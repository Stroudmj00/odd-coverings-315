import Ramp

namespace Seven.Convex
open Tower Mix
set_option maxHeartbeats 1100000

theorem width_pos {f : Table} (v : Vex f) (k i : Nat) : 0 ≤ width f k i :=
  sub_nn (v.mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)))

theorem width_rising {f : Table} (v : Vex f) (k : Nat) : Rising (width f k) := by
  intro i _
  have a := v.gain (Nat.le_mul_of_pos_left i (Nat.succ_pos k)) 1
  have b := v.mono (show (k+1)*i+1 ≤ (k+1)*(i+1) by rw [Nat.mul_succ];omega)
  unfold delta width; grind only

theorem wide_pos {f : Table} (v : Vex f) (x : Law Nat) (i : Nat) : 0 ≤ wide x f i := by
  have a := mean_le (x:=x) (f:=fun _ => 0) (g:=fun k => width f k i)
    (fun k => width_pos v k i)
  rw [const_mean] at a; exact a

theorem wide_rising {f : Table} (v : Vex f) (x : Law Nat) : Rising (wide x f) := by
  intro i hi
  apply sub_nn
  exact mean_le (x:=x) (f:=fun k => width f k i) (g:=fun k => width f k (i+1))
    (fun k => (width_rising v k).mono hi (Nat.le_succ _))

def pureCharge (p t : Nat) (D : Table) : Table :=
  fun i => tax p t i + transfer (qrate p t) D i

def Permit (p t : Nat) (D : Table) := qrate p t t * D t ≤ 1

namespace Fit
variable {p t : Nat} (h : Fit p t)

theorem early {i : Nat} (hi : i < t) (one : 1 ≤ i) (D : Table) :
    delta (pureCharge p t D) i = delta (qrate p t) i * D (i+1) := by
  have a := transfer_step (qrate p t) D one
  have b : tax p t i = tax p t (i+1) := by
    rw [tax,tax,Nat.sub_eq_zero_of_le (by omega : i ≤ t),Nat.sub_eq_zero_of_le hi]
  rw [delta,pureCharge,pureCharge,b]
  rw [delta] at a
  grind only

theorem late {i : Nat} (hi : t ≤ i) (one : 1 ≤ i) (D : Table) :
    delta (pureCharge p t D) i = ((p-1-t:Nat):Rat)⁻¹ := by
  have e : delta (qrate p t) i = 0 := by
    rw [delta,qrate,qrate,ramp,ramp,Nat.min_eq_right hi,Nat.min_eq_right (show t ≤ i+1 by omega),
      Rat.sub_self]
  have a := transfer_step (qrate p t) D one
  rw [e,Rat.zero_mul,delta] at a
  rw [delta,pureCharge,pureCharge,tax,tax,show i+1-t=i-t+1 by omega,
      Rat.natCast_add,Rat.div_def,Rat.div_def]
  grind only

include h

theorem charge_shape {D : Table} (d : Rising D) (n : ∀ i, 0 ≤ D i)
    (safe : Permit p t D) : Vex (pureCharge p t D) := by
  have a := h.pos
  have b := h.base_pos t
  rw [base_cut] at b
  apply from_deltas
  · have u := h.tax_nn 1
    have y := Rat.mul_nonneg (h.rate.pos 1 (by decide)) (n 1)
    rw [pureCharge,transferred _ _ (by decide : 1 ≤ 1),pay,prefix_one]
    grind only
  · simp only [pureCharge,transfer,tax,Nat.sub_eq_zero_of_le a,Nat.zero_sub,
      show max 1 0 = 1 from rfl,show max 1 1 = 1 from rfl]
  · intro i hi
    rcases Nat.lt_or_ge i t with e|e
    · rw [early e hi]
      exact Rat.mul_nonneg (h.rate.rising i hi) (n (i+1))
    rw [late e hi]
    exact Rat.le_of_lt (Rat.inv_pos.mpr b)
  · intro i hi
    have hi' : 1 ≤ i+1 := by omega
    rcases Nat.lt_or_ge i t with e|e
    · rw [early e hi]
      rcases Nat.lt_or_ge (i+1) t with l|l
      · rw [early l hi']
        have y := Rat.mul_le_mul_of_nonneg_right (h.q_bend hi l) (n (i+1))
        have r := Rat.mul_le_mul_of_nonneg_left (d.mono hi' (Nat.le_succ _))
          (h.rate.rising _ hi')
        exact Rat.le_trans y r
      have eq : i+1=t := by omega
      rw [late l hi',eq]
      apply Rat.le_of_mul_le_mul_right _ b
      rw [Rat.inv_mul_cancel _ (by grind only)]
      have z := h.q_step e
      rw [eq,base_cut] at z
      rw [show ∀ a b c : Rat, a*b*c=a*c*b from fun _ _ _ => by grind only,z]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
        (h.rate.rising.mono hi (Nat.le_of_lt e)) (n t)) safe
    rw [late e hi,late (by omega : t ≤ i+1) hi']
    exact Rat.le_refl

end Fit

theorem discounted {p t b H : Nat} {xs : Family} (need : Needed (b*p) H xs)
    (hp : Prime p) (fit : Fit p t) (safe : Permit p t (wide
      (sample p (Nat.zero_lt_of_lt hp.1) H) (diag xs))) :
    let x := sample p (Nat.zero_lt_of_lt hp.1) H
    let h := pureCharge p t (wide x (diag xs))
    let ys := transport p fit.rate x xs
    ∃ zs, Needed b H (zs++ys) ∧ ∀ n, lead zs n = mean (fun d => h (n d))
      (pureLaw p (Nat.zero_lt_of_lt hp.1) H) := by
  let pp := Nat.zero_lt_of_lt hp.1
  let x := sample p pp H
  let ys := transport p fit.rate x xs
  have v := fit.charge_shape (wide_rising (diag_vex xs) x) (wide_pos (diag_vex xs) x) safe
  apply apply_grid hp need v (l:=ramp p t)
    (fun i _ _ => fit.ramp_nn i) (fun i _ _ => fit.ramp_le (Nat.le_succ i))
  intro n ones i lo _
  have a := fit.end_charge (cost_nonneg xs n) i (rise p pp H n (lead xs))
  have u := via_le p fit.rate x xs n ones lo
  unfold rise at a
  unfold pureCharge
  change 1 + ramp p t i * (_ - loss (p-1) (cost n xs) i) ≤
    tax p t i + transfer (qrate p t) (wide x (diag xs)) i + cost n (transport p fit.rate x xs)
  unfold rise
  change 1 + ramp p t i * ((p:Rat)⁻¹ * (mean (pathAt p n (lead xs)) x - cost n xs) -
    loss (p-1) (cost n xs) i) ≤ _
  change 1 + ramp p t i * ((p:Rat)⁻¹ * (mean (pathAt p n (lead xs)) x - cost n xs) -
    loss (p-1) (cost n xs) i) ≤ tax p t i + cost n xs +
    ramp p t i * ((p:Rat)⁻¹ * (mean (pathAt p n (lead xs)) x - cost n xs)) at a
  exact Rat.le_trans a (by
    rw [Rat.add_assoc,←Rat.mul_assoc (ramp p t i),show ramp p t i*(p:Rat)⁻¹=qrate p t i by rfl]
    grind only)

#print axioms discounted
end Seven.Convex
