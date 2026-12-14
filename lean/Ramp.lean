import Transport

/-! A multiplier table valid at every prime p and every positive cut t
strictly below p-1. -/
namespace Seven.Convex
open Tower
set_option maxHeartbeats 1200000

structure Fit (p t : Nat) : Prop where
  pos : 1 ≤ t
  lt : t < p-1

def base (p t i : Nat) : Rat := ((p-1-min i t:Nat):Rat)
def ramp (p t : Nat) : Table := fun i => Far.ratio p (min i t)
def qrate (p t : Nat) : Table := fun i => ramp p t i * (p:Rat)⁻¹
def tax (p t i : Nat) : Rat := ((i-t:Nat):Rat) / ((p-1-t:Nat):Rat)

theorem rmul_cancel {x a b : Rat} (hp : 0 < x) (e : a*x=b*x) : a=b := by
  have t := congrArg (fun z => z*x⁻¹) e
  dsimp only at t
  rw [Rat.mul_assoc,Rat.mul_assoc,Rat.mul_inv_cancel _ (by grind only),Rat.mul_one,Rat.mul_one] at t
  exact t

namespace Fit
variable {p t : Nat} (h : Fit p t)
include h

theorem prime_pos : 1 < p := by have := h.lt; omega

theorem base_pos (i : Nat) : 0 < base p t i := by
  have := h.lt
  exact Rat.natCast_pos.mpr (by omega)

theorem base_next {i : Nat} (le : i < t) :
    base p t (i+1) + 1 = base p t i := by
  have := h.lt
  change ((p-1-min (i+1) t:Nat):Rat) + ((1:Nat):Rat) = ((p-1-min i t:Nat):Rat)
  rw [←Rat.natCast_add,show p-1-min (i+1) t + 1 = p-1-min i t by omega]

omit h in theorem base_cut : base p t t = ((p-1-t:Nat):Rat) := by rw [base,Nat.min_self]

omit h in theorem base_le {i j : Nat} (le : i ≤ j) : base p t j ≤ base p t i :=
  Rat.natCast_le_natCast.mpr (by omega)

theorem factor (i : Nat) : ramp p t i * base p t i = ((p-1:Nat):Rat) :=
  Far.ratio_eq (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) h.lt)

theorem ramp_nn (i : Nat) : 0 ≤ ramp p t i := by
  apply Rat.le_of_mul_le_mul_right _ (h.base_pos i)
  rw [Rat.zero_mul,h.factor]
  exact Rat.natCast_nonneg

theorem ramp_le {i j : Nat} (le : i ≤ j) : ramp p t i ≤ ramp p t j := by
  apply Rat.le_of_mul_le_mul_right _ (h.base_pos j)
  have a := Rat.mul_le_mul_of_nonneg_left (base_le (p:=p) (t:=t) le) (h.ramp_nn i)
  rw [h.factor] at a
  rw [h.factor];exact a

theorem ramp_cap (i : Nat) : ramp p t i ≤ (p:Rat) := by
  have := h.lt
  have b := Rat.natCast_le_natCast.mpr (show 1 ≤ p-1-min i t by omega)
  have c := Rat.mul_le_mul_of_nonneg_left b (h.ramp_nn i)
  change ramp p t i * 1 ≤ ramp p t i * base p t i at c
  rw [Rat.mul_one,h.factor] at c
  exact Rat.le_trans c (Rat.natCast_le_natCast.mpr (Nat.sub_le _ _))

theorem rate : Rate (qrate p t) := by
  have pos := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt h.prime_pos)
  have hi := Rat.le_of_lt (Rat.inv_pos.mpr pos)
  refine ⟨?_,fun i _ => Rat.mul_nonneg (h.ramp_nn i) hi,?_⟩
  · intro i _
    exact sub_nn (Rat.mul_le_mul_of_nonneg_right (h.ramp_le (Nat.le_succ i)) hi)
  · intro i _
    have b := Rat.mul_le_mul_of_nonneg_right (h.ramp_cap i) hi
    rw [Rat.mul_inv_cancel _ (by grind only)] at b
    exact b

theorem q_step {i : Nat} (hi : i < t) :
    delta (qrate p t) i * base p t (i+1) = qrate p t i := by
  have x := h.factor i
  rw [←h.base_next hi] at x
  have a := h.factor (i+1)
  have e : (ramp p t (i+1) - ramp p t i) * base p t (i+1) = ramp p t i := by grind only
  have b := congrArg (fun u => u*(p:Rat)⁻¹) e
  unfold delta qrate; grind only

theorem q_bend {i : Nat} (lo : 1 ≤ i) (hi : i+1 < t) :
    delta (qrate p t) i ≤ delta (qrate p t) (i+1) := by
  apply Rat.le_of_mul_le_mul_right _ (h.base_pos (i+2))
  rw [h.q_step hi]
  have a := Rat.mul_le_mul_of_nonneg_left (base_le (p:=p) (t:=t) (Nat.le_succ (i+1))) (h.rate.rising i lo)
  rw [h.q_step (show i < t by omega)] at a
  exact Rat.le_trans a (h.rate.rising.mono lo (Nat.le_succ i))

theorem tax_id (i : Nat) :
    ramp p t i * (1-((p-1:Nat):Rat)⁻¹*(i:Rat)) = 1-tax p t i := by
  let l := ((p-1:Nat):Rat)
  have lt := h.lt
  have lp : 0 < l := Rat.natCast_pos.mpr (by omega)
  have iv : l*l⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind only)
  have b := h.base_pos i
  apply rmul_cancel b
  change ramp p t i * (1-l⁻¹*(i:Rat)) * base p t i = _
  have f : ramp p t i * base p t i = l := h.factor i
  have a : ramp p t i * (1-l⁻¹*(i:Rat)) * base p t i = l-(i:Rat) := by
    rw [show ∀ u v w : Rat, u*v*w=u*w*v from fun _ _ _ => by grind only,f]
    rw [Tower.mul_sub,Rat.mul_one,←Rat.mul_assoc,iv,Rat.one_mul]
  rw [a]
  by_cases z : i ≤ t
  · have y : tax p t i = 0 := by rw [tax,Nat.sub_eq_zero_of_le z,Rat.div_def];exact Rat.zero_mul _
    have d := Rat.natCast_add (p-1-i) i
    rw [Nat.sub_add_cancel (by omega)] at d
    rw [y,base,Nat.min_eq_left z];unfold l;grind only
  · have u : base p t i = ((p-1-t:Nat):Rat) := by rw [base,Nat.min_eq_right (by omega : t ≤ i)]
    have z1 := Rat.natCast_add (p-1-t) t
    rw [Nat.sub_add_cancel (by omega)] at z1
    have z2 := Rat.natCast_add (i-t) t
    rw [Nat.sub_add_cancel (by omega)] at z2
    rw [u] at b
    rw [Tower.sub_mul,u,tax,Rat.div_mul_cancel (by grind only)]
    unfold l; grind only

theorem tax_nn (i : Nat) : 0 ≤ tax p t i := by
  have b := h.base_pos t
  rw [base_cut] at b
  rw [tax,Rat.div_def]
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr b))

theorem end_charge {u : Rat} (nn : 0 ≤ u) (i : Nat) (b : Rat) :
    1 + ramp p t i * (b - loss (p-1) u i) ≤
      tax p t i + u + ramp p t i * b := by
  have a := Rat.mul_nonneg (h.tax_nn i) nn
  rw [loss,Tower.mul_sub (ramp p t i),←Rat.mul_assoc (ramp p t i),h.tax_id]
  grind only

end Fit
end Seven.Convex
