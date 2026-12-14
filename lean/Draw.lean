import Allocate

/-! A Jensen inequality for a finite list of equal-weight columns,
with the exponent-zero count held fixed. -/
namespace Seven.Prices
open Tower Convex Mix Grid Pieces
set_option maxHeartbeats 1400000

theorem tally_const (c : Rat) (m : Nat) : tally (fun _ => c) m = (m:Rat)*c := by
  induction m with
  | zero => rw [tally];grind only
  | succ m ih => rw [tally,ih,Rat.natCast_add];grind only

theorem tally_nat (x : Nat → Nat) (m : Nat) :
    tally (fun i => (x i:Rat)) m = (count x m:Rat) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [tally,ih,count,Rat.natCast_add]

theorem tally_right (f : Table) (c : Rat) (m : Nat) :
    tally (fun i => f i*c) m = tally f m*c := by
  rw [Rat.mul_comm _ c,←tally_left]
  exact tally_eq (fun _ _ => Rat.mul_comm _ _)

theorem tally_nonneg {f : Table} {m : Nat} (h : ∀ i, i<m → 0 ≤ f i) : 0 ≤ tally f m := by
  have b := tally_mono (f:=fun _ => 0) h
  rw [tally_zero] at b;exact b

theorem average_count {f : Table} (v : Vex f) (a : Nat) (x : Nat → Nat) (m : Nat) :
    (m:Rat)*f (a+count x m) ≤ tally (fun j => f (a+m*x j)) m := by
  let i := a+count x m
  have y := tally_mono (e:=m) (f:=fun j => f i + (((a+m*x j:Nat):Rat)-(i:Rat))*delta f i)
    (g:=fun j => f (a+m*x j)) (fun j _ => v.support i _)
  simp only [Rat.natCast_add,Rat.natCast_mul] at y
  rw [tally_add,tally_const,tally_right,tally_sub,tally_add,tally_const,tally_left,tally_nat,
    tally_const] at y
  have e : (i:Rat) = (a:Rat)+(count x m:Rat) := Rat.natCast_add _ _
  rw [e,show (m:Rat)*a + (m:Rat)*(count x m:Rat) - (m:Rat)*((a:Rat)+(count x m:Rat)) = 0
    by grind only,Rat.zero_mul,Rat.add_zero] at y
  exact y

def slopeBound (f : Table) (s : Rat) := ∀ i, delta f i ≤ s

theorem lipschitz {f : Table} {s : Rat} (v : slopeBound f s) (a n : Nat) :
    f (a+n) ≤ f a+s*(n:Rat) := by
  induction n with
  | zero => rw [Nat.add_zero];grind only
  | succ n ih =>
    have b := v (a+n)
    rw [delta] at b
    rw [Nat.add_succ,Rat.natCast_add];grind only

theorem fare_slope (u : Vec) : slopeBound (fare u) (scaled (steep u)) := by
  intro i
  rw [fare_step]
  have le : delta (fare u) i ≤ delta (fare u) (max i u.size) :=
    (fare_vex u).steps (Nat.le_max_left _ _)
  rw [fare_step,fare_step,pref_after u (Nat.le_max_right _ _)] at le
  exact le

def draw (f : Table) (a z k : Nat) := (k:Rat)⁻¹*(f (a+k*z)-f a)

theorem draw_cap {f : Table} {s : Rat} (v : slopeBound f s) (a z : Nat)
    {k : Nat} (posk : 0 < k) : draw f a z k ≤ s*(z:Rat) := by
  have p := Rat.natCast_pos.mpr posk
  apply Rat.le_of_mul_le_mul_left _ p
  rw [draw,←Rat.mul_assoc,Rat.mul_inv_cancel _ (by grind only),Rat.one_mul]
  have b := lipschitz v a (k*z)
  rw [Rat.natCast_mul] at b;grind only

theorem draw_lip {f : Table} {s : Rat} (v : slopeBound f s) (a z y : Nat)
    {k : Nat} (posk : 0 < k) :
    draw f a (z+y) k ≤ draw f a z k + s*(y:Rat) := by
  have p := Rat.natCast_pos.mpr posk
  apply Rat.le_of_mul_le_mul_left _ p
  rw [draw,draw,Rat.mul_add,←Rat.mul_assoc,Rat.mul_inv_cancel _ (by grind only),
    Rat.one_mul,←Rat.mul_assoc,Rat.mul_inv_cancel _ (by grind only),Rat.one_mul,
    Nat.mul_add,←Nat.add_assoc]
  have b := lipschitz v (a+k*z) (k*y)
  rw [Rat.natCast_mul] at b;grind only

theorem draw_total {f : Table} (v : Vex f) (a : Nat) (x : Nat → Nat)
    {k : Nat} (posk : 0 < k) :
    f (a+count x k) - f a ≤ tally (fun j => draw f a (x j) k) k := by
  have p := Rat.natCast_pos.mpr posk
  apply Rat.le_of_mul_le_mul_left _ p
  unfold draw
  rw [tally_left,←Rat.mul_assoc,Rat.mul_inv_cancel _ (by grind only),Rat.one_mul,tally_sub,tally_const]
  have := average_count v a x k;grind only

#print axioms draw_total
end Seven.Prices
