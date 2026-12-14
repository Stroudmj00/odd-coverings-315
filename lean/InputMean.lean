import Means

namespace Seven.Convex
open Tower Mix Nesting
set_option maxHeartbeats 1200000

def pureFn (p : Nat) (n : Counts) (i : Nat) : Rat := (n (p^i) : Rat)

def sample (p : Nat) (hp : 0 < p) (H : Nat) : Law Nat := geom p hp 1 H

def lev (p : Nat) (hp : 0 < p) (H : Nat) (n : Counts) :=
  mean (pureFn p n) (sample p hp H)

def rise (p : Nat) (hp : 0 < p) (H : Nat) (n : Counts) (F : Price) :=
  (p:Rat)⁻¹ * (mean (pathAt p n F) (sample p hp H) - F n)

theorem spec_pure {p : Nat} (hp : 0 < p) (n : Counts) (H : Nat) :
    ((p^H:Nat):Rat)*lev p hp H n =
    ((p-1:Nat):Rat)*(pureWeight p n H : Rat) + pureFn p n (H+1) := by
  rw [lev,sample,roll_eq]
  induction H with
  | zero =>
    rw [roll,pureWeight]
    change _ = _*0 + _
    rw [Rat.mul_zero,Rat.zero_add]
  | succ H ih =>
    rw [roll_last hp,ih,pureWeight,Rat.natCast_add,Rat.natCast_mul,
      show 1+H=H+1 by omega,pred_cast hp]
    unfold pureFn; grind only

theorem move_mul (x y z : Rat) : x*(y*z) = y*(x*z) := by grind only

theorem spec_rise {p : Nat} (hp : 0 < p) (n : Counts) (F : Price) (H : Nat) :
    (p:Rat)*(((p^H:Nat):Rat)*rise p hp H n F) = increment p n F (H+1) := by
  have r := roll_increments hp n F (H+1)
  rw [roll,←roll_eq p hp, Nat.pow_succ,Rat.natCast_mul,pred_cast hp] at r
  have e : pathAt p n F 0 = F n := rfl
  rw [e] at r
  have pos := Rat.natCast_pos.mpr hp
  rw [rise,sample,move_mul (p:Rat),←Rat.mul_assoc (p:Rat),
    Rat.mul_inv_cancel _ (by grind only),Rat.one_mul]
  grind only

theorem rise_lower {p : Nat} (hp : 0 < p) (n : Counts) {F : Price} (g : Good F) (H : Nat) :
    increment p n F H ≤ ((p^H:Nat):Rat)*rise p hp H n F := by
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr hp)
  have h : F (capacity p n H) ≤ F (capacity p n (H+1)) := monotone g (grow p H 1 n)
  rw [spec_rise]
  conv => rhs; rw [increment]
  grind only

theorem rise_nn {p : Nat} (hp : 0 < p) (n : Counts) {F : Price} (g : Good F) (H : Nat) :
    0 ≤ rise p hp H n F := by
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (Nat.pow_pos hp (n:=H)))
  rw [Rat.mul_zero]
  exact Rat.le_trans (inc_pos g p H n) (rise_lower hp n g H)

theorem rise_scale {p : Nat} (hp : 0 < p) (n : Counts) (c : Rat) (F : Price) (H : Nat) :
    rise p hp H n (fun i => c * F i) = c * rise p hp H n F := by
  unfold rise pathAt
  rw [left]
  grind only

theorem lev_bound {p : Nat} (hp : 1 < p) (n : Counts) (H : Nat) :
    (pureWeight p n H : Rat) ≤
      ((p^H:Nat):Rat) * (((p-1:Nat):Rat)⁻¹ * lev p (Nat.zero_lt_of_lt hp) H n) := by
  have u : 0 < ((p-1:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
  apply Rat.le_of_mul_le_mul_left _ u
  rw [move_mul ((p-1:Nat):Rat),←Rat.mul_assoc ((p-1:Nat):Rat),
    Rat.mul_inv_cancel _ (by grind only),Rat.one_mul,spec_pure]
  have v : 0 ≤ pureFn p n (H+1) := Rat.natCast_nonneg
  grind only

def lead (xs : Family) : Price := fun n => Convex.cost n xs

theorem Needed.deficit {b H p : Nat} {xs : Family} (need : Needed (b*p) H xs) (hp : Prime p)
    {R : System} (ok : Allowed b H R) (hc : Covers R)
    {n : Counts} (le : below (counts R) n) (ones : below Branches.one n)
    (small : lead xs n ≤ 1) :
    (1-((p-1:Nat):Rat)⁻¹ * lev p (Nat.zero_lt_of_lt hp.1) H n) * (1-lead xs n) ≤
      rise p (Nat.zero_lt_of_lt hp.1) H n (lead xs) := by
  have up := Far.unitpos
  have a := Rat.mul_le_mul_of_nonneg_left small (Rat.le_of_lt up)
  rw [Rat.mul_one] at a
  have t := actual_deficit hp ok hc le ones (priced_good xs) need.adequate a
  let pp := Nat.zero_lt_of_lt hp.1
  have u := Rat.le_trans t (rise_lower pp n (priced_good xs) H)
  change (_-_) * (unit-unit*lead xs n) ≤ _ * rise p pp H n (fun y => unit * lead xs y) at u
  rw [rise_scale] at u
  have v := Rat.mul_le_mul_of_nonneg_right (lev_bound hp.1 n H)
    (show 0 ≤ 1-lead xs n by grind only)
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (Nat.pow_pos pp (n:=H)))
  have r := Rat.mul_le_mul_of_nonneg_left v (Rat.le_of_lt up)
  apply Rat.le_of_mul_le_mul_left _ up
  grind only

#print axioms Needed.deficit
end Seven.Convex
