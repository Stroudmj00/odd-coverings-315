import PrimeBlocks

/-! Unnormalized truncated geometric averages. The last prefix receives
the entire remaining weight, for arbitrary finite height. -/
namespace Seven.Tower
open Nesting
set_option maxHeartbeats 1200000

def roll (p : Nat) (f : Nat → Rat) (k : Nat) : Nat → Rat
  | 0 => f k
  | h+1 => ((p-1 : Nat) : Rat) * ((p^h : Nat) : Rat) * f k + roll p f (k+1) h

theorem pred_cast {p : Nat} (hp : 0 < p) : ((p-1:Nat):Rat) = (p:Rat)-1 := by
  have ep := Rat.natCast_add (p-1) 1
  rw [Nat.sub_add_cancel hp] at ep
  change (p:Rat) = ((p-1:Nat):Rat) + 1 at ep
  grind only

theorem roll_last {p : Nat} (hp : 0 < p) (f : Nat → Rat) (k h : Nat) :
    roll p f k (h+1) = (p:Rat)*roll p f k h + (f (k+h+1)-f (k+h)) := by
  induction h generalizing k with
  | zero =>
    simp only [roll,Nat.pow_zero,Nat.add_zero,pred_cast hp]
    change ((p:Rat)-1)*1*f k+_ = _
    grind only
  | succ h ih =>
    conv => rhs; rw [roll]
    rw [roll,ih,Nat.pow_succ,Rat.natCast_mul,
      show k+1+h = k+(h+1) by omega]
    grind only

def pathAt (p : Nat) (n : Counts) (F : Price) (j : Nat) : Rat := F (capacity p n j)

theorem roll_increments {p : Nat} (hp : 0 < p) (n : Counts) (F : Price) (h : Nat) :
    roll p (pathAt p n F) 0 h =
      ((p^h : Nat):Rat)*F n + increment p n F h := by
  induction h with
  | zero =>
    rw [roll,Nat.pow_zero,increment,pathAt,capacity]
    change F n = 1*F n + 0
    grind only
  | succ h ih =>
    rw [roll_last hp,ih,increment,Nat.pow_succ,Rat.natCast_mul,Nat.zero_add]
    unfold pathAt
    grind only

theorem roll_bound {p : Nat} (f T : Nat → Rat)
    (cap : ∀ k, f k ≤ T k)
    (step : ∀ k, ((p-1:Nat):Rat)*f k + T (k+1) ≤ (p:Rat)*T k)
    (k h : Nat) : roll p f k h ≤ ((p^h:Nat):Rat)*T k := by
  induction h generalizing k with
  | zero =>
    rw [roll,Nat.pow_zero]
    change f k ≤ 1*T k
    rw [Rat.one_mul]; exact cap k
  | succ h ih =>
    have a := ih (k+1)
    have z := Rat.mul_le_mul_of_nonneg_left (step k) (Rat.natCast_nonneg (a:=p^h))
    rw [roll,Nat.pow_succ,Rat.natCast_mul]
    grind only

theorem roll_mono (p : Nat) {f g : Nat → Rat} (le : ∀ j, f j ≤ g j)
    (k h : Nat) : roll p f k h ≤ roll p g k h := by
  induction h generalizing k with
  | zero => exact le k
  | succ h ih =>
    have a := Rat.mul_le_mul_of_nonneg_left (le k)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a:=p-1)) (Rat.natCast_nonneg (a:=p^h)))
    rw [roll,roll]
    exact Rat.le_trans (Rat.add_le_add_right.mpr a) (Rat.add_le_add_left.mpr (ih _))

def mixed (p : Nat) (c : Rat) (n : Counts) (F : Price) (h : Nat) : Rat :=
  F n + c * (increment p n F h / ((p^h:Nat):Rat))

theorem sub_mul (x y z : Rat) : (x-y)*z = x*z-y*z := by grind only
theorem mul_sub (x y z : Rat) : x*(y-z) = x*y-x*z := by grind only

theorem mixed_bound {p : Nat} (hp : 0 < p) (n : Counts) (F : Price) (h : Nat)
    {c : Rat} (lo : 0 ≤ c) (hi : c ≤ (p:Rat)) (g : Nat → Rat)
    (le : ∀ j, pathAt p n F j ≤ g j) :
    mixed p c n F h ≤ g 0 + c * (roll p g 0 h / ((p^h:Nat):Rat) - g 0) := by
  have pos : 0 < ((p^h:Nat):Rat) := Rat.natCast_pos.mpr (Nat.pow_pos hp)
  have eq := roll_increments hp n F h
  have a : F n ≤ g 0 := le 0
  have comp : ((p^h:Nat):Rat) * F n + c * increment p n F h ≤
      ((p^h:Nat):Rat) * g 0 + c*(roll p g 0 h - ((p^h:Nat):Rat) * g 0) := by
    rw [show increment p n F h = roll p (pathAt p n F) 0 h - ((p^h:Nat):Rat) * F n by grind only]
    cases h with
    | zero =>
      rw [roll,roll,Nat.pow_zero]
      change 1*F n + c*(F n - 1*F n) ≤ 1*g 0 + c*(g 0 - 1*g 0)
      grind only
    | succ h =>
      have x := Rat.mul_le_mul_of_nonneg_left (roll_mono p le 1 h) lo
      have y := Rat.mul_le_mul_of_nonneg_left a
        (Rat.mul_nonneg (show 0 ≤ (p:Rat)-c by grind only) (Rat.natCast_nonneg (a:=p^h)))
      rw [roll,roll,Nat.pow_succ,Rat.natCast_mul,pred_cast hp,
        show pathAt p n F 0 = F n by rfl]
      grind only
  apply Rat.le_of_mul_le_mul_right _ pos
  have d1 := Rat.div_mul_cancel (a:=increment p n F h) (show ((p^h:Nat):Rat) ≠ 0 by grind)
  have d2 := Rat.div_mul_cancel (a:=roll p g 0 h) (show ((p^h:Nat):Rat) ≠ 0 by grind)
  rw [mixed,Rat.add_mul,Rat.mul_assoc c,d1,Rat.add_mul,Rat.mul_assoc c,sub_mul,d2,
    Rat.mul_comm (F n),Rat.mul_comm (g 0)]
  exact comp

#print axioms mixed_bound
end Seven.Tower
