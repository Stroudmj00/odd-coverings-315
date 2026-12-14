import DeepCost

namespace Seven.Five
open Convex Mix Prices Tower 
set_option maxHeartbeats 1500000

def allowance : Rat := (40000:Rat)⁻¹

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem tail_arithmetic : distant 12 + (firstFees + distant 8) ≤ allowance := by
  decide +kernel

theorem joint_tail {f g : Table} (a : Major 12 f) (b : Major 8 g)
    (z : ∀ n, n ≤ 226 → g n=0) {M : Nat} (h : 17 ≤ M) :
    tails M 17 f + (stamp M 1 g + tails M 0 g) ≤ allowance :=
  Rat.le_trans (Rat.le_trans
    (Rat.add_le_add_right.mpr (distant_bound (by decide +kernel) a M))
    (Rat.add_le_add_left.mpr (quiet_bound b z h))) tail_arithmetic

#print axioms joint_tail
end Seven.Five
