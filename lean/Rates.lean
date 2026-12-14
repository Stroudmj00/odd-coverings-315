import JointBound

namespace Seven.Five
open Convex Mix Prices Tower Grid Pieces Check
set_option maxHeartbeats 1500000

def rho4 (r : Nat) := 4*powW 5 (r+2)
def rate4 (r : Nat) := rho4 r*((r+1:Nat):Rat)⁻¹
def portion (r : Nat) := rate4 r*((r+2:Nat):Rat)⁻¹

theorem inner_rate {r M : Nat} (h : r+1<M) : rate M r=rate4 r := by
  rw [rate,rho,if_neg (by omega)];rfl

theorem portion_nn (r : Nat) : 0 ≤ portion r := by
  rw [portion,←inner_rate (show r+1<r+2 by omega)]
  exact Rat.mul_nonneg (rate_pos _ _)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.succ_pos _))))

theorem return_rate (r : Nat) : portion r*((r+2:Nat):Rat)=rate4 r := by
  rw [portion,Rat.mul_assoc,Rat.inv_mul_cancel _
    (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos _))),Rat.mul_one]

theorem return_rho (r : Nat) : rate4 r*((r+1:Nat):Rat)=rho4 r := by
  rw [rate4,Rat.mul_assoc,Rat.inv_mul_cancel _
    (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos _))),Rat.mul_one]

theorem return_four (r : Nat) : rho4 r*((5^(r+2):Nat):Rat)=4 := by
  rw [rho4,Rat.mul_assoc,Rat.mul_comm (powW _ _),powW_cancel (by decide),Rat.mul_one]

theorem fee_rate (r : Nat) {x : Rat} {z : Nat} (h : x ≤ (z:Rat)) :
    rate4 r*x ≤ (Grid.ceil (4*z) (5^(r+2)*(r+1)):Rat) := by
  apply to_ceil (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _))
  rw [Rat.natCast_mul,Rat.natCast_mul,←Rat.mul_assoc, Rat.mul_comm _ (rate4 _),
    Rat.mul_comm ((5^(r+2):Nat):Rat),←Rat.mul_assoc,return_rho,return_four]
  exact Rat.mul_le_mul_of_nonneg_left h (by decide +kernel)

theorem fee_first (r : Nat) {x : Rat} {z : Nat} (h : x ≤ (z:Rat)) :
    portion r*x ≤ (Grid.ceil (4*z) (5^(r+2)*(r+1)*(r+2)):Rat) := by
  apply to_ceil (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _))
    (Nat.succ_pos _))
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_mul,←Rat.mul_assoc, Rat.mul_comm _ (portion _),
    Rat.mul_comm _ ((r+2:Nat):Rat),←Rat.mul_assoc,return_rate,
    Rat.mul_comm ((5^(r+2):Nat):Rat),←Rat.mul_assoc,return_rho,return_four]
  exact Rat.mul_le_mul_of_nonneg_left h (by decide +kernel)

theorem fee_other (r : Nat) {x : Rat} {z : Nat} (h : x ≤ (z:Rat)) :
    portion r*((r+1:Nat):Rat)*x ≤ (Grid.ceil (4*z) (5^(r+2)*(r+2)):Rat) := by
  apply to_ceil (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _))
  have a : (((5^(r+2):Nat):Rat)*((r+2:Nat):Rat))*(portion r*((r+1:Nat):Rat)) =
      portion r*((r+2:Nat):Rat)*((r+1:Nat):Rat)*((5^(r+2):Nat):Rat) := by grind only
  rw [Rat.natCast_mul,Rat.natCast_mul,←Rat.mul_assoc,a,return_rate,return_rho,return_four]
  exact Rat.mul_le_mul_of_nonneg_left h (by decide +kernel)

#print axioms fee_other
end Seven.Five
