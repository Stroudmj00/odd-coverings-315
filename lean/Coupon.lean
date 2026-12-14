import CouponCode
import TailLimit

namespace Seven.Five
open Convex Mix Prices Tower Grid Pieces
set_option maxHeartbeats 1500000

def token (D n t : Nat) := (rewardNum D n t:Rat)/(rewardDen D n t:Rat)

theorem rden_pos (D n t : Nat) : 0 < rewardDen D n t :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem token_mul (D n t : Nat) :
    (rewardDen D n t:Rat)*token D n t = (rewardNum D n t:Rat) := by
  rw [token,Rat.mul_comm]
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (rden_pos _ _ _)))

theorem token_nn (D n t : Nat) : 0 ≤ token D n t := by
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (rden_pos D n t))
  rw [token_mul,Rat.mul_zero];exact Rat.natCast_nonneg

theorem token_small {D n t : Nat} (l : t-n < D) :
    6*token D n t = 3*(D:Rat)-2*((t-n:Nat):Rat) := by
  have e := token_mul D n t
  rw [rewardNum,rewardDen,Nat.div_eq_of_lt l,Nat.pow_zero,Nat.mul_one,
    Nat.mod_eq_of_lt l,cast_sub (by omega),Rat.natCast_mul,Rat.natCast_mul] at e
  exact e

theorem token_far {D n t : Nat} (h : 0 < D) (l : D ≤ t-n) :
    3*token D n t = token D (n+D) t := by
  have a : t-n=t-(n+D)+D := by omega
  have e := token_mul D n t
  have q := token_mul D (n+D) t
  have d : rewardDen D n t = rewardDen D (n+D) t*3 := by
    rw [rewardDen,rewardDen,a,Nat.add_div_right _ h,Nat.pow_succ,Nat.mul_assoc]
  have u : rewardNum D n t = rewardNum D (n+D) t := by
    rw [rewardNum,rewardNum,a,Nat.add_mod_right]
  rw [d,u,Rat.natCast_mul,Rat.mul_assoc] at e
  have p := Rat.natCast_pos.mpr (rden_pos D (n+D) t)
  apply Rat.le_antisymm
  · apply Rat.le_of_mul_le_mul_left _ p
    rw [q,←e];exact Rat.le_refl
  apply Rat.le_of_mul_le_mul_left _ p
  rw [q,←e];exact Rat.le_refl

theorem token_inc {D : Nat} (h : 0 < D) (n t : Nat) :
    token D n t ≤ token D (n+D) t := by
  rcases Nat.lt_or_ge (t-n) D with l|l
  · have a := token_small l
    have b := token_small (show t-(n+D) < D by omega)
    rw [show t-(n+D)=0 by omega] at b
    have e := Rat.natCast_nonneg (a:=t-n)
    grind only
  have a := token_nn D n t
  rw [←token_far h l]
  grind only

theorem hinge_diff {D n t : Nat} (l : t-n < D) :
    Anchor.val t (n+D) - Anchor.val t n = (D:Rat)-((t-n:Nat):Rat) := by
  have e : n+D-t+(t-n)=n-t+D := by omega
  have z := congrArg (fun i : Nat => (i:Rat)) e
  simp only [Rat.natCast_add] at z
  unfold Anchor.val Anchor.hinge;grind only

theorem token_step {D : Nat} (h : 0 < D) (n t : Nat) :
    3*token D n t = Anchor.val t (n+D)-Anchor.val t n + token D (n+D) t := by
  rcases Nat.lt_or_ge (t-n) D with l|l
  · have a := token_small l
    have b := token_small (show t-(n+D) < D by omega)
    rw [show t-(n+D)=0 by omega] at b
    rw [hinge_diff l];grind only
  rw [token_far h l]
  unfold Anchor.val Anchor.hinge
  rw [show n+D-t=0 by omega,show n-t=0 by omega,Rat.sub_self,Rat.zero_add]

#print axioms token_step
end Seven.Five
