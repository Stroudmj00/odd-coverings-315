import Coupon
import CutPrice

namespace Seven.Five
open Convex Mix Prices Tower Grid Pieces
set_option maxHeartbeats 1500000

theorem fare_expansion (u : Vec) (n : Nat) :
    fare u n = tally (fun j => scaled (atN u j)*Anchor.val (j+1) n) u.size := by
  have cat (xs ys : List Table) : allCost (xs++ys) n = allCost xs n + allCost ys n := by
    induction xs with
    | nil => rw [List.nil_append,allCost,Rat.zero_add]
    | cons f xs ih => simp only [List.cons_append,allCost,ih,Rat.add_assoc]
  have t (l : Nat) : allCost ((singles u l).map fare) n =
      tally (fun j => scaled (atN u j)*Anchor.val (j+1) n) l := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [singles,List.map_append,cat,ih,tally]
      simp only [List.map_cons,List.map_nil,allCost,Rat.add_zero,spike_fare (Nat.lt_succ_self l)]
      rfl
  rw [←singles_total u]
  exact t _

def credit (u : Vec) (D n : Nat) :=
  tally (fun j => scaled (atN u j)*token D n (j+1)) u.size

theorem credit_nn (u : Vec) (D n : Nat) : 0 ≤ credit u D n :=
  tally_nonneg (fun _ _ => Rat.mul_nonneg (scaled_nonneg _) (token_nn _ _ _))

theorem credit_inc (u : Vec) {D : Nat} (h : 0 < D) (n : Nat) :
    credit u D n ≤ credit u D (n+D) :=
  tally_mono fun _ _ => Rat.mul_le_mul_of_nonneg_left (token_inc h _ _) (scaled_nonneg _)

theorem credit_step (u : Vec) {D : Nat} (h : 0 < D) (n : Nat) :
    3*credit u D n = fare u (n+D)-fare u n + credit u D (n+D) := by
  unfold credit
  rw [fare_expansion,fare_expansion,←tally_left,←tally_sub,←tally_add]
  apply tally_eq
  intro j _
  rw [Rat.mul_comm (scaled _) (token _ _ _),←Rat.mul_assoc,token_step h]
  grind only

theorem reward_up (u : Vec) (D n : Nat) :
    (S:Rat)*credit u D n ≤ (reward u D n:Rat) := by
  have a (l : Nat) : (S:Rat)*tally (fun j => scaled (atN u j)*token D n (j+1)) l ≤
      (rewardSum u D n l:Rat) := by
    induction l with
    | zero => rw [tally,Rat.mul_zero,rewardSum];exact Rat.le_refl
    | succ l ih =>
      rw [tally,Rat.mul_add,rewardSum,Rat.natCast_add]
      refine Rat.le_trans (Rat.add_le_add_right.mpr ih) ?_
      apply Rat.add_le_add_left.mpr
      rw [←Rat.mul_assoc,scale_eq]
      split
      · next z => rw [z];simp
      apply to_ceil (rden_pos _ _ _)
      rw [Rat.natCast_mul,Rat.mul_comm (atN u l:Rat) (token _ _ _),←Rat.mul_assoc,
        token_mul,Rat.mul_comm]
      exact Rat.le_refl
  exact a _

#print axioms reward_up
end Seven.Five
