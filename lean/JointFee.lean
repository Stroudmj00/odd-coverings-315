import Rates

namespace Seven.Five
open Convex Mix Prices Tower Grid Pieces Check
set_option maxHeartbeats 1500000

def jointPay (z : Charges3) (e g : Rat) (p : Point) (i : Cell) :=
  (spanSize p i:Rat)*(z.value:Rat) + e*1800*(z.anchor:Rat) + g*1800*(z.other:Rat)

theorem joint_scaled (q : Field) (u : Vec) (a b : Key) (i : Cell) (r : Nat)
    {e g : Rat} (he : 0 ≤ e) (hg : 0 ≤ g) :
    factor*(portion r*combined u r (baseN a b i r) (q.span i) e g) ≤
    q.avg (fun p => jointPay (charge u (hits a i) (hits b i) r) e g p i) := by
  let n := baseN a b i r
  have s := Rat.mul_le_mul_of_nonneg_left
    (fee_rate r (show (S:Rat)*fare u n ≤ (valN u n:Rat) by rw [val_eq];exact Rat.le_refl)) (q.span_nn i)
  have x := Rat.mul_le_mul_of_nonneg_left (fee_first r (reward_up u (r+2) n)) he
  have y := Rat.mul_le_mul_of_nonneg_left (fee_other r (reward_up u (r+2) n)) hg
  rw [←return_rate] at s
  simp only [jointPay,charge,hits_eq,q.avg.add,q.avg.right,q.avg_fixed,q.span_size]
  unfold combined factor
  unfold n at s x y
  unfold baseN at s x y ⊢
  grind only

theorem Region.joint_fee {M : Nat} {q : Field} {i : Cell} (E : Region M q i)
    (F : Frame) (P : Marks) (u : Vec) {r : Nat} (hr : r+1<M) (j : Nat) :
    factor*(rate M r*E.jointTerm F P (fare u) r j) ≤ q.avg (fun p =>
      jointPay (charge u (hits (key F P 0) i) (hits (key F P (j+1)) i) r)
        (freq F P 0 i M) (freq F P (j+1) i M) p i) := by
  have h := Rat.mul_le_mul_of_nonneg_left (E.joint_bound F P u r j) (portion_nn r)
  rw [←Rat.mul_assoc,return_rate,←inner_rate hr] at h
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt factor_pos))
    (joint_scaled _ _ _ _ _ _ (freq_nn _ _ _ _ _) (freq_nn _ _ _ _ _))

#print axioms Region.joint_fee
end Seven.Five
