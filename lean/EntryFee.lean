import EntryBound

namespace Seven.Five
open Convex Mix Prices Tower Grid Pieces Check
set_option maxHeartbeats 1500000

def entryPay (t : Chart) (a : Key) (e : Rat) (p : Point) (i : Cell) :=
  (anchorSize p i:Rat)*((Check.get t.first (hits a i):Nat):Rat) +
  e * (headroom p i:Rat)*((Check.get t.bonus (hits a i):Nat):Rat)

theorem entry_scaled (q : Field) (u : Vec) (a : Key) (i : Cell) {e : Rat} (he : 0 ≤ e) :
    factor*((q.area i-powW 5 1*q.span i)*fare u (base a i) +
      (q.ceiling i-powW 5 1)*e*credit u 1 (base a i)) ≤
    q.avg (fun p => entryPay (chart u) a e p i) := by
  simp only [entryPay,chart,cache_eq,hits_eq,q.avg.add,q.avg.right,q.avg.left,
    q.headroom_size,val_eq]
  have h := Rat.mul_le_mul_of_nonneg_right (q.anchor_size i)
    (Rat.mul_nonneg (Rat.le_of_lt Grid.pos) ((fare_vex u).nn (base a i)))
  have z := Rat.mul_le_mul_of_nonneg_left (reward_up u 1 (base a i))
    (Rat.mul_nonneg he (q.enough i))
  unfold factor;grind only

theorem Region.entry_fee {M : Nat} {q : Field} {i : Cell} (E : Region M q i)
    (F : Frame) (P : Marks) (u : Vec) :
    factor*E.initialTerm F P (fare u) ≤ q.avg (fun p =>
      entryPay (chart u) (key F P 0) (freq F P 0 i M) p i) :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (E.entry_bound F P u) (Rat.le_of_lt factor_pos))
    (entry_scaled _ _ _ _ (freq_nn _ _ _ _ _))

#print axioms Region.entry_fee
end Seven.Five
