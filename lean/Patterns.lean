import Triangle

namespace Seven.Five
open Convex Mix Prices Tower Grid Pieces Check
set_option maxHeartbeats 1500000

noncomputable section

structure Pattern where
  a : Key
  b : Nat → Key
  x : Law Cell
  y : Nat → Law Cell

def share (x : Law Cell) (i : Cell) := mean (fun e => ind (i=e)) x

def pattern (F : Frame) (P : Marks) (M : Nat) : Pattern :=
  ⟨key F P 0,fun j => key F P (j+1),selector F P 0 M,fun j => selector F P (j+1) M⟩

def partnerPay (t : Chart) (v : Pattern) (p : Point) (i : Cell) (j : Nat) :=
  jointPay (Check.read t j (hits v.a i) (hits (v.b j) i)) (share v.x i) (share (v.y j) i) p i

def cellPay (t : Chart) (v : Pattern) (p : Point) (i : Cell) :=
  entryPay t v.a (share v.x i) p i + tally (partnerPay t v p i) 17

def depthPay (u : Vec) (v : Pattern) (p : Point) (i : Cell) (r j : Nat) :=
  jointPay (charge u (hits v.a i) (hits (v.b j) i) r) (share v.x i) (share (v.y j) i) p i

theorem regrouped (u : Vec) (v : Pattern) (p : Point) (i : Cell) :
    tally (fun r => tally (depthPay u v p i r) (r+1)) 17 =
      tally (partnerPay (chart u) v p i) 17 :=
  regroup u (hits v.a i) (fun j => hits (v.b j) i) _ (fun j => share (v.y j) i) p i

namespace Region
variable {M : Nat} {q : Field} {i : Cell} (E : Region M q i) (F : Frame) (P : Marks) (u : Vec)

theorem slab_fee {r : Nat} (l : r+1<M) :
    factor*E.slab F P (fare u) r ≤ q.avg (fun p =>
      tally (depthPay u (pattern F P M) p i r) (r+1)) := by
  rw [slab,←tally_left,←tally_left,q.avg.over_tally]
  exact tally_mono fun j _ => E.joint_fee F P u l j

theorem cell_fee (big : 17<M) :
    factor*E.value F P (fare u) ≤
    q.avg (fun p => cellPay (chart u) (pattern F P M) p i) + factor*tails M 17 (fare u) := by
  have s := Rat.mul_le_mul_of_nonneg_left
    (E.sliced F P (fare_vex u) (by omega) (Nat.le_of_lt big)) (Rat.le_of_lt factor_pos)
  apply Rat.le_trans s
  rw [Rat.mul_add,Rat.mul_add,←tally_left]
  apply Rat.add_le_add_right.mpr
  simp only [cellPay,←regrouped,q.avg.add,q.avg.over_tally]
  apply Rat.le_trans (Rat.add_le_add_right.mpr (E.entry_fee F P u))
  apply Rat.add_le_add_left.mpr
  exact tally_mono fun r h => by
    have a := E.slab_fee F P u (show r+1<M by omega)
    rw [q.avg.over_tally] at a;exact a

end Region
end

#print axioms Region.cell_fee
end Seven.Five
