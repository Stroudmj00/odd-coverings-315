import EntryFee

namespace Seven.Five
open Convex Mix Prices Tower Grid Pieces Check
set_option maxHeartbeats 1500000

theorem split_depth {f : Table} (v : Vex f) (r a b x y : Nat) :
    ((r+2:Nat):Rat)*f (a+x+(r+1)*(b+y)) ≤
      f (a+(r+1)*b+(r+2)*x) + ((r+1:Nat):Rat)*f (a+(r+1)*b+(r+2)*y) := by
  have t := v.support (a+x+(r+1)*(b+y)) (a+(r+1)*b+(r+2)*x)
  have h := Rat.mul_le_mul_of_nonneg_left (v.support (a+x+(r+1)*(b+y)) (a+(r+1)*b+(r+2)*y))
    (Rat.natCast_nonneg (a:=r+1))
  simp only [Rat.natCast_mul,Rat.natCast_add] at t h ⊢
  grind only

noncomputable def baseN (a b : Key) (i : Cell) (r : Nat) := base a i + (r+1)*base b i

def combined (u : Vec) (r n : Nat) (s e g : Rat) :=
  ((r+2:Nat):Rat)*s*fare u n + e*credit u (r+2) n +
    ((r+1:Nat):Rat)*g*credit u (r+2) n

noncomputable section
theorem Region.joint_bound {M : Nat} {q : Field} {i : Cell} (E : Region M q i)
    (F : Frame) (P : Marks) (u : Vec) (r j : Nat) :
    ((r+2:Nat):Rat)*E.jointTerm F P (fare u) r j ≤
      combined u r (baseN (key F P 0) (key F P (j+1)) i r) (q.span i)
        (freq F P 0 i M) (freq F P (j+1) i M) := by
  let a := base (key F P 0) i
  let b := base (key F P (j+1)) i
  let X := fun k z => extraHits F P k M i z
  have y := E.x.mono (fun z => split_depth (fare_vex u) r a b (X 0 z) (X (j+1) z))
  rw [E.x.left,E.x.add,E.x.left] at y
  have c := discount F P 0 i E.tern u (Nat.succ_pos (r+1)) (a+(r+1)*b)
  have d := Rat.mul_le_mul_of_nonneg_left
    (discount F P (j+1) i E.tern u (Nat.succ_pos (r+1)) (a+(r+1)*b))
    (Rat.natCast_nonneg (a:=r+1))
  rw [E.span] at c d
  apply Rat.le_trans y
  change _ ≤ combined u r (a+(r+1)*b) _ _ _
  unfold combined X
  simp only [Rat.natCast_add] at d ⊢
  grind only
end

#print axioms Region.joint_bound
end Seven.Five
