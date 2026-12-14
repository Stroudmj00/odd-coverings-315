import ChartFacts

namespace Seven.Five
open Convex Mix Prices Tower Grid Pieces Check
set_option maxHeartbeats 1500000

theorem fifth_unit : 5*powW 5 1=1 := by decide +kernel

namespace Field
variable (q : Field) (i : Cell)

theorem enough : 0 ≤ q.ceiling i-powW 5 1 := by
  have := (q.ceiling_le i).1
  have := fifth_unit
  grind only

theorem span_size :
    q.avg (fun p => (spanSize p i:Rat))=1800*q.span i := by
  have t : q.avg (fun p => (s6 p i:Rat))=6*q.span i := by
    rw [span,←Rat.mul_assoc,Rat.mul_inv_cancel _ (by decide +kernel),Rat.one_mul]
  simp only [spanSize,Rat.natCast_mul,q.avg.left,t];grind only

theorem headroom_size : q.avg (fun p => (headroom p i:Rat))=1800*(q.ceiling i-powW 5 1) := by
  have t : q.avg (fun p => (a20 p i:Rat))=20*q.ceiling i := by
    rw [ceiling,←Rat.mul_assoc,Rat.mul_inv_cancel _ (by decide +kernel),Rat.one_mul]
  have b (p : Point) : 4 ≤ a20 p i := Nat.le_trans (by decide) (possible_area p i).2.2.1
  simp only [headroom,Rat.natCast_mul,cast_sub (b _),q.avg.left,q.avg.sub,q.avg_fixed,t]
  have := fifth_unit;grind only

theorem anchor_size :
    1800*(q.area i-powW 5 1*q.span i) ≤ q.avg (fun p => (anchorSize p i:Rat)) := by
  have t (p : Point) : (area1800 p i:Rat)-powW 5 1*(spanSize p i:Rat) ≤
      (anchorSize p i:Rat) := by
    have h := Rat.natCast_le_natCast.mpr (show area1800 p i ≤ anchorSize p i+60*s6 p i by
      unfold anchorSize;omega)
    rw [Rat.natCast_add,Rat.natCast_mul] at h
    have c := congrArg (fun a : Rat => a*(s6 p i:Rat)) fifth_unit
    dsimp only at c
    rw [spanSize,Rat.natCast_mul];grind only
  have a := q.avg.mono t
  rw [q.avg.sub,q.avg.left,←q.area_eq,q.span_size] at a
  grind only

end Field

noncomputable section
namespace Region
variable {M : Nat} {q : Field} {i : Cell} (E : Region M q i) (F : Frame) (P : Marks)

theorem entry_bound (u : Vec) :
    E.initialTerm F P (fare u) ≤
      (q.area i-powW 5 1*q.span i)*fare u (base (key F P 0) i) +
      (q.ceiling i-powW 5 1)*freq F P 0 i M*credit u 1 (base (key F P 0) i) := by
  let f := fare u
  let a := base (key F P 0) i
  let m := fun x => columnN F P M i x 0
  have h (x : Nat) : ((E.y x).mass-powW 5 1)*f (m x) ≤
      ((E.y x).mass-powW 5 1)*f a+(q.ceiling i-powW 5 1)*(f (m x)-f a) := by
    have hh : f a ≤ f (m x) := (fare_vex u).mono (Nat.le_add_right _ _)
    have := Rat.mul_le_mul_of_nonneg_right (E.ceiling x) (sub_nn hh)
    grind only
  have e := E.x.mono h
  rw [E.x.add,E.x.right,E.x.sub,E.area,E.x.const,E.span,E.x.left,E.x.sub,E.x.const,E.span] at e
  have c := discount F P 0 i E.tern u (by decide : 0<1) a
  simp only [Nat.one_mul,E.span] at c
  have s := Rat.mul_le_mul_of_nonneg_left c (q.enough i)
  apply Rat.le_trans e
  unfold m f columnN a;grind only

end Region
end

#print axioms Region.entry_bound
end Seven.Five
