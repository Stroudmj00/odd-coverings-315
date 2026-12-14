import HitBound

namespace Seven.Five
open Convex Mix Prices Tower 
set_option maxHeartbeats 1500000

structure Field where
  l : Layout
  x : Law Cell
  y : Law Joint

namespace Field
variable (q : Field)

def vertices := paired (point q.l) q.x q.y
def avg := asMeasure q.vertices
def span (i : Cell) : Rat := 6⁻¹ * q.avg (fun p => (s6 p i:Rat))
def ceiling (i : Cell) : Rat := 20⁻¹ * q.avg (fun p => (a20 p i:Rat))
def area (i : Cell) : Rat := 1800⁻¹ * q.avg (fun p => (area1800 p i:Rat))
def widthX (i u : Cell) := (s6 (point q.l u (0,0,0)) i : Rat)
def widthY (i : Cell) (j : Joint) := (a20 (point q.l 0 j) i : Rat)

theorem avg_eq (f : Point → Rat) :
    q.avg f = mean (fun u => mean (fun j => f (point q.l u j)) q.y) q.x :=
  paired_mean (point q.l) _ _ f

theorem avg_fixed (c : Rat) : q.avg (fun _ => c) = c := const_mean _ c

theorem span_eq (i : Cell) : 6*q.span i = mean (q.widthX i) q.x := by
  rw [span,←Rat.mul_assoc,Rat.mul_inv_cancel _ (by decide +kernel),Rat.one_mul,q.avg_eq]
  change mean (fun u => mean (fun _ => q.widthX i u) q.y) q.x = _
  simp only [const_mean]

theorem ceiling_eq (i : Cell) : 20*q.ceiling i = mean (q.widthY i) q.y := by
  rw [ceiling,←Rat.mul_assoc,Rat.mul_inv_cancel _ (by decide +kernel),Rat.one_mul,q.avg_eq]
  exact const_mean q.x (mean (q.widthY i) q.y)

theorem span_nn (i : Cell) : 0 ≤ q.span i :=
  Rat.mul_nonneg (by decide +kernel : (0:Rat) ≤ 6⁻¹) (q.avg.nonneg (fun _ => Rat.natCast_nonneg))

theorem ceiling_le (i : Cell) : 5 ≤ 20*q.ceiling i ∧ 20*q.ceiling i ≤ 15 := by
  rw [ceiling_eq]
  apply mean_limits
  intro j
  have z := (possible_area (point q.l 0 j) i).2.2
  exact ⟨Rat.natCast_le_natCast.mpr z.1,Rat.natCast_le_natCast.mpr z.2.1⟩

theorem area_nn (i : Cell) : 0 ≤ q.area i :=
  Rat.mul_nonneg (by decide +kernel : (0:Rat) ≤ 1800⁻¹) (q.avg.nonneg (fun _ => Rat.natCast_nonneg))

theorem area_eq (i : Cell) :
    1800*q.area i = q.avg (fun p => (area1800 p i:Rat)) := by
  rw [area,←Rat.mul_assoc,Rat.mul_inv_cancel _ (by decide +kernel),Rat.one_mul]

theorem area_cast (p : Point) (i : Cell) :
    (area1800 p i:Rat) = 15*(s6 p i:Rat)*(a20 p i:Rat)-225*ind (i=p.h) := by
  have le : (if i=p.h then 225 else 0) ≤ 15*s6 p i*a20 p i := by
    have := (possible_area p i).2.2.2.2
    split <;> omega
  rw [area1800,Grid.cast_sub le,Rat.natCast_mul,Rat.natCast_mul,ind_eq]
  split <;> grind only

theorem area_identity (i : Cell) :
    8*q.area i = 8*(q.span i*q.ceiling i)-mean (fun j => ind (i=j.2.2)) q.y := by
  have e := q.area_eq i
  have g : q.avg (fun p => (area1800 p i:Rat)) =
      mean (fun u => mean (fun j => 15*q.widthX i u*q.widthY i j-225*ind (i=j.2.2)) q.y) q.x := by
    rw [q.avg_eq]
    simp only [area_cast]
    rfl
  rw [g] at e
  simp only [mean_sub,left,right,const_mean] at e
  have h := q.span_eq i
  have t := q.ceiling_eq i
  rw [←h,←t] at e
  grind only

end Field

#print axioms Field.area_identity
end Seven.Five
