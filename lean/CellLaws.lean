import Cells

namespace Seven.Five
open Convex Mix Prices Tower 
set_option maxHeartbeats 1500000

noncomputable def both (F : Frame) (P : Marks) (i : Cell) (j : Nat) :=
  ind (root i=F.group (P 1 j)) + ind (i=F.cell (P 2 j))

def jointAt (F : Frame) (P : Marks) (r k j : Nat) : Joint :=
  (F.group (P 1 (r+2)),F.cell (P 2 (r+2)),F.cell (P (k+3) (j+1)))

def fitField (F : Frame) (P : Marks) (M : Nat) (l : Layout) : Field :=
  ⟨l,Mix.map (fun k => F.cell (P (k+4) 0)) (three (M-1)),
    chain (fun r => paired (jointAt F P r) (three M) (five M)) (five (M-1))⟩

variable {F : Frame} {P : Marks} {l : Layout}

theorem rcast {a b : Nat} (h : b ≤ a) :
    ((a-b:Nat):Rat) = (a:Rat)-(b:Rat) := Grid.cast_sub h

theorem width_x {q : Field} (a : Align F P q.l) (i u : Cell) :
    q.widthX i u = 6 - 2*ind (i=F.cell (P 3 0)) - ind (i=u) := by
  unfold Field.widthX s6
  rw [point,a,ind_eq,ind_eq]
  simp only [←Fin.ext_iff]
  split <;> split <;> decide +kernel

theorem width_y {q : Field} (a : Align F P q.l) (i : Cell) (j : Joint) :
    q.widthY i j = 15 - 4*both F P i 1 - (ind (root i=j.1)+ind (i=j.2.1)) := by
  unfold Field.widthY a20
  rw [point,a,both,ind_eq,ind_eq,ind_eq,ind_eq]
  simp only [←Fin.ext_iff]
  split <;> split <;> split <;> split <;> decide +kernel

theorem fit_span (a : Align F P l) (M : Nat) (i : Cell) :
    6*(fitField F P M l).span i = 6 - 2*ind (i=F.cell (P 3 0)) -
      mean (fun k => ind (i=F.cell (P (k+4) 0))) (three (M-1)) := by
  rw [Field.span_eq]
  have b : Align F P (fitField F P M l).l := a
  rw [show (fitField F P M l).widthX i =
    (fun u => 6 - 2*ind (i=F.cell (P 3 0)) - ind (i=u)) from funext (width_x b i)]
  rw [mean_sub,const_mean]
  simp only [fitField,map_mean]

theorem fit_ceiling (a : Align F P l) (M : Nat) (i : Cell) :
    20*(fitField F P M l).ceiling i = 15 - 4*both F P i 1 -
      mean (fun j => both F P i (j+2)) (five (M-1)) := by
  rw [Field.ceiling_eq]
  have b : Align F P (fitField F P M l).l := a
  rw [show (fitField F P M l).widthY i =
    (fun j => 15 - 4*both F P i 1 - (ind (root i=j.1)+ind (i=j.2.1))) from funext (width_y b i)]
  rw [mean_sub,const_mean]
  congr 1
  simp only [fitField,chain_mean,paired_mean,jointAt,const_mean];rfl

theorem fit_area (F : Frame) (P : Marks) (M : Nat) (l : Layout) (i : Cell) :
    let q := fitField F P M l
    8*q.area i = 8*(q.span i*q.ceiling i)-
      mean (fun k => mean (fun j => ind (i=F.cell (P (k+3) (j+1)))) (five M)) (three M) := by
  dsimp only
  rw [Field.area_identity]
  congr 1
  simp only [fitField,chain_mean,paired_mean,jointAt,const_mean]

#print axioms fit_area
end Seven.Five
