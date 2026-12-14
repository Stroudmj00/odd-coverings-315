import CellLaws

namespace Seven.Five
open Convex Mix Prices Tower 
set_option maxHeartbeats 1500000

theorem unroll {p M : Nat} (hp : 0 < p) (hm : 0 < M) (f : Table) :
    (p:Rat)*partSum p M f = partSum p (M-1) (fun j => f (j+1)) + f 0 := by
  cases M with
  | zero => omega
  | succ m =>
    rw [Nat.add_sub_cancel,partSum,partSum,Pieces.tally_head,Rat.mul_add,←tally_left,
      ←Rat.mul_assoc,peel_weight hp 0,powW_zero,Rat.one_mul]
    congr 1
    apply tally_eq;intro j _
    rw [←Rat.mul_assoc,peel_weight hp]

variable {F : Frame} {P : Marks} {l : Layout} {M : Nat}

noncomputable def ternLoss (F : Frame) (P : Marks) (i : Cell) (M x : Nat) :=
  tally (fun k => ind (higher F P 0 i x k)) M

theorem lose_x {x : Measure Nat} (h : Capped 3 M x) (m : 0 < M) (e : Align F P l)
    (i : Cell) : (fitField F P M l).span i ≤ 1 - x (ternLoss F P i M) := by
  let f := fun k => ind (i=F.cell (P (k+3) 0))
  have b : x (ternLoss F P i M) ≤ partSum 3 M f := by
    apply bound_sum (f:=fun k a => ind (higher F P 0 i a k))
    intro k t
    rw [Rat.mul_comm]
    exact cap_mul h t _ _
  have c := unroll (by decide : 0 < 3) m f
  have d := third (M-1) (f:=fun j => f (j+1)) (fun j => ind_pos _)
  have a : 6*(fitField F P M l).span i = 6-2*f 0-mean (fun j => f (j+1)) (three (M-1)) :=
    fit_span e M i
  grind only

theorem ternary_supply (e : Align F P l) (m : 0 < M) (i : Cell) :
    ∃ x : Measure Nat, Capped 3 M x ∧ x.mass=(fitField F P M l).span i ∧
      x.Supported (CleanX F P M i) := by
  let u := uniform 3 (by decide) M
  have c : Capped 3 M u := standard _ _ _
  have a : u.mass=1 := uniform_mass _ _ _
  have y := lose_x c m e i
  rw [←a] at y
  have nn (j : Nat) : 0 ≤ ternLoss F P i M j := tally_nonneg (fun _ _ => ind_pos _)
  have low (j : Nat) (bad : ¬CleanX F P M i j) : 1 ≤ ternLoss F P i M j := by
    apply Classical.byContradiction
    intro lt
    apply bad
    intro k h w
    have z := hit_exists (f:=fun k => ind (higher F P 0 i j k))
      (fun _ _ => ind_pos _) h
    simp only [ind_one w] at z
    exact lt z
  obtain ⟨x,s,a,b⟩ := u.trim _ (Field.span_nn _ i) _ nn low y
  exact ⟨x,c.down s,a,b⟩

noncomputable def qSum (F : Frame) (P : Marks) (i : Cell) (j y : Nat) :=
  tally (fun a => ind (Cross F P i 0 y a j)) 3

theorem qSum_bound {y : Measure Nat} (h : Capped 5 M y) (i : Cell)
    {j : Nat} (hj : j ≤ M) : y (qSum F P i j) ≤ powW 5 j * (1 + both F P i j) := by
  have t (a : Nat) : y (fun z => ind (Cross F P i 0 z a j)) ≤
      ind (Tern F i 0 (P a j) a)*powW 5 j := cap_mul h hj _ _
  have b₀ := t 0
  have b₁ := t 1
  have b₂ := t 2
  simp only [Tern,ind_one True.intro] at b₀
  simp only [Tern] at b₁ b₂
  unfold qSum both
  simp only [tally,y.add,y.zero]
  grind only

noncomputable def quinLoss (F : Frame) (P : Marks) (i : Cell) (M y : Nat) :=
  tally (fun j => qSum F P i (j+1) y) M

theorem lose_y {y : Measure Nat} (h : Capped 5 M y) (m : 0 < M) (e : Align F P l)
    (i : Cell) : (fitField F P M l).ceiling i ≤ 1 - y (quinLoss F P i M) := by
  let f := fun j => 1 + both F P i (j+1)
  have b : y (quinLoss F P i M) ≤ partSum 5 M f :=
    bound_sum y M (fun j => qSum F P i (j+1)) f (fun j hj => qSum_bound h i hj)
  have c := unroll (by decide : 0 < 5) m f
  have d := fifth (M-1) (f:=fun j => f (j+1)) (fun j =>
    Rat.add_nonneg (by decide +kernel) (Rat.add_nonneg (ind_pos _) (ind_pos _)))
  have a := fit_ceiling e M i
  unfold f at *
  rw [mean_add,const_mean] at d
  grind only

theorem quinary_supply (e : Align F P l) (m : 0 < M) (i : Cell) :
    ∃ y : Measure Nat, Capped 5 M y ∧ y.mass=(fitField F P M l).ceiling i ∧
      y.Supported (CleanY F P M i) := by
  let u := uniform 5 (by decide) M
  have c : Capped 5 M u := standard _ _ _
  have a : u.mass=1 := uniform_mass _ _ _
  have z := lose_y c m e i
  rw [←a] at z
  have nn (j y : Nat) : 0 ≤ qSum F P i j y := tally_nonneg (fun _ _ => ind_pos _)
  have t (y : Nat) : 0 ≤ quinLoss F P i M y := tally_nonneg (fun _ _ => nn _ y)
  have low (y : Nat) (bad : ¬CleanY F P M i y) : 1 ≤ quinLoss F P i M y := by
    apply Classical.byContradiction
    intro lt
    apply bad
    intro k l j h w
    have v := hit_exists (f:=fun a => ind (Cross F P i 0 y a (j+1))) (fun _ _ => ind_pos _) l
    simp only [ind_one w] at v
    exact lt (Rat.le_trans v (hit_exists (f:=fun z => qSum F P i (z+1) y) (fun _ _ => nn _ y) h))
  have e₀ : 0 ≤ (fitField F P M l).ceiling i := by
    have w := (fitField F P M l).ceiling_le i
    grind only
  obtain ⟨x,s,a,b⟩ := u.trim _ e₀ _ t low z
  exact ⟨x,c.down s,a,b⟩

#print axioms quinary_supply
end Seven.Five
