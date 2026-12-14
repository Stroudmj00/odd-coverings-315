import PureLoss

namespace Seven.Five
open Convex Mix Prices Tower 
set_option maxHeartbeats 1500000

variable {F : Frame} {P : Marks} {l : Layout} {M : Nat}

noncomputable def sliceLoss (F : Frame) (P : Marks) (i : Cell) (M k x y : Nat) :=
  tally (fun j => ind (Cross F P i x y (k+3) (j+1))) M

noncomputable def mixLoss (F : Frame) (P : Marks) (i : Cell) (M x y : Nat) :=
  tally (fun k => sliceLoss F P i M k x y) M

theorem pair_paid {x y : Measure Nat} (a : Capped 3 M x) (b : Capped 5 M y)
    (i : Cell) {j k : Nat} (hk : k<M) (hj : j<M) :
    x (fun u => y (fun v => ind (Cross F P i u v (k+3) (j+1)))) ≤
      powW 3 (k+1)*(powW 5 (j+1)*ind (i=F.cell (P (k+3) (j+1)))) := by
  let z := P (k+3) (j+1)
  have low (u : Nat) := cap_mul b hj (Tern F i u z (k+3)) z
  have tern := cap_mul a hk (i=F.cell z) (z/9)
  apply Rat.le_trans (x.mono low)
  rw [x.right]
  have h := Rat.mul_le_mul_of_nonneg_right tern (Rat.le_of_lt (powW_pos (by decide : 0 < 5) (j+1)))
  change x (fun u => ind (i=F.cell z ∧ Digit 3 (k+1) (z/9) u)) * _ ≤
    _ * (_ * ind (i=F.cell z))
  grind only

theorem slice_paid {x y : Measure Nat} (a : Capped 3 M x) (b : Capped 5 M y)
    (i : Cell) {k : Nat} (hk : k<M) :
    4*x (fun u => y (sliceLoss F P i M k u)) ≤
      powW 3 (k+1)*mean (fun j => ind (i=F.cell (P (k+3) (j+1)))) (five M) := by
  let f := fun j => ind (i=F.cell (P (k+3) (j+1)))
  have u : x (fun s => y (sliceLoss F P i M k s)) ≤ powW 3 (k+1)*partSum 5 M f := by
    unfold sliceLoss partSum
    rw [←tally_left]
    simp only [Measure.over_tally]
    exact tally_mono (fun j e => pair_paid a b i hk e)
  have t := Rat.mul_le_mul_of_nonneg_left
    (fifth M (f:=f) (fun j => ind_pos _)) (Rat.le_of_lt (powW_pos (by decide : 0<3) (k+1)))
  apply Rat.le_trans _ t
  rw [move_mul (powW 3 (k+1)) 4]
  exact Rat.mul_le_mul_of_nonneg_left u (by decide +kernel)

theorem mixed_paid {x y : Measure Nat} (a : Capped 3 M x) (b : Capped 5 M y)
    (i : Cell) :
    8*x (fun u => y (mixLoss F P i M u)) ≤
      mean (fun k => mean (fun j => ind (i=F.cell (P (k+3) (j+1)))) (five M)) (three M) := by
  let f := fun k => mean (fun j => ind (i=F.cell (P (k+3) (j+1)))) (five M)
  have z : 4*x (fun u => y (mixLoss F P i M u)) ≤ partSum 3 M f := by
    unfold mixLoss
    simp only [Measure.over_tally]
    rw [←tally_left]
    exact tally_mono (fun k e => slice_paid a b i e)
  have t := third M (f:=f) (fun k => mean_nn _ (fun _ => ind_pos _))
  apply Rat.le_trans _ t
  rw [show (8:Rat)=2*4 by decide +kernel,Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left z (by decide +kernel)

theorem loss_nonneg (i : Cell) (x y : Nat) : 0 ≤ mixLoss F P i M x y :=
  tally_nonneg (fun _ _ => tally_nonneg (fun _ _ => ind_pos _))

theorem failure_cost (i : Cell) (x y : Nat) (h : ¬ CleanPair F P M i x y) :
    1 ≤ mixLoss F P i M x y := by
  apply Classical.byContradiction
  intro lt
  apply h
  intro k l j m v
  have z := hit_exists (f:=fun j => ind (Cross F P i x y (k+3) (j+1))) (fun _ _ => ind_pos _) m
  simp only [ind_one v] at z
  exact lt (Rat.le_trans z (hit_exists (f:=fun k => sliceLoss F P i M k x y)
    (fun _ _ => tally_nonneg (fun _ _ => ind_pos _)) l))

theorem pair_supply {x y : Measure Nat} (a : Capped 3 M x) (b : Capped 5 M y)
    {i : Cell} (xm : x.mass=(fitField F P M l).span i)
    (ym : y.mass=(fitField F P M l).ceiling i) :
    (fitField F P M l).area i ≤ x (fun u => (y.keep (CleanPair F P M i u)).mass) := by
  have z := mixed_paid (F:=F) (P:=P) a b i
  have s := fit_area F P M l i
  have r (u : Nat) := y.keep_loss (CleanPair F P M i u) (mixLoss F P i M u)
    (loss_nonneg i u) (failure_cost i u)
  apply Rat.le_trans _ (x.mono r)
  rw [x.sub,x.const,xm,ym]
  dsimp only at s
  grind only

#print axioms pair_supply
end Seven.Five
