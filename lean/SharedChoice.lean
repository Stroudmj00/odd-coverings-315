import Assignments

namespace Seven.Five
open Convex Mix Prices Tower Grid Pieces
set_option maxHeartbeats 1500000

theorem pays {a b c d g e p w W : Rat} (prev : a + W*(c-e) ≤ b)
    (step : d ≤ a + w*g) (s : 3*c=g+p) (t : 3*w=W) :
    d + w*(p-e) ≤ b + 2*w*e := by
  rw [←t] at prev
  have z := congrArg (fun y => w*y) s
  dsimp only at z;grind only

theorem saves {a b c e w W : Rat} (prev : a + W*(c-e) ≤ b)
    (h : e ≤ c) (t : 3*w=W) (u : 0 ≤ w) :
    a + w*(c-e) ≤ b := by
  rw [←t] at prev
  have := Rat.mul_le_mul_of_nonneg_left h u
  grind only

noncomputable section
variable (F : Frame) (P : Marks) (j : Nat) (i : Cell)
    {M : Nat} {x : Measure Nat} (cap : Capped 3 M x)
include cap

theorem deposit (u : Vec) {D : Nat} (hd : 0<D) (n : Nat) {k : Nat} (le : k≤M) :
    acc F P j i x (fare u) D n k + powW 3 k*(credit u D (upperN F P j i D n k)-credit u D n) ≤
      fare u n*x.mass + 2*partSum 3 k (selected F P j i)*credit u D n := by
  induction k with
  | zero =>
    simp only [acc,atDepth,extraHits,count,upperN,allocated,Nat.mul_zero,Nat.add_zero,
      x.const,partSum,tally,Rat.sub_self,Rat.mul_zero,Rat.zero_mul,Rat.add_zero]
    exact Rat.le_refl
  | succ k ih =>
    have prev := ih (by omega)
    have t : 3*powW 3 (k+1)=powW 3 k := peel_weight (by decide : 0<3) k
    have a : partSum 3 (k+1) (selected F P j i) =
        partSum 3 k (selected F P j i) + powW 3 (k+1)*selected F P j i k := rfl
    rw [a,selected]
    by_cases z : i=slotAt F P j k
    · have e : upperN F P j i D n (k+1) = upperN F P j i D n k+D := by
        rw [upperN,allocated,count,bit_one z,Nat.mul_succ,←Nat.add_assoc];rfl
      have h := pays prev (acc_step F P j i cap le (fare_vex u) D n)
        (credit_step u hd (upperN F P j i D n k)) t
      rw [e,ind_one z,Rat.mul_one]
      grind only
    have e : upperN F P j i D n (k+1) = upperN F P j i D n k := by
      rw [upperN,allocated,count,bit_zero z,Nat.add_zero];rfl
    rw [e,acc_same F P j i z,ind_zero z,Rat.mul_zero,Rat.add_zero]
    exact saves prev (credit_base u hd n (allocated F P j i k)) t
      (Rat.le_of_lt (powW_pos (by decide) _))

theorem discount (u : Vec) {D : Nat} (hd : 0<D) (n : Nat) :
    x (fun z => fare u (n+D*extraHits F P j M i z)) ≤
      fare u n*x.mass + freq F P j i M*credit u D n := by
  have p := deposit F P j i cap u hd n (Nat.le_refl M)
  have c : 0 ≤ credit u D (upperN F P j i D n M)-credit u D n :=
    sub_nn (credit_base u hd n _)
  have a := Rat.mul_nonneg (Rat.le_of_lt (powW_pos (by decide : 0<3) M)) c
  have b := Rat.mul_le_mul_of_nonneg_right (selected_le F P j i M) (credit_nn u D n)
  change acc F P j i x (fare u) D n M ≤ _
  grind only

end

#print axioms discount
end Seven.Five
