import Decay

namespace Seven.Five
open Convex Mix Prices Tower 
set_option maxHeartbeats 1500000

def Major (c : Rat) (f : Table) := ∀ n : Nat, 0<n → f n ≤ c*((n^3:Nat):Rat)

def short (D : Nat) := 226/D-2
def sliceCap (D j : Nat) (c : Rat) := (5:Rat)*decay 3 0 3 (c*((D^3:Nat):Rat)) j

theorem stamp_bound {f : Table} {c : Rat} (nn : 0 ≤ c) (a : Major c f)
    {D k : Nat} (hd : 0 < D) (z : ∀ j, j<k → f (D*(j+3)) = 0) (M : Nat) :
    stamp M D f ≤ sliceCap D k c := by
  rw [stamp_size]
  apply decay_sum (l:=4) (by decide : 0 < 3) (by decide)
    (Rat.mul_nonneg nn (Rat.natCast_nonneg (a:=D^3))) (by omega : 3 ≤ k+3) 0
  · intro j h
    dsimp only;rw [z _ h,Rat.mul_zero];exact Rat.le_refl
  intro j _
  have u := a _ (Nat.mul_pos hd (show 0 < j+3 by omega))
  rw [Nat.mul_pow,Rat.natCast_mul,←Rat.mul_assoc] at u
  exact Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt (powW_pos (by decide) _))

theorem short_cap {f : Table} (a : Major 8 f) (z : ∀ n, n ≤ 226 → f n=0)
    {D : Nat} (hd : 0 < D) (M : Nat) :
    stamp M D f ≤ sliceCap D (short D) 8 := by
  apply stamp_bound (by decide +kernel) a hd _ M
  intro j l
  apply z
  unfold short at l
  exact Nat.le_trans (Nat.mul_le_mul_left D (show j+3 ≤ 226/D by omega)) (Nat.mul_div_le _ _)

def distant (c : Rat) := (2:Rat)*decay 5 2 2 (10*5*c*27) 17

theorem distant_bound {f : Table} {c : Rat} (nn : 0 ≤ c) (a : Major c f) (M : Nat) :
    tails M 17 f ≤ distant c := by
  have nn' : 0 ≤ 10*5*c*27 := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) nn) (by decide +kernel)
  rw [tails_size]
  apply decay_sum (l:=1) (by decide : 0 < 5) (by decide) nn' (by decide : 3 ≤ 17+2) 2
  · intro i h;dsimp only;rw [omitted,if_pos h,Rat.zero_mul];exact Rat.le_refl
  intro i hi
  have x := stamp_bound (k:=0) nn a (show 0<i+2 by omega) (by intro j h;omega) M
  have t := Rat.mul_le_mul_of_nonneg_left x (omitted_nn 17 i)
  apply Rat.le_trans t
  rw [omitted,if_neg (by omega : ¬i<17),sliceCap,decay,powW_zero,decay]
  grind only

def firstFees :=
  sliceCap 1 (short 1) 8 +
    tally (fun r => 10*powW 5 (r+2)*sliceCap (r+2) (short (r+2)) 8) 17

theorem include_early {f : Table} (M : Nat) (h : 17 ≤ M) :
    tails M 0 f =
      tally (fun r => 10*powW 5 (r+2)*stamp M (r+2) f) 17 + tails M 17 f := by
  suffices ∀ n, tally (fun r => omitted 0 r*stamp M (r+2) f) n =
      tally (fun r => 10*powW 5 (r+2)*stamp M (r+2) f) (min n 17) +
        tally (fun r => omitted 17 r*stamp M (r+2) f) n by
    have t := this M
    rw [Nat.min_eq_right h] at t
    exact t
  intro n
  induction n with
  | zero => simp only [Nat.zero_min,tally,Rat.add_zero]
  | succ n ih =>
    rw [tally,tally.eq_2 (fun r => omitted 17 r*stamp M (r+2) f),ih,
      omitted,if_neg (by omega : ¬n<0),omitted]
    split
    · next l =>
      rw [Nat.min_eq_left l,Nat.min_eq_left (by omega : n ≤ 17),
        tally.eq_2 (fun r => 10*powW 5 (r+2)*stamp M (r+2) f)]
      grind only
    · rw [Nat.min_eq_right (by omega : 17 ≤ n+1),Nat.min_eq_right (by omega : 17 ≤ n)]
      grind only

theorem quiet_bound {f : Table} (a : Major 8 f) (z : ∀ n, n ≤ 226 → f n=0)
    {M : Nat} (big : 17 ≤ M) :
    stamp M 1 f + tails M 0 f ≤ firstFees + distant 8 := by
  have t := tally_mono (e:=17) (f:=fun r => 10*powW 5 (r+2)*stamp M (r+2) f)
    (g:=fun r => 10*powW 5 (r+2)*sliceCap (r+2) (short (r+2)) 8)
    (fun i _ => Rat.mul_le_mul_of_nonneg_left (short_cap a z (by omega) M)
      (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (powW_pos (by decide) _))))
  rw [include_early M big,←Rat.add_assoc,firstFees]
  exact Rat.le_trans (Rat.add_le_add_right.mpr
    (Rat.le_trans (Rat.add_le_add_right.mpr (short_cap a z (by decide) M))
      (Rat.add_le_add_left.mpr t))) (Rat.add_le_add_left.mpr (distant_bound (by decide +kernel) a M))

#print axioms quiet_bound
end Seven.Five
