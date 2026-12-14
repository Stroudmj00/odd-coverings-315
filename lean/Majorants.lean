import QuinarySum

namespace Seven.Five
open Convex Mix Prices Tower 
set_option maxHeartbeats 1500000

def weighted_mono {α : Type} (N : Nat) (c : Table) (h : ∀ j, 0 ≤ c j)
    (x : Nat → α) : Measure α :=
  ⟨fun f => tally (fun j => c j * f (x j)) N,
    (fun f g => by simp only [Rat.mul_add,tally_add]),
    (fun s f => by
      dsimp only
      rw [←tally_left];apply tally_eq;intro i _;dsimp only;grind only),
    fun z => tally_mono (fun i _ => Rat.mul_le_mul_of_nonneg_left (z _) (h i))⟩

def stamp (M D : Nat) : Measure Nat :=
  weighted_mono (M+1) (powW 3) (fun _ => Rat.le_of_lt (powW_pos (by decide) _))
    (fun j => D*(j+3))

theorem stamp_size (M D : Nat) (f : Table) :
    stamp M D f = tally (fun j => powW 3 j*f (D*(j+3))) (M+1) := rfl

def omitted (L r : Nat) := if r<L then (0:Rat) else 10*powW 5 (r+2)

theorem omitted_nn (L r : Nat) : 0 ≤ omitted L r := by
  unfold omitted
  split
  · exact Rat.le_refl
  exact Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (powW_pos (by decide) _))

def tails (M L : Nat) : Measure Nat where
  value f := tally (fun r => omitted L r * stamp M (r+2) f) M
  add f g := by simp only [Measure.add,Rat.mul_add,tally_add]
  left s f := by
    simp only [Measure.left]
    rw [←tally_left]
    apply tally_eq;intro r _
    dsimp only;grind only
  mono h := tally_mono (fun r _ =>
    Rat.mul_le_mul_of_nonneg_left ((stamp M (r+2)).mono h) (omitted_nn L r))

theorem tails_size (M L : Nat) (f : Table) :
    tails M L f = tally (fun r => omitted L r * stamp M (r+2) f) M := rfl

theorem marker_bound {F : Frame} {P : Marks} {j k M : Nat} {i : Cell}
    {x : Measure Nat} (a : Capped 3 M x) (l : k<M) :
    x (fun u => ind (higher F P j i u k)) ≤ powW 3 (k+1) :=
  Rat.le_trans (x.mono (fun _ => ind_le (fun b => b.2))) (a.cap _ l _)

theorem extra_le (F : Frame) (P : Marks) (j n : Nat) (i : Cell) (x : Nat) :
    extraHits F P j n i x ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (bit_max _)

theorem column_stamp {M : Nat} {x : Measure Nat} (a : Capped 3 M x)
    {f : Table} (v : Vex f) (D : Nat) (F : Frame) (P : Marks) (j : Nat) (i : Cell)
    {N : Nat} (l : N ≤ M) :
    x (fun u => f (D*columnN F P N i u j)) ≤ stamp N D f := by
  induction N with
  | zero =>
    have h : ∀ u, f (D*columnN F P 0 i u j) ≤ f (D*3) :=
      fun _ => v.mono (Nat.mul_le_mul_left _ (base_range _ _).2)
    rw [stamp_size,tally,tally,powW_zero,Rat.one_mul,Rat.zero_add]
    exact constant_meas a.size h (v.nn _)
  | succ n ih =>
    have c := marker_bound (F:=F) (P:=P) (j:=j) (i:=i) a l
    have step (u : Nat) : f (D*columnN F P (n+1) i u j) ≤
        f (D*columnN F P n i u j) + ind (higher F P j i u n) * f (D*(n+1+3)) := by
      by_cases e : higher F P j i u n
      · have m : columnN F P (n+1) i u j ≤ n+1+3 := by
          have t := extra_le F P j (n+1) i u
          have s := (base_range (key F P j) i).2
          unfold columnN;omega
        have le := v.mono (Nat.mul_le_mul_left D m)
        have b := v.nn (D*columnN F P n i u j)
        rw [ind_one e,Rat.one_mul];grind only
      rw [ind_zero e,Rat.zero_mul,Rat.add_zero,columnN,columnN,extraHits,extraHits,count,
        bit_zero e,Nat.add_zero]
      exact Rat.le_refl
    have m := x.mono step
    rw [x.add,x.right] at m
    rw [stamp_size,tally,←stamp_size]
    exact Rat.le_trans m (Rat.le_trans (Rat.add_le_add_right.mpr (ih (by omega)))
      (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_right c (v.nn _))))

#print axioms column_stamp
end Seven.Five
