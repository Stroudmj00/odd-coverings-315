import Region

namespace Seven.Five
open Convex Mix Prices Tower 
set_option maxHeartbeats 1500000

theorem secant_gain {f : Table} (v : Vex f) {a b i n : Nat} (h : a ≤ b) (l : i ≤ n) :
    (n:Rat)*(f (a+i)-f a) ≤ (i:Rat)*(f (b+n)-f b) := by
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (v.gain h i) Rat.natCast_nonneg)
  have s := v.support (b+i) b
  have t := v.support (b+i) (b+n)
  have m : (i:Rat) ≤ (n:Rat) := Rat.natCast_le_natCast.mpr l
  rw [Rat.natCast_add] at s
  rw [Rat.natCast_add,Rat.natCast_add] at t
  have e := Rat.mul_le_mul_of_nonneg_left s (sub_nn m)
  have u := Rat.mul_le_mul_of_nonneg_left t (Rat.natCast_nonneg (a:=i))
  grind only

theorem gain_mean {α : Type} (x : Measure α) {f : Table} (v : Vex f)
    {a z : α → Nat} {b n : Nat} {w : Rat} (hn : 0 < n)
    (u : ∀ i, a i ≤ b) (l : ∀ i, z i ≤ n)
    (c : x (fun i => (z i:Rat)) ≤ w*(n:Rat)) :
    x (fun i => f (a i+z i)) ≤ x (fun i => f (a i)) + w*(f (b+n)-f b) := by
  have p := Rat.natCast_pos.mpr hn
  have h := x.mono (f:=fun i => (n:Rat)*(f (a i+z i)-f (a i)))
    (g:=fun i => (z i:Rat)*(f (b+n)-f b)) (fun i => secant_gain v (u i) (l i))
  rw [x.left,x.sub,x.right] at h
  have m := Rat.mul_le_mul_of_nonneg_right c (sub_nn (v.mono (Nat.le_add_right b n)))
  apply Rat.le_of_mul_le_mul_left _ p
  grind only

theorem count_mono {f g : Nat → Nat} {m : Nat} (u : ∀ j, j<m → f j ≤ g j) :
    count f m ≤ count g m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [count,count];exact Nat.add_le_add (ih (fun j h => u j (by omega))) (u m (by omega))

def seriesAt (f : Table) (a : Nat) (n : Nat → Nat) (j : Nat) := f (a+count n j)

theorem block_sum {α : Type} (x : Measure α) {f : Table} (v : Vex f)
    (a : Nat) (n : Nat → Nat) (z : α → Nat → Nat) (m : Nat)
    (pos : ∀ j, 0 < n j) (le : ∀ i j, z i j ≤ n j)
    (c : ∀ j, j<m → x (fun i => (z i j:Rat)) ≤ powW 5 (j+1)*(n j:Rat)) :
    x (fun i => f (a+count (z i) m)) ≤ x.mass*f a +
      tally (fun j => powW 5 (j+1)*(seriesAt f a n (j+1)-seriesAt f a n j)) m := by
  induction m with
  | zero =>
    simp only [count,Nat.add_zero,x.const,tally,Rat.add_zero]
    rw [Rat.mul_comm];exact Rat.le_refl
  | succ m ih =>
    have h := gain_mean x v (a:=fun i => a+count (z i) m) (b:=a+count n m)
      (z:=fun i => z i m) (pos m) (fun i => Nat.add_le_add_left
        (count_mono (fun j _ => le i j)) _) (fun i => le i m) (c m (by omega))
    have q := ih (fun j l => c j (by omega))
    simp only [count,←Nat.add_assoc,tally,seriesAt] at h q ⊢
    grind only

#print axioms block_sum
end Seven.Five
