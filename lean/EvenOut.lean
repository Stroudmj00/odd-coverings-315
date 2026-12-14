import Purchase

namespace Seven.Prices
open Tower Convex Mix Grid Pieces
set_option maxHeartbeats 1800000

theorem dilation {f : Table} (v : Vex f) (L : Nat) :
    Vex (fun n => f (L*n)) := by
  intro m
  refine ⟨v.nn _,?_,?_⟩
  · intro i _
    simpa only [delta] using sub_nn (v.mono (Nat.mul_le_mul_left L (Nat.le_succ i)))
  intro i _
  have e := v.gain (Nat.mul_le_mul_left L (Nat.le_succ i)) L
  simpa only [delta,Nat.mul_succ] using e

def dil (p k j : Nat) (n : Counts) : Counts := fun d => (k+1)*n (loadAt p d k j)

theorem dil_real (p k j : Nat) {F : Price} (f : Realized F) :
    Realized (fun n => F (dil p k j n)) := by
  obtain ⟨xs,rfl⟩ := f
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons a xs ih =>
    exact (across_real (dilation a.vex (k+1)) (.point (loadAt p a.d k j))).sum ih

def spreadOne (p : Nat) (F : Price) (k : Nat) : Price := fun n =>
  ((k+1:Nat):Rat)⁻¹ * tally (fun j => F (dil p k j n)) (k+1)

def pool (p : Nat) (x : Law Nat) (F : Price) : Price := fun n =>
  mean (fun k => spreadOne p F k n) x

theorem pool_real (p : Nat) (x : Law Nat) {F : Price} (h : Realized F) :
    Realized (pool p x F) := by
  apply mean_real x (f:=spreadOne p F)
  intro k
  exact real_scale (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.succ_pos k))))
    (series_real (a:=fun j n => F (dil p k j n)) (fun j => dil_real p k j h) (k+1))

theorem pool_flat (p : Nat) (x : Law Nat) (F : Price) (m : Nat) :
    line (pool p x F) m = look x (line F) m := by
  unfold line pool look
  congr 1;funext k
  have eq (j : Nat) : dil p k j (flat m) = flat ((k+1)*m) := rfl
  simp only [spreadOne,eq,tally_const,←Rat.mul_assoc,
    Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos k))),Rat.one_mul]

theorem spread_bound (p k : Nat) (n : Counts) (xs : Family) :
    ((k+1:Nat):Rat)*lead xs (capacity p n k) ≤
    tally (fun j => lead xs (dil p k j n)) (k+1) := by
  induction xs with
  | nil =>
    change _ * 0 ≤ tally (fun _ => 0) _
    rw [Rat.mul_zero,tally_zero];exact Rat.le_refl
  | cons a xs ih =>
    have y := average_count a.vex 0 (fun j => n (loadAt p a.d k j)) (k+1)
    simp only [count_on,Nat.zero_add] at y
    change _ * (a.f (capacity p n k a.d)+lead xs (capacity p n k)) ≤
      tally (fun j => a.f ((k+1)*n (loadAt p a.d k j)) + lead xs (dil p k j n)) (k+1)
    rw [tally_add];grind only

theorem pool_bound (p : Nat) (x : Law Nat) (n : Counts) {F : Price} (h : Realized F) :
    mean (pathAt p n F) x ≤ pool p x F n := by
  obtain ⟨xs,rfl⟩ := h
  apply mean_le
  intro k
  have u := Rat.natCast_pos.mpr (Nat.succ_pos k)
  apply Rat.le_of_mul_le_mul_left _ u
  rw [spreadOne,←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt u),Rat.one_mul]
  exact spread_bound p k n xs

def remain (c : Terms) (x : Law Nat) (R : Price) : Price :=
  fun n => scaled c.factor * R n + maximum c * (c.p:Rat)⁻¹ * pool c.p x R n

theorem remain_real {c : Terms} (r : Regular c) (x : Law Nat) {R : Price} (a : Realized R) :
    Realized (remain c x R) :=
  (real_scale (scaled_nonneg _) a).sum (real_scale
    (Rat.mul_nonneg (scaled_nonneg _) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr r.pos))))
    (pool_real c.p x a))

theorem remain_win {c : Terms} (r : Regular c) (H : Nat) {R : Price} (a : Realized R) :
    Wins c r.pos H R (remain c (sample c.p r.pos H) R) (fun _ => 0) := by
  intro n _ i l h
  let x := sample c.p r.pos H
  have u := Rat.mul_le_mul_of_nonneg_right (r.tail i l h) (real_nn a n)
  have d := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr r.pos))
  have z := Rat.mul_le_mul_of_nonneg_left (pool_bound c.p x n a)
    (Rat.mul_nonneg (show 0 ≤ lam c i from scaled_nonneg _) d)
  have y := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right (r.high i l h) d)
    (real_nn (pool_real c.p x a) n)
  unfold rise remain
  unfold x at *
  grind only

#print axioms remain_win
end Seven.Prices
