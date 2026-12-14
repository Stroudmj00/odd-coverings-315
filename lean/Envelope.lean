import Secured
namespace Seven.Grid
open Tower Convex Mix Pieces Prices
set_option maxHeartbeats 1600000

def peak (f g : Table) (n : Nat) := if f n < g n then g n else f n

theorem peak_left (f g : Table) (n : Nat) : f n ≤ peak f g n := by
  unfold peak;split <;> grind only
theorem peak_right (f g : Table) (n : Nat) : g n ≤ peak f g n := by
  unfold peak;split <;> grind only

theorem vex_peak {f g : Table} (a : Vex f) (b : Vex g) : Vex (peak f g) := by
  intro m
  refine ⟨Rat.le_trans (a.nn _) (peak_left _ _ _),?_,?_⟩
  · intro i _
    apply sub_nn
    rw [peak]
    split
    · exact Rat.le_trans (b.mono (Nat.le_succ i)) (peak_right _ _ _)
    exact Rat.le_trans (a.mono (Nat.le_succ i)) (peak_left _ _ _)
  intro i _
  have q := peak_left f g i
  have r := peak_right f g i
  have w := peak_left f g (i+1+1)
  have x := peak_right f g (i+1+1)
  have l := a.steps (Nat.le_succ i)
  have h := b.steps (Nat.le_succ i)
  unfold delta at *
  by_cases e : f (i+1)<g (i+1)
  · rw [show peak f g (i+1) = g (i+1) from if_pos e];grind only
  rw [show peak f g (i+1) = f (i+1) from if_neg e];grind only

theorem linear_bound (u : Row) (i : Nat) :
    valN u i ≤ steep u * i := by
  have e := Rat.mul_le_mul_of_nonneg_left (lipschitz (fare_slope u) 0 i) (Rat.le_of_lt pos)
  rw [Nat.zero_add,fare_zero,Rat.zero_add,←val_eq,scaled_spill] at e
  exact Rat.natCast_le_natCast.mp e

theorem full_linear (us : List Row) (i : Nat) : fullN i us ≤ sumRate us * i := by
  induction us with
  | nil => simp [fullN,sumRate]
  | cons u us ih => rw [fullN,sumRate,Nat.add_mul];exact Nat.add_le_add (linear_bound u i) ih

theorem cube_le {n : Nat} (hn : 1 ≤ n) : n ≤ n^3 := by
  rw [show n^3=n*n*n by simp [Nat.pow_succ]]
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ hn) (Nat.le_mul_of_pos_right _ hn)

def gift (w : Reserve) : Table := fun n => scaled w.capital + fare w.row n

theorem gift_val (w : Reserve) (n : Nat) :
    (S:Rat)*gift w n = (w.value n:Rat) := by
  rw [gift,Rat.mul_add,scale_eq,←val_eq,←Rat.natCast_add];rfl

theorem gift_cube {w : Reserve} {u : Nat → Nat} (test : reserveTest w u = true) :
    Cubes (8*S) (gift w) := by
  have s := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp test).2
  intro n hn
  rw [gift_val];apply Rat.natCast_le_natCast.mpr
  have f : w.value n ≤ (w.capital+steep w.row)*n := by
    rw [Reserve.value,Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hn) (linear_bound _ n)
  exact Nat.le_trans f (Nat.mul_le_mul s (cube_le hn))

theorem gift_bound {w : Reserve} {u : Nat → Nat} {R : Price}
    (test : reserveTest w u = true) (a : Enclosed cube2 u R) (v : Vex (line R))
    {n : Nat} (h : n ≤ w.cut) : line R n ≤ gift w n := by
  have sm := (Bool.and_eq_true _ _ |>.mp test).1
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at sm
  have posN (i : Nat) (hi : i < w.cut) : line R (i+1) ≤ gift w (i+1) := by
    apply Rat.le_of_mul_le_mul_left _ pos
    rw [gift_val];exact Rat.le_trans (a.upper _ (by omega)) (Rat.natCast_le_natCast.mpr (sm i hi))
  cases n with
  | zero =>
    have x := Rat.le_trans (v.mono (by decide : 0 ≤ 1)) (posN 0 (Nat.succ_pos _))
    rw [gift,fare_one] at x
    rw [gift,fare_zero];exact x
  | succ i => exact posN i h

structure Shield (w : Reserve) (R : Price) : Prop where
  small : ∀ n, n ≤ w.cut → line R n = gift w n
  large : Cubes (8*S) (line R)

theorem protect {b H B : Nat} {R : Price} {us : List Row} {w : Reserve} {u : Nat → Nat}
    (p : Portfolio b H B us R) (a : Enclosed cube2 u R) (test : reserveTest w u = true) :
    ∃ Y, Portfolio b H B us Y ∧ Shield w Y := by
  obtain ⟨r,F,f,need⟩ := p
  obtain ⟨xs,rx⟩ := r
  let W := peak (line R) (gift w)
  let N := limit H+w.cut
  have v : Vex (line R) := (show Realized R from ⟨xs,rx⟩).line_vex
  have h : Vex W := vex_peak v ((Vex.const (scaled_nonneg _)).add (fare_vex _))
  have d : Under N (diag xs) W := by
    intro i _
    change line (lead xs) i ≤ _
    rw [rx];exact peak_left _ _ _
  obtain ⟨ys,z,e⟩ := inflate N xs (h N) d
  have t : Realized (lead ys) := ⟨ys,rfl⟩
  refine ⟨lead ys,⟨t,F,f,?_⟩,⟨?_,?_⟩⟩
  · obtain ⟨zs,hz⟩ := put_real B (f.real.sum t)
    rw [←hz]
    apply clip (cost_good zs) (show limit H ≤ N by unfold N;omega)
    intro D ok hc n cap one sm
    have i := need D ok hc n cap one
    change 1 ≤ lead zs n
    rw [hz]
    apply Rat.le_trans i
    apply Rat.add_le_add_left.mpr
    apply Rat.add_le_add_left.mpr
    rw [←rx];exact z n sm
  · intro n l
    change diag ys n = _
    rw [e,before (show n ≤ N by unfold N;omega)]
    have u := gift_bound test a v l
    unfold W peak;split <;> grind only
  intro n l
  change _ * diag ys n ≤ _
  rw [e]
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (h.prolonged_le N n) (Rat.le_of_lt pos))
  unfold W peak;split
  · exact gift_cube test n l
  exact Rat.le_trans (a.cubes n l)
    (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right _ (by decide +kernel : cube2 ≤ 8*S)))

#print axioms protect
end Seven.Grid
