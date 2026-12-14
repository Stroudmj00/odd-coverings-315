import Minorant
import ExteriorTail

namespace Seven.Convex
open Tower Nesting
set_option maxHeartbeats 900000

def Vex (f : Table) := ∀ N, Shape N f

theorem Vex.nn {f : Table} (h : Vex f) (i : Nat) : 0 ≤ f i :=
  (h i).nonneg (Nat.le_refl _)

theorem Vex.inc {f : Table} (h : Vex f) (i : Nat) : 0 ≤ delta f i :=
  (h (i+1)).inc i (Nat.lt_succ_self _)

theorem Vex.steps {f : Table} (h : Vex f) {i j : Nat} (le : i ≤ j) :
    delta f i ≤ delta f j := (h (j+1)).steps le (Nat.lt_succ_self _)

theorem Vex.mono {f : Table} (h : Vex f) {i j : Nat} (le : i ≤ j) :
    f i ≤ f j := (h j).mono le (Nat.le_refl _)

theorem Vex.gain {f : Table} (h : Vex f) {a b : Nat} (le : a ≤ b) (x : Nat) :
    f (a+x) - f a ≤ f (b+x) - f b := by
  induction x with
  | zero => simp only [Nat.add_zero]; grind only
  | succ x ih =>
    have z := h.steps (Nat.add_le_add_right le x)
    unfold delta at z
    rw [Nat.add_succ,Nat.add_succ]
    grind only

theorem Shape.add {N : Nat} {f g : Table} (h : Shape N f) (v : Shape N g) :
    Shape N (fun i => f i+g i) := by
  refine ⟨Rat.add_nonneg h.nn v.nn,?_,?_⟩
  · intro i le
    have := Rat.add_nonneg (h.inc i le) (v.inc i le)
    unfold delta at *; grind only
  · intro i le
    have a := h.bend i le
    have b := v.bend i le
    unfold delta at *; grind only

theorem Vex.add {f g : Table} (h : Vex f) (v : Vex g) :
    Vex (fun i => f i+g i) := fun N => (h N).add (v N)

theorem Vex.const {c : Rat} (hn : 0 ≤ c) : Vex (fun _ => c) := by
  intro N
  refine ⟨hn,fun i _ => ?_,fun i _ => ?_⟩ <;> unfold delta <;> grind only

theorem Vex.scale {f : Table} (h : Vex f) {c : Rat} (hn : 0 ≤ c) :
    Vex (fun i => c*f i) := by
  intro N
  refine ⟨Rat.mul_nonneg hn (h.nn _),?_,?_⟩
  · intro i _
    have := Rat.mul_nonneg hn (h.inc i)
    unfold delta at *; grind only
  · intro i _
    have := Rat.mul_le_mul_of_nonneg_left (h.steps (Nat.le_succ i)) hn
    unfold delta at *; grind only

theorem Vex.hinge (t L : Nat) : Vex (fun i => Anchor.val t (L*i)) := by
  intro N
  refine ⟨Rat.natCast_nonneg,?_,?_⟩
  · intro i _
    have a := Anchor.ordered t (Nat.mul_le_mul_left L (Nat.le_succ i))
    unfold delta; grind only
  · intro i _
    have a := (Anchor.convex t).diff (fun _ => L*i) (fun _ => L*(i+1))
      (fun _ => L) (fun _ => Nat.mul_le_mul_left L (Nat.le_succ _))
    change Anchor.val t (L*i+L)-Anchor.val t (L*i) ≤
      Anchor.val t (L*(i+1)+L)-Anchor.val t (L*(i+1)) at a
    rw [←Nat.mul_succ,←Nat.mul_succ] at a
    exact a

/-- Extend a finite convex table linearly after the last knot. -/
def prolong (N : Nat) (f : Table) (i : Nat) :=
  if i ≤ N then f i else f N + ((i:Rat)-(N:Rat))*(if N=0 then 0 else delta f (N-1))

theorem before {N i : Nat} (le : i ≤ N) (f : Table) : prolong N f i = f i :=
  if_pos le

theorem extend_step {N i : Nat} (f : Table) :
    delta (prolong N f) i = if N=0 then 0 else delta f (min i (N-1)) := by
  by_cases a : i < N
  · rw [delta,before a,before (Nat.le_of_lt a),if_neg (by omega : N ≠ 0),
      Nat.min_eq_left (by omega)]
    rfl
  rw [delta,prolong,if_neg (by omega : ¬i+1 ≤ N),Rat.natCast_add,
    Nat.min_eq_right (by omega)]
  by_cases b : i=N
  · subst i
    rw [before (Nat.le_refl _)]
    split <;> grind only
  rw [prolong,if_neg (by omega : ¬i ≤ N)]
  split <;> grind only

theorem Shape.prolonged {N : Nat} {f : Table} (h : Shape N f) :
    Vex (prolong N f) := by
  intro m
  refine ⟨by rw [before (Nat.zero_le _)];exact h.nn,?_,?_⟩
  · intro i _
    rw [extend_step]
    split
    · exact Rat.le_refl
    · exact h.inc _ (by omega)
  · intro i _
    rw [extend_step,extend_step]
    split
    · exact Rat.le_refl
    · exact h.steps (by omega) (by omega)

theorem Vex.prolonged_le {f : Table} (h : Vex f) (N i : Nat) :
    prolong N f i ≤ f i := by
  induction i with
  | zero => rw [before (Nat.zero_le _)]; exact Rat.le_refl
  | succ i ih =>
    have a : delta (prolong N f) i ≤ delta f i := by
      rw [extend_step]
      split
      · exact h.inc _
      · exact h.steps (Nat.min_le_left _ _)
    unfold delta at a; grind only

structure Atom where
  d : Nat
  f : Table
  vex : Vex f

abbrev Family := List Atom

def cost (n : Counts) : Family → Rat
  | [] => 0
  | a::as => a.f (n a.d) + cost n as

def diag (us : Family) : Table := fun i => cost (flat i) us

theorem diag_vex (us : Family) : Vex (diag us) := by
  induction us with
  | nil => exact Vex.const Rat.le_refl
  | cons a us ih => exact a.vex.add ih

theorem cost_good (us : Family) : Good (fun n => cost n us) := by
  induction us with
  | nil =>
    constructor <;> intros <;> unfold gain <;> simp only [cost] <;> grind only
  | cons a us ih =>
    constructor
    · intro x v
      have b := ih.inc x v
      have c := a.vex.mono (Nat.le_add_right (x a.d) (v a.d))
      unfold gain at *
      simp only [cost,plus] at *
      grind only
    · intro x y v le
      have b := ih.diff x y v le
      have c := a.vex.gain (le a.d) (v a.d)
      unfold gain at *
      simp only [cost,plus] at *
      grind only

theorem cost_nonneg (us : Family) (n : Counts) : 0 ≤ cost n us := by
  induction us with
  | nil => exact Rat.le_refl
  | cons a us ih => exact Rat.add_nonneg (a.vex.nn _) ih

theorem cost_cat (n : Counts) (xs ys : Family) :
    cost n (xs ++ ys) = cost n xs + cost n ys := by
  induction xs with
  | nil => simp only [List.nil_append,cost,Rat.zero_add]
  | cons a xs ih => rw [List.cons_append,cost,cost,ih,Rat.add_assoc]

end Seven.Convex
