import Nine
import Anchor
import Sweep
import Mixtures

namespace Seven
open Nesting

/-- Finite nonnegative linear combinations of counts. The coefficients
may include a common denominator clearing factor for a pure-prime loss. -/
abbrev Linear := List (Nat × Nat)

def dot (x : Counts) : Linear → Nat
  | [] => 0
  | (m,w)::ls => w*x m + dot x ls

theorem linear_add (x y : Counts) (L : Linear) :
    dot (plus x y) L = dot x L + dot y L := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    obtain ⟨m,w⟩ := z
    simp only [dot,ih,plus,Nat.mul_add]
    omega

theorem linear_inc {x y : Counts} (le : below x y) (L : Linear) :
    dot x L ≤ dot y L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons z L ih =>
    obtain ⟨m,w⟩ := z
    exact Nat.add_le_add (Nat.mul_le_mul_left w (le m)) ih

def hingePrice (t : Nat) (L : Linear) : Price := fun x => Anchor.val t (dot x L)

theorem hinge_good (t : Nat) (L : Linear) : Good (hingePrice t L) := by
  constructor
  · intro a v
    unfold gain hingePrice
    rw [linear_add]
    exact (Anchor.convex t).inc (fun _ => dot a L) (fun _ => dot v L)
  · intro a b v h
    unfold gain hingePrice
    rw [linear_add,linear_add]
    exact (Anchor.convex t).diff (fun _ => dot a L) (fun _ => dot b L)
      (fun _ => dot v L) (fun _ => linear_inc h L)

inductive Built : Price → Prop
  | constant (b : Rat) : Built (fun _ => b)
  | weighted {f : Price} (prior : Built f) (t : Nat) (L : Linear) (w : Rat) (hw : 0 ≤ w) :
      Built (fun x => f x + w*hingePrice t L x)

theorem built_good {f : Price} (b : Built f) : Good f := by
  induction b with
  | constant _ =>
    constructor <;> intros <;> unfold gain <;> grind only
  | weighted _ t L w hw ih =>
    constructor
    · intro a v
      have r := ih.inc a v
      have s := Rat.mul_nonneg hw ((hinge_good t L).inc a v)
      unfold gain at *
      grind only
    · intro a b v d
      have r := ih.diff a b v d
      have s := Rat.mul_le_mul_of_nonneg_left ((hinge_good t L).diff a b v d) hw
      unfold gain at *
      grind only

namespace Branches
/-- A finite price can depend on the two lists, which need not cover.
Only the lower comparison is conditional on the coverage of a list. -/
def Pays (F : Price) (R : System) := Covers R → ∀ n : Counts, below (counts R) n →
    below one n → below n twice → (Diagonal.scale : Rat) ≤ F n

def FiniteFive : Prop := ∀ R S, Later R → Later S → ∃ F : Price,
    Built F ∧ Pays F R ∧ Pays F S ∧
    Diagonal.Below 5 1 1 Diagonal.upper7 (F one) ∧
    Diagonal.Below 5 1 2 Diagonal.upper7 (F twice)

theorem finite_nine (prices : FiniteFive) : Forces 9 := by
  intro C v hc
  apply Classical.byContradiction
  intro h
  obtain ⟨i,j,ne,a,b⟩ := two v
  obtain ⟨F,built,left,right,fst,snd⟩ :=
    prices _ _ (later v h a) (later v h b)
  have low (k : Int) : below one (plus one (extra C k)) := fun _ => Nat.le_add_right _ _
  have big (k : Int) : below (plus one (extra C k)) twice := by
    intro m
    unfold plus one twice extra
    split <;> omega
  have hi := left (cover hc h i) _ (upper v i) (low i) (big i)
  have hj := right (cover hc h j) _ (upper v j) (low j) (big j)
  have cap := Rat.natCast_lt_natCast.mpr
    (show Diagonal.upper5 1 + Diagonal.upper5 2 < Diagonal.scale + Diagonal.scale by
      have := Diagonal.gap
      omega)
  rw [Rat.natCast_add,Rat.natCast_add] at cap
  have l := Diagonal.five fst
  have r := Diagonal.five snd
  have p := pair_bound (smaller (built_good built)) _ _ (disjoint v ne)
  grind only
end Branches

#print axioms built_good
#print axioms Branches.finite_nine
end Seven
