import Charges
import Statement

/-! The five-cell geometry, its relabeling and the exact vertex areas. -/
namespace Seven
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

abbrev Cell := Fin 5
abbrev Root := Fin 2
abbrev Layout := Fin 12

def root (i : Cell) : Root := if i.val < 2 then 0 else 1

def rename (i j k : Cell) : Cell :=
  if k = i then j else if k = j then i else k

def canonB (b : Cell) : Cell := if b.val < 2 then 0 else 2

def canonC (b c : Cell) : Cell :=
  if b = c then canonB b else if c.val < 2 then 1
  else if b.val < 2 then 2 else 3

def perm (b c x : Cell) : Cell :=
  rename (rename b (canonB b) c) (canonC b c) (rename b (canonB b) x)

def layout (l : Layout) := layouts[l.val]?.getD (0,0,0)

theorem representative :
    ∀ (a : Root) (b c : Cell), ∃ l : Layout,
      layout l = (a.val,(perm b c b).val,(perm b c c).val) ∧
      (∀ i : Cell, root (perm b c i) = root i) ∧
      (∀ i j : Cell, perm b c i = perm b c j → i = j) ∧
      (∀ i : Cell, ∃ j : Cell, perm b c j = i) := by
  decide +kernel

structure Point where
  l : Layout
  u : Cell
  r : Root
  d : Cell
  h : Cell

def weight (l : Layout) (i : Cell) : Nat :=
  ((weights[l.val]?.getD #[])[i.val]?).getD 0

def s6 (p : Point) (i : Cell) : Nat :=
  6 - (if i.val = (layout p.l).2.2 then 2 else 0) - (if i = p.u then 1 else 0)

def a20 (p : Point) (i : Cell) : Nat :=
  15 - (if (root i).val = (layout p.l).1 then 4 else 0)
     - (if i.val = (layout p.l).2.1 then 4 else 0)
     - (if root i = p.r then 1 else 0) - (if i = p.d then 1 else 0)

theorem possible_area (p : Point) (i : Cell) :
    3 ≤ s6 p i ∧ s6 p i ≤ 6 ∧ 5 ≤ a20 p i ∧ a20 p i ≤ 15 ∧
    225 ≤ 15 * s6 p i * a20 p i := by
  have s : 3 ≤ s6 p i ∧ s6 p i ≤ 6 := by unfold s6; split <;> split <;> omega
  have a : 5 ≤ a20 p i ∧ a20 p i ≤ 15 := by
    unfold a20; split <;> split <;> split <;> split <;> omega
  exact ⟨s.1,s.2,a.1,a.2,Nat.mul_le_mul (Nat.mul_le_mul_left 15 s.1) a.1⟩

def area1800 (p : Point) (i : Cell) : Nat :=
  15 * s6 p i * a20 p i - (if i = p.h then 225 else 0)

def mass (p : Point) : Nat :=
  let f := fun i => weight p.l i * area1800 p i
  f 0 + f 1 + f 2 + f 3 + f 4

#print axioms representative
#print axioms possible_area
end Seven
