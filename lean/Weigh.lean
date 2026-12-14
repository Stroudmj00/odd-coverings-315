import Patterns

namespace Seven.Five
open Convex Mix Prices Tower Grid Pieces Check
set_option maxHeartbeats 1500000

theorem sum_both {a b c d : Rat} (x : a ≤ b) (y : c ≤ d) : a+c ≤ b+d :=
  Rat.le_trans (Rat.add_le_add_right.mpr x) (Rat.add_le_add_left.mpr y)

def sumCells (f : Cell → Rat) := f 0 + f 1 + f 2 + f 3 + f 4

def weigh (l : Layout) : Measure Cell := by
  refine ⟨fun f => sumCells (fun i => (weight l i:Rat)*f i),?_,?_,?_⟩
  · intro f g;unfold sumCells;dsimp only;grind only
  · intro c f;unfold sumCells;dsimp only;grind only
  intro f g h
  have e (i : Cell) := Rat.mul_le_mul_of_nonneg_left (h i)
    (Rat.natCast_nonneg (a:=weight l i))
  exact sum_both (sum_both (sum_both (sum_both (e 0) (e 1)) (e 2)) (e 3)) (e 4)

theorem weigh_nat (l : Layout) (f : Cell → Nat) :
    weigh l (fun i => (f i:Rat))=(sum5 (fun i => weight l i*f i):Rat) := by
  simp only [sum5,Rat.natCast_add,Rat.natCast_mul];rfl

theorem weigh_mass (l : Layout) : (weigh l).mass=(sum5 (weight l):Rat) := by
  have := weigh_nat l (fun _ => 1)
  simp only [Nat.mul_one] at this
  exact this

theorem cases_cell : ∀ i : Cell, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide +kernel

theorem select_cell (l : Layout) (f : Cell → Rat) (e : Cell) :
    weigh l (fun i => ind (i=e)*f i)=(weight l e:Rat)*f e := by
  change sumCells (fun i => (weight l i:Rat)*(ind (i=e)*f i))=_
  rcases cases_cell e with rfl|rfl|rfl|rfl|rfl <;>
    simp +decide [sumCells,ind_eq,Rat.zero_mul,Rat.mul_zero,Rat.one_mul,Rat.add_zero,Rat.zero_add]

theorem select_mean (l : Layout) (x : Law Cell) (f : Cell → Rat) :
    weigh l (fun i => share x i*f i) = mean (fun e => (weight l e:Rat)*f e) x := by
  have t := (weigh l).over_mean x (fun i e => ind (i=e)*f i)
  simp only [Mix.right,select_cell] at t
  exact t

theorem select_nat (l : Layout) (x : Law Cell) (f : Cell → Nat) :
    weigh l (fun i => share x i*(f i:Rat)) =
    mean (fun e => ((weight l e*f e:Nat):Rat)) x := by
  simp only [Rat.natCast_mul,select_mean]

theorem mean_max (x : Law Cell) (f : Cell → Nat) :
    mean (fun e => (f e:Rat)) x ≤ (max5 f:Rat) := by
  have e := mean_le (x:=x) (f:=fun e => (f e:Rat)) (g:=fun _ => (max5 f:Rat))
    (fun i => Rat.natCast_le_natCast.mpr (max5_le f i))
  rw [const_mean] at e;exact e

#print axioms select_mean
end Seven.Five
