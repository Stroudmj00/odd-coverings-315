import DiagonalData

/-! Two positive linear combinations of the diagonal upper bounds.
Integer arithmetic with denominator (p-1-t) * p^25 before ceiling.
Grid.bound_diagonal verifies the inputs. Tail and Sweep bound the omitted terms. -/
namespace Seven.Diagonal

def scale : Nat := 1000000

def upper11 (n : Nat) := if n ≤ 160 then input[n]?.getD (100*scale*n^3)
  else 100*scale*n^3

def terms (p n : Nat) (V : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => terms p n V i + (p-1)^2 * p^(23-i) * V ((i+2)*n)

def sweep (p t bound : Nat) (V : Nat → Nat) (n : Nat) :=
  let denom := (p-1-t)*p^25
  let first := ((p-1-t)*p-(p-1))*p^24*V n
  let pure := scale*(n-t)*p^25
  let tail := 2*(p-1)^2*scale*bound*(25*n)^3
  (first + pure + terms p n V 23 + tail + denom - 1) / denom

def upper7 := sweep 7 2 100 upper11
def upper5 := sweep 5 1 400 upper7

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem size : input.size = 161 := by decide +kernel
theorem majorant : ∀ i : Fin 161, upper11 i.val ≤ 100*scale*i.val^3 := by
  decide +kernel

theorem first : upper5 1 = 226234 := by decide +kernel
theorem second : upper5 2 = 1724856 := by decide +kernel
theorem gap : upper5 1 + upper5 2 + 48910 = 2 * scale := by
  rw [first,second]
  decide

#print axioms gap
end Seven.Diagonal
