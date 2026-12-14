import Fibers
import Vertices

/-! Multiplicities on the remaining moduli after fixing the small coordinates. -/
namespace Seven

abbrev Counts := Nat → Nat
abbrev Price := Counts → Rat

def counts (C : System) : Counts := fun m => C.countP (fun r => r.1 == m)

noncomputable def marks (C : System) (x : Int) : Counts :=
  fun v => (activeRows C x).countP fun r => high (stride C) r.1 == v

theorem fiber_counts (C : System) (x : Int) : counts (fiber C x) = marks C x := by
  funext v
  unfold counts fiber marks
  rw [List.countP_map]
  rfl

#print axioms fiber_counts
end Seven
