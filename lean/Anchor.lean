import Nesting

/-! A single increasing convex hinge. -/
namespace Seven.Anchor
open Seven.Nesting

def hinge (t n : Nat) := n - t
def val (t n : Nat) : Rat := (hinge t n : Rat)
def price (t : Nat) (a : Vec Unit) : Rat := val t (a ())

theorem ordered {a b : Nat} (t : Nat) (h : a ≤ b) : val t a ≤ val t b :=
  Rat.natCast_le_natCast.mpr (by unfold hinge; omega)

theorem convex (t : Nat) : Good (price t) := by
  constructor
  · intro a v
    have p := ordered t (Nat.le_add_right (a ()) (v ()))
    unfold gain price plus
    grind only
  · intro a b v h
    have ab := h ()
    have q : hinge t (a () + v ()) + hinge t (b ()) ≤
        hinge t (b () + v ()) + hinge t (a ()) := by unfold hinge; omega
    have z := Rat.natCast_le_natCast.mpr q
    rw [Rat.natCast_add,Rat.natCast_add] at z
    unfold gain price plus val
    grind only

#print axioms convex
end Seven.Anchor
