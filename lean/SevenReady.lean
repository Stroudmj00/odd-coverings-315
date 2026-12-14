import Surplus

namespace Seven.Five
open Convex Mix Prices Tower Grid Pieces Check
set_option maxHeartbeats 1500000

attribute [local irreducible] sum11 reserve list11 tariffs

noncomputable def labels (C : System) : Labels := fun d => marksOf (Slots.atLabel C d)

theorem seven (ok : Grid.Confirmed) (low : Check.test = true) : Forces 7 := by
  apply eliminate
  intro C v hc fr
  obtain ⟨A,h⟩ := covering_offer v hc fr
  obtain ⟨F,T,x,y,m⟩ := fees_ready ok (H:=height C+32) (by omega)
  obtain ⟨pars,t⟩ := (Bool.and_eq_true _ _).mp low
  obtain ⟨s,c,d⟩ := of_decide_eq_true pars
  have a := (weigh A.field.l).mono (h _ m)
  apply A.impossible (labels C) (Nat.lt_of_lt_of_le (by decide : 17<20) (Nat.le_add_left 20 _)) x y c d s t
  rw [A.seen_mass]
  exact a

theorem finish (ok : Grid.Confirmed) (low : Check.test = true) : Forces 315 :=
  Digits.forces315 (seven ok low) (Grid.nine ok)

#print axioms finish
end Seven.Five
