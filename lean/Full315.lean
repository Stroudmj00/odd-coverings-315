import SevenReady
import FullNine
import ChartTest

/-! The unconditional theorems. The seven exact, compiler-evaluated integer
tests are confined to the imported numeric test modules. -/
namespace Seven

theorem forcesSeven : Forces 7 :=
  Five.seven Grid.confirmed Five.Check.chart_evaluation

theorem forces315 : Forces 315 :=
  Digits.forces315 forcesSeven Grid.forces_nine

theorem common_multiple_315 (C : List (Nat × Int))
    (nd : (C.map Prod.fst).Nodup)
    (valid : ∀ r ∈ C, 1 < r.1 ∧ r.1 % 2 = 1)
    (covers : ∀ n : Int, ∃ r ∈ C, n % (r.1 : Int) = r.2 % (r.1 : Int))
    (Q : Nat) (multiple : ∀ r ∈ C, r.1 ∣ Q) : 315 ∣ Q :=
  Nat.dvd_trans (forces315 C ⟨nd,valid⟩ covers) (least C Q multiple)

end Seven

#check Seven.forcesSeven
#check Seven.forces315
#check Seven.common_multiple_315
#print axioms Seven.forcesSeven
#print axioms Seven.forces315
#print axioms Seven.common_multiple_315
