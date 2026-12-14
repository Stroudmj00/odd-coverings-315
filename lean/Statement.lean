import Std

/-! Exact signed-residue statement. No squarefreeness, exponent or size restriction. -/
namespace Seven

abbrev Row := Nat × Int
abbrev System := List Row

def Valid (C : System) : Prop :=
  (C.map Prod.fst).Nodup ∧ ∀ r ∈ C, 1 < r.1 ∧ r.1 % 2 = 1

def Covers (C : System) : Prop :=
  ∀ n : Int, ∃ r ∈ C, n % (r.1 : Int) = r.2 % (r.1 : Int)

def period : System → Nat
  | [] => 1
  | r :: rs => Nat.lcm r.1 (period rs)

def Forces (k : Nat) : Prop :=
  ∀ C : System, Valid C → Covers C → k ∣ period C

def Free (C : System) : Prop := ∀ r ∈ C, ¬ 7 ∣ r.1

theorem divides_period (C : System) (r : Row) (h : r ∈ C) : r.1 ∣ period C := by
  induction C with
  | nil => contradiction
  | cons a C ih =>
    rw [period]
    rcases List.mem_cons.mp h with e | e
    · subst r; exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (ih e) (Nat.dvd_lcm_right _ _)

theorem least (C : System) (Q : Nat) (h : ∀ r ∈ C, r.1 ∣ Q) : period C ∣ Q := by
  induction C with
  | nil => exact Nat.one_dvd _
  | cons a C ih =>
    exact Nat.lcm_dvd (h a List.mem_cons_self)
      (ih (fun r hr => h r (List.mem_cons_of_mem a hr)))

theorem eliminate (bad : ∀ C, Valid C → Covers C → Free C → False) : Forces 7 := by
  intro C hv hc
  apply Classical.byContradiction
  intro h
  exact bad C hv hc fun r hr h7 => h (Nat.dvd_trans h7 (divides_period C r hr))

#print axioms eliminate
end Seven
