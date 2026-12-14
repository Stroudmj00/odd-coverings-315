import Full315

/-! A second formulation with all hypotheses expanded, using % on signed
integers. This statement has no references to definitions in the proof. -/
theorem publicationCheck315 (C : List (Nat × Int))
    (nd : (C.map Prod.fst).Nodup)
    (valid : ∀ r ∈ C, 1 < r.1 ∧ r.1 % 2 = 1)
    (covers : ∀ n : Int, ∃ r ∈ C, n % (r.1 : Int) = r.2 % (r.1 : Int))
    (Q : Nat) (multiple : ∀ r ∈ C, r.1 ∣ Q) : 315 ∣ Q := by
  have claim : Seven.Forces 315 := Seven.forces315
  exact Nat.dvd_trans (claim C ⟨nd,valid⟩ covers) (Seven.least C Q multiple)

#check publicationCheck315
#print axioms publicationCheck315
