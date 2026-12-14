import Compress
namespace Seven.Digits

noncomputable def transform (C : System) (b : Nat) (r : Row) : Row := by
  classical
  exact (change b r.1, if h : ∃ z, Hit (lift C b z) r then h.choose else 0)

theorem new_cover {C : System} (v : Valid C) (c : Covers C)
    {b : Nat} (hb : 1 < b) (ub : b ≤ 7) (cp : b.Coprime (period C)) :
    Covers (C.map (transform C b)) := by
  intro x
  obtain ⟨r,mem,hit⟩ := c (lift C b x)
  have h : Hit (lift C b x) r :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hit)
  have ex : ∃ z, Hit (lift C b z) r := ⟨x,h⟩
  refine ⟨transform C b r,List.mem_map.mpr ⟨r,mem,rfl⟩,?_⟩
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  unfold transform
  rw [dif_pos ex]
  exact reflect_row C b hb ub r mem (by have := (v.2 r mem).1; omega)
    (Nat.Coprime.coprime_dvd_right (divides_period C r mem) cp) x _ h ex.choose_spec

theorem valid_change {C : System} (v : Valid C)
    {b : Nat} (hb : 1 < b) (odd : b % 2 = 1) (cp : b.Coprime (period C)) :
    Valid (C.map (transform C b)) := by
  have pos (r : Row) (h : r ∈ C) : 0 < r.1 := by have := (v.2 r h).1; omega
  have cm (r : Row) (h : r ∈ C) := Nat.Coprime.coprime_dvd_right (divides_period C r h) cp
  constructor
  · have nodup := v.1
    unfold List.Nodup at nodup ⊢
    rw [List.pairwise_map] at nodup
    rw [List.pairwise_map,List.pairwise_map]
    exact nodup.imp_of_mem (fun {r s} hr hs hne he =>
      hne (identify hb (pos r hr) (pos s hs) (cm r hr) (cm s hs) he))
  · intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    have p := pos r hr
    obtain ⟨big,o⟩ := v.2 r hr
    have up := Nat.pos_of_dvd_of_pos (udvd p) p
    change 1 < b^k r.1 * u r.1 ∧ (b^k r.1 * u r.1) % 2 = 1
    constructor
    · by_cases z : k r.1 = 0
      · have e := (spec p).2.1
        rw [z,Nat.pow_zero,Nat.one_mul] at e ⊢
        omega
      exact Nat.lt_of_lt_of_le (Nat.one_lt_pow z hb)
        (Nat.le_mul_of_pos_right _ up)
    · have ou : u r.1 % 2 = 1 := by
        by_cases h : u r.1 % 2 = 0
        · have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) (udvd p))
          omega
        omega
      have ob (i : Nat) : b^i % 2 = 1 := by
        induction i with
        | zero => simp
        | succ i ih => rw [Nat.pow_succ,Nat.mul_mod,ih,odd]
      rw [Nat.mul_mod,ou,ob]

theorem free_change {C : System} (v : Valid C)
    {b : Nat} (cb : b.Coprime 7) :
    Free (C.map (transform C b)) := by
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  have p : 0 < r.1 := by have := (v.2 r hr).1; omega
  have cp := (cb.pow_left (k r.1)).mul_left (spec p).2.2
  intro h
  have bad := cp.symm.eq_one_of_dvd h
  contradiction

/-- If every odd cover uses a multiple of seven, no smaller odd prime
can be absent. The reduction uses full towers, never squarefreeness. -/
theorem descending (seven : Forces 7) (b : Nat) (hb : 1 < b) (ub : b ≤ 7)
    (odd : b % 2 = 1) (cb : b.Coprime 7)
    (prime : ∀ d, d ∣ b → d = 1 ∨ d = b) : Forces b := by
  intro C v c
  rcases prime _ (Nat.gcd_dvd_left b (period C)) with h|h
  · have cp := Nat.coprime_iff_gcd_eq_one.mpr h
    have valid := valid_change v hb odd cp
    have cover := new_cover v c hb ub cp
    have free := free_change v cb
    have div := seven _ valid cover
    have contra : (period (C.map (transform C b))).Coprime 7 := by
      generalize C.map (transform C b) = R at free ⊢
      clear div valid cover
      induction R with
      | nil => exact Nat.coprime_one_left _
      | cons r R ih =>
        have first := cop7 (free r List.mem_cons_self)
        have rest := ih (fun s hs => free s (List.mem_cons_of_mem _ hs))
        rw [period]
        exact Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul _ _) (first.mul_left rest)
    have bad := contra.symm.eq_one_of_dvd div
    contradiction
  · rw [← h]
    exact Nat.gcd_dvd_right _ _

theorem five_of_seven (seven : Forces 7) : Forces 5 := by
  apply descending seven 5 (by decide) (by decide) (by decide) (by decide)
  intro d hd
  have h : ∀ i : Fin 6, i.val ∣ 5 → i.val = 1 ∨ i.val = 5 := by decide
  have le := Nat.le_of_dvd (by decide : 0 < 5) hd
  exact h ⟨d,by omega⟩ hd

theorem three_of_seven (seven : Forces 7) : Forces 3 := by
  apply descending seven 3 (by decide) (by decide) (by decide) (by decide)
  intro d hd
  have h : ∀ i : Fin 4, i.val ∣ 3 → i.val = 1 ∨ i.val = 3 := by decide
  have le := Nat.le_of_dvd (by decide : 0 < 3) hd
  exact h ⟨d,by omega⟩ hd

theorem forces105 (seven : Forces 7) : Forces 105 := by
  intro C v c
  have e : 105 = Nat.lcm (Nat.lcm 3 5) 7 := by decide
  rw [e]
  exact Nat.lcm_dvd (Nat.lcm_dvd (three_of_seven seven _ v c) (five_of_seven seven _ v c))
    (seven _ v c)

theorem forces315 (seven : Forces 7) (nine : Forces 9) : Forces 315 := by
  intro C v c
  have e : 315 = Nat.lcm 105 9 := by decide
  rw [e]
  exact Nat.lcm_dvd (forces105 seven _ v c) (nine _ v c)

#print axioms forces105
#print axioms forces315
end Seven.Digits
