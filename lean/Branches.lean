import Digits
import Reduction
import Nesting

/-! Two surviving branches when the period is not divisible by nine.
This is a finite form of the reduction used in §4 of Dai, Li, Li and Yi.
Both branches use the original residues on the prime-to-three part. -/
namespace Seven.Branches

def trim (m : Nat) := if 3 ∣ m then m/3 else m
def live (i : Int) (r : Row) : Bool := decide (¬ 3 ∣ r.1 ∨ r.2 % 3 = i % 3)
def rows (C : System) (i : Int) : System :=
  (C.filter (live i)).map (fun r => (trim r.1,r.2))
def avoids (C : System) (i : Int) :=
  ∀ r ∈ C, r.1 = 3 → r.2 % 3 ≠ i % 3

theorem uniq {C : System} (nd : (C.map Prod.fst).Nodup) {r s : Row}
    (hr : r ∈ C) (hs : s ∈ C) (e : r.1 = s.1) : r = s := by
  induction C with
  | nil => contradiction
  | cons a C ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hr with h|h <;> rcases List.mem_cons.mp hs with k|k
    · exact h.trans k.symm
    · subst r; exact False.elim (nd.1 (List.mem_map.mpr ⟨s,k,e.symm⟩))
    · subst s; exact False.elim (nd.1 (List.mem_map.mpr ⟨r,h,e⟩))
    · exact ih nd.2 h k

theorem two {C : System} (v : Valid C) :
    ∃ i j : Int, i%3 ≠ j%3 ∧ avoids C i ∧ avoids C j := by
  by_cases h : ∃ r ∈ C, r.1 = 3
  · obtain ⟨r,hr,e⟩ := h
    have ok (x : Int) (hx : r.2%3 ≠ x%3) : avoids C x := by
      intro s hs f
      rw [uniq v.1 hs hr (f.trans e.symm)]
      exact hx
    exact ⟨r.2+1,r.2+2,by omega,ok _ (by omega),ok _ (by omega)⟩
  · have ok (i : Int) : avoids C i := fun r hr eq => False.elim (h ⟨r,hr,eq⟩)
    exact ⟨0,1,by decide,ok _,ok _⟩

theorem trim_dvd (m : Nat) : trim m ∣ m := by
  unfold trim
  split
  · exact Nat.div_dvd_of_dvd (by assumption)
  · exact Nat.dvd_refl _

theorem cop {m : Nat} (h : ¬ 9 ∣ m) : (trim m).Coprime 3 := by
  have z : ¬ 3 ∣ trim m := by unfold trim; split <;> omega
  have d := Nat.gcd_dvd_right (trim m) 3
  have e := Nat.gcd_dvd_left (trim m) 3
  have p : ∀ i : Fin 4, i.val ∣ 3 → i.val = 1 ∨ i.val = 3 := by decide
  have le := Nat.le_of_dvd (by decide : 0 < 3) d
  rcases p ⟨(trim m).gcd 3,by omega⟩ d with f|f
  · exact Nat.coprime_iff_gcd_eq_one.mpr f
  · change (trim m).gcd 3 = 3 at f
    rw [f] at e
    contradiction

theorem trim_mono {m n : Nat} (d : m ∣ n) (h : ¬ 9 ∣ m) : trim m ∣ trim n := by
  have hd := Nat.dvd_trans (trim_dvd m) d
  unfold trim at ⊢
  by_cases t : 3 ∣ n
  · rw [if_pos t]
    apply (cop h).dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' t]
    exact hd
  · rw [if_neg t]
    exact hd

def Later (R : System) := ∀ s ∈ R, 1 < s.1 ∧ s.1 % 2 = 1 ∧ s.1.Coprime 3

theorem later {C : System} (v : Valid C) (h : ¬ 9 ∣ period C)
    {i : Int} (a : avoids C i) : Later (rows C i) := by
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  obtain ⟨mem,act⟩ := List.mem_filter.mp hr
  have ne : r.1 ≠ 3 := by
    intro e
    have f := a r mem e
    simp [live,e,f] at act
  obtain ⟨big,od⟩ := v.2 r mem
  have c := cop (m:=r.1) (fun hd => h (Nat.dvd_trans hd (divides_period _ _ mem)))
  refine ⟨?_,?_,c⟩ <;> simp only [trim] <;> split <;> omega

theorem cover {C : System} (hc : Covers C) (h : ¬ 9 ∣ period C)
    (i : Int) : Covers (rows C i) := by
  intro x
  obtain ⟨z,hx,hi⟩ := Digits.combine _ _ (cop h) x i
  obtain ⟨r,mem,hit⟩ := hc z
  have raw := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hit)
  have d := divides_period C r mem
  have holds : live i r = true := by
    apply decide_eq_true
    by_cases t : 3 ∣ r.1
    · have rz := Int.dvd_trans (Int.natCast_dvd_natCast.mpr t) raw
      have e := Int.dvd_sub hi rz
      rw [show z-i-(z-r.2)=r.2-i by omega] at e
      exact Or.inr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd e))
    · exact Or.inl t
  refine ⟨(trim r.1,r.2),List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨mem,holds⟩,rfl⟩,?_⟩
  have p := Int.dvd_trans (Int.natCast_dvd_natCast.mpr (trim_dvd r.1)) raw
  have q := Int.dvd_trans (Int.natCast_dvd_natCast.mpr
    (trim_mono d (fun hd => h (Nat.dvd_trans hd d)))) hx
  have e := Int.dvd_sub p q
  rw [show z-r.2-(z-x)=x-r.2 by omega] at e
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd e)
end Seven.Branches
