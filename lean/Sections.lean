import Levels
namespace Seven.Tower
open Nesting

def Prime (p : Nat) := 1 < p ∧ ∀ a, a ∣ p → a = 1 ∨ a = p

def Allowed (b H : Nat) (R : System) := ∀ r ∈ R,
  1 < r.1 ∧ r.1 ≤ H ∧ r.1.Coprime b

theorem factor {p : Nat} (hp : Prime p) (m : Nat) (hm : 0 < m) :
    ∃ k d : Nat, k ≤ m ∧ m = p^k * d ∧ d.Coprime p := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : p ∣ m
    · have lt := Nat.div_lt_self hm hp.1
      have pp : 0 < p := Nat.lt_trans (by decide) hp.1
      obtain ⟨k,d,le,e,c⟩ := ih _ lt (Nat.div_pos (Nat.le_of_dvd hm h) pp)
      refine ⟨k+1,d,by omega,?_,c⟩
      rw [Nat.pow_succ,Nat.mul_comm (p^k),Nat.mul_assoc,←e,Nat.mul_div_cancel' h]
    · refine ⟨0,m,Nat.zero_le _,by simp,?_⟩
      rcases hp.2 _ (Nat.gcd_dvd_right m p) with e|e
      · exact Nat.coprime_iff_gcd_eq_one.mpr e
      · have z := Nat.gcd_dvd_left m p
        rw [e] at z
        contradiction

def pull (p : Nat) (R : System) (h x : Nat) : System :=
  (R ++ tailRows p R x h).filter (fun r => decide (r.1.Coprime p))

theorem member {p : Nat} (R : System) (h x : Nat) (r : Row)
    (hr : r ∈ R) (e d : Nat) (le : e ≤ h) (eq : r.1=p^e*d)
    (cp : d.Coprime p) (pp : 0 < p)
    (act : (x : Int) % (p^e : Nat) = r.2 % (p^e : Nat)) :
    (d,r.2) ∈ pull p R h x := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_append.mpr ?_,decide_eq_true cp⟩
  cases e with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at eq
    left
    rw [←eq]
    exact hr
  | succ e =>
    right
    induction h with
    | zero => omega
    | succ h ih =>
      rw [tailRows,List.mem_append]
      by_cases t : e+1 ≤ h
      · exact Or.inl (ih t)
      have ee : e = h := by omega
      subst h
      refine Or.inr (List.mem_filter.mpr ⟨?_,decide_eq_true act⟩)
      apply List.mem_map.mpr
      refine ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true (show p^(e+1) ∣ r.1 from ⟨d,eq⟩)⟩,?_⟩
      change (r.1/p^(e+1),r.2) = _
      rw [eq,Nat.mul_div_cancel_left _ (Nat.pow_pos pp)]

theorem product_coprime (p : Nat) (R : System) (hc : ∀ r ∈ R, r.1.Coprime p) :
    (period R).Coprime p := by
  induction R with
  | nil => exact Nat.coprime_one_left _
  | cons r R ih =>
    rw [period]
    exact Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul _ _)
      ((hc _ List.mem_cons_self).mul_left (ih fun s h => hc s (List.mem_cons_of_mem _ h)))

theorem projected {p b H : Nat} (hp : Prime p) {R : System}
    (ok : Allowed b H R) (cover : Covers R) (x : Nat) :
    Covers (pull p R H x) := by
  intro y
  have pp : 0 < p := Nat.lt_trans (by decide) hp.1
  have cop := product_coprime p (pull p R H x)
    (fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2)
  obtain ⟨z,hy,hx⟩ := Digits.combine _ _ (cop.pow_right H) y x
  obtain ⟨r,hr,hit⟩ := cover z
  obtain ⟨big,le,_⟩ := ok r hr
  obtain ⟨e,d,em,eq,cp⟩ := factor hp r.1 (by omega)
  have eh := Nat.le_trans em le
  have raw := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hit)
  have sub (a : Nat) (ha : a ∣ r.1) (u : Int) (hu : (a:Int) ∣ z-u) :
      u % a = r.2 % a := by
    have dif := Int.dvd_sub (Int.dvd_trans (Int.natCast_dvd_natCast.mpr ha) raw) hu
    rw [show z-r.2-(z-u)=u-r.2 by omega] at dif
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd dif)
  have act := sub (p^e) ⟨d,eq⟩ x
    (Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p eh)) hx)
  have mem := member R H x r hr e d eh eq cp pp act
  have div : d ∣ r.1 := ⟨p^e,by rw [Nat.mul_comm]; exact eq⟩
  exact ⟨(d,r.2),mem,sub d div y
    (Int.dvd_trans (Int.natCast_dvd_natCast.mpr (divides_period _ _ mem)) hy)⟩

theorem ancestry (p : Nat) (R : System) (x h : Nat) (s : Row)
    (hs : s ∈ R ++ tailRows p R x h) : ∃ r ∈ R, s.1 ∣ r.1 := by
  induction h with
  | zero =>
    simp [tailRows] at hs
    exact ⟨s,hs,Nat.dvd_refl _⟩
  | succ h ih =>
    rw [tailRows,← List.append_assoc,List.mem_append] at hs
    rcases hs with prev | now
    · exact ih prev
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_filter.mp now).1
    obtain ⟨mem,div⟩ := List.mem_filter.mp hr
    exact ⟨r,mem,Nat.div_dvd_of_dvd (of_decide_eq_true div)⟩

theorem transferred {p b H : Nat} {R : System} (ok : Allowed b H R) (x : Nat)
    (free : counts (tailRows p R x H) 1 = 0) : Allowed (b*p) H (pull p R H x) := by
  intro s hs
  obtain ⟨mem,cp⟩ := List.mem_filter.mp hs
  obtain ⟨r,hr,div⟩ := ancestry p R x H s mem
  obtain ⟨big,le,c⟩ := ok r hr
  have pos : 0 < r.1 := by omega
  have sp := Nat.pos_of_dvd_of_pos div pos
  have ne : s.1 ≠ 1 := by
    rcases List.mem_append.mp mem with h|h
    · have := (ok s h).1; omega
    · exact fun e => List.countP_eq_zero.mp free s h (beq_iff_eq.mpr e)
  exact ⟨by omega,Nat.le_trans (Nat.le_of_dvd pos div) le,
    (Nat.Coprime.coprime_dvd_left div c).mul_right (of_decide_eq_true cp)⟩

theorem counts_le {p H : Nat} {n : Counts} {R : System}
    (bound : below (counts R) n) (x : Nat) :
    below (counts (pull p R H x)) (atLevel p n R H x) := by
  intro m
  apply Nat.le_trans (subcounts _ _ m)
  rw [append_counts]
  exact Nat.add_le_add_right (bound m) _

#print axioms projected
#print axioms transferred
end Seven.Tower
