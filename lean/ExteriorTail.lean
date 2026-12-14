import FarStep

/-! The exterior construction above a dyadic cutoff works for every finite
modulus bound. No maximum number of distinct primes is assumed. -/
namespace Seven.Tower
open Nesting

structure Sound (b H : Nat) (F : Price) : Prop where
  built : Built F
  nn : ∀ n, 0 ≤ F n
  need : Adequate b H F

theorem Sound.prepend {b H p t : Nat} {F : Price}
    (s : Sound (b*p) H F) (hp : Prime p) (ht : t < p-1) (pos : 0 < H) :
    Sound b H (insertPrice p t H F) :=
  ⟨insert_built ht s.built pos,insert_nn ht (built_good s.built) s.nn H,
    adequate_insert hp ht (built_good s.built) s.nn s.need⟩

def Screen (b k : Nat) := ∀ p, Prime p → p ≤ k → p ∣ b

theorem has_factor {m : Nat} (big : 1 < m) : ∃ p, Prime p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : Prime m
    · exact ⟨m,h,Nat.dvd_refl m⟩
    have step (d : Nat) (dv : d ∣ m) (ne : d ≠ 1) (lt : d ≠ m) :
        ∃ p, Prime p ∧ p ∣ m := by
      have a := Nat.le_of_dvd (by omega : 0 < m) dv
      have b := Nat.pos_of_dvd_of_pos dv (by omega : 0 < m)
      obtain ⟨p,hp,dp⟩ := ih d (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans dp dv⟩
    apply Classical.byContradiction
    intro z
    apply h
    refine ⟨big,fun d dv => ?_⟩
    by_cases ne : d = 1
    · exact .inl ne
    exact .inr (Classical.byContradiction (fun lt => z (step d dv ne lt)))

theorem zero_sound {b H : Nat} (scr : Screen b H) : Sound b H (fun _ => 0) := by
  refine ⟨.constant 0, fun _ => Rat.le_refl, ?_⟩
  intro R ok hc _ _ _
  obtain ⟨r,mem,_⟩ := hc 0
  obtain ⟨big,le,cp⟩ := ok r mem
  obtain ⟨p,pr,dv⟩ := has_factor big
  have h := scr _ pr (Nat.le_trans (Nat.le_of_dvd (by omega) dv) le)
  have := (Nat.Coprime.coprime_dvd_left dv cp).eq_one_of_dvd h
  have := pr.1
  omega

end Seven.Tower

namespace Seven.Far
open Tower

theorem unitpos : 0 < unit := by decide +kernel

theorem construct {H : Nat} (pos : 0 < H) (ps : List Nat) (pr : Primes ps)
    (large : ∀ p ∈ ps, 100 ≤ p) (b : Nat)
    (full : ∀ p, Prime p → p ≤ H → p ∣ b ∨ p ∈ ps) :
    ∃ F, Sound b H F ∧ ∀ n : Nat, 0 < n →
       F (flat n) ≤ unit * coefficient ps * (n:Rat)^3 := by
  induction ps generalizing b with
  | nil =>
    have e : Screen b H := fun p hp le =>
      (full p hp le).resolve_right (List.not_mem_nil)
    refine ⟨_,zero_sound e,fun n _ => ?_⟩
    rw [coefficient,Rat.mul_zero,Rat.zero_mul]
    exact Rat.le_refl
  | cons p ps ih =>
    have big := large p List.mem_cons_self
    have cov (q) (hq : Prime q) (le : q ≤ H) : q ∣ b*p ∨ q ∈ ps := by
      rcases full q hq le with d|mem
      · exact .inl (Nat.dvd_trans d (Nat.dvd_mul_right b p))
      rcases List.mem_cons.mp mem with rfl|m
      · exact .inl (Nat.dvd_mul_left _ _)
      exact .inr m
    obtain ⟨F,s,bound⟩ := ih (fun q m => pr q (List.mem_cons_of_mem _ m))
      (fun q m => large q (List.mem_cons_of_mem _ m)) (b*p) cov
    refine ⟨_,s.prepend (pr p List.mem_cons_self) (cut_lt big) pos,?_⟩
    intro n hn
    have kn := Rat.le_trans (s.nn _) (bound 1 Nat.one_pos)
    have nn : 0 ≤ unit * coefficient ps := by
      change 0 ≤ unit * coefficient ps * 1^3 at kn
      grind only
    have h := cube_insert big nn bound n H hn
    rw [coefficient]
    exact Rat.le_trans h (by
      rw [show (1+weight p)*(unit*coefficient ps)+unit*charge p =
        unit*((1+weight p)*coefficient ps+charge p) by grind only]; exact Rat.le_refl)

/-- This is the unconditional starting bound for the finite prime sweep. -/
theorem exterior {H j b : Nat} (pos : 0 < H) (hj : 22 ≤ j) (scr : Screen b (2^j)) :
    ∃ F, Sound b H F ∧ ∀ n : Nat, 0 < n →
      F (flat n) ≤ unit * (3 / ((2^j:Nat):Rat)^2) * (n:Rat)^3 := by
  classical
  let ps := (List.range (H+1)).filter (fun p => decide (2^j < p ∧ Prime p))
  have mem (p) : p ∈ ps ↔ p ≤ H ∧ 2^j < p ∧ Prime p := by
    simp only [ps,List.mem_filter,List.mem_range,Nat.lt_succ_iff,decide_eq_true_eq]
  have ord : ps.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have pr : Primes ps := fun p m => ((mem p).mp m).2.2
  have lo : ∀ p ∈ ps, 2^j < p := fun p m => ((mem p).mp m).2.1
  have large : ∀ p ∈ ps, 100 ≤ p := by
    intro p m
    have := lo p m
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    omega
  have full (p) (pp : Prime p) (le : p ≤ H) : p ∣ b ∨ p ∈ ps := by
    rcases Nat.lt_or_ge (2^j) p with h|h
    · exact .inr ((mem p).mpr ⟨le,h,pp⟩)
    exact .inl (scr p pp h)
  obtain ⟨F,s,d⟩ := construct pos ps pr large b full
  refine ⟨F,s,fun n hn => Rat.le_trans (d n hn) ?_⟩
  exact Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left (tail_bound hj ps ord pr lo) (Rat.le_of_lt unitpos))
    (Rat.pow_nonneg Rat.natCast_nonneg)

#print axioms exterior
end Seven.Far
