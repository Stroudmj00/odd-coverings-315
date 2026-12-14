import Fibers

/-! Changing the alphabet of one prime coordinate, preserving cylinders.
All residues, including negative representatives, are allowed. -/
namespace Seven.Digits

-- Adapted from the companion squarefree development, Audit/WideCRT.lean.
theorem bezout (n m : Nat) :
    ∃ a b : Int, (n : Int)*a + (m : Int)*b = (n.gcd m : Int) := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    by_cases z : n = 0
    · subst n
      exact ⟨0,1,by simp⟩
    obtain ⟨a,b,h⟩ := ih (m % n) (Nat.mod_lt _ (by omega)) n
    rw [Int.natCast_emod,Int.emod_def] at h
    refine ⟨b-((m : Int)/n)*a,a,?_⟩
    rw [Nat.gcd_rec,← h]
    grind only

theorem combine (m n : Nat) (h : m.Coprime n) (x y : Int) :
    ∃ z : Int, (m : Int) ∣ z-x ∧ (n : Int) ∣ z-y := by
  obtain ⟨a,b,e⟩ := bezout m n
  rw [h.gcd_eq_one,Int.natCast_one] at e
  refine ⟨x+m*(a*(y-x)),⟨a*(y-x),by omega⟩,⟨b*(x-y),?_⟩⟩
  have h1 : ((m : Int)*a+n*b)*(y-x) = y-x := by rw [e,Int.one_mul]
  grind only

theorem together {m n : Nat} (h : m.Coprime n) {x : Int}
    (hm : (m : Int) ∣ x) (hn : (n : Int) ∣ x) : ((m*n : Nat) : Int) ∣ x :=
  Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (h.mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hm))
    (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hn))))

def encode (b : Nat) : Nat → Int → Int
  | 0, _ => 0
  | n+1, x => x % b + 7 * encode b n (x / b)

theorem reflection (b : Nat) (hb : 1 < b) (ub : b ≤ 7)
    (k n : Nat) (le : k ≤ n) (x y : Int)
    (h : (7 : Int)^k ∣ encode b n x - encode b n y) :
    (b : Int)^k ∣ x-y := by
  induction k generalizing n x y with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [encode,encode,Int.pow_succ,Int.mul_comm] at h
      have rem : x % b = y % b := by
        have hx := Int.emod_lt_of_pos x (show (0 : Int) < b by omega)
        have hy := Int.emod_lt_of_pos y (show (0 : Int) < b by omega)
        have ax := Int.emod_nonneg x (show (b : Int) ≠ 0 by omega)
        have ay := Int.emod_nonneg y (show (b : Int) ≠ 0 by omega)
        obtain ⟨c,hc⟩ := h
        rw [Int.mul_assoc] at hc
        omega
      rw [rem,show ∀ u v w : Int, u + 7*v - (u + 7*w) = 7*(v-w) by intros; omega] at h
      have sub := ih n (by omega) (x/b) (y/b) (Int.dvd_of_mul_dvd_mul_left (by decide) h)
      have eq : x-y = (b : Int)*(x/b-y/b) := by
        rw [Int.mul_sub]
        have ax := Int.emod_add_mul_ediv x b
        have ay := Int.emod_add_mul_ediv y b
        omega
      rw [eq,Int.pow_succ,Int.mul_comm]
      exact Int.mul_dvd_mul (Int.dvd_refl _) sub

theorem cop7 {m : Nat} (h : ¬ 7 ∣ m) : m.Coprime 7 := by
  have d := Nat.gcd_dvd_right m 7
  have a := Nat.gcd_dvd_left m 7
  have p : ∀ i : Fin 8, i.val ∣ 7 → i.val = 1 ∨ i.val = 7 := by decide
  have e := Nat.le_of_dvd (by decide : 0 < 7) d
  rcases p ⟨m.gcd 7,by omega⟩ d with h1 | h7
  · exact Nat.coprime_iff_gcd_eq_one.mpr h1
  · change m.gcd 7 = 7 at h7
    exact False.elim (h (h7 ▸ a))

theorem extract (m : Nat) (hm : 0 < m) :
    ∃ k u : Nat, k ≤ m ∧ m = 7^k * u ∧ u.Coprime 7 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : 7 ∣ m
    · have lt : m/7 < m := Nat.div_lt_self hm (by decide)
      obtain ⟨k,u,le,eq,cp⟩ := ih _ lt (Nat.div_pos (Nat.le_of_dvd hm h) (by decide))
      refine ⟨k+1,u,by omega,?_,cp⟩
      rw [Nat.pow_succ,Nat.mul_comm (7^k),Nat.mul_assoc,← eq,Nat.mul_div_cancel' h]
    · exact ⟨0,m,by omega,by simp,cop7 h⟩

end Seven.Digits
