import RunGrid

/-! The primality test is exact. The threshold rule and the depth rule
are arbitrary inputs to the computation. -/
namespace Seven.Grid
open Tower Convex
set_option maxHeartbeats 1000000

theorem trial_spec (n fuel d : Nat) (bound : n < (d+fuel)*(d+fuel)) :
    trial n fuel d = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [Nat.add_zero] at bound
    simp only [trial,true_iff]
    intro m ge le _
    exact Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul ge ge) le) bound
  | succ f ih =>
    rw [trial]
    split
    · next h =>
      exact ⟨fun _ m ge le _ => Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul ge ge) le) h,
        fun _ => rfl⟩
    · next h =>
      split
      · next dv =>
        exact ⟨by simp,fun all => False.elim
          (all d (Nat.le_refl _) (Nat.le_of_not_lt h) (Nat.dvd_of_mod_eq_zero dv))⟩
      · next nd =>
        have b : n < (d+1+f)*(d+1+f) := by rw [show d+1+f = d+f.succ by omega];exact bound
        rw [ih _ b]
        constructor
        · intro all m ge le
          by_cases e : d = m
          · subst m;exact fun dv => nd (Nat.dvd_iff_mod_eq_zero.mp dv)
          exact all m (by omega) le
        · exact fun all m ge => all m (by omega)

theorem prime_iff (n : Nat) : prime n = true ↔ Prime n := by
  have bound : n < (2+n)*(2+n) :=
    Nat.lt_of_lt_of_le (show n < 2+n by omega) (Nat.le_mul_of_pos_left _ (by omega))
  simp only [prime,Bool.and_eq_true,decide_eq_true_eq,trial_spec n n 2 bound]
  constructor
  · rintro ⟨gt,test⟩
    refine ⟨gt,?_⟩
    intro d hd
    have pos := Nat.pos_of_dvd_of_pos hd (by omega)
    obtain ⟨q,eq⟩ := hd
    by_cases d1 : d = 1
    · exact .inl d1
    by_cases q1 : q = 1
    · exact .inr (by rw [eq,q1,Nat.mul_one])
    have q0 : 0 < q := by
      by_cases z : q = 0
      · rw [z,Nat.mul_zero] at eq;omega
      omega
    rcases Nat.le_total d q with h|h
    · exact (test d (by omega) (by rw [eq];exact Nat.mul_le_mul_left _ h) ⟨q,eq⟩).elim
    · exact (test q (by omega) (by rw [eq];exact Nat.mul_le_mul_right _ h)
        ⟨d,eq.trans (Nat.mul_comm _ _)⟩).elim
  · intro hp
    refine ⟨hp.1,?_⟩
    intro d ge le dvd
    rcases hp.2 _ dvd with h|h
    · omega
    · subst d
      have := Nat.mul_le_mul_right n ge
      omega

def Checked (m : Nat) (g : Mesh) (u : Row) :=
  ∀ H b, 0 < H → Screen b m → Available b H g u

theorem Checked.decrease {m : Nat} {g : Mesh} {u : Row}
    (h : Checked (m+1) g u) (composite : ¬ Prime (m+1)) : Checked m g u := by
  intro H b hp scr
  apply h H b hp
  intro p pp le
  by_cases e : p=m+1
  · subst p;exact False.elim (composite pp)
  exact scr _ pp (by omega)

theorem Checked.descend {m : Nat} {g : Mesh} {u : Row} {t D : Nat}
    (h : Checked (m+1) g u) (pr : Prime (m+1))
    (ok : accept g u (m+1) t D = true) :
    Checked m g (evolve g u (m+1) t D) := by
  intro H b hp scr
  have s : Screen (b*(m+1)) (m+1) := by
    intro p pp le
    by_cases e : p=m+1
    · subst p; exact Nat.dvd_mul_left _ _
    exact Nat.dvd_trans (scr p pp (by omega)) (Nat.dvd_mul_right b _)
  exact (h H _ hp s).step pr ok

theorem sweep_ok (g : Mesh) (t D : Nat → Nat) (lo n : Nat) (u v : Row)
    (start : Checked (lo+n) g u) (res : sweep g t D lo n u = some v) :
    Checked lo g v := by
  induction n generalizing u with
  | zero =>
    rw [sweep,Option.some.injEq] at res
    subst u;exact start
  | succ n ih =>
    rw [sweep] at res
    split at res
    · next pr =>
      split at res
      · next ok => exact ih _ (start.descend ((prime_iff _).mp pr) ok) res
      · contradiction
    · next comp =>
      exact ih u (start.decrease (fun e => comp ((prime_iff _).mpr e))) res

theorem Checked.recast {m : Nat} {g : Mesh} {u : Row}
    (h : Checked m g u) {g' : Mesh} (eq : g'.top = g.top) :
    Checked m g' (Grid.recast g g' u) := by
  intro H b pos scr
  obtain ⟨xs,need,v⟩ := h H b pos scr
  refine ⟨xs,need,v.vex,?_,?_⟩
  · intro i hi
    rw [Grid.recast,get_pack _ _ _ hi]
    exact v.query_bound _
  · intro n le
    rw [eq] at le
    rw [Grid.recast,get_pack _ _ _ (Nat.le_refl _),g'.high,eq]
    have z := query_high g u 0
    simp only [Nat.zero_add,Nat.one_pow,Nat.mul_one,Nat.one_mul] at z
    exact Rat.le_trans (v.above n le)
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr z) Rat.natCast_nonneg)

#print axioms sweep_ok
end Seven.Grid
