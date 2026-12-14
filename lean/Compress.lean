import Digits

namespace Seven.Digits
open Classical

noncomputable def parts (m : Nat) : Nat × Nat :=
  if h : 0 < m then
    ((extract m h).choose,(extract m h).choose_spec.choose)
  else (0,1)

noncomputable def k (m : Nat) : Nat := (parts m).1
noncomputable def u (m : Nat) : Nat := (parts m).2
noncomputable def change (b m : Nat) := b^(k m)*u m

theorem spec {m : Nat} (h : 0 < m) :
    k m ≤ m ∧ m = 7^k m * u m ∧ (u m).Coprime 7 := by
  unfold k u parts
  rw [dif_pos h]
  exact (extract m h).choose_spec.choose_spec

theorem udvd {m : Nat} (h : 0 < m) : u m ∣ m := by
  exact ⟨7^k m,by rw [Nat.mul_comm]; exact (spec h).2.1⟩

theorem tail_coprime {m b : Nat} (h : 0 < m) (hc : b.Coprime m) :
    b.Coprime (u m) := Nat.Coprime.coprime_dvd_right (udvd h) hc

theorem identify {b m n : Nat} (hb : 1 < b) (hm : 0 < m) (hn : 0 < n)
    (cm : b.Coprime m) (cn : b.Coprime n) (eq : change b m = change b n) : m = n := by
  have dv (x y : Nat) (hy : 0 < y) (cy : b.Coprime y) (e : change b x = change b y) :
      b^k x ∣ b^k y := by
    apply ((tail_coprime hy cy).pow_left (k x)).dvd_of_dvd_mul_right
    change b^k x ∣ change b y
    rw [← e]
    exact Nat.dvd_mul_right _ _
  have powers := Nat.dvd_antisymm (dv m n hn cn eq) (dv n m hm cm eq.symm)
  have keq : k m = k n := by
    rcases Nat.lt_trichotomy (k m) (k n) with h|h|h
    · have := Nat.pow_lt_pow_right hb h; omega
    · exact h
    · have := Nat.pow_lt_pow_right hb h; omega
  unfold change at eq
  rw [keq] at eq
  have same := Nat.mul_left_cancel (Nat.pow_pos (by omega : 0 < b)) eq
  exact (spec hm).2.1.trans (by rw [keq,same]; exact (spec hn).2.1.symm)

noncomputable def block : System → Nat
  | [] => 1
  | r :: C => u r.1 * block C

theorem block_ok (C : System) : (block C).Coprime 7 := by
  induction C with
  | nil => exact Nat.coprime_one_left _
  | cons r C ih =>
    rw [block]
    apply Nat.Coprime.mul_left _ ih
    by_cases h : 0 < r.1
    · exact (spec h).2.2
    · unfold u parts
      rw [dif_neg h]
      exact Nat.coprime_one_left _

theorem block_dvd {r : Row} {C : System} (h : r ∈ C) : u r.1 ∣ block C := by
  induction C with
  | nil => contradiction
  | cons a C ih =>
    rw [block]
    rcases List.mem_cons.mp h with he|he
    · subst a; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih he) (Nat.dvd_mul_left _ _)

theorem liftSpec (C : System) (b : Nat) (x : Int) : ∃ z : Int, (block C : Int) ∣ z-x ∧
    ((7^height C : Nat) : Int) ∣ z-encode b (height C) x :=
  combine (block C) (7^height C) ((block_ok C).pow_right _)
    x (encode b (height C) x)

noncomputable def lift (C : System) (b : Nat) (x : Int) := (liftSpec C b x).choose

theorem reflect_row (C : System) (b : Nat) (hb : 1 < b) (ub : b ≤ 7)
    (r : Row) (hr : r ∈ C) (hp : 0 < r.1) (hc : b.Coprime r.1)
    (x y : Int) (hx : Hit (lift C b x) r) (hy : Hit (lift C b y) r) :
    (change b r.1 : Int) ∣ x-y := by
  have ax := (liftSpec C b x).choose_spec
  have ay := (liftSpec C b y).choose_spec
  change (block C : Int) ∣ lift C b x-x ∧ _ at ax
  change (block C : Int) ∣ lift C b y-y ∧ _ at ay
  have diff : (r.1 : Int) ∣ lift C b x - lift C b y := by
    have d := Int.dvd_sub hx hy
    rwa [show lift C b x-r.2-(lift C b y-r.2) = lift C b x-lift C b y by omega] at d
  have le := Nat.le_trans (spec hp).1 (below_height hr)
  apply together ((tail_coprime hp hc).pow_left _)
  · have dv : 7^k r.1 ∣ r.1 := ⟨u r.1,(spec hp).2.1⟩
    have h1 := Int.dvd_trans (Int.natCast_dvd_natCast.mpr dv) diff
    have h2 := Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 7 le))
      (Int.dvd_sub ax.2 ay.2)
    have h3 := Int.dvd_sub h1 h2
    change ((7^k r.1 : Nat) : Int) ∣ lift C b x-lift C b y-
      (lift C b x-encode b (height C) x-(lift C b y-encode b (height C) y)) at h3
    rw [show lift C b x-lift C b y-
      (lift C b x-encode b (height C) x-(lift C b y-encode b (height C) y)) =
      encode b (height C) x-encode b (height C) y by omega,Int.natCast_pow] at h3
    rw [Int.natCast_pow]
    exact reflection b hb ub _ _ le x y h3
  · have h1 := Int.dvd_trans (Int.natCast_dvd_natCast.mpr (udvd hp)) diff
    have h2 := Int.dvd_trans (Int.natCast_dvd_natCast.mpr (block_dvd hr))
      (Int.dvd_sub ax.1 ay.1)
    have d := Int.dvd_sub h1 h2
    rwa [show lift C b x-lift C b y-(lift C b x-x-(lift C b y-y)) = x-y by omega] at d
end Seven.Digits
