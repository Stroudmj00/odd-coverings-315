import Statement

/-! Projection to a progression with all powers of the chosen primes removed.
No bound on the period or on any prime-power exponent is assumed. -/
namespace Seven

def low (q m : Nat) := Nat.gcd m q
def high (q m : Nat) := m / low q m

theorem mul_parts (q m : Nat) : low q m * high q m = m :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left m q)

theorem split_powers (b n m : Nat) (pos : 0 < m) (bound : m ≤ n) :
    ∃ d v : Nat, m = d*v ∧ d ∣ b^n ∧ v.Coprime b := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    by_cases h : m.Coprime b
    · exact ⟨1,m,(Nat.one_mul _).symm,Nat.one_dvd _,h⟩
    let g := m.gcd b
    have gp : 0 < g := Nat.gcd_pos_of_pos_left b pos
    have gt : 1 < g := by
      have ne : g ≠ 1 := fun he => h (Nat.coprime_iff_gcd_eq_one.mpr he)
      omega
    have dm : g ∣ m := Nat.gcd_dvd_left _ _
    have dv := Nat.div_lt_self pos gt
    obtain ⟨d,v,eq,hd,hv⟩ := ih (m/g) (Nat.div_pos (Nat.le_of_dvd pos dm) gp) (by omega)
    refine ⟨g*d,v,?_,?_,hv⟩
    · rw [Nat.mul_assoc, ← eq, Nat.mul_div_cancel' dm]
    · rw [Nat.pow_succ,Nat.mul_comm g d]
      exact Nat.mul_dvd_mul hd (Nat.gcd_dvd_right _ _)

theorem strip (b n m : Nat) (pos : 0 < m) (bound : m ≤ n) :
    (high (b^n) m).Coprime b := by
  obtain ⟨d,v,eq,hd,hv⟩ := split_powers b n m pos bound
  have cp := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right m (b^n)) (hv.pow_right n).symm
  have e : low (b^n) m = d := by
    apply Nat.dvd_antisymm
    · apply cp.dvd_of_dvd_mul_right
      rw [←eq]
      exact Nat.gcd_dvd_left _ _
    · apply Nat.dvd_gcd _ hd
      rw [eq]
      exact Nat.dvd_mul_right _ _
  have gp := Nat.gcd_pos_of_pos_left (b^n) pos
  change 0 < low (b^n) m at gp
  rw [e] at gp
  unfold high
  rw [e, eq,Nat.mul_div_cancel_left _ gp]
  exact hv

def height : System → Nat
  | [] => 0
  | r :: C => r.1 + height C

theorem below_height {C : System} {r : Row} (h : r ∈ C) : r.1 ≤ height C := by
  induction C with
  | nil => contradiction
  | cons s C ih =>
    rw [height]
    rcases List.mem_cons.mp h with eq | mem
    · subst r; omega
    · have := ih mem; omega

def stride (C : System) := 15 ^ height C

def Hit (x : Int) (r : Row) := (r.1 : Int) ∣ x - r.2

def Active (q : Nat) (x : Int) (r : Row) : Prop :=
  (¬ r.1 ∣ q) ∧ (low q r.1 : Int) ∣ x - r.2

def Survives (C : System) (x : Int) : Prop :=
  ∀ r ∈ C, r.1 ∣ stride C → ¬ Hit x r

noncomputable def activeRows (C : System) (x : Int) : System := by
  classical
  exact C.filter fun r => decide (Active (stride C) x r)

theorem active_iff (C : System) (x : Int) (r : Row) :
    r ∈ activeRows C x ↔ r ∈ C ∧ Active (stride C) x r := by
  classical
  simp [activeRows]

noncomputable def seed (q : Nat) (x : Int) (r : Row) : Int := by
  classical
  exact if h : ∃ k : Int, Hit (x+q*k) r then Classical.choose h else 0

noncomputable def project (q : Nat) (x : Int) (r : Row) : Row :=
  (high q r.1,seed q x r)

noncomputable def fiber (C : System) (x : Int) : System :=
  (activeRows C x).map (project (stride C) x)

theorem residue_low {q m : Nat} {x y t : Int}
    (h : (m : Int) ∣ x+q*t-y) : (low q m : Int) ∣ x-y := by
  have hu := Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m q)) h
  have hv : (m.gcd q : Int) ∣ (q:Int)*t := Int.dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m q))
  have e := Int.dvd_sub hu hv
  rw [show x+q*t-y-q*t=x-y by omega] at e
  exact e

theorem project_hit (q : Nat) (x t : Int) (r : Row)
    (cp : (high q r.1).Coprime q) (h : Hit (x+q*t) r) :
    Hit t (project q x r) := by
  have hs : Hit (x+q*seed q x r) r := by
    have ex : ∃ k : Int, Hit (x+q*k) r := ⟨t,h⟩
    unfold seed
    rw [dif_pos ex]
    exact Classical.choose_spec ex
  have hd : high q r.1 ∣ r.1 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have df := Int.dvd_trans (Int.natCast_dvd_natCast.mpr hd) (Int.dvd_sub h hs)
  rw [show x+q*t-r.2-(x+q*seed q x r-r.2)=(q:Int)*(t-seed q x r) by
    rw [Int.mul_sub]; omega] at df
  have dn := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr df)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at dn
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (cp.dvd_of_dvd_mul_left dn))

theorem projected_cover {C : System} (hv : Valid C) (hc : Covers C)
    {x : Int} (surv : Survives C x) : Covers (fiber C x) := by
  intro t
  obtain ⟨r,hr,hh⟩ := hc (x+stride C*t)
  have h := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hh)
  have lo := residue_low h
  have act : Active (stride C) x r := by
    refine ⟨fun hd => surv r hr hd ?_,lo⟩
    unfold low at lo
    rw [Nat.gcd_eq_left hd] at lo
    exact lo
  have cp := strip 15 (height C) r.1 (by have := (hv.2 r hr).1; omega) (below_height hr)
  refine ⟨project (stride C) x r,List.mem_map.mpr ⟨r,(active_iff _ _ _).mpr ⟨hr,act⟩,rfl⟩,?_⟩
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd (project_hit _ _ _ r (cp.pow_right (height C)) h))

def Exterior (R : System) := ∀ r ∈ R, 1 < r.1 ∧ r.1 % 2 = 1 ∧
  (r.1).Coprime 15 ∧ ¬ 7 ∣ r.1

theorem projected_exterior {C : System} (hv : Valid C) (hf : Free C)
    (x : Int) : Exterior (fiber C x) := by
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  obtain ⟨mem,out,_⟩ := (active_iff C x r).mp hr
  obtain ⟨gt,od⟩ := hv.2 r mem
  let d := high (stride C) r.1
  have hd : d ∣ r.1 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have pos := Nat.pos_of_dvd_of_pos hd (by omega)
  have ne : d ≠ 1 := by
    intro h
    have eq := mul_parts (stride C) r.1
    change low (stride C) r.1 * d = r.1 at eq
    rw [h,Nat.mul_one] at eq
    exact out (eq ▸ (show low (stride C) r.1 ∣ stride C from Nat.gcd_dvd_right _ _))
  have odd : d % 2 = 1 := by
    by_cases h : d % 2 = 0
    · have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) hd)
      omega
    · omega
  exact ⟨show 1 < d by omega,odd,strip 15 _ _ (by omega) (below_height mem),
    fun h => hf r mem (Nat.dvd_trans h hd)⟩

#print axioms projected_cover
#print axioms projected_exterior
end Seven
