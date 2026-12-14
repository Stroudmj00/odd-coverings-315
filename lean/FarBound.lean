import PrimeBlocks
/-! A rational bound beyond any dyadic cutoff with exponent at least
22. The multiplier includes the whole prime-power tower. -/
namespace Seven.Far
open Tower
set_option maxHeartbeats 1000000

def weight (p : Nat) : Rat := 11 * ((p-1 : Nat) : Rat)⁻¹
def charge (p : Nat) : Rat := 2 * (((p-1 : Nat) : Rat)⁻¹)^3

def coefficient : List Nat → Rat
  | [] => 0
  | p::ps => (1+weight p)*coefficient ps + charge p

theorem cube_support (u : Rat) (hu : 0 ≤ u) : 3*u - 1 ≤ 4*u^3 := by
  have hs : 0 ≤ (2*u-1)*(2*u-1) := by
    rcases Rat.nonneg_total (2*u-1) with h|h
    · exact Rat.mul_nonneg h h
    · have t := Rat.mul_nonneg h h
      grind
  have h := Rat.mul_nonneg hs (show 0 ≤ u+1 by grind)
  have he : (2*u-1)*(2*u-1)*(u+1) = 4*u^3-(3*u-1) := by grind
  rw [he] at h
  grind

-- An algebraic majorant replaces the exponential in the dyadic estimate.
def P (x : Rat) : Rat := 6 + 6*x + 3*x^2 + 2*x^3

theorem grow (x u : Rat) (hx : 0 ≤ x) (hu : 0 ≤ u) (cap : 20*x ≤ 21) :
    (1+u)*P x ≤ P (x+u) := by
  have t := Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (n:=2) hx) hu)
    (show 0 ≤ 3-2*x by grind)
  have b := Rat.mul_nonneg (show 0 ≤ 3+6*x by grind) (Rat.pow_nonneg (n:=2) hu)
  have c := Rat.pow_nonneg (n:=3) hu
  have eq : P (x+u) - (1+u)*P x =
      x^2*u*(3-2*x) + (3+6*x)*u^2 + 2*u^3 := by unfold P; grind only
  rw [Rat.le_iff_sub_nonneg, eq]
  grind only

theorem capped (x : Rat) (hx : 0 ≤ x) (h : 20*x ≤ 21) : P x ≤ 18 := by
  have s := Rat.pow_nonneg (n:=2) hx
  have t := Rat.mul_le_mul_of_nonneg_right h hx
  have u := Rat.mul_le_mul_of_nonneg_right h s
  have e1 : 20*x*x = 20*x^2 := by grind only
  have e2 : 20*x*x^2 = 20*x^3 := by grind only
  unfold P
  grind only

private theorem sum_nonneg (us : List Rat) (pos : ∀ u ∈ us, 0 ≤ u) : 0 ≤ us.sum := by
  induction us with
  | nil => exact Rat.le_refl
  | cons u us ih =>
    exact Rat.add_nonneg (pos u (by simp)) (ih (fun v hv => pos v (by simp [hv])))

def growth : List Rat → Rat
  | [] => 1
  | u :: us => (1+u) * growth us

theorem product_majorant (us : List Rat) (pos : ∀ u ∈ us, 0 ≤ u)
    (cap : 20*us.sum ≤ 21) :
    6 * growth us ≤ P us.sum := by
  induction us with
  | nil => simp [P, growth] <;> grind only
  | cons u us ih =>
    have hu := pos u (by simp)
    have htail : ∀ v ∈ us, 0 ≤ v := fun v hv => pos v (by simp [hv])
    rw [List.sum_cons] at cap
    have hcap : 20*us.sum ≤ 21 := by grind only
    have a := Rat.mul_le_mul_of_nonneg_left (ih htail hcap) (show 0 ≤ 1+u by grind)
    have b := grow us.sum u (sum_nonneg us htail) hu hcap
    rw [growth, List.sum_cons, Rat.add_comm u]
    have eq (z : Rat) : 6*((1+u)*z) = (1+u)*(6*z) := by grind only
    rw [eq]
    exact Rat.le_trans a b

/-- In one dyadic block use u = 11/(r-1) for each prime r in the block. -/
theorem block_product (us : List Rat) (pos : ∀ u ∈ us, 0 ≤ u)
    (cap : 20*us.sum ≤ 21) : growth us ≤ 3 := by
  have h := Rat.le_trans (product_majorant us pos cap)
    (capped us.sum (sum_nonneg us pos) cap)
  grind only

/-- With n² as the normalization, the next block's contribution is
    divided by four. A finite backwards induction can start at zero. -/
theorem block_step (charge growth rest : Rat) (hc : 20*charge ≤ 12)
    (hg : growth ≤ 3) (hp : 0 ≤ growth) (hr : rest ≤ 3) :
    4*charge + growth*rest ≤ 4*3 := by
  have h := Rat.mul_le_mul_of_nonneg_left hr hp
  grind only

theorem cancel {a b n : Rat} (pos : 0 < n) (h : a*n ≤ b*n) : a ≤ b := by
  rw [← Rat.not_lt]
  intro gt
  exact (Rat.not_lt.mpr h) (Rat.mul_lt_mul_of_pos_right gt pos)


theorem prices {n p : Nat} (lo : n < p) (big : 0 < n) :
    0 ≤ weight p ∧ 0 ≤ charge p ∧
    20 * weight p * (n : Rat) ≤ 220 ∧
    20 * charge p * (n : Rat)^3 ≤ 40 := by
  let x : Rat := ((p-1:Nat) : Rat)
  have pos : 0 < x := Rat.natCast_pos.mpr (by omega)
  have bound : (n:Rat) ≤ x := Rat.natCast_le_natCast.mpr (show n ≤ p-1 by omega)
  have inv := Rat.inv_pos.mpr pos
  have u := Rat.mul_le_mul_of_nonneg_left bound (Rat.le_of_lt inv)
  have j : x⁻¹ * (n:Rat) ≤ 1 := by
    rw [Rat.inv_mul_cancel _ (by grind)] at u; exact u
  have z := Rat.mul_nonneg (Rat.le_of_lt inv) (Rat.natCast_nonneg (a:=n))
  have y := Rat.mul_le_mul_of_nonneg_right j z
  have v := Rat.mul_le_mul_of_nonneg_left y z
  change 0 ≤ 11*x⁻¹ ∧ 0 ≤ 2*(x⁻¹)^3 ∧ 20*(11*x⁻¹)*(n:Rat) ≤ 220 ∧
    20*(2*(x⁻¹)^3)*(n:Rat)^3 ≤ 40
  have r := Rat.pow_nonneg (n:=3) (Rat.le_of_lt inv)
  have h : 20*(2*(x⁻¹)^3)*(n:Rat)^3 =
      40 * ((x⁻¹*(n:Rat))*((x⁻¹*(n:Rat))*(x⁻¹*(n:Rat)))) := by grind only
  rw [h]; grind only

theorem sum_bound (ps : List Nat) (f : Nat → Rat) (a b : Rat)
    (cap : ∀ p ∈ ps, 20 * f p * a ≤ b) :
    20 * (ps.map f).sum * a ≤ b * (ps.length : Rat) := by
  induction ps with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil]; change 20*0*a ≤ b*0; grind only
  | cons p ps ih =>
    have h := ih (fun _ mem => cap _ (List.mem_cons_of_mem _ mem))
    have z := cap p List.mem_cons_self
    rw [List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add]
    change _ ≤ b * ((ps.length : Rat) + 1)
    have id (u v : Rat) : 20*(u+v)*a = 20*u*a + 20*v*a := by grind only
    rw [id]
    grind only

def multiplier (ps : List Nat) := growth (ps.map weight)

theorem coefficient_append (ps qs : List Nat) :
    coefficient (ps ++ qs) = coefficient ps + multiplier ps * coefficient qs := by
  induction ps with
  | nil => simp [multiplier,growth,coefficient] <;> grind
  | cons p ps ih =>
    rw [List.cons_append,coefficient,coefficient,ih,
      show multiplier (p::ps) = (1+weight p)*multiplier ps by rfl]
    grind only

theorem block_majorant {n : Nat} {ps : List Nat} (nz : 0 < n) (lo : ∀ p ∈ ps, n < p) :
    1 ≤ multiplier ps ∧ 0 ≤ (ps.map charge).sum ∧
      coefficient ps ≤ multiplier ps * (ps.map charge).sum := by
  induction ps with
  | nil => simp [multiplier,growth,coefficient] <;> grind
  | cons p ps ih =>
    obtain ⟨a,b,c⟩ := ih (fun _ mem => lo _ (List.mem_cons_of_mem _ mem))
    obtain ⟨w,z,_⟩ := prices (lo p List.mem_cons_self) nz
    have m := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ 1+weight p by grind)
    have prod : 1 ≤ (1+weight p)*multiplier ps := by grind
    rw [show multiplier (p::ps) = (1+weight p)*multiplier ps by rfl,
      List.map_cons,List.sum_cons,coefficient]
    refine ⟨prod,Rat.add_nonneg z b,?_⟩
    have major := Rat.mul_le_mul_of_nonneg_left c (show 0 ≤ 1+weight p by grind)
    have h := Rat.mul_le_mul_of_nonneg_right prod z
    have id (x y s t : Rat) : x*y*(s+t) = x*y*s + x*(y*t) := by grind only
    rw [id]
    grind only

theorem block_bounds {j : Nat} {ps : List Nat} (hj : 22 ≤ j) (block : Block (2^j) ps) :
    0 ≤ multiplier ps ∧ multiplier ps ≤ 3 ∧ 20*(coefficient ps * ((2^j : Nat) : Rat)^2) ≤ 12 := by
  let n := 2^j
  have nz : 0 < n := Nat.pow_pos (by decide)
  have np : (0 : Rat) < n := Rat.natCast_lt_natCast.mpr nz
  have count := prime_count block
  have sz := Nat.mul_le_mul_right ps.length hj
  have cap : 11*ps.length ≤ n := by unfold n; omega
  have small := Rat.natCast_le_natCast.mpr cap
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at small
  have lo : ∀ p ∈ ps, n < p := fun _ h => (block.2.2 _ h).1
  obtain ⟨one,nonneg,major⟩ := block_majorant nz lo
  have wc := sum_bound ps weight (n : Rat) 220 (fun _ h => (prices (lo _ h) nz).2.2.1)
  have wt : 20*(ps.map weight).sum ≤ 21 := cancel np (by grind only)
  have bound : multiplier ps ≤ 3 := by
    apply block_product _ _ wt
    intro u hu
    obtain ⟨p,mem,rfl⟩ := List.mem_map.mp hu
    exact (prices (lo _ mem) nz).1
  refine ⟨by grind,bound,?_⟩
  have cc := sum_bound ps charge ((n : Rat)^3) 40 (fun _ h => (prices (lo _ h) nz).2.2.2)
  have sum : 20*(ps.map charge).sum * (n : Rat)^2 ≤ 4 := by
    apply cancel np
    rw [Rat.mul_assoc,← Rat.pow_succ]
    grind only
  have m := Rat.le_trans major (Rat.mul_le_mul_of_nonneg_right bound nonneg)
  have z := Rat.mul_le_mul_of_nonneg_right m (Rat.pow_nonneg (n:=2) (Rat.le_of_lt np))
  change 20*(coefficient ps * (n : Rat)^2) ≤ 12
  grind only
theorem partition_at (b : Nat) (ps : List Nat) (ord : ps.Pairwise (· < ·)) :
    ∃ us vs : List Nat, ps = us ++ vs ∧ (∀ p ∈ us, p ≤ b) ∧ ∀ p ∈ vs, b < p := by
  induction ps with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons p ps ih =>
    obtain ⟨low,rest⟩ := List.pairwise_cons.mp ord
    by_cases h : p ≤ b
    · obtain ⟨us,vs,eq,a,c⟩ := ih rest
      refine ⟨p::us,vs,by rw [eq];rfl,?_,c⟩
      intro q mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact h
      exact a q mem
    refine ⟨[],p::ps,rfl,by simp,?_⟩
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · omega
    have := low q mem
    omega

theorem combine {j : Nat} (us vs : List Nat) (hj : 22 ≤ j) (bl : Block (2^j) us)
    (later : coefficient vs * ((2^(j+1) : Nat) : Rat)^2 ≤ 3) :
    coefficient (us ++ vs) * ((2^j : Nat) : Rat)^2 ≤ 3 := by
  obtain ⟨lo,hi,cap⟩ := block_bounds hj bl
  have h := block_step _ _ _ cap hi lo later
  rw [Nat.pow_succ,Rat.natCast_mul,Rat.natCast_ofNat] at h
  rw [coefficient_append]
  have id (a b c n : Rat) :
      4*((a+b*c)*n^2) = 4*(a*n^2) + b*(c*(n*2)^2) := by grind only
  have e := id (coefficient us) (multiplier us) (coefficient vs) ((2^j : Nat) : Rat)
  grind only

theorem bounded {j : Nat} (length : Nat) (hj : 22 ≤ j) (ps : List Nat)
    (ord : ps.Pairwise (· < ·)) (pr : Primes ps)
    (range : ∀ p ∈ ps, 2^j < p ∧ p ≤ 2^(j+length)) :
    coefficient ps * ((2^j : Nat) : Rat)^2 ≤ 3 := by
  induction length generalizing j ps with
  | zero =>
    cases ps with
    | nil => rw [coefficient,Rat.zero_mul]; grind
    | cons p ps =>
      have := range p List.mem_cons_self
      simp only [Nat.add_zero] at this
      omega
  | succ length ih =>
    obtain ⟨us,vs,rfl,upper,lower⟩ := partition_at (2^(j+1)) ps ord
    obtain ⟨left,right,_⟩ := List.pairwise_append.mp ord
    have a (p : Nat) (mem : p ∈ us) := List.mem_append.mpr
      (Or.inl mem : p ∈ us ∨ p ∈ vs)
    have b (p : Nat) (mem : p ∈ vs) := List.mem_append.mpr
      (Or.inr mem : p ∈ us ∨ p ∈ vs)
    have bl : Block (2^j) us := by
      refine ⟨fun p h => pr p (a p h), List.Pairwise.imp Nat.ne_of_lt left,?_⟩
      intro p h
      refine ⟨(range p (a p h)).1,?_⟩
      rw [Nat.mul_comm,← Nat.pow_succ]
      exact upper p h
    apply combine _ _ hj bl
    apply ih (by omega) vs right (fun p h => pr p (b p h))
    intro p h
    rw [show j+1+length = j+length.succ by omega]
    exact ⟨lower p h,(range p (b p h)).2⟩

theorem tail_bound {j : Nat} (hj : 22 ≤ j) (ps : List Nat) (ord : ps.Pairwise (· < ·))
    (pr : Primes ps) (lo : ∀ p ∈ ps, 2^j < p) :
    coefficient ps ≤ 3 / ((2^j : Nat) : Rat)^2 := by
  have within (p : Nat) (h : p ∈ ps) : p ≤ ps.sum := by
    clear ord pr lo
    induction ps with
    | nil => simp at h
    | cons q qs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl|h
      · omega
      have := ih h
      omega
  have range (p : Nat) (h : p ∈ ps) : 2^j < p ∧ p ≤ 2^(j+ps.sum) :=
    ⟨lo _ h, Nat.le_trans (within _ h) (Nat.le_trans (Nat.le_add_left _ _)
      (Nat.le_of_lt Nat.lt_two_pow_self))⟩
  have m := bounded ps.sum hj ps ord pr range
  have np : (0 : Rat) < ((2^j : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (Nat.pow_pos (by decide))
  have pos := Rat.mul_pos np np
  have sq : (0 : Rat) < ((2^j : Nat) : Rat)^2 := by grind only
  apply cancel sq
  rwa [Rat.div_mul_cancel (by grind)]

#print axioms tail_bound
end Seven.Far
