import Bridge
/-! Elementary prime counts, adapted from the author's squarefree
companion. The product refers only to the list of primes. No assumption
on the exponents of covering moduli is made. -/
namespace Seven.Far
open Tower

def factors : List Nat → Nat
  | [] => 1
  | p::ps => p * factors ps

def Primes (ps : List Nat) := ∀ p ∈ ps, Prime p

theorem coprime_primes {p q : Nat} (hp : Prime p) (hq : Prime q) (ne : p ≠ q) :
    p.Coprime q := by
  have a := hp.2 _ (Nat.gcd_dvd_left p q)
  have b := hq.2 _ (Nat.gcd_dvd_right p q)
  exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)

theorem no_repeat {p : Nat} {ps : List Nat} (hp : Prime p)
    (ok : Primes ps) (absent : p ∉ ps) : p.Coprime (factors ps) := by
  induction ps with
  | nil => exact Nat.coprime_one_right _
  | cons q qs ih =>
    have ne : p ≠ q := fun h => absent (List.mem_cons.mpr (Or.inl h))
    have notin : p ∉ qs := fun h => absent (List.mem_cons_of_mem _ h)
    exact (coprime_primes hp (ok q List.mem_cons_self) ne).mul_right
      (ih (fun _ h => ok _ (List.mem_cons_of_mem _ h)) notin)

def binom : Nat → Nat → Nat
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 1
  | n+1,k+1 => binom n k + binom n (k+1)

def fac : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*fac k

def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => falling n k * (n-k)

theorem falling_zero {n k : Nat} (gt : n < k) : falling n k = 0 := by
  cases k with
  | zero => omega
  | succ k => rw [falling,Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero]

theorem falling_pos {n k : Nat} (le : k ≤ n) : 0 < falling n k := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih => exact Nat.mul_pos (ih (by omega)) (by omega)

theorem falling_succ (n k : Nat) : falling (n+1) (k+1) = (n+1)*falling n k := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    rw [falling,ih,Nat.succ_sub_succ_eq_sub,Nat.mul_assoc]; rfl

theorem binom_identity (n k : Nat) : fac k * binom n k = falling n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rw [binom,Nat.mul_zero,falling_zero (by omega)]
  | succ n ih =>
    cases k with
    | zero => simp [fac,binom,falling]
    | succ k =>
      rw [binom,Nat.mul_add,ih (k+1),fac,Nat.mul_assoc,ih k,falling_succ,falling]
      by_cases h : k ≤ n
      · rw [Nat.mul_comm (falling n k),← Nat.add_mul]
        rw [show k+1+(n-k) = n+1 by omega]
      · rw [falling_zero (show n < k by omega)]
        simp

theorem binom_bound (n k : Nat) : binom n k ≤ 2^n := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero => exact Nat.pow_pos (by decide)
    | succ k =>
      rw [binom,Nat.pow_succ]
      have := ih k
      have := ih (k+1)
      omega

theorem divides_falling {n k p : Nat} (hi : p ≤ n) (lo : n < p+k) :
    p ∣ falling n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [falling]
    by_cases h : n < p + k
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_right _ _)
    rw [show n-k = p by omega]
    exact Nat.dvd_mul_left _ _

theorem coprime_fac {p n : Nat} (hp : Prime p) (lt : n < p) :
    p.Coprime (fac n) := by
  induction n with
  | zero => exact Nat.coprime_one_right _
  | succ n ih =>
    have c : p.Coprime (n+1) := by
      have le := Nat.le_of_dvd (Nat.succ_pos n) (Nat.gcd_dvd_right p (n+1))
      have opt := hp.2 _ (Nat.gcd_dvd_left p (n+1))
      exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)
    exact c.mul_right (ih (by omega))

def Block (n : Nat) (ps : List Nat) : Prop :=
  Primes ps ∧ ps.Nodup ∧ ∀ p ∈ ps, n < p ∧ p ≤ 2*n

theorem product_divides {n : Nat} {ps : List Nat} (h : Block n ps) :
    factors ps ∣ binom (2*n) n := by
  induction ps with
  | nil => exact Nat.one_dvd _
  | cons p ps ih =>
    obtain ⟨pr,nd,within⟩ := h
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have hp := pr p List.mem_cons_self
    obtain ⟨lo,hi⟩ := within p List.mem_cons_self
    have tail : Primes ps := fun _ hx => pr _ (List.mem_cons_of_mem _ hx)
    have hd := divides_falling (k := n) hi (by omega)
    rw [← binom_identity] at hd
    exact (no_repeat hp tail fresh).mul_dvd_of_dvd_of_dvd
      ((coprime_fac hp lo).dvd_of_dvd_mul_left hd)
      (ih ⟨tail,rest,fun _ hx => within _ (List.mem_cons_of_mem _ hx)⟩)

theorem product_lower (n : Nat) (ps : List Nat) (h : ∀ p ∈ ps, n < p) :
    n^ps.length ≤ factors ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [factors,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.le_of_lt (h _ List.mem_cons_self))
      (ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx)))

theorem prime_count {j : Nat} {ps : List Nat} (h : Block (2^j) ps) :
    j * ps.length ≤ 2 * (2^j) := by
  let n := 2^j
  have pos : 0 < binom (2*n) n := by
    have nz := falling_pos (show n ≤ 2*n by omega)
    rw [← binom_identity] at nz
    by_cases z : binom (2*n) n = 0
    · rw [z,Nat.mul_zero] at nz
      omega
    omega
  have bound := Nat.le_trans (product_lower n ps (fun p hp => (h.2.2 p hp).1))
    (Nat.le_trans (Nat.le_of_dvd pos (product_divides h)) (binom_bound (2*n) n))
  unfold n at bound
  rw [← Nat.pow_mul] at bound
  exact Nat.le_of_not_gt (fun gt => (Nat.not_lt_of_le bound) (Nat.pow_lt_pow_right (by decide) gt))

#print axioms prime_count
end Seven.Far
