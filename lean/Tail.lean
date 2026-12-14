import Diagonals

/-! Integer majorants, including an arbitrary number of terms above
the cutoff. No estimate at one finite truncation is extrapolated. -/
namespace Seven.Diagonal
def cubic (b n : Nat) := scale*b*n^3

theorem all11 (n : Nat) : upper11 n ≤ cubic 100 n := by
  by_cases h : n ≤ 160
  · change upper11 n ≤ 100*scale*n^3; exact majorant ⟨n,by omega⟩
  rw [upper11,if_neg h,cubic,Nat.mul_comm scale 100]
  exact Nat.le_refl _

theorem terms_bound {V : Nat → Nat} {b : Nat} (h : ∀ n, V n ≤ cubic b n)
    (p n j : Nat) : terms p n V j ≤ terms p 1 (cubic b) j * n^3 := by
  induction j with
  | zero => simp [terms]
  | succ j ih =>
    rw [terms,terms,Nat.add_mul _ _ (n^3)]
    apply Nat.add_le_add ih
    apply Nat.le_trans (Nat.mul_le_mul_left _ (h _))
    rw [Nat.mul_one,cubic,cubic,Nat.mul_pow]
    simp only [Nat.mul_assoc]
    exact Nat.le_refl _

def coefficient (p t b : Nat) :=
  ((p-1-t)*p-(p-1))*p^24*cubic b 1 + scale*p^25 +
  terms p 1 (cubic b) 23 + 2*(p-1)^2*scale*b*25^3

theorem cubic_step {V : Nat → Nat} {p t b c : Nat}
    (pos : 0 < (p-1-t)*p^25) (h : ∀ n, V n ≤ cubic b n)
    (test : coefficient p t b ≤ scale*c*((p-1-t)*p^25)) (n : Nat) :
    sweep p t b V n ≤ cubic c n := by
  rw [sweep,Nat.div_le_iff_le_mul pos]
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  apply Nat.le_trans (m := coefficient p t b * n^3)
  · unfold coefficient
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
    apply Nat.add_le_add
    · apply Nat.add_le_add _ (terms_bound h p n 23)
      apply Nat.add_le_add
      · apply Nat.le_trans (Nat.mul_le_mul_left _ (h n))
        simp only [cubic,Nat.one_pow,Nat.mul_one,Nat.mul_assoc]
        exact Nat.le_refl _
      · have hn : n-t ≤ n^3 := by
          cases n with
          | zero => simp
          | succ n =>
            apply Nat.le_trans (Nat.sub_le _ _)
            rw [show 3 = 1+2 by decide,Nat.pow_add,Nat.pow_one]
            exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
        rw [Nat.mul_assoc, Nat.mul_comm (n-t),← Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ hn
    · rw [Nat.mul_pow, Nat.mul_assoc (2*(p-1)^2*scale*b) (25^3)]
      exact Nat.le_refl _
  · rw [cubic,Nat.mul_right_comm (scale*c)]
    exact Nat.mul_le_mul_right _ test

theorem all7 (n : Nat) : upper7 n ≤ cubic 400 n :=
  cubic_step (by decide) all11 (by decide +kernel) n

/-- Numerator of the first k tail terms after factoring out the first
geometric weight. The common denominator is p^k. -/
def tailNum (p n : Nat) (V : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => V (x*n)*p^(k+1) + tailNum p n V (x+1) k

theorem ratio (p x : Nat) (hp : 5 ≤ p) (hx : 25 ≤ x) :
    2*(x+1)^3 ≤ x^3*p := by
  have h := Nat.pow_le_pow_left (show 4*(x+1) ≤ 5*x by omega) 3
  rw [Nat.mul_pow,Nat.mul_pow] at h
  have h5 := Nat.mul_le_mul_left (x^3) hp
  omega

theorem tail_majorant {V : Nat → Nat} {b : Nat} (h : ∀ n, V n ≤ cubic b n)
    (p n x k : Nat) (hp : 5 ≤ p) (hx : 25 ≤ x) :
    tailNum p n V x k ≤ 2*cubic b (x*n)*p^k := by
  induction k generalizing x with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have r : 2*cubic b ((x+1)*n) ≤ cubic b (x*n)*p := by
      have z := Nat.mul_le_mul_left (scale*b*n^3) (ratio p x hp hx)
      rw [cubic,cubic,Nat.mul_pow,Nat.mul_pow]
      simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using z
    have u := Nat.le_trans (ih (x+1) (by omega)) (Nat.mul_le_mul_right (p^k) r)
    rw [Nat.mul_assoc (cubic b (x*n)) p, Nat.mul_comm p (p^k),← Nat.pow_succ] at u
    rw [tailNum,Nat.mul_assoc, Nat.two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (h _)) u

#print axioms all7
#print axioms tail_majorant
end Seven.Diagonal
