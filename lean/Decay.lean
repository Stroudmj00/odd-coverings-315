import Slabs

namespace Seven.Five
open Convex Mix Prices Tower 
set_option maxHeartbeats 1500000

theorem geometric_sum {f g : Table} {K : Nat} {L : Rat} (l : 0 ≤ L)
    (b : ∀ i, 0 ≤ g i) (early : ∀ i, i<K → f i ≤ 0)
    (late : ∀ i, K ≤ i → f i + L*g (i+1) ≤ L*g i) (n : Nat) :
    tally f n ≤ L*g K := by
  have v (k : Nat) : tally f k + L*g (max k K) ≤ L*g K := by
    induction k with
    | zero => rw [tally,Nat.zero_max,Rat.zero_add];exact Rat.le_refl
    | succ k ih =>
      rw [tally]
      by_cases h : k<K
      · rw [Nat.max_eq_right h]
        rw [Nat.max_eq_right (Nat.le_of_lt h)] at ih
        have z := early k h;grind only
      have e := Nat.le_of_not_lt h
      rw [Nat.max_eq_left (by omega : K ≤ k+1)]
      rw [Nat.max_eq_left e] at ih
      have z := late k e;grind only
  have h := v n
  have c := Rat.mul_nonneg l (b (max n K))
  grind only

theorem cubic_factor {n p l : Nat} (h : 3 ≤ n) (t : (l+1)*4^3 ≤ l*p*3^3) :
    (l+1)*(n+1)^3 ≤ l*p*n^3 := by
  have e := Nat.pow_le_pow_left (show 3*(n+1) ≤ 4*n by omega) 3
  rw [Nat.mul_pow,Nat.mul_pow] at e
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3^3)
  apply Nat.le_trans (m:=(l+1)*(4^3*n^3))
  · rw [Nat.mul_left_comm (3^3)]
    exact Nat.mul_le_mul_left _ e
  rw [←Nat.mul_assoc, Nat.mul_left_comm (3^3),←Nat.mul_assoc (l*p)]
  exact Nat.mul_le_mul_right _ t

def decay (p t b : Nat) (c : Rat) (j : Nat) :=
  powW p (j+t)*(c*(((j+b)^3:Nat):Rat))

theorem decay_pos {p : Nat} (hp : 0 < p) (t b : Nat) {c : Rat} (nn : 0 ≤ c) (j : Nat) :
    0 ≤ decay p t b c j := Rat.mul_nonneg (Rat.le_of_lt (powW_pos hp _))
      (Rat.mul_nonneg nn Rat.natCast_nonneg)

theorem decay_step {p l : Nat} (hp : 0 < p) (e : (l+1)*4^3 ≤ l*p*3^3)
    {c : Rat} (nn : 0 ≤ c) {b j : Nat} (d : 3 ≤ j+b) (t : Nat) :
    decay p t b c j + ((l+1:Nat):Rat)*decay p t b c (j+1) ≤
      ((l+1:Nat):Rat)*decay p t b c j := by
  have s := Rat.natCast_le_natCast.mpr (cubic_factor d e)
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_add] at s
  have a := Rat.mul_le_mul_of_nonneg_left s (Rat.mul_nonneg
    (Rat.le_of_lt (powW_pos hp (j+t+1))) nn)
  rw [Rat.natCast_add]
  unfold decay
  rw [show j+1+t=j+t+1 by omega,show j+1+b=j+b+1 by omega,←peel_weight hp (j+t)]
  grind only

theorem decay_sum {p l : Nat} (hp : 0 < p) (e : (l+1)*4^3 ≤ l*p*3^3)
    {c : Rat} (nn : 0 ≤ c) {b K : Nat} (d : 3 ≤ K+b) (t : Nat) {f : Table}
    (early : ∀ i, i<K → f i ≤ 0) (late : ∀ i, K ≤ i → f i ≤ decay p t b c i) (n : Nat) :
    tally f n ≤ ((l+1:Nat):Rat)*decay p t b c K := by
  apply geometric_sum Rat.natCast_nonneg (decay_pos hp t b nn) early _ n
  intro i a
  exact Rat.le_trans (Rat.add_le_add_right.mpr (late i a)) (decay_step hp e nn (by omega) t)

#print axioms decay_sum
end Seven.Five
