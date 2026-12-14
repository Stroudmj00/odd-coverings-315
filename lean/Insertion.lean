import Nesting

namespace Seven.Nesting

/-- Rational endpoint interpolation for a nondecreasing multiplier.
The two losses A and C are allowed to have either sign. -/
theorem interpolate (s t A C B l m P Q : Rat)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (one : s+t=1)
    (ord : C ≤ A) (nl : 0 ≤ l) (inc : l ≤ m) (mean : s*A+t*C ≤ B)
    (left : 1+l*(B-A) ≤ P) (right : 1+m*(B-C) ≤ Q) :
    1 ≤ s*P+t*Q := by
  have c : C ≤ B := by
    have v := Rat.mul_le_mul_of_nonneg_left ord hs
    have e : (s+t)*C = C := by rw [one,Rat.one_mul]
    grind only
  have first := Rat.mul_le_mul_of_nonneg_left mean nl
  have bonus := Rat.mul_le_mul_of_nonneg_left c
    (Rat.mul_nonneg ht (show 0 ≤ m-l by grind only))
  have p := Rat.mul_le_mul_of_nonneg_left left hs
  have q := Rat.mul_le_mul_of_nonneg_left right ht
  have e : (s+t)*(l*B) = l*B := by rw [one,Rat.one_mul]
  grind only

#print axioms interpolate
end Seven.Nesting
