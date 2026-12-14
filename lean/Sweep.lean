import Tail
namespace Seven.Diagonal

def denominator (p t : Nat) := (p-1-t)*p^25
def fixed (p t n : Nat) (V : Nat → Nat) :=
  ((p-1-t)*p-(p-1))*p^24*V n + scale*(n-t)*p^25 + terms p n V 23
def partialNum (p t n : Nat) (V : Nat → Nat) (k : Nat) :=
  fixed p t n V * p^k + (p-1)^2 * tailNum p n V 25 k

theorem ceil_spec (n d : Nat) (h : 0 < d) : n ≤ d*((n+d-1)/d) := by
  have e := Nat.div_add_mod (n+d-1) d
  have m := Nat.mod_lt (n+d-1) h
  omega

theorem full {V : Nat → Nat} {b : Nat} (h : ∀ n, V n ≤ cubic b n)
    (p t n k : Nat) (hp : 5 ≤ p) (hd : 0 < denominator p t) :
    partialNum p t n V k ≤ denominator p t * p^k * sweep p t b V n := by
  let last := 2*(p-1)^2*scale*b*(25*n)^3
  have r := Nat.mul_le_mul_left ((p-1)^2) (tail_majorant h p n 25 k hp (by decide))
  have z : (p-1)^2 * tailNum p n V 25 k ≤ last * p^k := by
    simpa only [last,cubic,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using r
  have a : fixed p t n V + last ≤ denominator p t * sweep p t b V n :=
    ceil_spec (fixed p t n V + last) (denominator p t) hd
  have w := Nat.mul_le_mul_right (p^k) a
  rw [Nat.add_mul,Nat.mul_right_comm (denominator p t)] at w
  exact Nat.le_trans (Nat.add_le_add_left z _) w

/-- Every finite truncation of the weighted bound is dominated.
Tower.diagonal_insert makes the comparison for the actual cover cost. -/
def Below (p t n : Nat) (V : Nat → Nat) (cost : Rat) : Prop :=
  ∀ x : Rat, (∀ k : Nat, (partialNum p t n V k : Rat) ≤
    ((denominator p t * p^k : Nat) : Rat) * x) → cost ≤ x

theorem bound {V : Nat → Nat} {b : Nat} (h : ∀ n, V n ≤ cubic b n)
    (p t n : Nat) (hp : 5 ≤ p) (hd : 0 < denominator p t)
    {cost : Rat} (hc : Below p t n V cost) : cost ≤ (sweep p t b V n : Rat) := by
  apply hc
  intro k
  have z := Rat.natCast_le_natCast.mpr (full h p t n k hp hd)
  rw [Rat.natCast_mul] at z
  exact z

theorem seven {n : Nat} {cost : Rat} (h : Below 7 2 n upper11 cost) :
    cost ≤ (upper7 n : Rat) := bound all11 7 2 n (by decide) (by decide) h

theorem five {n : Nat} {cost : Rat} (h : Below 5 1 n upper7 cost) :
    cost ≤ (upper5 n : Rat) := bound all7 5 1 n (by decide) (by decide) h

#print axioms seven
#print axioms five
end Seven.Diagonal
