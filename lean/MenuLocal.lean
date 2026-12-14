import MenuCheck

namespace Seven.Prices
open Tower Convex Mix Pieces Grid
set_option maxHeartbeats 1450000

def lam (c : Terms) : Table := fun i => scaled (c.rate i)
def maximum (c : Terms) := scaled c.last

structure Regular (c : Terms) : Prop where
  prime : Prime c.p
  posM : 1 ≤ c.m
  rising : ∀ i, 1 ≤ i → i < c.L → lam c i ≤ lam c (i+1)
  high : ∀ i, 1 ≤ i → i ≤ c.L → lam c i ≤ maximum c
  tail : ∀ i, 1 ≤ i → i ≤ c.L →
    lam c i*(beta c.p i-(c.p:Rat)⁻¹) ≤ scaled c.factor

theorem Regular.pos {c : Terms} (r : Regular c) : 0 < c.p := Nat.zero_lt_of_lt r.prime.1

theorem local_test {c : Terms} (r : Regular c) {H : Nat} (legs : 3 ≤ H+1)
    (h : c.K ≤ H) {u : Vec} {b : Menu} (test : menuTest c u b = true)
    {i : Nat} (lo : 1 ≤ i) (hi : i ≤ c.L) :
    Local c.p r.pos H 3 c.K c.m (fare u) (scaled (steep u)) (fun j => fare (b.row j))
      (lam c i) (beta c.p i) (scaled (atN b.profit i))
      (fun a j => scaled (prices c u b i a j)) := by
  have x := test
  simp only [menuTest,Bool.and_eq_true,slopeTest,List.all_eq_true,List.mem_range,
    decide_eq_true_eq] at x
  have size := x.1.1.1.1
  have last := x.1.1.1.2
  have primary := x.1.1.2
  have others := x.1.2
  refine ⟨r.posM,legs,fare_vex _,fare_slope _,scaled_nonneg _,?_,?_,?_,
    fun a l m => cost_bound c u b r.prime.1 test lo hi l m,
    fun a _ _ j hj z l m => price_bound c u b i a j z l m hj h r.pos⟩
  · intro n big
    rw [end_slope _ (Nat.le_trans (size 0 (by decide)) big)]
    have w := primary (i-1) (by omega)
    rw [Nat.sub_add_cancel lo] at w
    exact beta_le r.prime.1 hi w
  · intro n big
    rw [end_slope _ (Nat.le_trans (size 0 (by decide)) big)]
    have z := power_le (j:=1) r.pos (s:=steep u) (t:=steep (b.row 0))
      (q:=c.last) (by rw [Nat.pow_one];exact last)
    rw [powW_succ,powW_zero,Rat.mul_one] at z
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_right (r.high i lo hi)
        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr r.pos))))
      (scaled_nonneg _)) z
  · intro j l n big
    rw [end_slope _ (Nat.le_trans (size (j+1) (by omega)) big)]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_right (r.high i lo hi) (Rat.le_of_lt (powW_pos r.pos (j+1))))
      (scaled_nonneg _)) (power_le r.pos (others j l))

#print axioms local_test
end Seven.Prices
