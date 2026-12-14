import Backward

namespace Seven.Grid
open Convex Tower
set_option maxHeartbeats 1200000

theorem den_big {p t : Nat} (h : Fit p t) (n : Nat) : p ≤ den p t n := by
  have := h.lt
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem den_pos {p t : Nat} (h : Fit p t) (n : Nat) : 0 < den p t n :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt h.prime_pos) (den_big h n)

theorem den_eq {p t : Nat} (h : Fit p t) (n : Nat) :
    (den p t n : Rat)*qrate p t n = ((p-1:Nat):Rat) := by
  have hp := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt h.prime_pos)
  rw [den,Rat.natCast_mul,qrate]
  change (p:Rat)*base p t n*(ramp p t n*(p:Rat)⁻¹) = _
  rw [show ∀ a b c d : Rat, a*b*(c*d)=a*d*(c*b) from fun _ _ _ _ => by grind only,
    h.factor,Rat.mul_inv_cancel _ (by grind only),Rat.one_mul]

theorem linear_upper {p t : Nat} (h : Fit p t) (n a b : Nat)
    {x y C D : Rat} (nn : 0 ≤ D) (u : C*x ≤ D*(a:Rat)) (v : C*y ≤ D*(b:Rat)) :
    C*(x + qrate p t n*(y-x)) ≤ D*(ceil
      ((den p t n-(p-1))*a+(p-1)*b) (den p t n) : Rat) := by
  let d := den p t n
  have big : p-1 ≤ d := Nat.le_trans (Nat.sub_le p 1) (den_big h n)
  have r := ceiled ((d-(p-1))*a+(p-1)*b) d (den_pos h n)
  rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul,cast_sub big] at r
  have aa := Rat.mul_le_mul_of_nonneg_left u (sub_nn (Rat.natCast_le_natCast.mpr big))
  have bb := Rat.mul_le_mul_of_nonneg_left v (Rat.natCast_nonneg (a:=p-1))
  have cc := Rat.mul_le_mul_of_nonneg_left r nn
  have eq : (d:Rat)*qrate p t n = ((p-1:Nat):Rat) := den_eq h n
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (show 0 < d from den_pos h n))
  change (d:Rat)*(C*(x+qrate p t n*(y-x))) ≤ (d:Rat)*(D*(ceil ((d-(p-1))*a+(p-1)*b) d:Rat))
  rw [move_mul (d:Rat) C,Rat.mul_add,←Rat.mul_assoc (d:Rat),eq]
  grind only

theorem tax_upper {p t : Nat} (h : Fit p t) (m : Nat) :
    (S:Rat)*tax p t m ≤ (ceil (S*(m-t)) (p-1-t) : Rat) := by
  have := h.lt
  apply to_ceil (by omega)
  have z : 0 < ((p-1-t:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
  rw [move_mul,tax,Rat.mul_comm ((p-1-t:Nat):Rat),Rat.div_mul_cancel (by grind only),
    Rat.natCast_mul];exact Rat.le_refl

theorem calc_bound {p t : Nat} (h : Fit p t) (n a b : Nat)
    {x y : Rat} (u : (S:Rat)*x ≤ (a:Rat)) (v : (S:Rat)*y ≤ (b:Rat)) :
    (S:Rat)*nextAt p t n x y ≤ (advance p t n a b : Rat) := by
  have z := linear_upper h n a b (by decide +kernel : (0:Rat) ≤ 1)
    (by rw [Rat.one_mul];exact u : (S:Rat)*x ≤ 1*(a:Rat))
    (by rw [Rat.one_mul];exact v : (S:Rat)*y ≤ 1*(b:Rat))
  rw [Rat.one_mul] at z
  rw [advance,Rat.natCast_add,nextAt,Rat.mul_add]
  exact Rat.le_trans (Rat.add_le_add_right.mpr z) (Rat.add_le_add_left.mpr (tax_upper h n))

theorem extend_cube {l n t : Rat} (tn : 0 ≤ t) (k : 2*t ≤ l) (m : l ≤ n) :
    l^3*(n-t) ≤ n^3*(l-t) := by
  have x : 0 ≤ l := by grind only
  have a := Rat.mul_nonneg (sub_nn m) (show 0 ≤ l-t by grind only)
  have b := Rat.mul_le_mul_of_nonneg_left k x
  have d := Rat.mul_nonneg (sub_nn m) (show 0 ≤ (l-t)*n-l*t by grind only)
  have e := Rat.mul_le_mul_of_nonneg_left (show l^2*(n-t) ≤ n^2*(l-t) by grind only) x
  have y := Rat.mul_le_mul_of_nonneg_right m
    (Rat.mul_nonneg (Rat.pow_nonneg (n:=2) (Rat.le_trans x m)) (show 0 ≤ l-t by grind only))
  grind only

theorem tax_cube {p t K n : Nat} (h : Fit p t) (cap : 2*t ≤ K) (le : K ≤ n) :
    ((K^3:Nat):Rat)*tax p t n ≤ ((n^3:Nat):Rat)*tax p t K := by
  have u := Rat.natCast_le_natCast.mpr cap
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at u
  have a := extend_cube Rat.natCast_nonneg u (Rat.natCast_le_natCast.mpr le)
  have z := h.base_pos t
  rw [Fit.base_cut] at z
  rw [tax,tax,Rat.div_def,Rat.div_def,cast_sub (by omega : t ≤ n),cast_sub (by omega : t ≤ K),
    Rat.natCast_pow,Rat.natCast_pow,←Rat.mul_assoc,←Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt (Rat.inv_pos.mpr z))

theorem calc_top {p t K n : Nat} (h : Fit p t) (cap : 2*t ≤ K) (le : K ≤ n)
    {a b : Nat} {x y : Rat}
    (u : ((K^3:Nat):Rat)*((S:Rat)*x) ≤ (a:Rat)*((n^3:Nat):Rat))
    (v : ((K^3:Nat):Rat)*((S:Rat)*y) ≤ ((n^3:Nat):Rat)*(b:Rat)) :
    ((K^3:Nat):Rat)*((S:Rat)*nextAt p t n x y) ≤ (advance p t K a b:Rat)*((n^3:Nat):Rat) := by
  rw [Rat.mul_comm (a:Rat),←Rat.mul_assoc] at u
  rw [←Rat.mul_assoc] at v
  have z := linear_upper h K a b (Rat.natCast_nonneg (a:=n^3)) u v
  have s := Rat.mul_le_mul_of_nonneg_left (tax_cube h cap le) (Rat.le_of_lt pos)
  have r := Rat.mul_le_mul_of_nonneg_left (tax_upper h K) (Rat.natCast_nonneg (a:=n^3))
  have eq : qrate p t n = qrate p t K := by
    unfold qrate ramp; rw [Nat.min_eq_right (by omega : t ≤ n),Nat.min_eq_right (by omega : t ≤ K)]
  rw [nextAt,eq,advance,Rat.natCast_add]
  grind only

#print axioms calc_top
end Seven.Grid
