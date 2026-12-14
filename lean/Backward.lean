import Mesh

/-! Round upwards after each geometric interpolation. The directions in
these estimates are valid even when the height is smaller than the number
of entries used by the checker. -/
namespace Seven.Grid
open Convex Mix Tower
set_option maxHeartbeats 1100000

theorem blend_big (p a b : Nat) : a ≤ blend p a b := Nat.le_add_right _ _

theorem blend_budget (p a b : Nat) (hp : 0 < p) :
    (p-1)*a+b ≤ p*blend p a b := by
  have z := Diagonal.ceil_spec (b-a) p hp
  rw [blend,Nat.mul_add,Nat.sub_mul,Nat.one_mul]
  have := Nat.le_mul_of_pos_left a hp
  unfold ceil
  omega

theorem coin_bound {p : Nat} (hp : 0 < p) {α : Type} {x y : Law α} {f : α → Rat}
    {a b z : Nat} {d : Rat} (hn : 0 ≤ d)
    (h : mean f x ≤ d*(a:Rat)) (u : mean f y ≤ d*(b:Rat))
    (r : (p-1)*a+b ≤ p*z) : mean f (coin p hp x y) ≤ d*(z:Rat) := by
  have g := Rat.natCast_le_natCast.mpr r
  rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul] at g
  have v := Rat.mul_le_mul_of_nonneg_left g hn
  have w := Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a:=p-1))
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr hp)
  rw [coin_eq]
  grind only

theorem cube_budget {p : Nat} (hp : 17 ≤ p) (z k : Nat) :
    (p-1)*(z*(k+1)^3) + 2*z*(k+1+1)^3 ≤ p*(2*z*(k+1)^3) := by
  have a := Nat.pow_le_pow_left (show k+1+1 ≤ 2*(k+1) by omega) 3
  rw [Nat.mul_pow] at a
  have b := Nat.mul_le_mul_left (2*z) a
  have c := Nat.mul_le_mul_right (z*(k+1)^3) (show p-1+16 ≤ p*2 by omega)
  rw [Nat.add_mul] at c
  have s : 2*z*(2^3*(k+1)^3) = 16*(z*(k+1)^3) := by
    rw [show (16:Nat)=2*2^3 by decide];ac_rfl
  rw [s] at b
  exact Nat.le_trans (Nat.add_le_add_left b _) (Nat.le_trans c (by
    rw [Nat.mul_assoc p 2,Nat.mul_assoc 2]; exact Nat.le_refl _))

theorem beyond {p : Nat} (big : 17 ≤ p) {hp : 0 < p} {f : Table}
    {d : Rat} (hn : 0 ≤ d) (z k h : Nat)
    (hi : ∀ j, k ≤ j → f j ≤ d*((z*(j+1)^3:Nat):Rat)) :
    mean f (geom p hp k h) ≤ d*((2*z*(k+1)^3:Nat):Rat) := by
  induction h generalizing k with
  | zero =>
    apply Rat.le_trans (hi k (Nat.le_refl _))
    exact Rat.mul_le_mul_of_nonneg_left
      (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right _ (by omega : z ≤ 2*z))) hn
  | succ h ih =>
    rw [geom]
    exact coin_bound hp hn (hi k (Nat.le_refl _)) (ih _ (fun j le => hi _ (by omega)))
      (cube_budget big z k)

theorem back_bound {p : Nat} (big : 17 ≤ p) {hp : 0 < p} {f : Table}
    {d : Rat} (hn : 0 ≤ d) (a : Nat → Nat) (z k h D : Nat)
    (val : ∀ j, k ≤ j → f j ≤ d*(a j:Rat))
    (hi : ∀ j, k ≤ j → f j ≤ d*((z*(j+1)^3:Nat):Rat)) :
    mean f (geom p hp k h) ≤ d*(backward p a z k D:Rat) := by
  induction D generalizing k h with
  | zero => exact beyond big hn z k h hi
  | succ D ih =>
    rw [backward]
    cases h with
    | zero =>
      exact Rat.le_trans (val k (Nat.le_refl _)) (Rat.mul_le_mul_of_nonneg_left
        (Rat.natCast_le_natCast.mpr (blend_big _ _ _)) hn)
    | succ h =>
      apply coin_bound hp hn (val k (Nat.le_refl _)) _ (blend_budget _ _ _ hp)
      exact ih _ _ (fun j le => val j (by omega)) (fun j le => hi j (by omega))

theorem Holds.cube {g : Mesh} {u : Row} {v : Table} (a : Holds g u v)
    (j : Nat) :
    (S:Rat) * v ((j+1)*g.top) ≤ ((atN u g.last*(j+1)^3:Nat):Rat) := by
  have b := a.above ((j+1)*g.top) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  rw [Nat.mul_pow,Rat.natCast_mul,←Rat.mul_assoc (atN u g.last:Rat),
    ←Rat.natCast_mul] at b
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (Nat.pow_pos g.positive (n:=3)))
  rw [Rat.mul_comm ((g.top^3:Nat):Rat) (((atN u g.last*(j+1)^3:Nat):Rat))]
  exact b

theorem Holds.ahead_le {g : Mesh} {u : Row} {v : Table} (a : Holds g u v)
    {p : Nat} (big : 17 ≤ p) {hp : 0 < p} (D H : Nat) {n : Nat} (le : n ≤ g.top) :
    (S:Rat)*look (sample p hp H) v n ≤ (ahead g u p D n:Rat) := by
  have z := back_bound big (hp:=hp) (f:=fun j => (S:Rat)*v ((j+1)*n))
    (by decide +kernel : (0:Rat) ≤ 1) (fun j => query g u ((j+1)*n))
    (atN u g.last) 1 H D
    (fun j _ => by rw [Rat.one_mul]; exact a.query_bound _)
    (fun j _ => by
      rw [Rat.one_mul]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (a.vex.mono (Nat.mul_le_mul_left _ le))
        (Rat.le_of_lt pos)) (a.cube j))
  rw [left,Rat.one_mul] at z
  exact z


theorem query_high (g : Mesh) (u : Row) (j : Nat) :
    atN u g.last*(j+1)^3 ≤ query g u ((j+1)*g.top) := by
  rw [query,if_pos (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),Nat.mul_pow]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos g.positive (n:=3))
  rw [show g.top^3*(atN u g.last*(j+1)^3)=atN u g.last*((j+1)^3*g.top^3) by ac_rfl]
  exact Diagonal.ceil_spec _ _ (Nat.pow_pos g.positive)

theorem Holds.ahead_top {g : Mesh} {u : Row} {v : Table} (a : Holds g u v)
    {p : Nat} (big : 17 ≤ p) {hp : 0 < p} (D H : Nat) {n : Nat} (le : g.top ≤ n) :
    ((g.top^3:Nat):Rat)*((S:Rat)*look (sample p hp H) v n) ≤
      ((n^3:Nat):Rat)*(ahead g u p D g.top:Rat) := by
  let f (j : Nat) := ((g.top^3:Nat):Rat)*((S:Rat)*v ((j+1)*n))
  have b (j : Nat) : f j ≤ ((n^3:Nat):Rat)*((atN u g.last*(j+1)^3:Nat):Rat) := by
    have z := a.above ((j+1)*n) (Nat.le_trans le (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    rw [Nat.mul_pow,Rat.natCast_mul,←Rat.mul_assoc (atN u g.last:Rat),←Rat.natCast_mul] at z
    rw [Rat.mul_comm ((n^3:Nat):Rat)]
    exact z
  have z := back_bound big (hp:=hp) (f:=f) (Rat.natCast_nonneg (a:=n^3))
    (fun j => query g u ((j+1)*g.top)) (atN u g.last) 1 H D
    (fun j _ => Rat.le_trans (b j) (Rat.mul_le_mul_of_nonneg_left
      (Rat.natCast_le_natCast.mpr (query_high g u j)) Rat.natCast_nonneg))
    (fun j _ => b j)
  unfold f at z
  rw [left,left] at z
  exact z

#print axioms Holds.ahead_top
end Seven.Grid
