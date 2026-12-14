import BudgetCode
import Deposit
namespace Seven.Grid
open Tower Convex Mix Pieces Prices
set_option maxHeartbeats 1600000

theorem mid_budget {p : Nat} (hp : 11 ≤ p) (z k : Nat) :
    (p-1)*(z*(k+1)^3) + 4*z*(k+1+1)^3 ≤ p*(4*z*(k+1)^3) := by
  have a := Nat.pow_le_pow_left (show k+1+1 ≤ 2*(k+1) by omega) 3
  rw [Nat.mul_pow] at a
  have b := Nat.mul_le_mul_left (4*z) a
  have c := Nat.mul_le_mul_right (z*(k+1)^3) (show p-1+32 ≤ p*4 by omega)
  rw [Nat.add_mul] at c
  have s : 4*z*(2^3*(k+1)^3) = 32*(z*(k+1)^3) := by
    rw [show (32:Nat)=4*2^3 by decide];ac_rfl
  rw [s] at b
  exact Nat.le_trans (Nat.add_le_add_left b _) (Nat.le_trans c (by
    rw [Nat.mul_assoc p 4,Nat.mul_assoc 4]; exact Nat.le_refl _))

theorem mid_tail {p : Nat} (big : 11 ≤ p) {hp : 0 < p} {f : Table}
    {d : Rat} (hn : 0 ≤ d) (z k h : Nat)
    (hi : ∀ j, k ≤ j → f j ≤ d*((z*(j+1)^3:Nat):Rat)) :
    mean f (geom p hp k h) ≤ d*((4*z*(k+1)^3:Nat):Rat) := by
  induction h generalizing k with
  | zero =>
    apply Rat.le_trans (hi k (Nat.le_refl _))
    exact Rat.mul_le_mul_of_nonneg_left
      (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right _ (by omega : z ≤ 4*z))) hn
  | succ h ih =>
    rw [geom]
    exact coin_bound hp hn (hi k (Nat.le_refl _)) (ih _ (fun j le => hi _ (by omega)))
      (mid_budget big z k)

theorem mid_bound {p : Nat} (big : 11 ≤ p) {hp : 0 < p} {f : Table}
    {d : Rat} (hn : 0 ≤ d) (a : Nat → Nat) (z k h D : Nat)
    (val : ∀ j, k ≤ j → f j ≤ d*(a j:Rat))
    (hi : ∀ j, k ≤ j → f j ≤ d*((z*(j+1)^3:Nat):Rat)) :
    mean f (geom p hp k h) ≤ d*(backward p a (2*z) k D:Rat) := by
  induction D generalizing k h with
  | zero => rw [backward,←Nat.mul_assoc];exact mid_tail big hn z k h hi
  | succ D ih =>
    rw [backward]
    cases h with
    | zero =>
      exact Rat.le_trans (val k (Nat.le_refl _)) (Rat.mul_le_mul_of_nonneg_left
        (Rat.natCast_le_natCast.mpr (blend_big _ _ _)) hn)
    | succ h =>
      apply coin_bound hp hn (val k (Nat.le_refl _)) _ (blend_budget _ _ _ hp)
      exact ih _ _ (fun j le => val j (by omega)) (fun j le => hi j (by omega))

theorem scaled_cube {f : Table} {A n : Nat} (h : Cubes A f) (hn : 1 ≤ n) (j : Nat) :
    (S:Rat)*f ((j+1)*n) ≤ (1:Rat)*(((A*n^3)*(j+1)^3:Nat):Rat) := by
  rw [Rat.one_mul,show A*n^3*(j+1)^3=A*((j+1)*n)^3 by rw [Nat.mul_pow];ac_rfl]
  exact h _ (Nat.mul_pos (Nat.succ_pos _) hn)

theorem rough {p A n H : Nat} {hp : 0 < p} (big : 11 ≤ p) (hn : 1 ≤ n)
    {f : Table} (a : Cubes A f) :
    (S:Rat)*look (sample p hp H) f n ≤ ((32*(A*n^3):Nat):Rat) := by
  have z := mid_tail big (hp:=hp) (f:=fun j => (S:Rat)*f ((j+1)*n))
    (by decide +kernel : (0:Rat) ≤ 1) (A*n^3) 1 H (fun j _ => scaled_cube a hn j)
  rw [left,Rat.one_mul,show 4*(A*n^3)*(1+1)^3=32*(A*n^3) by
    rw [show (32:Nat)=4*(1+1)^3 by decide];ac_rfl] at z
  exact z

theorem bump_bound {p A n H : Nat} {hp : 0 < p} (big : 11 ≤ p) (hn : 1 ≤ n)
    {u : Nat → Nat} {R : Price} (a : Enclosed A u R) (D : Nat) :
    (S:Rat)*look (sample p hp H) (line R) n ≤ (bump p A D u n:Rat) := by
  have z := mid_bound big (hp:=hp) (f:=fun j => (S:Rat)*line R ((j+1)*n))
    (by decide +kernel : (0:Rat) ≤ 1) (fun j => u ((j+1)*n)) (A*n^3) 1 H D
    (fun j _ => by rw [Rat.one_mul];exact a.upper _ (Nat.mul_pos (Nat.succ_pos _) hn))
    (fun j _ => scaled_cube a.cubes hn j)
  rw [left,Rat.one_mul] at z
  exact z

#print axioms bump_bound
end Seven.Grid
