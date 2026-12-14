import GridFill
import LowerCode

namespace Seven.Grid
open Convex Tower Mix
set_option maxHeartbeats 1500000

theorem lower_secant {v : Table} (h : Vex v) {a b n u l : Nat}
    (hi : (S:Rat)*v a ≤ (u:Rat)) (lo : (l:Rat) ≤ (S:Rat)*v b) (bn : b ≤ n) :
    ((l+(n-b)*(l-u)/(b-a):Nat):Rat) ≤ (S:Rat)*v n := by
  have m := Rat.le_trans lo (Rat.mul_le_mul_of_nonneg_left (h.mono bn) (Rat.le_of_lt pos))
  by_cases ab : a < b
  · by_cases ul : u ≤ l
    · have w := Rat.mul_le_mul_of_nonneg_left (h.support b a) (Rat.le_of_lt pos)
      have r := Rat.mul_le_mul_of_nonneg_left (h.support b n) (Rat.le_of_lt pos)
      have u1 := Rat.mul_le_mul_of_nonneg_left
        (show (l:Rat)-(u:Rat) ≤ ((b:Rat)-(a:Rat))*((S:Rat)*delta v b) by grind only)
        (sub_nn (Rat.natCast_le_natCast.mpr bn))
      have t := Rat.natCast_pos.mpr (show 0 < b-a by omega)
      have q := Rat.mul_le_mul_of_nonneg_left r (Rat.le_of_lt t)
      have s := Rat.mul_le_mul_of_nonneg_left lo (Rat.le_of_lt t)
      have d := Rat.natCast_le_natCast.mpr (Nat.mul_div_le ((n-b)*(l-u)) (b-a))
      apply Rat.le_of_mul_le_mul_left _ t
      rw [Rat.natCast_mul,Rat.natCast_mul,cast_sub ul,cast_sub bn] at d
      rw [cast_sub (Nat.le_of_lt ab)] at q s d ⊢
      rw [Rat.natCast_add];grind only
    rw [Nat.sub_eq_zero_of_le (by omega : l ≤ u),Nat.mul_zero,Nat.zero_div,Nat.add_zero]
    exact m
  rw [Nat.sub_eq_zero_of_le (by omega : b ≤ a),Nat.div_zero,Nat.add_zero]
  exact m

theorem Lower.hint {g : Mesh} {l u : Row} {v : Table}
    (a : Lower g l v) (b : Holds g u v) (n : Nat) :
    (floorHint g l u n:Rat) ≤ (S:Rat)*v n := by
  rw [floorHint]
  split
  · next e =>
    exact lower_secant b.vex (b.knots _ (by omega)) (a _ (Nat.min_le_left _ _)) e
  exact Rat.mul_nonneg (Rat.le_of_lt pos) (b.vex.nn n)

theorem down_le {p : Nat} {hp : 0 < p} {f : Table} (a : Nat → Nat) (k D H : Nat)
    (f0 : ∀ i, 0 ≤ f i) (cap : ∀ i, (a i:Rat) ≤ f i) (enough : D ≤ H) :
    (down p a k D:Rat) ≤ mean f (geom p hp k H) := by
  induction D generalizing k H with
  | zero =>
    have z := mean_le (x:=geom p hp k H) (f:=fun _ => 0) f0
    rw [const_mean] at z
    exact z
  | succ d ih =>
    cases H with
    | zero => omega
    | succ h =>
      have l := Rat.natCast_le_natCast.mpr (Nat.mul_div_le
        ((p-1)*a k + down p a (k+1) d) p)
      rw [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_mul] at l
      apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr hp)
      rw [down,geom,coin_eq]
      refine Rat.le_trans l ?_
      exact Rat.le_trans (Rat.add_le_add_left.mpr (ih _ h (by omega)))
        (Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_left (cap k) Rat.natCast_nonneg))

theorem Lower.behind_le {g : Mesh} {l u : Row} {v : Table}
    (a : Lower g l v) (b : Holds g u v) {p : Nat} {hp : 0 < p} {D H : Nat}
    (enough : D ≤ H) (n : Nat) :
    (behind g l u p D n:Rat) ≤ (S:Rat)*look (sample p hp H) v n := by
  have z := down_le (hp:=hp) (f:=fun j => (S:Rat)*v ((j+1)*n))
    (fun j => floorHint g l u ((j+1)*n)) 1 D H
    (fun _ => Rat.mul_nonneg (Rat.le_of_lt pos) (b.vex.nn _)) (fun _ => a.hint b _) enough
  rw [left] at z
  exact z

#print axioms Lower.behind_le
end Seven.Grid
