import TurnCode
import Packets

namespace Seven.Grid
open Tower Convex Mix Pieces
set_option maxHeartbeats 1600000

structure Encloses (q : RangeQ) (x : Rat) : Prop where
  posDen : 0 < q.denom
  le : (q.small:Rat) ≤ (q.denom:Rat)*((S:Rat)*x)
  ge : (q.denom:Rat)*((S:Rat)*x) ≤ (q.big:Rat)

theorem lower_gap {a b : Nat} {x y : Rat} (nn : y ≤ x) (l : (a:Rat) ≤ x) (u : y ≤ (b:Rat)) :
    ((a-b:Nat):Rat) ≤ x-y := sub_floor nn l u

theorem upper_gap {a b : Nat} {x y : Rat} (u : x ≤ (a:Rat)) (l : (b:Rat) ≤ y) :
    x-y ≤ ((a-b:Nat):Rat) := by
  by_cases h : b ≤ a
  · rw [cast_sub h];grind only
  have := Rat.natCast_le_natCast.mpr (Nat.le_of_not_ge h)
  have := Rat.natCast_nonneg (a:=a-b)
  grind only

theorem rate_change {p t i : Nat} (h : Fit p t) (lt : i < t) :
    ((den p t i*(p-1-min (i+1) t):Nat):Rat)*delta (qrate p t) i = ((p-1:Nat):Rat) := by
  rw [Rat.natCast_mul,Rat.mul_assoc,Rat.mul_comm _ (delta _ _)]
  change _*(delta (qrate p t) i * base p t (i+1)) = _
  rw [h.q_step lt,den_eq h]

theorem encloses {p t D H : Nat} {hp : 0 < p} {g : Mesh} {l u : Row} {v : Table}
    (a : Lower g l v) (b : Holds g u v) (d : D ≤ H) (h : Fit p t) (big : 17 ≤ p)
    (top : t ≤ g.top) (i : Nat) :
    Encloses (pureRange g l u p t D i)
      (delta (pureCharge p t (wide (sample p hp H) v)) i) := by
  let x := sample p hp H
  let f := wide x v
  rw [pureRange]
  split
  · next z =>
    subst i
    have e : delta (pureCharge p t f) 0 = 0 := by
      have w := h.pos
      simp only [delta,pureCharge,tax,transfer,Nat.sub_eq_zero_of_le w,Nat.zero_sub,
        show max 1 0=1 by decide,show max 1 1=1 by decide,Rat.sub_self]
    change Encloses ⟨0,0,1⟩ (delta (pureCharge p t f) 0)
    rw [e];exact ⟨Nat.one_pos,by simp,by simp⟩
  · next nz =>
    split
    · next lt =>
      have u1 := a.behind_le b (hp:=hp) d (i+1)
      have u2 := b.ahead_le (hp:=hp) big D H (by omega : i+1 ≤ g.top)
      have lo := a.hint b (i+1)
      have hi := b.query_bound (i+1)
      have nn := wide_pos b.vex x (i+1)
      rw [width_look] at nn
      have c := Rat.mul_le_mul_of_nonneg_left (show v (i+1) ≤ look x v (i+1) by grind only)
        (Rat.le_of_lt pos)
      have l1 := Rat.mul_le_mul_of_nonneg_left (lower_gap c u1 hi)
        (Rat.natCast_nonneg (a:=p-1))
      have l2 := Rat.mul_le_mul_of_nonneg_left (upper_gap u2 lo)
        (Rat.natCast_nonneg (a:=p-1))
      have s : ((den p t i*(p-1-min (i+1) t):Nat):Rat)*((S:Rat)*delta (pureCharge p t f) i)
          = ((p-1:Nat):Rat)*((S:Rat)*look x v (i+1)-(S:Rat)*v (i+1)) := by
        rw [Fit.early lt (by omega),move_mul,←Rat.mul_assoc _ (delta _ _),rate_change h lt]
        unfold f;rw [width_look];grind only
      have := h.lt
      refine ⟨Nat.mul_pos (den_pos h _) (by omega : 0 < p-1-min (i+1) t),?_,?_⟩
      · rw [←s,←Rat.natCast_mul] at l1
        exact l1
      rw [←s,←Rat.natCast_mul] at l2
      exact l2
    · next late =>
      have := h.lt
      have y : ((p-1-t:Nat):Rat)*((S:Rat)*delta (pureCharge p t f) i) = (S:Rat) := by
        have q := Rat.natCast_pos.mpr (by omega : 0 < p-1-t)
        rw [Fit.late (by omega) (by omega),move_mul,Rat.mul_inv_cancel _ (by grind only),Rat.mul_one]
      change Encloses ⟨S,S,p-1-t⟩ (delta (pureCharge p t f) i)
      exact ⟨by dsimp;omega,by dsimp;rw [y];exact Rat.le_refl,by dsimp;rw [y];exact Rat.le_refl⟩

#print axioms encloses
end Seven.Grid
