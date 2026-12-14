import CarryCode
import Grouped

namespace Seven.Pieces
open Grid Convex Mix Tower
set_option maxHeartbeats 1500000

theorem delta_zero_column (q f : Table) (k j : Nat) : delta (column q f k j) 0 = 0 := by
  have e : ∀ g : Table, stairs g 0 = stairs g 1 := fun a => (prefix_one a).symm
  simp only [delta,Convex.column,pay,e,anchor,show max 1 0 = 1 by decide,show max 1 1 = 1 by decide,
    Rat.sub_self]

theorem scaled_step (u : Vec) (m : Nat) :
    (readSlope (slopes u) m:Rat) = (S:Rat)*delta (fare u) m := by
  rw [slopes_get,fare_step,scale_eq]

theorem marginal_eq {p t : Nat} (h : Fit p t) (u : Vec) (j k m : Nat) :
    (marginal p t (slopes u) j k m:Rat) =
      (den p t m:Rat)*((S:Rat)*delta (slot (qrate p t) (fare u) j k) m) := by
  have z := den_eq h m
  have y := Nat.le_trans (Nat.sub_le p 1) (den_big h m)
  unfold marginal slot
  by_cases e : m=0
  · subst m
    simp only [if_true]
    split
    · rw [delta_zero_column];grind only
    split
    · rw [delta_zero_column];grind only
    unfold delta;grind only
  rw [if_neg e]
  have hm : 1 ≤ m := by omega
  by_cases a : j=0
  · rw [if_pos a,if_pos a,column_step _ _ _ _ hm,addOn_delta _ _ _ hm,
      anchor_delta _ _ _ hm,if_pos rfl,Rat.natCast_add,Rat.natCast_mul,
      Rat.natCast_mul,cast_sub y,scaled_step,scaled_step,move_mul (den p t m:Rat) (S:Rat),
      Rat.mul_add (den p t m:Rat),←Rat.mul_assoc (den p t m:Rat) (qrate p t m),z]
    grind only
  rw [if_neg a,if_neg a]
  by_cases b : j ≤ k
  · rw [if_pos b,if_pos b,column_step _ _ _ _ hm,addOn_delta _ _ _ hm,
      anchor_delta _ _ _ hm,if_neg (by omega : j-1≠k),Rat.natCast_mul,scaled_step,
      Rat.zero_add,move_mul (den p t m:Rat) (S:Rat),
      ←Rat.mul_assoc (den p t m:Rat) (qrate p t m),z]
    grind only
  rw [if_neg b,if_neg b];unfold delta;grind only

theorem sub_floor {x y : Rat} {a b : Nat} (nonneg : y ≤ x)
    (lo : (a:Rat) ≤ x) (hi : y ≤ (b:Rat)) : ((a-b:Nat):Rat) ≤ x-y := by
  by_cases e : b ≤ a
  · rw [cast_sub e];grind only
  rw [Nat.sub_eq_zero_of_le (by omega : a ≤ b)]
  exact sub_nn nonneg

theorem change_bound {p t : Nat} (h : Fit p t) (u : Vec) (j k i : Nat) :
    (changeAt p t (slopes u) j k i:Rat) ≤ (S:Rat)*bend (slot (qrate p t) (fare u) j k) i := by
  have v := slot_vex h.rate (fare_vex u) j k
  rw [changeAt,bend,show ∀ a b c : Rat, a*(b-c)=a*b-a*c from fun _ _ _ => by grind only]
  apply sub_floor (Rat.mul_le_mul_of_nonneg_left (v.steps (Nat.le_succ _)) (Rat.le_of_lt pos))
  · apply from_floor (den_pos h _);rw [marginal_eq h];exact Rat.le_refl
  apply to_ceil (den_pos h _);rw [marginal_eq h];exact Rat.le_refl

theorem bend_mean {α : Type} (f : α → Table) (x : Law α) (i : Nat) :
    bend (fun m => mean (fun k => f k m) x) i = mean (fun k => bend (f k) i) x := by
  simp only [bend,delta,mean_sub]

theorem carry_bound {p t : Nat} (h : Fit p t) (hp : 0 < p) (u : Vec) (j n i : Nat)
    {K H : Nat} (enough : K ≤ H) :
    scaled (atN (carry p t K n (slopes u) j) i) ≤
      bend (blended (qrate p t) (fare u) (sample p hp H) j) i := by
  by_cases e : i < (carry p t K n (slopes u) j).size
  · have z := down_le (hp:=hp) (f:=fun k => (S:Rat)*bend (slot (qrate p t) (fare u) j k) i)
      (fun k => changeAt p t (slopes u) j k i) 1 K H
      (fun k => Rat.mul_nonneg (Rat.le_of_lt pos) (bend_under (slot_vex h.rate (fare_vex u) j k) i))
      (fun k => change_bound h u j k i) enough
    rw [left,←bend_mean (slot (qrate p t) (fare u) j)] at z
    apply Rat.le_of_mul_le_mul_left _ pos
    rw [scale_eq,atN,Array.getElem?_eq_getElem e]
    simp only [carry,Array.getElem_ofFn,Option.getD_some];exact z
  rw [at_after _ (Nat.le_of_not_lt e),scaled_zero]
  exact bend_under (blended_vex h.rate (fare_vex u) _ _) _

#print axioms carry_bound
end Seven.Pieces
