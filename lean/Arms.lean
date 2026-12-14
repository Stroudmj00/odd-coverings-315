import Draw

namespace Seven.Prices
open Convex Tower Mix Grid Pieces
set_option maxHeartbeats 1400000

/-- Here i is the column of exponent i+1. K limits exact averaging.
The remaining positive terms use the global slope. -/
def arm (f : Table) (s : Rat) (J K i a z k : Nat) :=
  if i < k then if i < J ∧ k ≤ K then draw f a z k else s*(z:Rat) else 0

def armMean (p : Nat) (hp : 0 < p) (H : Nat) (f : Table) (s : Rat)
    (J K i a z : Nat) := weighted p hp H (arm f s J K i a z)

theorem late_arm {p H J i : Nat} (hp : 0 < p) (f : Table) (s : Rat)
    (K a z : Nat) (lo : J ≤ i) (hi : i < H+1) :
    armMean p hp H f s J K i a z = powW p (i+1)*(s*(z:Rat)) := by
  have e : arm f s J K i a z = fun k => if i+1 ≤ k then s*(z:Rat) else 0 := by
    funext k
    simp only [arm,show ¬ i<J by omega,false_and,if_false]
    rfl
  rw [armMean,e,tail_weight hp (by omega) hi]

theorem arm_increase {p H J i : Nat} (hp : 0 < p) {f : Table} {s : Rat} (v : slopeBound f s)
    (K a z y : Nat) (hi : i < H+1) :
    armMean p hp H f s J K i a (z+y) ≤
      armMean p hp H f s J K i a z + powW p (i+1)*(s*(y:Rat)) := by
  rw [armMean,armMean,←tail_weight (H:=H) hp (by omega) hi]
  have b := weighted_le (hp:=hp) (H:=H) (f:=arm f s J K i a (z+y))
    (g:=fun k => arm f s J K i a z k + if i+1 ≤ k then s*(y:Rat) else 0)
    (by
      intro k lo _
      simp only [arm]
      by_cases h : i < k
      · simp only [if_pos h,if_pos (show i+1 ≤ k from h)]
        split
        · exact draw_lip v _ _ _ lo
        rw [Rat.natCast_add,Rat.mul_add];exact Rat.le_refl
      simp only [if_neg h,if_neg (show ¬i+1≤k from h)]
      grind only)
  unfold weighted at *
  rw [mean_add,Rat.mul_add] at b;exact b

theorem arm_sum {f : Table} {s : Rat} (v : Vex f) (l : slopeBound f s)
    (a : Nat) (x : Nat → Nat) (J K : Nat) {k m : Nat} (lo : 0 < k) (hi : k ≤ m) :
    f (a+count x k) - f a ≤ tally (fun i => arm f s J K i a (x i) k) m := by
  rw [tally_after hi (fun i le => by rw [arm,if_neg (by omega : ¬i<k)])]
  apply Rat.le_trans (draw_total v a x lo)
  apply tally_mono
  intro i h
  rw [arm,if_pos h]
  split
  · exact Rat.le_refl
  exact draw_cap l _ _ lo

def changeMean (p : Nat) (hp : 0 < p) (H : Nat) (f : Table) (a : Nat) (x : Nat → Nat) :=
  weighted p hp H (fun k => f (a + count x k) - f a)

theorem sum_bound {p H J : Nat} (hp : 0 < p) {f : Table} {s : Rat} (v : Vex f)
    (l : slopeBound f s) (a : Nat) (x : Nat → Nat) (K : Nat) (low : J ≤ H+1) :
    changeMean p hp H f a x ≤
      tally (fun i => armMean p hp H f s J K i a (x i)) J +
      tally (fun i => powW p (J+i+1)*(s*(x (J+i):Rat))) (H+1-J) := by
  have b := weighted_le (hp:=hp) (H:=H) (f:=fun k => f (a+count x k)-f a)
    (g:=fun k => tally (fun i => arm f s J K i a (x i) k) (H+1))
    (fun _ lo hi => arm_sum v l a x J K lo hi)
  rw [weight_sum p hp H (fun i => arm f s J K i a (x i))] at b
  have e : tally (fun i => armMean p hp H f s J K i a (x i)) (H+1) =
      tally (fun i => armMean p hp H f s J K i a (x i)) J +
      tally (fun i => armMean p hp H f s J K (J+i) a (x (J+i))) (H+1-J) := by
    rw [←split_tally,Nat.add_sub_of_le low]
  apply Rat.le_trans b
  rw [show tally (fun i => weighted p hp H (arm f s J K i a (x i))) (H+1) = _ from e]
  apply Rat.add_le_add_left.mpr
  apply tally_mono
  intro i h
  rw [late_arm hp f s K a _ (by omega : J ≤ J+i) (by omega : J+i < H+1)]
  exact Rat.le_refl

#print axioms sum_bound
end Seven.Prices
