import Coverage

namespace Seven.Grid
open Tower Convex Mix Pieces Prices
set_option maxHeartbeats 1500000

def entering (f : Table) (N : Nat) :=
  delta f N - (if N=0 then 0 else delta f (N-1))

theorem successive (f : Table) (N i : Nat) :
    prolong (N+1) f i = prolong N f i + entering f N * Anchor.val N i := by
  by_cases e : i ≤ N
  · rw [before (by omega : i ≤ N+1),before e,Anchor.val,Anchor.hinge,Nat.sub_eq_zero_of_le e]
    grind only
  have l : N < i := by omega
  conv => rhs; lhs; rw [prolong,if_neg e]
  rw [entering,Anchor.val,Anchor.hinge,cast_sub (Nat.le_of_lt l)]
  by_cases t : i=N+1
  · rw [t,before (Nat.le_refl _),Rat.natCast_add,show delta f N=f (N+1)-f N by rfl]
    grind only
  rw [prolong,if_neg (by omega : ¬i≤N+1),if_neg (by omega : N+1≠0),
    Nat.add_sub_cancel,Rat.natCast_add,show delta f N=f (N+1)-f N by rfl]
  grind only

theorem atom_built {f : Table} (v : Vex f) (d N : Nat) :
    Built (fun n => prolong N f (n d)) := by
  induction N with
  | zero =>
    have e : (fun n : Counts => prolong 0 f (n d)) = fun _ => f 0 := by
      funext n;rw [prolong];split
      · next h => rw [show n d=0 by omega]
      rw [if_pos rfl,Rat.mul_zero,Rat.add_zero]
    rw [e];exact Built.constant _
  | succ N ih =>
    have s : 0 ≤ entering f N := by
      apply sub_nn
      split
      · exact v.inc N
      exact v.steps (by omega)
    have t := Built.weighted ih N [(d,1)] _ s
    simp only [successive]
    simpa only [hingePrice,dot,Nat.one_mul,Nat.add_zero] using t

def trimmed (N : Nat) : Family → Price
  | [] => zero
  | a::xs => fun n => prolong N a.f (n a.d) + trimmed N xs n

theorem trim_built (N : Nat) (xs : Family) : Built (trimmed N xs) := by
  induction xs with
  | nil => exact .constant 0
  | cons a xs ih => exact sum_built (atom_built a.vex a.d N) ih

theorem trim_le (N : Nat) (xs : Family) (n : Counts) : trimmed N xs n ≤ cost n xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    exact Rat.le_trans (Rat.add_le_add_right.mpr (a.vex.prolonged_le N (n a.d))) (Rat.add_le_add_left.mpr ih)

theorem trim_eq (N : Nat) (xs : Family) (n : Counts) (le : ∀ i, n i ≤ N) :
    trimmed N xs n = cost n xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [trimmed,before (le a.d),ih,cost]

theorem trim_need {b H : Nat} {xs : Family} (v : Needed b H xs) :
    Meets b H (trimmed (limit H) xs) := by
  apply clip (built_good (trim_built _ _)) (Nat.le_refl _)
  intro D ok hc n cap ones sm
  rw [trim_eq _ _ _ sm]
  exact v _ ok hc n cap ones

theorem high_exists (ok : Confirmed) : ∃ book, High book := by
  let xs := fun H => Classical.choose (priced_family ok H)
  have a (H : Nat) : Needed 210 H (xs H) ∧ ∀ n, 0 < n →
      unit*diag (xs H) n ≤ (Diagonal.upper11 n:Rat) := Classical.choose_spec (priced_family ok H)
  let G := fun H => trimmed (limit H) (xs H)
  have u := Rat.le_of_lt Far.unitpos
  refine ⟨fun H n => unit*G H n,fun _ _ => scale_built (trim_built _ _) u,?_,?_,?_⟩
  · intro H _ n
    have nn : 0 ≤ G H n := by
      unfold G
      induction xs H with
      | nil => exact Rat.le_refl
      | cons a xs ih => exact Rat.add_nonneg ((a.vex _).prolonged.nn _) ih
    exact Rat.mul_nonneg u nn
  · intro H _ D t hc n cap ones
    have h := Rat.mul_le_mul_of_nonneg_left (trim_need (a H).1 D t hc n cap ones) u
    rw [Rat.mul_one] at h;exact h
  intro H _ n l
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (trim_le _ _ _) u) ((a H).2 n l)

theorem nine (ok : Confirmed) : Forces 9 := by
  obtain ⟨book,h⟩ := high_exists ok
  exact forcesNine h

#print axioms nine
end Seven.Grid
