import Packs

/-! The entry at index j is the coefficient of (m-j-1)₊. -/
namespace Seven.Pieces
open Tower Convex Mix Grid
set_option maxHeartbeats 1150000

def bend (f : Table) (j : Nat) := delta f (j+1)-delta f j

theorem bend_plus (f g : Table) (j : Nat) :
    bend (fun m => f m+g m) j = bend f j + bend g j := by
  unfold bend delta;grind only

theorem bend_sum (F G : Price) (j : Nat) :
    bend (line (total F G)) j = bend (line F) j + bend (line G) j :=
  bend_plus _ _ _

theorem bend_times (f : Table) (x : Rat) (j : Nat) :
    bend (fun i => x*f i) j = x * bend f j := by
  unfold bend delta;grind only

theorem bend_under {f : Table} (v : Vex f) (i : Nat) : 0 ≤ bend f i :=
  sub_nn (v.steps (Nat.le_succ _))

theorem vex_sub {f g : Table} (v : Vex f) (lo : g 0 = 0) (un : g 1 = 0)
    (le : ∀ i, bend g i ≤ bend f i) : Vex (fun i => f i-g i) := by
  have grown (i : Nat) : delta g i ≤ delta f i := by
    induction i with
    | zero => have := v.inc 0;rw [delta,lo,un];grind only
    | succ i ih =>
      have z := le i
      unfold bend at z;grind only
  intro n
  refine ⟨by have := v.nn 0;grind only,?_,?_⟩
  · intro m _
    have a := grown m
    unfold delta at *;grind only
  · intro m _
    have a := le m
    unfold bend delta at *;grind only

def tooth (j : Nat) : Table := fun m => Anchor.val (j+1) m
def ray (j : Nat) (x : Rat) : Table := fun m => x*tooth j m

theorem tooth_step (j m : Nat) : delta (tooth j) m = if j < m then 1 else 0 := by
  unfold delta tooth Anchor.val Anchor.hinge
  split
  · rw [show m+1-(j+1)=m-(j+1)+1 by omega,Rat.natCast_add]
    grind only
  · rw [show m+1-(j+1)=0 by omega, show m-(j+1)=0 by omega,Rat.sub_self]

theorem tooth_bend (j i : Nat) : bend (tooth j) i = if i=j then 1 else 0 := by
  rw [bend,tooth_step,tooth_step]
  split <;> split <;> split <;> first | omega | grind only

theorem ray_bend (j : Nat) (x : Rat) (i : Nat) :
    bend (ray j x) i = if i=j then x else 0 := by
  unfold ray
  rw [bend_times,tooth_bend]
  split <;> grind only

theorem ray_small (j : Nat) (x : Rat) {m : Nat} (le : m ≤ 1) :
    ray j x m = 0 := by
  unfold ray tooth Anchor.val Anchor.hinge
  rw [show m-(j+1)=0 by omega];grind only

theorem ray_vex (j : Nat) {x : Rat} (nn : 0 ≤ x) : Vex (ray j x) := by
  have a : Vex (tooth j) := by
    simpa only [Nat.one_mul,tooth] using Vex.hinge (j+1) 1
  exact a.scale nn

theorem subtract_ray {f : Table} (v : Vex f) {j : Nat} {x : Rat} (le : x ≤ bend f j) :
    Vex (fun i => f i - ray j x i) := by
  apply vex_sub v (ray_small _ _ (by decide)) (ray_small _ _ (by decide))
  intro i
  rw [ray_bend]
  split
  · next e => subst i;exact le
  exact bend_under v _

theorem scaled_add (m n : Nat) : scaled (m+n) = scaled m + scaled n := by
  rw [scaled,scaled,scaled,Rat.natCast_add,Rat.div_def,Rat.div_def,Rat.div_def]
  grind only

theorem scaled_mono {m n : Nat} (le : m ≤ n) : scaled m ≤ scaled n := by
  apply Rat.le_of_mul_le_mul_left _ pos
  rw [scale_eq,scale_eq]
  exact Rat.natCast_le_natCast.mpr le

theorem scaled_zero : scaled 0 = 0 := by rw [scaled,Rat.div_def];grind only

#print axioms subtract_ray
end Seven.Pieces
