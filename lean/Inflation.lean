import Scalar
import Catalogue

namespace Seven.Convex
open Tower Nesting
set_option maxHeartbeats 1000000

theorem prolong_add {a b f : Table} (h : ∀ i, a i + b i = f i) (N i : Nat) :
    prolong N a i + prolong N b i = prolong N f i := by
  unfold prolong
  split
  · exact h _
  have z := h N
  split
  · grind only
  · have s := h (N-1)
    have r := h (N-1+1)
    unfold delta
    grind only

theorem inflate (N : Nat) (xs : Family) {W : Table} (w : Shape N W)
    (cap : Under N (diag xs) W) :
    ∃ ys : Family,
      (∀ n : Counts, (∀ d, n d ≤ N) → cost n xs ≤ cost n ys) ∧
      ∀ i, diag ys i = prolong N W i := by
  induction xs generalizing W with
  | nil =>
    refine ⟨[⟨2,prolong N W,w.prolonged⟩],fun n _ => cost_nonneg _ n,?_⟩
    intro i
    simp only [diag,cost,flat,Rat.add_zero]
  | cons x xs ih =>
    obtain ⟨a,b,sa,sb,fa,fb,e⟩ := divide w (x.vex N) (diag_vex xs N) cap
    obtain ⟨ys,v,d⟩ := ih sb fb
    refine ⟨⟨x.d,prolong N a,sa.prolonged⟩::ys,?_,?_⟩
    · intro n small
      change x.f (n x.d) + cost n xs ≤ prolong N a (n x.d) + cost n ys
      rw [before (small _)]
      exact Rat.le_trans (Rat.add_le_add_right.mpr (fa _ (small _))) (Rat.add_le_add_left.mpr (v n small))
    · intro i
      change prolong N a i + diag ys i = _
      rw [d,prolong_add e]

def Needed (b H : Nat) (xs : Family) : Prop := ∀ R, Allowed b H R → Covers R →
  ∀ n, below (counts R) n → below Branches.one n → 1 ≤ cost n xs

def limit (H : Nat) := (Slots.catalogue H).length + 1

theorem clip {b H N : Nat} {F : Price}
    (good : Good F) (big : limit H ≤ N)
    (small : ∀ R, Allowed b H R → Covers R →
      ∀ n, below (counts R) n → below Branches.one n → (∀ d, n d ≤ N) → 1 ≤ F n) :
    ∀ R, Allowed b H R → Covers R →
      ∀ n, below (counts R) n → below Branches.one n → 1 ≤ F n := by
  intro R ok hc n le ones
  let m := padCounts (counts (Slots.reduced H R))
  have d : below m n := fun i =>
    Nat.max_le.mpr ⟨ones i,Nat.le_trans (Slots.reduce_counts H R i) (le i)⟩
  have bdd (i : Nat) : m i ≤ N := by
    have r : counts (Slots.reduced H R) i ≤ (Slots.reduced H R).length := List.countP_le_length
    have e : (Slots.reduced H R).length ≤ (Slots.catalogue H).length := List.length_filter_le _ _
    unfold limit at big
    change max 1 (counts _ _) ≤ N
    omega
  have z := small _ (Slots.reduce_allowed ok) (Slots.reduce_cover ok hc) m
    (fun _ => Nat.le_max_right _ _) (fun _ => Nat.le_max_left _ _) bdd
  exact Rat.le_trans z (monotone good d)

theorem Needed.inflate {b H N : Nat} {xs : Family} (need : Needed b H xs)
    (big : limit H ≤ N) {W : Table} (w : Shape N W) (cap : Under N (diag xs) W) :
    ∃ ys, Needed b H ys ∧ ∀ i, diag ys i = prolong N W i := by
  obtain ⟨ys,v,d⟩ := Seven.Convex.inflate N xs w cap
  refine ⟨ys,?_,d⟩
  exact clip (cost_good ys) big (fun R ok hc n le ones sm =>
    Rat.le_trans (need _ ok hc n le ones) (v _ sm))

def priced (xs : Family) : Price := fun n => unit * cost n xs

theorem priced_good (xs : Family) : Good (priced xs) := by
  have g := cost_good xs
  have u := Rat.le_of_lt Far.unitpos
  constructor
  · intro a v
    have z := Rat.mul_nonneg u (g.inc a v)
    unfold gain priced at *; grind only
  · intro a b v le
    have z := Rat.mul_le_mul_of_nonneg_left (g.diff a b v le) u
    unfold gain priced at *; grind only

theorem Needed.adequate {b H : Nat} {xs : Family} (h : Needed b H xs) :
    Adequate b H (priced xs) := by
  intro R ok hc n le ones
  have z := Rat.mul_le_mul_of_nonneg_left (h R ok hc n le ones) (Rat.le_of_lt Far.unitpos)
  rw [Rat.mul_one] at z
  exact z

/-- Every finite interval can be used. The modulus bound H is independent
of the chosen interval. -/
def Offered (b H : Nat) (V : Table) :=
  ∀ N : Nat, ∃ xs, Needed b H xs ∧ Under N (diag xs) V

theorem Offered.exact {b H : Nat} {V : Table} (e : Offered b H V)
    {N : Nat} (big : limit H ≤ N) (v : Shape N V) :
    ∃ xs, Needed b H xs ∧ ∀ i ≤ N, diag xs i = V i := by
  obtain ⟨ys,need,bnd⟩ := e N
  obtain ⟨xs,h,eq⟩ := need.inflate big v bnd
  exact ⟨xs,h,fun i hi => (eq i).trans (before hi V)⟩

#print axioms Needed.inflate
end Seven.Convex
