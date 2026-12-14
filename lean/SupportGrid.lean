import Endpoint

/-! The pure powers take one common price. Each arbitrary marked
exponent receives its geometric share. -/
namespace Seven.Convex
open Tower Nesting Mix
set_option maxHeartbeats 1100000

def pureLaw (p : Nat) (hp : 0 < p) (H : Nat) :=
  Mix.map (fun i => p^i) (sample p hp H)

def Cond (p : Nat) (hp : 0 < p) (H : Nat) (xs : Family)
    (l h : Table) (G : Price) :=
  ∀ n, below Branches.one n → ∀ i, 1 ≤ i → i ≤ p-1 →
    1+l i*(rise p hp H n (lead xs)-loss (p-1) (lead xs n) i) ≤ h i + G n

theorem apply_grid {p b H : Nat} (hp : Prime p) {xs ys : Family} (need : Needed (b*p) H xs)
    {l h : Table} (v : Vex h)
    (lp : ∀ i, 1 ≤ i → i ≤ p-1 → 0 ≤ l i)
    (li : ∀ i, 1 ≤ i → i < p-1 → l i ≤ l (i+1))
    (test : Cond p (Nat.zero_lt_of_lt hp.1) H xs l h (lead ys)) :
    ∃ zs, Needed b H (zs++ys) ∧ ∀ n,
      lead zs n = mean (fun d => h (n d)) (pureLaw p (Nat.zero_lt_of_lt hp.1) H) := by
  let pp := Nat.zero_lt_of_lt hp.1
  obtain ⟨zs,eq⟩ := sampled (pureLaw p pp H) v
  refine ⟨zs,?_,eq⟩
  intro R ok hc n cap ones
  have gn := cost_nonneg ys n
  have x : Vex (fun i => h i + lead ys n) := v.add (Vex.const gn)
  have pr := hp.1
  have a := tilt (by omega : 0 < p-1) (sample p pp H) (fun k => n (p^k))
    (fun k => ones _) (rise_nn pp n (cost_good xs) H) (need.deficit hp ok hc cap ones)
    x lp li (test n ones)
  rw [mean_add,const_mean] at a
  rw [cost_cat,eq,pureLaw,map_mean]
  exact a

theorem cond_mono {p H : Nat} {hp : 0 < p} {xs : Family} {l h : Table}
    {F G : Price} (u : Cond p hp H xs l h F) (le : ∀ n, below Branches.one n → F n ≤ G n) :
    Cond p hp H xs l h G := by
  intro n ones i lo hi
  exact Rat.le_trans (u n ones i lo hi) (Rat.add_le_add_left.mpr (le n ones))

theorem apply_diag {p b H : Nat} (hp : Prime p) {xs ys : Family} (need : Needed (b*p) H xs)
    {l h : Table} (v : Vex h)
    (lp : ∀ i, 1 ≤ i → i ≤ p-1 → 0 ≤ l i)
    (li : ∀ i, 1 ≤ i → i < p-1 → l i ≤ l (i+1))
    (test : Cond p (Nat.zero_lt_of_lt hp.1) H xs l h (lead ys)) :
    ∃ zs, Needed b H (zs++ys) ∧ ∀ i, diag (zs++ys) i = h i + diag ys i := by
  obtain ⟨zs,u,eq⟩ := apply_grid hp need v lp li test
  refine ⟨zs,u,fun i => ?_⟩
  have a : Convex.cost (flat i) zs = h i := (eq (flat i)).trans (const_mean (pureLaw p (Nat.zero_lt_of_lt hp.1) H) (h i))
  rw [diag,cost_cat,a]; rfl

#print axioms apply_grid
end Seven.Convex
