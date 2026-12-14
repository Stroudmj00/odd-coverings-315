import Pure

/-! Exact scalar identity for the transported diagonal, and monotone
comparison of the two numerical inputs that the checker uses. -/
namespace Seven.Convex
open Tower Mix
set_option maxHeartbeats 1100000

def nextAt (p t i : Nat) (a b : Rat) : Rat :=
  a + qrate p t i*(b-a) + tax p t i

def look (x : Law Nat) (f : Table) (m : Nat) :=
  mean (fun k => f ((k+1)*m)) x

theorem width_look (x : Law Nat) (f : Table) (m : Nat) :
    wide x f m = look x f m - f m := by rw [wide,look];unfold width;rw [mean_sub,const_mean]

theorem Fit.next_mono {p t : Nat} (fit : Fit p t) {i : Nat} (hi : 1 ≤ i)
    {a a' b b' : Rat} (l : a ≤ a') (r : b ≤ b') :
    nextAt p t i a b ≤ nextAt p t i a' b' := by
  have u := Rat.mul_le_mul_of_nonneg_left l (sub_nn (fit.rate.cap _ hi))
  have v := Rat.mul_le_mul_of_nonneg_left r (fit.rate.pos _ hi)
  unfold nextAt; grind only

theorem Fit.permit {p t : Nat} (fit : Fit p t) {x : Law Nat} {f : Table}
    (v : Vex f) {z : Rat} (h : look x f t ≤ z) (b : qrate p t t * z ≤ 1) :
    Permit p t (wide x f) := by
  have nn := v.nn t
  apply Rat.le_trans _ b
  apply Rat.mul_le_mul_of_nonneg_left _ (fit.rate.pos _ fit.pos)
  rw [width_look]; grind only

theorem exact_step {p t b H : Nat} {xs : Family} (need : Needed (b*p) H xs)
    (hp : Prime p) (fit : Fit p t) (safe : Permit p t (wide
      (sample p (Nat.zero_lt_of_lt hp.1) H) (diag xs))) :
    let x := sample p (Nat.zero_lt_of_lt hp.1) H
    let h := pureCharge p t (wide x (diag xs))
    let ys := transport p fit.rate x xs
    ∃ zs, Needed b H (zs++ys) ∧
      (∀ n, lead zs n = mean (fun d => h (n d)) (pureLaw p (Nat.zero_lt_of_lt hp.1) H)) ∧
      (∀ i, 1 ≤ i → diag (zs++ys) i =
        nextAt p t i (diag xs i) (look x (diag xs) i)) := by
  obtain ⟨zs,u,z⟩ := discounted need hp fit safe
  refine ⟨zs,u,z,?_⟩
  let pp := Nat.zero_lt_of_lt hp.1
  let x := sample p pp H
  let h := pureCharge p t (wide x (diag xs))
  let y := transport p fit.rate x xs
  intro i hi
  have a : diag zs i = h i :=
    (z (flat i)).trans (const_mean (pureLaw p pp H) (h i))
  have c : diag (zs++y) i = diag zs i + diag y i := cost_cat (flat i) _ _
  have d := via_flat p fit.rate x xs hi
  change diag (zs++y) i = nextAt p t i (diag xs i) (look x (diag xs) i)
  rw [c,a,nextAt,←width_look]
  unfold h y pureCharge
  grind only

theorem next_exists {p t b H : Nat} {xs : Family} (need : Needed (b*p) H xs)
    (hp : Prime p) (fit : Fit p t) (safe : Permit p t (wide
      (sample p (Nat.zero_lt_of_lt hp.1) H) (diag xs))) :
    ∃ zs, Needed b H zs ∧ ∀ i, 1 ≤ i → diag zs i =
        nextAt p t i (diag xs i) (look (sample p (Nat.zero_lt_of_lt hp.1) H) (diag xs) i) := by
  obtain ⟨zs,u,_,v⟩ := exact_step need hp fit safe
  exact ⟨_,u,v⟩

#print axioms exact_step
end Seven.Convex
