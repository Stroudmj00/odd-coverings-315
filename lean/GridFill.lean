import Lift

namespace Seven.Grid
open Convex Tower
set_option maxHeartbeats 1200000

theorem Holds.raised {g : Mesh} {u : Row} {f : Table} (h : Holds g u f)
    (test : lines g u = true) {i : Nat} (hi : i ≤ g.last) :
    Holds g u (Grid.raised g u i f) := by
  obtain ⟨s,b⟩ := at_line hi test
  have eq (n : Nat) :
      (S:Rat)*(scaled (atN u i)+((n:Rat)-(g.spot i:Rat))*scaled (slope g u i)) =
      (atN u i:Rat)+((n:Rat)-(g.spot i:Rat))*(slope g u i:Rat) := by
    rw [Rat.mul_add,scale_eq,move_mul,scale_eq]
  refine ⟨convex_lift h.vex _ _ _ (scaled_nonneg _),?_,?_⟩
  · intro k hk
    rw [Grid.raised,liftLine]
    split
    · rw [eq];exact b _ hk
    exact h.knots _ hk
  · intro n le
    rw [Grid.raised,liftLine]
    split
    · rw [eq,Rat.natCast_pow,Rat.natCast_pow]
      have q := b _ (Nat.le_refl _)
      rw [g.high] at q
      exact tangent_cube (Rat.natCast_pos.mpr g.positive) Rat.natCast_nonneg
        (Rat.natCast_le_natCast.mpr le) s (by grind only)
    exact h.above n le

theorem Holds.prolong {g : Mesh} {u : Row} {v : Table} (h : Holds g u v) (N : Nat) :
    Holds g u (Convex.prolong N v) := by
  have le (i) := Rat.mul_le_mul_of_nonneg_left (h.vex.prolonged_le N i) (Rat.le_of_lt pos)
  exact ⟨(h.vex N).prolonged, fun j hj => Rat.le_trans (le _) (h.knots _ hj),
    fun n hn => Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (le n) Rat.natCast_nonneg)
      (h.above n hn)⟩

def Lower (g : Mesh) (l : Row) (v : Table) :=
  ∀ i, i ≤ g.last → (atN l i:Rat) ≤ (S:Rat)*v (g.spot i)

theorem fill {g : Mesh} {u : Row} {b H : Nat} (av : Available b H g u)
    (test : lines g u = true) :
    ∃ ys, Needed b H ys ∧ Holds g u (diag ys) ∧ Lower g u (diag ys) := by
  suffices ∀ n, n ≤ g.last+1 →
    ∃ f : Table, Holds g u f ∧ (∀ i, i < n → (atN u i:Rat) ≤ (S:Rat)*f (g.spot i)) ∧
      ∃ xs, Needed b H xs ∧ ∀ i, diag xs i ≤ f i by
    obtain ⟨f,h,l,xs,need,bnd⟩ := this _ (Nat.le_refl _)
    let N := limit H + g.top
    obtain ⟨ys,v,e⟩ := need.inflate (Nat.le_add_right _ g.top) (h.vex N) (fun i _ => bnd i)
    have d : diag ys = Convex.prolong N f := funext e
    refine ⟨ys,v,d ▸ h.prolong N,?_⟩
    intro i hi
    rw [d,before (Nat.le_trans (g.place i).2 (Nat.le_add_left g.top (limit H)))]
    exact l i (Nat.lt_succ_of_le hi)
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨xs,h,v⟩ := av
    exact ⟨_,v,by omega, xs,h,fun _ => Rat.le_refl⟩
  | succ n ih =>
    intro h
    obtain ⟨f,v,l,xs,a,bnd⟩ := ih (by omega)
    refine ⟨_,v.raised test (by omega : n ≤ g.last),?_,xs,a,fun i =>
      Rat.le_trans (bnd _) (left_le f _ _ _ i)⟩
    intro i hi
    by_cases e : i=n
    · subst i
      have z := Rat.mul_le_mul_of_nonneg_left
        (right_le f (g.spot n:Rat) (scaled (atN u n)) (scaled (slope g u n)) (g.spot n))
        (Rat.le_of_lt pos)
      rw [Rat.sub_self,Rat.zero_mul,Rat.add_zero,scale_eq] at z
      exact z
    exact Rat.le_trans (l i (by omega))
      (Rat.mul_le_mul_of_nonneg_left (left_le f _ _ _ _) (Rat.le_of_lt pos))

#print axioms fill
end Seven.Grid
