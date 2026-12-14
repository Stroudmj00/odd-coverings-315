import GridCode
import Projection

/-! Integer, outward-rounded enclosures at knots. The intervals between
knots use convexity. A bad search hint can only select the coarse bound. -/
namespace Seven.Grid
open Convex
set_option maxHeartbeats 1200000

theorem ceiled (n d : Nat) (hd : 0 < d) :
    (n:Rat) ≤ (d:Rat)*(ceil n d:Rat) := by
  rw [← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Diagonal.ceil_spec n d hd)

theorem to_ceil {x : Rat} {a d : Nat} (hd : 0 < d) (b : (d:Rat)*x ≤ (a:Rat)) :
    x ≤ (ceil a d:Rat) :=
  Rat.le_of_mul_le_mul_left (Rat.le_trans b (ceiled a d hd)) (Rat.natCast_pos.mpr hd)

theorem cast_sub {i j : Nat} (h : i ≤ j) :
    ((j-i:Nat):Rat) = (j:Rat)-(i:Rat) := by
  have z := Rat.natCast_add (j-i) i
  rw [Nat.sub_add_cancel h] at z
  grind only

theorem pos : 0 < (S:Rat) := by decide +kernel

theorem chord {v : Table} (g : Vex v) {a b x l r : Nat} (lo : a ≤ x) (hi : x ≤ b) (lt : a < b)
    (u : (S:Rat)*v a ≤ (l:Rat)) (w : (S:Rat)*v b ≤ (r:Rat)) :
    (S:Rat)*v x ≤ (ceil ((b-x)*l+(x-a)*r) (b-a):Rat) := by
  have n := Rat.natCast_le_natCast.mpr lo
  have m := Rat.natCast_le_natCast.mpr hi
  have h := Rat.mul_le_mul_of_nonneg_left (g.support x a) (Rat.le_of_lt pos)
  have j := Rat.mul_le_mul_of_nonneg_left (g.support x b) (Rat.le_of_lt pos)
  have p := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h u) (sub_nn m)
  have q := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans j w) (sub_nn n)
  apply to_ceil (by omega)
  rw [cast_sub (Nat.le_of_lt lt),Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul,
    cast_sub lo,cast_sub hi]
  grind only

namespace Mesh

theorem positive (g : Mesh) : 0 < g.top := Nat.mul_pos g.large (Nat.pow_pos (by decide))

theorem place (g : Mesh) (i : Nat) : 1 ≤ g.spot i ∧ g.spot i ≤ g.top := by
  have := g.positive
  rw [spot];split
  · exact ⟨this,Nat.le_refl _⟩
  · exact ⟨Nat.le_min.mpr ⟨this,Nat.le_max_left _ _⟩,Nat.min_le_left _ _⟩

theorem high (g : Mesh) : g.spot g.last = g.top := by rw [spot,if_pos (Nat.le_refl _)]

end Mesh

theorem get_pack (g : Mesh) (f : Nat → Nat) (i : Nat) (hi : i ≤ g.last) :
    atN (pack g f) i = f (g.spot i) := by
  have b : i < (pack g f).size := by simp only [pack,Array.size_ofFn];omega
  rw [atN,Array.getElem?_eq_getElem b]
  simp [pack]

structure Holds (g : Mesh) (u : Row) (v : Table) : Prop where
  vex : Vex v
  knots : ∀ i, i ≤ g.last → (S:Rat)*v (g.spot i) ≤ (atN u i:Rat)
  above : ∀ n : Nat, g.top ≤ n →
    ((g.top^3:Nat):Rat)*((S:Rat)*v n) ≤ (atN u g.last:Rat)*((n^3:Nat):Rat)

theorem Holds.high {g : Mesh} {u : Row} {v : Table} (h : Holds g u v) :
    (S:Rat)*v g.top ≤ (atN u g.last:Rat) := g.high ▸ h.knots _ (Nat.le_refl _)

theorem Holds.query_bound {g : Mesh} {u : Row} {v : Table} (h : Holds g u v) (n : Nat) :
    (S:Rat)*v n ≤ (query g u n:Rat) := by
  rw [query]
  split
  · next le =>
    apply to_ceil (Nat.pow_pos g.positive)
    rw [Rat.natCast_mul];exact h.above n le
  · next lt =>
    dsimp only
    split
    · next d =>
      have z := h.knots _ d.1
      rw [d.2] at z;exact z
    · split
      · next t =>
        exact chord h.vex (Nat.le_of_lt t.2.1) (Nat.le_of_lt t.2.2)
          (Nat.lt_trans t.2.1 t.2.2) (h.knots _ (by omega)) (h.knots _ t.1)
      · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (h.vex.mono (by omega)) (Rat.le_of_lt pos))
          h.high

#print axioms Holds.query_bound
end Seven.Grid
