import Inflation

namespace Seven.Convex
open Tower Nesting
set_option maxHeartbeats 1200000

def scaleAtom (c : Rat) (h : 0 ≤ c) (a : Atom) : Atom :=
  ⟨a.d,fun i => c*a.f i,a.vex.scale h⟩

def times (c : Rat) (h : 0 ≤ c) (xs : Family) := xs.map (scaleAtom c h)

theorem times_cost {c : Rat} (h : 0 ≤ c) (n : Counts) (xs : Family) :
    cost n (times c h xs) = c*cost n xs := by
  induction xs with
  | nil => exact (Rat.mul_zero _).symm
  | cons a xs ih =>
    change c*a.f (n a.d) + cost n (times c h xs) = c * (a.f (n a.d) + cost n xs)
    rw [ih,Rat.mul_add]

def spread (t z : Nat) (L : Linear) : Family :=
  L.map fun x => ⟨x.1,fun i => (x.2:Rat)*Anchor.val t (z*i),
    (Vex.hinge t z).scale Rat.natCast_nonneg⟩

theorem dot_flat (i : Nat) (L : Linear) : dot (flat i) L = dot (flat 1) L * i := by
  induction L with
  | nil => simp [dot]
  | cons x xs ih => cases x; simp only [dot,ih,flat,Nat.mul_one,Nat.add_mul]

theorem spread_flat (t z i : Nat) (L : Linear) :
    cost (flat i) (spread t z L) = (dot (flat 1) L : Rat) * Anchor.val t (z*i) := by
  induction L with
  | nil => change 0 = 0*_; rw [Rat.zero_mul]
  | cons x xs ih =>
    obtain ⟨d,w⟩ := x
    change (w:Rat)*Anchor.val t (z*i) + cost (flat i) (spread t z xs) =
      ((w*1+dot (flat 1) xs:Nat):Rat)*Anchor.val t (z*i)
    rw [ih,Nat.mul_one,Rat.natCast_add,Rat.add_mul]

def linearLoss (n : Counts) (t z : Nat) : Linear → Nat
  | [] => 0
  | (d,w)::xs => w*(z*n d - t)+linearLoss n t z xs

theorem spread_cast (n : Counts) (t z : Nat) (L : Linear) :
    cost n (spread t z L) = (linearLoss n t z L : Rat) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨d,w⟩ := x
    change (w:Rat)*Anchor.val t (z*n d) + cost n (spread t z xs) = _
    rw [ih,linearLoss,Rat.natCast_add,Rat.natCast_mul]
    rfl

theorem spread_loss (n : Counts) (t z : Nat) (L : Linear) :
    z*dot n L ≤ linearLoss n t z L + dot (flat 1) L * t := by
  induction L with
  | nil => simp [dot]
  | cons x xs ih =>
    obtain ⟨d,w⟩ := x
    have a := Nat.mul_le_mul_left w (show z*n d ≤ z*n d-t+t by omega)
    rw [Nat.mul_add] at a
    rw [dot,dot,linearLoss,flat,Nat.mul_one,Nat.mul_add,Nat.add_mul,Nat.mul_left_comm z w]
    omega

theorem hinge_split (t : Nat) (L : Linear) :
    ∃ xs : Family, (∀ n, hingePrice t L n ≤ cost n xs) ∧
      ∀ i, hingePrice t L (flat i) = diag xs i := by
  let z := dot (flat 1) L
  by_cases h : z=0
  · have zero (n : Counts) : dot n L = 0 := by
      unfold z at h
      clear z
      induction L with
      | nil => rfl
      | cons x xs ih =>
        obtain ⟨d,w⟩ := x
        rw [dot,flat,Nat.mul_one] at h
        rw [dot,show w=0 by omega,Nat.zero_mul,Nat.zero_add,ih (by omega)]
    have e (n : Counts) : hingePrice t L n = 0 := by
      unfold hingePrice Anchor.val Anchor.hinge; rw [zero,Nat.zero_sub]; rfl
    refine ⟨[],fun n => ?_,fun i => e _⟩
    rw [e]; exact Rat.le_refl
  have zp : 0 < (z:Rat) := Rat.natCast_pos.mpr (by omega)
  have zi := Rat.le_of_lt (Rat.inv_pos.mpr zp)
  have nz : (z:Rat) ≠ 0 := by grind only
  refine ⟨times _ zi (spread t z L),?_,?_⟩
  · intro n
    rw [times_cost,spread_cast]
    apply Rat.le_of_mul_le_mul_left _ zp
    rw [←Rat.mul_assoc,Rat.mul_inv_cancel _ nz,Rat.one_mul,hingePrice,Anchor.val,
      ←Rat.natCast_mul]
    apply Rat.natCast_le_natCast.mpr
    rw [Anchor.hinge,Nat.mul_sub]
    have a := spread_loss n t z L
    change z * dot n L ≤ linearLoss n t z L + z*t at a
    omega
  · intro i
    rw [diag,times_cost,spread_flat,hingePrice,dot_flat]
    change Anchor.val t (z*i) = (z:Rat)⁻¹*((z:Rat)*Anchor.val t (z*i))
    rw [←Rat.mul_assoc,Rat.inv_mul_cancel _ nz,Rat.one_mul]

theorem distribute {F : Price} (s : Built F) :
    ∃ xs : Family, (∀ n, F n ≤ F (flat 0) + cost n xs) ∧
      ∀ i, F (flat i) = F (flat 0) + diag xs i := by
  induction s with
  | constant b =>
    refine ⟨[],fun _ => ?_,fun i => ?_⟩
    · rw [cost,Rat.add_zero]; exact Rat.le_refl
    · rw [diag,cost,Rat.add_zero]
  | @weighted F _ t L w hw ih =>
    obtain ⟨xs,le,d⟩ := ih
    obtain ⟨ys,bl,dd⟩ := hinge_split t L
    have zero : hingePrice t L (flat 0) = 0 := by
      rw [hingePrice,dot_flat,Nat.mul_zero,Anchor.val,Anchor.hinge,Nat.zero_sub];rfl
    refine ⟨xs ++ times w hw ys,?_,?_⟩
    · intro n
      dsimp only
      rw [cost_cat,times_cost,zero]
      have a := le n
      have b := Rat.mul_le_mul_of_nonneg_left (bl n) hw
      grind only
    · intro i
      dsimp only
      rw [diag,cost_cat,times_cost,zero,d i,dd i]
      unfold diag; grind only

/-- Convert any finite positive hinge construction to scalar prices with
the very same diagonal. Costs in the new family are normalized to one. -/
theorem scalarize {b H : Nat} {F : Price} (h : Sound b H F) :
    ∃ xs, Needed b H xs ∧ ∀ i, unit*diag xs i = F (flat i) := by
  obtain ⟨xs,big,same⟩ := distribute h.built
  let ys : Family := ⟨2,fun _ => F (flat 0),Vex.const (h.nn _)⟩::xs
  have up := Far.unitpos
  have ui := Rat.le_of_lt (Rat.inv_pos.mpr up)
  have e (n : Counts) : unit * cost n (times _ ui ys) = F (flat 0) + cost n xs := by
    rw [times_cost,←Rat.mul_assoc,Rat.mul_inv_cancel _ (by grind only),Rat.one_mul]
    rfl
  refine ⟨times _ ui ys,?_,fun i => (e _).trans (same i).symm⟩
  intro R ok hc n le ones
  apply Rat.le_of_mul_le_mul_left _ up
  rw [Rat.mul_one,e]
  exact Rat.le_trans (h.need _ ok hc _ le ones) (big n)

theorem start {H j b : Nat} (pos : 0 < H) (hj : 22 ≤ j) (scr : Screen b (2^j)) :
    Offered b H (fun i => (3 / ((2^j:Nat):Rat)^2) * ((max 1 i:Nat):Rat)^3) := by
  obtain ⟨F,s,cap⟩ := Far.exterior pos hj scr
  obtain ⟨xs,need,d⟩ := scalarize s
  intro N
  refine ⟨xs,need,?_⟩
  intro i hi
  apply Rat.le_of_mul_le_mul_left _ Far.unitpos
  rw [d,← Rat.mul_assoc]
  exact Rat.le_trans (monotone (built_good s.built) (show below (flat i) (flat (max 1 i))
    from fun _ => Nat.le_max_right _ _)) (cap _ (by omega))

#print axioms scalarize
#print axioms start
end Seven.Convex
