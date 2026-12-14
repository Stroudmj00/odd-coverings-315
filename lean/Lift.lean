import HighSweep

/-! Raising a convex family to meet a prescribed grid. A supporting
line at each knot is checked only against integers. -/
namespace Seven.Grid
open Convex Tower
set_option maxHeartbeats 1400000

def liftLine (f : Table) (x y m : Rat) : Table :=
  fun i => if f i < y+((i:Rat)-x)*m then y+((i:Rat)-x)*m else f i

theorem left_le (f : Table) (x y m : Rat) (i : Nat) :
    f i ≤ liftLine f x y m i := by
  rw [liftLine];split
  · next h => exact Rat.le_of_lt h
  exact Rat.le_refl

theorem right_le (f : Table) (x y m : Rat) (i : Nat) :
    y+((i:Rat)-x)*m ≤ liftLine f x y m i := by
  rw [liftLine];split
  · exact Rat.le_refl
  grind only

theorem convex_lift {f : Table} (v : Vex f) (x y m : Rat) (hm : 0 ≤ m) :
    Vex (liftLine f x y m) := by
  intro N
  refine ⟨Rat.le_trans (v.nn _) (left_le _ _ _ _ _),?_,?_⟩
  · intro i _
    apply sub_nn
    have a := left_le f x y m (i+1)
    have b := right_le f x y m (i+1)
    have z := v.mono (Nat.le_succ i)
    rw [Rat.natCast_add] at b
    dsimp only [liftLine] at *
    split <;> split <;> grind only
  · intro i _
    have a := left_le f x y m (i+1+1)
    have b := right_le f x y m (i+1+1)
    have c := left_le f x y m i
    have d := right_le f x y m i
    have z := v.steps (Nat.le_succ i)
    rw [Rat.natCast_add,Rat.natCast_add] at b
    unfold delta at *
    generalize liftLine f x y m (i+1+1) = l at *
    generalize liftLine f x y m i = r at *
    rw [liftLine,Rat.natCast_add]
    split <;> grind only

theorem tangent_cube {K n m u a : Rat}
    (posK : 0 < K) (nn : 0 ≤ u) (le : K ≤ n)
    (step : m*K ≤ 3*u) (bound : a ≤ u+(n-K)*m) :
    K^3*a ≤ u*n^3 := by
  have x := Rat.le_of_lt posK
  have y := sub_nn le
  have b := Rat.mul_le_mul_of_nonneg_left bound (Rat.pow_nonneg (n:=3) x)
  have c := Rat.mul_le_mul_of_nonneg_left step (Rat.mul_nonneg (Rat.pow_nonneg (n:=2) x) y)
  have z := Rat.mul_nonneg (Rat.mul_nonneg nn (Rat.pow_nonneg (n:=2) y))
    (show 0 ≤ n+2*K by grind only)
  grind only

def slope (g : Mesh) (u : Row) (i : Nat) :=
  if g.spot (i-1) < g.spot i then
    ceil (atN u i-atN u (i-1)) (g.spot i-g.spot (i-1))
  else 0

def lines (g : Mesh) (u : Row) : Bool :=
  (List.range (g.last+1)).all fun i =>
    let m := slope g u i
    decide (m*g.top ≤ 3*atN u g.last) &&
    (List.range (g.last+1)).all (fun k =>
      decide (atN u i+g.spot k*m ≤ atN u k+g.spot i*m))

def scaled (n : Nat) : Rat := (n:Rat)/(S:Rat)

theorem scale_eq (n : Nat) : (S:Rat)*scaled n = (n:Rat) := by
  rw [scaled,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt pos)]

theorem scaled_nonneg (n : Nat) : 0 ≤ scaled n := by
  rw [scaled,Rat.div_def]
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos))

def raised (g : Mesh) (u : Row) (i : Nat) (f : Table) :=
  liftLine f (g.spot i:Rat) (scaled (atN u i)) (scaled (slope g u i))

theorem at_line {g : Mesh} {u : Row} {i : Nat} (hi : i ≤ g.last)
    (tested : lines g u = true) :
    ((slope g u i:Rat)*(g.top:Rat) ≤ 3*(atN u g.last:Rat)) ∧
    ∀ k, k ≤ g.last → (atN u i:Rat)+((g.spot k:Rat)-(g.spot i:Rat))*(slope g u i:Rat) ≤
      (atN u k:Rat) := by
  have z := (List.all_eq_true.mp tested i
    (List.mem_range.mpr (Nat.lt_succ_of_le hi)))
  simp only [Bool.and_eq_true] at z
  have m := Rat.natCast_le_natCast.mpr (of_decide_eq_true z.1)
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at m
  refine ⟨m,fun k hk => ?_⟩
  have a := Rat.natCast_le_natCast.mpr (of_decide_eq_true
    (List.all_eq_true.mp z.2 k (List.mem_range.mpr (Nat.lt_succ_of_le hk))))
  rw [Rat.natCast_add,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul] at a
  grind only

#print axioms convex_lift
end Seven.Grid
