import Cubic
import HighData

/-! The two finite tests imply a uniform result at the first retained
prime. The same table is valid at every height H. -/
namespace Seven.Grid
open Convex Tower
set_option maxHeartbeats 1200000

theorem coarse_hi (z n : Nat) :
    (S:Rat)*((z:Rat)/(bigS:Rat)*(n:Rat)^3) ≤ (ceil (S*z*n^3) bigS:Rat) := by
  apply to_ceil (by decide)
  have h := big_pos
  rw [move_mul _ (S:Rat),←Rat.mul_assoc (bigS:Rat),
    Rat.mul_comm (bigS:Rat),Rat.div_mul_cancel (by grind only),
    Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_pow,Rat.mul_assoc]
  exact Rat.le_refl

theorem Cube.begin_grid {g : Mesh} {z : Nat} (c : Cube g.top z) :
    Checked g.top g (coarse g z) := by
  intro H b h scr
  obtain ⟨F,s,cap⟩ := c H b h scr
  obtain ⟨xs,need,e⟩ := scalarize s
  have u (n) (lo : 1 ≤ n) : (S:Rat)*diag xs n ≤
      (S:Rat)*((z:Rat)/(bigS:Rat)*(n:Rat)^3) := by
    apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt pos)
    apply Rat.le_of_mul_le_mul_left _ Far.unitpos
    rw [e,←Rat.mul_assoc]
    exact cap _ lo
  refine ⟨xs,need,diag_vex xs,?_,?_⟩
  · intro i hi
    rw [coarse,get_pack _ _ _ hi]
    exact Rat.le_trans (u _ (g.place i).1) (coarse_hi _ _)
  · intro n le
    have a := Rat.mul_le_mul_of_nonneg_left (u n (Nat.le_trans g.positive le))
      (Rat.natCast_nonneg (a:=g.top^3))
    have x := Rat.mul_le_mul_of_nonneg_right (coarse_hi z g.top) (Rat.natCast_nonneg (a:=n^3))
    rw [coarse,get_pack _ _ _ (Nat.le_refl _),g.high]
    rw [Rat.natCast_pow] at a x
    rw [Rat.natCast_pow,Rat.natCast_pow]
    exact Rat.le_trans a (Rat.le_trans (by
      rw [show ∀ d A b : Rat, d*(A*b)=(A*d)*b from fun _ _ _ => by grind only] <;> grind only) x)

theorem Holds.trans {g : Mesh} {u v : Row} {f : Table}
    (h : Holds g u f) (test : boundedBy g u v = true) : Holds g v f := by
  have le (i : Nat) (hi : i ≤ g.last) : (atN u i:Rat) ≤ (atN v i:Rat) :=
    Rat.natCast_le_natCast.mpr (of_decide_eq_true
      (List.all_eq_true.mp test _ (List.mem_range.mpr (by omega : i < g.last+1))))
  exact ⟨h.vex,fun i hi => Rat.le_trans (h.knots _ hi) (le i hi),fun n hn =>
    Rat.le_trans (h.above n hn) (Rat.mul_le_mul_of_nonneg_right
      (le _ (Nat.le_refl _)) Rat.natCast_nonneg)⟩

def checkJoin (r : Option Row) (f : Row → Option Row) (c : Row) :=
  match r.bind f with | none => false | some row => boundedBy thick row c

def runThin := sweep thin threshold depth 10000 (1048576-10000) (coarse thin targetC)
def runThick (u : Row) := sweep thick threshold depth 211 (10000-211) (recast thin thick u)

theorem join_checked (r : Option Row) (f : Row → Option Row)
    (a : ∀ u, r = some u → Checked 10000 thin u)
    (b : ∀ u v, Checked 10000 thin u → f u = some v → Checked 211 thick v)
    (test : checkJoin r f caps = true) :
    Checked 211 thick caps := by
  unfold checkJoin at test
  cases e : r.bind f with
  | none => rw [e] at test; contradiction
  | some v =>
    rw [e] at test
    obtain ⟨u,hr,hf⟩ := Option.bind_eq_some_iff.mp e
    intro H base posH scr
    obtain ⟨xs,need,hi⟩ := b u v (a u hr) hf H base posH scr
    exact ⟨xs,need,hi.trans test⟩

attribute [local irreducible] sweep cubicScan

theorem high_ok (c : cubicScan 1048576 (outer - 1048576) startC ≤ targetC)
    (check : checkJoin runThin runThick caps = true) : Checked 211 thick caps := by
  have start : Checked 1048576 thin (coarse thin targetC) :=
    Cube.begin_grid (g:=thin) ((scan_ok (lo:=1048576) (n:=outer-1048576)
      (by decide) (show Cube (1048576 + (outer - 1048576)) startC from start_cube)).weaken c)
  exact join_checked runThin runThick
    (fun u => sweep_ok thin threshold depth 10000 (1048576-10000) (coarse thin targetC) u start)
    (fun u v a => sweep_ok thick threshold depth 211 (10000-211) (recast thin thick u) v
      (a.recast (g':=thick) (by decide))) check

#print axioms high_ok
end Seven.Grid
