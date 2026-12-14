import Viewport

namespace Seven.Five
open Convex Mix Prices Tower Grid Pieces Check
set_option maxHeartbeats 1500000

def billAt (us : List Vec) (p : Point) :=
  bill p ((us.map chart).map (prepare p.l p.u))

theorem bill_succ (u : Vec) (us : List Vec) (p : Point) :
    billAt (u::us) p = ceilingAt (chart u) p + billAt us p := rfl

theorem tariff_major {F : Price} {us : List Vec} (x : Exact us F)
    (c : sumRate us ≤ 12*S) : Major 12 (line F) := by
  intro n hn
  apply Rat.le_of_mul_le_mul_left _ Grid.pos
  rw [x.line,←full_val]
  have l : n ≤ n^3 := Nat.le_self_pow (by decide) n
  have a := Rat.natCast_le_natCast.mpr
    (Nat.le_trans (full_linear us n) (Nat.mul_le_mul c l))
  rw [Rat.natCast_mul,Rat.natCast_mul] at a
  grind only

namespace Patch
variable {M : Nat} (A : Patch M) (R : Labels) (big : 17<M)
include big

theorem tariff_bound {F : Price} {us : List Vec} (x : Exact us F) :
    factor*A.seen R F ≤ A.field.avg (fun p => (billAt us p:Rat)) +
      factor*tails M 17 (line F)*A.volume := by
  induction x with
  | nil =>
    change factor*A.seen R (fun _ => 0) ≤ A.field.avg (fun _ => 0) +
      factor*tails M 17 (fun _ => 0)*A.volume
    simp only [Measure.zero,Rat.mul_zero,Rat.zero_mul,Rat.zero_add];exact Rat.le_refl
  | @cons u us F w h ih =>
    have a := A.averaged_row R u w big
    have e : line (total (across (fare u) w) F)=fun n => fare u n+line F n := by
      change (fun n => line (across (fare u) w) n + _) = _
      rw [across_flat];rfl
    rw [e]
    unfold total
    rw [(A.seen R).add,(tails _ _).add]
    simp only [bill_succ,Rat.natCast_add,A.field.avg.add]
    grind only

theorem late_bound {F : Price} (x : Realized F) :
    A.seen R F ≤ (stamp M 1 (line F) + tails M 0 (line F))*A.volume := by
  obtain ⟨xs,rfl⟩ := x
  induction xs with
  | nil =>
    change A.seen R (fun _ => 0) ≤ (stamp M 1 (fun _ => 0) + tails M 0 (fun _ => 0))*_
    simp only [Measure.zero,Rat.zero_add,Rat.zero_mul];exact Rat.le_refl
  | cons a xs ih =>
    have h := A.residual_row R a.vex a.d big
    have e : line (lead (a::xs))=fun n => a.f n + line (lead xs) n := rfl
    have t : lead (a::xs)=fun n => a.f (n a.d) + lead xs n := rfl
    rw [e,t,(A.seen R).add,(stamp _ _).add,(tails _ _).add]
    grind only

theorem upper_bill {F T : Price} {us : List Vec} {D : Nat}
    (x : Exact us F) (y : Late D T) (c : sumRate us ≤ 12*S) (d : 226 ≤ D) :
    factor*A.seen R (total F T) ≤ A.field.avg (fun p => (billAt us p:Rat)) +
      factor*allowance*A.volume := by
  have a := A.tariff_bound R big x
  have b := Rat.mul_le_mul_of_nonneg_left (A.late_bound R big y.real) (Rat.le_of_lt factor_pos)
  have t := joint_tail (tariff_major x c) y.major (fun n h => y.none n (Nat.le_trans h d))
    (Nat.le_of_lt big)
  have h := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right t A.volume_nn)
    (Rat.le_of_lt factor_pos)
  unfold total
  rw [(A.seen R).add];grind only

end Patch

#print axioms Patch.upper_bill
end Seven.Five
