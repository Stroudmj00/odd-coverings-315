import Combined

namespace Seven.Five
open Convex Mix Prices Tower Grid Pieces Check
set_option maxHeartbeats 1500000

noncomputable section

abbrev Labels := Nat → Marks

namespace Patch
variable {M : Nat} (A : Patch M) (R : Labels)

def vector (i : Cell) (w : Nat × Nat) : Counts :=
  fun d => allHits A.frame (R d) M i w.1 w.2

def seen : Measure Counts where
  value f := weigh A.field.l (fun i => (A.site i).total (fun w => f (A.vector R i w)))
  add f g := by simp only [Measure.add]
  left c f := by simp only [Measure.left]
  mono h := (weigh _).mono fun i => (A.site i).total.mono fun _ => h _

def volume := (weigh A.field.l).mass

theorem volume_nn : 0 ≤ A.volume := (weigh _).pos

theorem seen_mass : (A.seen R).mass=weigh A.field.l A.field.area := by
  change weigh A.field.l (fun i => (A.site i).total.mass)=_
  simp only [Region.mass]

theorem mass_avg : 1800*(A.seen R).mass=A.field.avg (fun p => (mass p:Rat)) := by
  rw [A.seen_mass,←(weigh _).left]
  simp only [A.field.area_eq]
  rw [A.field.weigh_avg]
  rw [A.field.avg_eq,A.field.avg_eq]
  simp only [weigh_nat]
  rfl

theorem one_row (u : Vec) (d : Nat) (big : 17<M) :
    factor*A.seen R (fun n => fare u (n d)) ≤
    A.field.avg (fun p => (ceilingAt (chart u) p:Rat)) + factor*tails M 17 (fare u)*A.volume := by
  have h := (weigh A.field.l).mono
    (fun i => (A.site i).cell_fee A.frame (R d) u big)
  rw [(weigh _).left,(weigh _).add,(weigh _).const (factor*tails M 17 (fare u))] at h
  exact Rat.le_trans h (Rat.add_le_add_right.mpr (A.field.charge_bound _ _))

theorem averaged_row (u : Vec) (w : Law Nat) (big : 17<M) :
    factor*A.seen R (across (fare u) w) ≤
    A.field.avg (fun p => (ceilingAt (chart u) p:Rat)) + factor*tails M 17 (fare u)*A.volume := by
  unfold across
  rw [(A.seen R).over_mean,←Mix.left]
  apply Rat.le_trans (mean_le (fun d => A.one_row R u d big))
  rw [const_mean];exact Rat.le_refl

theorem residual_row {f : Table} (v : Vex f) (d : Nat) (big : 17<M) :
    A.seen R (fun n => f (n d)) ≤ (stamp M 1 f + tails M 0 f)*A.volume := by
  have h := (weigh A.field.l).mono
    (fun i => (A.site i).rough A.frame (R d) v (by omega))
  rw [(weigh _).const (stamp M 1 f + tails M 0 f)] at h
  exact h

end Patch
end

#print axioms Patch.averaged_row
end Seven.Five
