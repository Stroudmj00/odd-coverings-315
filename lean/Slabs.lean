import Majorants

namespace Seven.Five
open Convex Mix Prices Tower 
set_option maxHeartbeats 1500000

noncomputable section
namespace Region
variable {M : Nat} {q : Field} {i : Cell} (E : Region M q i) (F : Frame) (P : Marks)

def value (f : Table) := E.total (fun w => f (allHits F P M i w.1 w.2))

def initialTerm (f : Table) :=
  E.x (fun u => ((E.y u).mass - powW 5 1) * f (columnN F P M i u 0))

def jointTerm (f : Table) (r j : Nat) :=
  E.x (fun u => f (columnN F P M i u 0+(r+1)*columnN F P M i u (j+1)))

def slab (f : Table) (r : Nat) := rate M r * tally (E.jointTerm F P f r) (r+1)

theorem y_bounds {f : Table} (v : Vex f) (big : 0 < M) :
    E.value F P f ≤ E.initialTerm F P f + tally (E.slab F P f) M := by
  let a := fun u => columnN F P M i u 0
  let n := fun u j => columnN F P M i u (j+1)
  let z := fun u y j => activeN F P M i u y (j+1)
  have h (u : Nat) := integrated (E.y u) v (a u) (n u) (z u) big
    (fun j => column_pos _ _ _ _ _ _) (fun y j => active_le _ _ _ _ _ _ _)
    (fun j l => active_cap _ _ _ _ l (E.quin u))
  have e := E.x.mono h
  simp only [Measure.add,Measure.over_tally,Measure.left] at e
  exact e

theorem simple_first {f : Table} (v : Vex f) :
    E.initialTerm F P f ≤ stamp M 1 f := by
  have h := column_stamp E.tern v 1 F P 0 i (Nat.le_refl _)
  simp only [Nat.one_mul] at h
  apply Rat.le_trans _ h
  apply E.x.mono
  intro u
  have t := (E.quin u).size
  have b := powW_pos (by decide : 0 < 5) 1
  have p := Rat.mul_le_mul_of_nonneg_right
    (show (E.y u).mass-powW 5 1 ≤ 1 by grind only) (v.nn (columnN F P M i u 0))
  rw [Rat.one_mul] at p;exact p

theorem simple_joint {f : Table} (v : Vex f) (r j : Nat) :
    E.jointTerm F P f r j ≤ 2*stamp M (r+2) f := by
  have h (a b : Nat) : f (a+(r+1)*b) ≤ f ((r+2)*a)+f ((r+2)*b) := by
    rcases Nat.le_total a b with l|l
    · have m := v.mono (show a+(r+1)*b ≤ (r+2)*b by rw [Nat.succ_mul (r+1)];omega)
      have c := v.nn ((r+2)*a);grind only
    have m := v.mono (show a+(r+1)*b ≤ (r+2)*a by
      have := Nat.mul_le_mul_left (r+1) l;rw [Nat.succ_mul (r+1)];omega)
    have c := v.nn ((r+2)*b);grind only
  have e := E.x.mono (fun u => h (columnN F P M i u 0) (columnN F P M i u (j+1)))
  rw [E.x.add] at e
  have a := column_stamp E.tern v (r+2) F P 0 i (Nat.le_refl _)
  have b := column_stamp E.tern v (r+2) F P (j+1) i (Nat.le_refl _)
  unfold jointTerm;grind only

theorem simple_slab {f : Table} (v : Vex f) (r : Nat) :
    E.slab F P f r ≤ 10*powW 5 (r+2)*stamp M (r+2) f := by
  have h := tally_mono (e:=r+1) (fun j _ => E.simple_joint F P v r j)
  rw [tally_const] at h
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h (rate_pos M r))
  have p := Rat.natCast_pos.mpr (Nat.succ_pos r)
  rw [rate,Rat.mul_assoc (rho M r),←Rat.mul_assoc ((r+1:Nat):Rat)⁻¹,
    Rat.inv_mul_cancel _ (Rat.ne_of_gt p),Rat.one_mul,←Rat.mul_assoc]
  have a : rho M r*2 ≤ 10*powW 5 (r+2) := by
    have y := powW_pos (by decide : 0<5) (r+2)
    rw [rho];split <;> grind only
  exact Rat.mul_le_mul_of_nonneg_right a ((stamp M _).nonneg v.nn)

theorem sliced {f : Table} (v : Vex f) (big : 0 < M) {L : Nat} (le : L ≤ M) :
    E.value F P f ≤ E.initialTerm F P f + tally (E.slab F P f) L + tails M L f := by
  have b (n : Nat) (h : n ≤ M) :
      tally (E.slab F P f) n ≤ tally (E.slab F P f) (min n L) +
        tally (fun r => omitted L r * stamp M (r+2) f) n := by
    induction n with
    | zero => simp only [Nat.zero_min,tally,Rat.add_zero];exact Rat.le_refl
    | succ n ih =>
      have y := ih (by omega)
      rw [tally,tally.eq_2 (fun r => omitted L r * stamp M (r+2) f)]
      by_cases a : n<L
      · rw [Nat.min_eq_left a,tally,omitted,if_pos a,Rat.zero_mul]
        rw [Nat.min_eq_left (by omega)] at y
        grind only
      have s := E.simple_slab F P v n
      rw [Nat.min_eq_right (by omega : L ≤ n+1),omitted,if_neg a]
      rw [Nat.min_eq_right (by omega)] at y
      grind only
  have t := b M (Nat.le_refl _)
  rw [Nat.min_eq_right le,←tails_size] at t
  have u := E.y_bounds F P v big
  grind only

theorem rough {f : Table} (v : Vex f) (big : 0 < M) :
    E.value F P f ≤ stamp M 1 f + tails M 0 f := by
  have u := E.sliced F P v big (Nat.zero_le _)
  rw [tally] at u
  have s := E.simple_first F P v
  grind only

end Region
end

#print axioms Region.sliced
end Seven.Five
