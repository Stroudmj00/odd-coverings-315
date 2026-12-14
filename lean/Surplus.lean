import AllFees

namespace Seven.Five
open Convex Mix Prices Tower Grid Pieces Check
set_option maxHeartbeats 1500000

theorem sweep_implies {us : List Vec} (t : sweepAll (us.map chart)=true) (p : Point) :
    billAt us p + fixup p.l + 1 ≤ hurdle p := by
  simp only [sweepAll,Check.batch,List.all_eq_true,List.mem_finRange,decide_eq_true_eq,
    forall_const] at t
  exact t p.l p.u p.r p.d p.h

theorem fix_eq (l : Layout) : (fixup l:Rat) = factor*allowance*(weigh l).mass := by
  have z : ((S/40000:Nat):Rat)=(S:Rat)*allowance := by decide +kernel
  rw [fixup,Rat.natCast_mul,Rat.natCast_mul,z,factor,weigh_mass]
  grind only

attribute [local irreducible] sum11 reserve list11 tariffs

theorem sweep_avg {us : List Vec} (t : sweepAll (us.map chart)=true) (q : Field) :
    q.avg (fun p => (billAt us p:Rat)) + factor*allowance*(weigh q.l).mass + 1 ≤
    ((S-sum11:Nat):Rat)*q.avg (fun p => (mass p:Rat)) := by
  have h : q.avg (fun p => (billAt us p:Rat)+(fixup q.l:Rat)+1) ≤
      q.avg (fun p => ((S-sum11:Nat):Rat)*(mass p:Rat)) := by
    apply q.at_vertices
    intro p e
    have a := Rat.natCast_le_natCast.mpr (sweep_implies t p)
    rw [hurdle,e,Rat.natCast_add,Rat.natCast_add,Rat.natCast_mul] at a
    exact a
  rw [q.avg.add,q.avg.add,q.avg_fixed,q.avg_fixed,q.avg.left,fix_eq] at h
  exact h

theorem scaled_gap (h : sum11 < S) (x : Rat) :
    ((S-sum11:Nat):Rat)*(1800*x)=factor*(x-scaled sum11*x) := by
  rw [Grid.cast_sub (Nat.le_of_lt h),factor]
  have z := congrArg (fun t : Rat => t*x) (scale_eq sum11)
  dsimp only at z
  grind only

theorem Patch.impossible {M : Nat} (A : Patch M) (R : Labels) (big : 17<M)
    {F T : Price} {us : List Vec} {D : Nat} (x : Exact us F) (y : Late D T)
    (c : sumRate us ≤ 12*S) (d : 226 ≤ D) (s : sum11 < S)
    (t : sweepAll (us.map chart)=true) (v : (A.seen R).mass ≤ A.seen R (put sum11 (total F T))) :
    False := by
  have h := sweep_avg t A.field
  rw [←A.mass_avg R,scaled_gap s] at h
  have z := A.upper_bill R big x y c d
  change (A.seen R).mass ≤ A.seen R (fun n => scaled sum11+total F T n) at v
  rw [(A.seen R).add,(A.seen R).const] at v
  have k := Rat.mul_le_mul_of_nonneg_left v (Rat.le_of_lt factor_pos)
  unfold volume at z
  grind only

#print axioms Patch.impossible
end Seven.Five
