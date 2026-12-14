import Fares

/-! Restore one common hinge out of the unused part of a price.
The weights on its labels are part of the existence proof. -/
namespace Seven.Pieces
open Convex Tower Mix Grid
set_option maxHeartbeats 1200000

theorem across_zero (w : Law Nat) (j : Nat) (n : Counts) :
    across (ray j 0) w n = 0 := by
  simp only [across,ray,Rat.zero_mul,const_mean]

theorem join_ray (j : Nat) (u v : Law Nat) {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ w : Law Nat, across (ray j (a+b)) w = total (across (ray j a) u) (across (ray j b) v) := by
  by_cases z : a+b=0
  · have s : a=0 := by grind only
    have t : b=0 := by grind only
    refine ⟨u,?_⟩
    rw [z,s,t];funext n;unfold total;rw [across_zero,across_zero,Rat.add_zero]
  have c : 0 < a+b := by grind only
  let x := (a+b)⁻¹
  have q := Rat.le_of_lt (Rat.inv_pos.mpr c)
  have e : x*(a+b)=1 := Rat.inv_mul_cancel _ z
  refine ⟨.mix (x*a) (x*b) (Rat.mul_nonneg q ha) (Rat.mul_nonneg q hb)
    (by rw [←Rat.mul_add,e]) u v,?_⟩
  funext n
  simp only [across,total,mean,ray,left]
  rw [←Rat.mul_assoc,←Rat.mul_assoc,show x*a*(a+b)=a by
    rw [Rat.mul_comm x, Rat.mul_assoc,e,Rat.mul_one],
    show x*b*(a+b)=b by rw [Rat.mul_comm x,Rat.mul_assoc,e,Rat.mul_one]]

theorem detach (xs : Family) (j : Nat) {z : Rat} (nn : 0 ≤ z) (le : z ≤ bend (diag xs) j) :
    ∃ w R, Realized R ∧ lead xs = total (across (ray j z) w) R := by
  induction xs generalizing z with
  | nil =>
    have c : z = 0 := by
      simp only [bend,delta,diag,cost] at le;grind only
    refine ⟨.point 2,lead [],⟨[],rfl⟩,?_⟩
    rw [c];funext n;rw [total,across_zero,Rat.zero_add]
  | cons a xs ih =>
    have t : bend (diag (a::xs)) j = bend a.f j + bend (diag xs) j :=
      bend_plus a.f (diag xs) j
    rw [t] at le
    have h := bend_under a.vex j
    have g := bend_under (diag_vex xs) j
    let d := if z ≤ bend a.f j then z else bend a.f j
    have parts : 0 ≤ d ∧ d ≤ bend a.f j ∧ 0 ≤ z-d ∧ z-d ≤ bend (diag xs) j := by
      unfold d;split <;> grind only
    obtain ⟨w,R,v,r⟩ := ih parts.2.2.1 parts.2.2.2
    obtain ⟨y,e⟩ := join_ray j (.point a.d) w parts.1 parts.2.2.1
    rw [show d+(z-d)=z by grind only] at e
    let b : Atom := ⟨a.d,fun i => a.f i-ray j d i,subtract_ray a.vex parts.2.1⟩
    refine ⟨y,total (lead [b]) R,(show Realized (lead [b]) from ⟨[b],rfl⟩).sum v,?_⟩
    rw [e];funext n
    change a.f (n a.d) + lead xs n =
      ray j d (n a.d) + across (ray j (z-d)) w n + (a.f (n a.d)-ray j d (n a.d)+0+R n)
    rw [r,total];grind only

theorem recover {F : Price} {us : List Vec} {N j z : Nat} (h : Kept us F) (idx : j < N)
    (le : scaled (coeff us j + z) ≤ bend (line F) j ∨ z = 0) :
    Kept (spike N j z::us) F := by
  obtain ⟨R,G,v,k,e,u⟩ := Packed.split h
  have b : scaled z ≤ bend (line R) j := by
    rcases le with c|c
    · rw [e,bend_sum,u,coeff_eq,scaled_add] at c;grind only
    rw [c,scaled_zero];exact bend_under v.line_vex _
  obtain ⟨xs,rfl⟩ := v
  obtain ⟨w,T,r,t⟩ := detach xs j (scaled_nonneg z) b
  rw [e,t,←assoc,comm G,assoc]
  unfold Kept;rw [List.map_cons,spike_fare idx]
  exact .cons w (ray_vex j (scaled_nonneg z)) (k.more r)

#print axioms recover
end Seven.Pieces
