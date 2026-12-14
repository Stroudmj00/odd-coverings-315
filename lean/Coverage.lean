import Envelope
namespace Seven.Grid
open Tower Convex Mix Pieces Prices
set_option maxHeartbeats 1800000

theorem fixed_bound {n : Nat} (hn : 1 ≤ n) (B : Nat) (us : List Row) :
    B+fullN n us ≤ (B+sumRate us)*n^3 := by
  rw [Nat.add_mul]
  have e := cube_le hn
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.le_trans hn e))
    (Nat.le_trans (full_linear us n) (Nat.mul_le_mul_left _ e))

theorem bound_diagonal {B : Nat} {us : List Row} {w : Reserve} {F R : Price}
    (a : Exact us F) (r : Shield w R) (q : quota w us B = true)
    (n : Nat) (hn : 0 < n) :
    unit * line (put B (total F R)) n ≤ (Diagonal.upper11 n:Rat) := by
  simp only [quota,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at q
  apply Rat.le_of_mul_le_mul_left _ pos
  rw [move_mul (S:Rat) unit]
  change unit*((S:Rat)*(scaled B+(line F n+line R n))) ≤ _
  rw [Rat.mul_add,scale_eq,Rat.mul_add (S:Rat),a.line,←full_val]
  by_cases h : n ≤ 160
  · have t := q.2 (n-1) (by omega)
    rw [Nat.sub_add_cancel hn] at t
    rw [r.small n (Nat.le_trans h q.1.2),gift_val,unit,←Rat.natCast_add,←Rat.natCast_add,
      ←Rat.natCast_mul,←Rat.natCast_mul,←Nat.add_assoc]
    exact Rat.natCast_le_natCast.mpr t
  have bound := Nat.le_trans (fixed_bound hn B us) (Nat.mul_le_mul_right (n^3) q.1.1)
  have b := Rat.natCast_le_natCast.mpr bound
  rw [Rat.natCast_add] at b
  rw [←Rat.add_assoc]
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans (Rat.add_le_add_right.mpr b) (Rat.add_le_add_left.mpr (r.large n hn)))
      (Rat.le_of_lt Far.unitpos))
  rw [unit,←Rat.natCast_add,←Rat.natCast_mul,←Rat.natCast_mul,Diagonal.upper11,
    if_neg h,←Nat.add_mul,←Nat.mul_assoc,←Nat.mul_assoc]
  exact Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right _ (by decide +kernel))

attribute [local irreducible] base11 list11 reserve residual2

theorem price_ready (ok : Confirmed) {H : Nat} (big : 32 ≤ H) :
    ∃ F R, Exact list11 F ∧ Realized R ∧ Shield reserve R ∧
      Meets 210 H (put base11 (total F R)) := by
  obtain ⟨R,p,e⟩ := secured ok big
  obtain ⟨T,⟨r,F,f,v⟩,s⟩ := protect p e (caps_valid ok).1
  exact ⟨F,T,f,r,s,v⟩

theorem priced_family (ok : Confirmed) (H : Nat) :
    ∃ xs, Needed 210 H xs ∧ ∀ m : Nat, 0 < m → unit*diag xs m ≤ (Diagonal.upper11 m:Rat) := by
  obtain ⟨F,R,f,r,s,v⟩ := price_ready ok (H:=H+32) (by omega)
  obtain ⟨xs,h⟩ := put_real base11 (f.real.sum r)
  refine ⟨xs,?_,?_⟩
  · change Meets 210 H (lead xs)
    rw [h]
    intro D a
    apply v
    intro d m
    obtain ⟨b,z,c⟩ := a d m
    exact ⟨b,Nat.le_trans z (Nat.le_add_right _ _),c⟩
  intro m posM
  change _ * line (lead xs) m ≤ _
  rw [h]
  exact bound_diagonal f s (caps_valid ok).2 m posM

#print axioms priced_family
end Seven.Grid
