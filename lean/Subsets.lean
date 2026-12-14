import Integral

namespace Seven.Five
open Convex Mix Prices Tower 
set_option maxHeartbeats 1500000

variable {α : Type}
namespace Measure

theorem Smaller.trans {x y z : Measure α} (a : x.Smaller y) (b : y.Smaller z) :
    x.Smaller z := fun f h => Rat.le_trans (a f h) (b f h)

theorem Smaller.mass {x y : Measure α} (a : x.Smaller y) : x.mass ≤ y.mass :=
  a _ (fun _ => by decide +kernel)

theorem rescale (x : Measure α) {z : Rat} (h : 0 ≤ z) (le : z ≤ x.mass) :
    ∃ s : Rat, 0 ≤ s ∧ s ≤ 1 ∧ s*x.mass=z := by
  by_cases a : x.mass=0
  · exact ⟨0,Rat.le_refl,by decide +kernel,by grind only⟩
  have b := x.pos
  have u : 0 < x.mass := by grind only
  have e : (x.mass)⁻¹*x.mass=1 := Rat.inv_mul_cancel _ a
  refine ⟨z*(x.mass)⁻¹,Rat.mul_nonneg h (Rat.le_of_lt (Rat.inv_pos.mpr u)),?_,?_⟩
  · apply Rat.le_of_mul_le_mul_right _ u
    rw [Rat.mul_assoc,e,Rat.mul_one,Rat.one_mul];exact le
  rw [Rat.mul_assoc,e,Rat.mul_one]

theorem shrink (x : Measure α) {z : Rat} (h : 0 ≤ z) (le : z ≤ x.mass)
    {P : α → Prop} (p : x.Supported P) :
    ∃ y : Measure α, y.Smaller x ∧ y.mass=z ∧ y.Supported P := by
  obtain ⟨s,a,b,e⟩ := x.rescale h le
  refine ⟨x.times s a,?_,e,?_⟩
  · intro f t
    have q := Rat.mul_le_mul_of_nonneg_right b (x.nonneg t)
    rw [Rat.one_mul] at q;exact q
  exact fun f g v => Rat.mul_le_mul_of_nonneg_left (p f g v) a

theorem trim (x : Measure α) (P : α → Prop) {z : Rat} (h : 0 ≤ z)
    (f : α → Rat) (nn : ∀ i, 0 ≤ f i) (gone : ∀ i, ¬P i → 1 ≤ f i)
    (le : z ≤ x.mass - x f) :
    ∃ y : Measure α, y.Smaller x ∧ y.mass=z ∧ y.Supported P := by
  obtain ⟨y,sm,m,q⟩ := (x.keep P).shrink h (Rat.le_trans le (x.keep_loss P f nn gone))
    (x.keep_supported P)
  exact ⟨y,sm.trans (x.keep_small P),m,q⟩

end Measure

noncomputable def bit (P : Prop) : Nat := by classical exact if P then 1 else 0
noncomputable def ind (P : Prop) : Rat := (bit P:Rat)

theorem bit_eq (P : Prop) [Decidable P] : bit P = if P then 1 else 0 := by
  unfold bit;split <;> simp_all
theorem ind_eq (P : Prop) [Decidable P] : ind P = if P then 1 else 0 := by
  rw [ind,bit_eq];split <;> rfl

theorem bit_one {P : Prop} (a : P) : bit P = 1 := by
  classical
  rw [bit_eq,if_pos a]
theorem bit_zero {P : Prop} (a : ¬P) : bit P = 0 := by
  classical
  rw [bit_eq,if_neg a]

theorem ind_one {P : Prop} (a : P) : ind P = 1 := by rw [ind,bit_one a];rfl
theorem ind_zero {P : Prop} (a : ¬P) : ind P = 0 := by rw [ind,bit_zero a];rfl
theorem ind_pos (P : Prop) : 0 ≤ ind P := Rat.natCast_nonneg
theorem bit_max (P : Prop) : bit P ≤ 1 := by
  classical
  rw [bit_eq];split <;> omega
theorem ind_max (P : Prop) : ind P ≤ 1 := Rat.natCast_le_natCast.mpr (bit_max P)

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  classical
  simp only [ind_eq]
  split <;> split <;> split <;> grind only

theorem ind_le {P Q : Prop} (v : P → Q) : ind P ≤ ind Q := by
  by_cases p : P
  · rw [ind_one p,ind_one (v p)];exact Rat.le_refl
  rw [ind_zero p];exact ind_pos _

#print axioms Measure.trim
end Seven.Five
