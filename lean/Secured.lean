import ReserveCode
import ProjectionCap
namespace Seven.Grid
open Tower Convex Mix Pieces Prices
set_option maxHeartbeats 1800000

theorem p13 : plan13.spec.p = 13 := rfl
theorem p11 : plan11.spec.p = 11 := rfl

def Confirmed : Prop :=
  Checked 211 thick caps ∧ lines thick caps = true ∧ stageTest stage inputs = true ∧
    jobsOK = true ∧ auditCaps = true

attribute [local irreducible] plan13 plan11 firstSum list11 list17 send17 send11 inputs stage
  reserve cube0

theorem secured (ok : Confirmed) {H : Nat} (big : 32 ≤ H) :
    ∃ R, Portfolio 210 H base11 list11 R ∧ Enclosed cube2 residual2 R := by
  obtain ⟨ch,li,got,jobs,capsOK⟩ := ok
  rw [auditCaps,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,ratesOK,Bool.and_eq_true] at capsOK
  obtain ⟨⟨⟨st,r₁,r₂⟩,_⟩,_⟩ := capsOK
  rw [jobsOK,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at jobs
  obtain ⟨⟨⟨ok₁,ok₂⟩,ok₃⟩,ok₄⟩ := jobs
  obtain ⟨R₀,p₀,a₀⟩ := starting big ch li got st ok₁
  rw [←p13] at p₀
  obtain ⟨R₁,p₁,a₁⟩ := run_plan (b:=210*11) big p₀ ok₂ a₀ r₁ 24
  rw [←p11] at p₁
  obtain ⟨R₂,p₂,a₂⟩ := run_plan (b:=210) big p₁ ok₃ a₁ r₂ 24
  exact ⟨R₂,Prices.replace p₂ ok₄,a₂⟩

theorem caps_valid (ok : Confirmed) :
    reserveTest reserve residual2 = true ∧ quota reserve list11 base11 = true := by
  have a := ok.2.2.2.2
  rw [auditCaps,Bool.and_eq_true,Bool.and_eq_true] at a
  exact ⟨a.1.2,a.2⟩

#print axioms secured
end Seven.Grid
