import Geometric
import FarBound

namespace Seven.Far
open Tower
set_option maxHeartbeats 1000000

/-- Geometric comparison with a polynomial supersolution. -/
theorem cube_step {x l r : Rat} (big : 1 ≤ x) (small : 12*r ≤ 1) (eq : 4*l*r = 29) :
    l*x^3 + ((x+1)^3 + r*(x+1)^2) ≤ (l+1)*(x^3 + r*x^2) := by
  have a := Rat.mul_nonneg (show 0 ≤ x-1 by grind only) (show 0 ≤ 17*x+4 by grind only)
  have b := Rat.mul_le_mul_of_nonneg_right small (show 0 ≤ 2*x+1 by grind only)
  have c := congrArg (fun t : Rat => t*x^2) eq
  grind only

def correction (p : Nat) : Rat := 29/(4*((p-1:Nat):Rat))

theorem corr_bounds {p : Nat} (big : 100 ≤ p) :
    0 ≤ correction p ∧ 12*correction p ≤ 1 ∧ 4*((p-1:Nat):Rat)*correction p = 29 := by
  have h := Rat.natCast_le_natCast.mpr (show 99 ≤ p-1 by omega)
  rw [Rat.natCast_ofNat] at h
  have nz : 0 < 4*((p-1:Nat):Rat) := by grind only
  have eq : 4*((p-1:Nat):Rat)*correction p = 29 := by
    rw [Rat.mul_comm,correction,Rat.div_mul_cancel (by grind only)]
  have a : 0 ≤ correction p := by
    apply Rat.le_of_mul_le_mul_left _ nz
    rw [Rat.mul_zero,eq]; decide +kernel
  have b := Rat.mul_le_mul_of_nonneg_right h a
  exact ⟨a, by grind only,eq⟩

def mass3 (D : Rat) (j : Nat) := D * ((j:Rat)+1)^3

theorem div_le {a b x : Rat} (pos : 0 < x) (h : a ≤ b*x) : a/x ≤ b := by
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.div_mul_cancel (by grind only)]
  exact h

theorem cube_mean {p : Nat} (big : 100 ≤ p) {D : Rat} (d : 0 ≤ D) (h : Nat) :
    roll p (mass3 D) 0 h / ((p^h:Nat):Rat) ≤ D * (1 + correction p) := by
  let r := correction p
  let T (k : Nat) : Rat := D * (((k:Rat)+1)^3 + r*((k:Rat)+1)^2)
  obtain ⟨rn,cap,eq⟩ := corr_bounds big
  have pos : 0 < ((p^h:Nat):Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by omega))
  have h0 : T 0 = D*(1+correction p) := by
    change D*((0+1)^3+correction p*(0+1)^2)=_
    grind only
  apply div_le pos
  rw [Rat.mul_comm (D*(1+correction p)),←h0]
  apply roll_bound
  · intro k
    apply Rat.mul_le_mul_of_nonneg_left _ d
    have z := Rat.mul_nonneg rn (Rat.pow_nonneg (n:=2) (show 0 ≤ (k:Rat)+1 by
      have := Rat.natCast_nonneg (a:=k)
      grind only))
    unfold r; grind only
  · intro k
    have b : 1 ≤ (k:Rat)+1 := by have := Rat.natCast_nonneg (a:=k); grind only
    have z := Rat.mul_le_mul_of_nonneg_left (cube_step b cap eq) d
    simp only [T,r,mass3,Rat.natCast_add] 
    rw [pred_cast (by omega : 0 < p)] at z ⊢
    grind only

theorem flat_upper {p : Nat} (big : 100 ≤ p) {K c : Rat} (nn : 0 ≤ K)
    (cl : 0 ≤ c) (ch : c ≤ (p:Rat)) (lim : 29*c ≤ 44)
    {F : Price} (bound : ∀ n : Nat, 0 < n → F (flat n) ≤ K*(n:Rat)^3)
    (n h : Nat) (hn : 0 < n) :
    mixed p c (flat n) F h ≤ (1+weight p)*K*(n:Rat)^3 := by
  let D := K*(n:Rat)^3
  have d : 0 ≤ D := Rat.mul_nonneg nn (Rat.pow_nonneg Rat.natCast_nonneg)
  have a := mixed_bound (by omega : 0 < p) (flat n) F h cl ch (mass3 D)
    (fun k => by
      rw [pathAt,cap_flat]
      have t := bound ((k+1)*n) (Nat.mul_pos (Nat.succ_pos k) hn)
      rw [Rat.natCast_mul,Rat.natCast_add] at t
      unfold mass3 D
      grind only)
  have e : mass3 D 0 = D := by change D*(0+1)^3 = D; grind only
  rw [e] at a
  have m := Rat.mul_le_mul_of_nonneg_left (cube_mean big d h) cl
  have r : c*correction p ≤ weight p := by
    have bp : 0 < ((p-1:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
    apply Rat.le_of_mul_le_mul_right _ bp
    have eq := (corr_bounds big).2.2
    have ww : weight p * ((p-1:Nat):Rat) = 11 := by
      rw [weight,Rat.mul_assoc,Rat.inv_mul_cancel _ (by grind only),Rat.mul_one]
    rw [ww]
    have id := congrArg (fun y => c*y) eq
    grind only
  have b := Rat.mul_le_mul_of_nonneg_right r d
  rw [Rat.mul_assoc (1+weight p)]
  change _ ≤ (1+weight p)*D
  grind only

#print axioms flat_upper
end Seven.Far
