import PrimeSweep

/-! One number suffices until the start of the more detailed grid. -/
namespace Seven.Grid
open Tower Convex Far
set_option maxHeartbeats 1800000

def Cube (m z : Nat) :=
  ∀ H b, 0 < H → Screen b m →
    ∃ F, Sound b H F ∧ ∀ n : Nat, 0 < n →
      F (flat n) ≤ unit * ((z:Rat)/(bigS:Rat)) * (n:Rat)^3

theorem big_pos : 0 < (bigS:Rat) := by decide +kernel

theorem Cube.weaken {m x y : Nat} (c : Cube m x) (le : x ≤ y) : Cube m y := by
  intro H b h s
  obtain ⟨F,hf,g⟩ := c H b h s
  refine ⟨F,hf,fun n hn => Rat.le_trans (g _ hn) ?_⟩
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.pow_nonneg Rat.natCast_nonneg)
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt unitpos)
  rw [Rat.div_def,Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le)
    (Rat.le_of_lt (Rat.inv_pos.mpr big_pos))

theorem Cube.reduce {m z : Nat} (c : Cube (m+1) z) (comp : ¬ Prime (m+1)) :
    Cube m z := by
  intro H b h s
  apply c H b h
  intro p hp le
  by_cases e : p = m+1
  · subst p;exact False.elim (comp hp)
  exact s _ hp (by omega)

theorem start_cube : Cube outer startC := by
  intro H b h s
  obtain ⟨F,v,bnd⟩ := exterior (j:=24) (b:=b) h (by decide) s
  refine ⟨F,v,fun n hn => Rat.le_trans (bnd n hn) ?_⟩
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.pow_nonneg Rat.natCast_nonneg)
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt unitpos)
  decide +kernel

theorem update_cube {p : Nat} (hp : 100 ≤ p) (z : Nat) :
    (1+Far.weight p)*(unit*((z:Rat)/(bigS:Rat)))+unit*charge p ≤
      unit*((cubicStep p z:Rat)/(bigS:Rat)) := by
  let d : Rat := ((p-1:Nat):Rat)
  have hd : 0 < d := Rat.natCast_pos.mpr (by omega)
  have nd : d ≠ 0 := by grind only
  have b := ceiled (11*z*(p-1)^2+2*bigS) ((p-1)^3) (Nat.pow_pos (by omega))
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat] at b
  have q := big_pos
  let r := (ceil (11*z*(p-1)^2+2*bigS) ((p-1)^3):Rat)
  change 11*(z:Rat)*d^2+2*(bigS:Rat) ≤ d^3*r at b
  rw [show (cubicStep p z : Rat) = (z:Rat)+r from Rat.natCast_add _ _]
  rw [show ∀ a b c u : Rat, a*(u*b)+u*c = u*(a*b+c) from fun _ _ _ _ => by grind only]
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt unitpos)
  apply Rat.le_of_mul_le_mul_right _ q
  rw [Rat.add_mul,Rat.mul_assoc,Rat.div_mul_cancel (by grind only),Rat.div_mul_cancel (by grind only)]
  apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos (n:=3) hd)
  change d^3*((1+11*d⁻¹)*(z:Rat)+2*(d⁻¹)^3*(bigS:Rat)) ≤ d^3*((z:Rat)+r)
  have id := Rat.mul_inv_cancel d nd
  have v : d^3*d⁻¹=d^2 := by grind only
  have w : d^3*(d⁻¹)^3=1 := by
    rw [show ∀ a b : Rat, a^3*b^3=(a*b)^3 from fun _ _ => by grind only,id];decide
  rw [Rat.mul_add,Rat.mul_add,←Rat.mul_assoc, Rat.mul_add,Rat.mul_one,
      show d^3*(11*d⁻¹)=11*d^2 by rw [move_mul,v],
      show d^3*(2*(d⁻¹)^3*(bigS:Rat))=2*(bigS:Rat) by
        rw [←Rat.mul_assoc,move_mul,w,Rat.mul_one]]
  grind only

theorem Cube.step {m z : Nat} (c : Cube (m+1) z) (pr : Prime (m+1)) (big : 100 ≤ m+1) :
    Cube m (cubicStep (m+1) z) := by
  intro H b h s
  have sc : Screen (b*(m+1)) (m+1) := by
    intro p pp le
    by_cases e : p=m+1
    · subst p; exact Nat.dvd_mul_left _ _
    exact Nat.dvd_trans (s p pp (by omega)) (Nat.dvd_mul_right b _)
  obtain ⟨F,hf,g⟩ := c H _ h sc
  have nn : 0 ≤ unit * ((z:Rat)/(bigS:Rat)) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.le_of_lt unitpos)
      (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr big_pos)))
  exact ⟨_,hf.prepend pr (cut_lt big) h, fun n hn => Rat.le_trans
    (cube_insert big nn g n H hn)
    (Rat.mul_le_mul_of_nonneg_right (update_cube big _) (Rat.pow_nonneg Rat.natCast_nonneg))⟩

theorem scan_ok {lo n z : Nat} (big : 100 ≤ lo) (h : Cube (lo+n) z) :
    Cube lo (cubicScan lo n z) := by
  induction n generalizing z with
  | zero => exact h
  | succ n ih =>
    rw [cubicScan]
    apply ih
    split
    · next pr => exact h.step ((prime_iff _).mp pr) (Nat.le_trans big (Nat.le_add_right lo (n+1)))
    · next comp => exact h.reduce (fun p => comp ((prime_iff _).mpr p))

#print axioms scan_ok
end Seven.Grid
