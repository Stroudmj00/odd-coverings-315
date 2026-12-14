import CubeMean

namespace Seven.Far
open Tower Nesting
set_option maxHeartbeats 1400000

def cut (p : Nat) : Nat := (p+1)/3

theorem cut_lt {p : Nat} (big : 100 ≤ p) : cut p < p-1 := by unfold cut; omega

theorem cube_pure {t l n u : Rat} (ln : 0 ≤ l)
    (dn : 0 ≤ l-t) (lo : l ≤ 3*t) (hi : 2*t ≤ l)
    (eq : u*l = n) (un : 0 ≤ u) :
    n-t ≤ 2*u^3*(l-t) := by
  rcases @Rat.le_total u 1 with a|a
  · have x := Rat.mul_le_mul_of_nonneg_right (cube_support u un) dn
    have y := Rat.mul_nonneg (show 0 ≤ 3*t-l by grind only) (show 0 ≤ 1-u by grind only)
    grind only
  · have b := Rat.mul_le_mul_of_nonneg_right a un
    have c := Rat.mul_le_mul_of_nonneg_right b un
    have d := Rat.mul_le_mul_of_nonneg_right (show u ≤ u^3 by grind only) ln
    have z := Rat.mul_le_mul_of_nonneg_left hi (Rat.pow_nonneg (n:=3) un)
    grind only

theorem flat_pure {p : Nat} (big : 100 ≤ p) (n : Nat) :
    ((n-cut p:Nat):Rat) ≤ charge p * (n:Rat)^3 * ((p-1-cut p:Nat):Rat) := by
  have cn := Rat.natCast_nonneg (a:=n)
  have lp : 0 < ((p-1:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
  let l := ((p-1:Nat):Rat)
  let t := (cut p : Rat)
  have inv : 0 ≤ l⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr lp)
  have ce : ((p-1-cut p:Nat):Rat) = l-t := by
    have add := Rat.natCast_add (p-1-cut p) (cut p)
    rw [Nat.sub_add_cancel (Nat.le_of_lt (cut_lt big))] at add
    unfold l t; grind only
  rw [ce]
  have dn : 0 ≤ l-t := by rw [←ce]; exact Rat.natCast_nonneg
  have u := Rat.mul_nonneg inv cn
  have id : charge p * (n:Rat)^3 = 2*(l⁻¹*(n:Rat))^3 := by unfold charge l; grind only
  rw [id]
  by_cases ht : cut p ≤ n
  · have a := Rat.natCast_add (n-cut p) (cut p)
    rw [Nat.sub_add_cancel ht] at a
    have e : ((n-cut p:Nat):Rat) = (n:Rat)-t := by unfold t; grind only
    rw [e]
    apply cube_pure (Rat.le_of_lt lp) dn _ _ _ u
    · have h := Rat.natCast_le_natCast.mpr (show p-1 ≤ 3*cut p by unfold cut; omega)
      rw [Rat.natCast_mul,Rat.natCast_ofNat] at h; exact h
    · have h := Rat.natCast_le_natCast.mpr (show 2*cut p ≤ p-1 by unfold cut; omega)
      rw [Rat.natCast_mul,Rat.natCast_ofNat] at h; exact h
    · rw [Rat.mul_comm l⁻¹, Rat.mul_assoc, Rat.inv_mul_cancel _ (by unfold l; grind only),Rat.mul_one]
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel : (0:Rat) ≤ 2) (Rat.pow_nonneg u)) dn

def ratio (p t : Nat) : Rat := ((p-1:Nat):Rat) / ((p-1-t:Nat):Rat)

theorem ratio_eq {p t : Nat} (ht : t < p-1) :
    ratio p t * ((p-1-t:Nat):Rat) = ((p-1:Nat):Rat) := by
  have pos : 0 < ((p-1-t:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
  exact Rat.div_mul_cancel (by grind only)

theorem ratio_cap {p : Nat} (big : 100 ≤ p) :
    0 ≤ ratio p (cut p) ∧ ratio p (cut p) ≤ (p:Rat) ∧ 29*ratio p (cut p) ≤ 44 := by
  have ht := cut_lt big
  have pos : 0 < ((p-1-cut p:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
  have a := ratio_eq ht
  have h := Rat.natCast_le_natCast.mpr
    (show 29*(p-1) ≤ 44*(p-1-cut p) by unfold cut; omega)
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_ofNat] at h
  have c : 29*ratio p (cut p) ≤ 44 := by
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [Rat.mul_assoc,a]
    exact h
  have x := Rat.natCast_le_natCast.mpr big
  rw [Rat.natCast_ofNat] at x
  refine ⟨?_,by grind only,c⟩
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.zero_mul,a]
  exact Rat.natCast_nonneg

theorem insert_upper {p t : Nat} (hp : 1 < p) (ht : t < p-1) (m h : Nat)
    (F : Price) {u : Rat} (cap : ((m-t:Nat):Rat) ≤ u*((p-1-t:Nat):Rat)) :
    insertPrice p t h F (flat m) ≤ mixed p (ratio p t) (flat m) F h + unit*u := by
  apply Rat.le_of_mul_le_mul_right _ (positive_denom ht h)
  rw [insert_eq ht,raw,Rat.add_mul]
  have q : 0 < ((p^h:Nat):Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by omega))
  have purele := Rat.natCast_le_natCast.mpr (flat_penalty hp m t h)
  rw [Rat.natCast_mul] at purele
  have y := Rat.mul_le_mul_of_nonneg_right cap (Rat.le_of_lt q)
  have z := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans purele y)
    (show 0 ≤ unit from Rat.natCast_nonneg)
  have eq : mixed p (ratio p t) (flat m) F h * (denom p t h : Rat) =
      (denom p t h : Rat) * F (flat m) + ((p-1:Nat):Rat)*increment p (flat m) F h := by
    rw [mixed,Rat.add_mul,Rat.mul_comm (F _),denom,Rat.natCast_mul,
      show ∀ a b c d : Rat, (a*b)*(c*d) = (a*c)*(b*d) from fun _ _ _ _ => by grind only,
      ratio_eq ht,Rat.div_mul_cancel (by grind only)]
  rw [eq,denom,Rat.natCast_mul]
  apply Rat.add_le_add_left.mpr
  rw [←Rat.mul_assoc, Rat.mul_assoc unit u]
  rw [Rat.mul_assoc unit]
  exact z

theorem cube_insert {p : Nat} (big : 100 ≤ p) {K : Rat} (nn : 0 ≤ K)
    {F : Price} (bound : ∀ n : Nat, 0 < n → F (flat n) ≤ K*(n:Rat)^3)
    (n h : Nat) (hn : 0 < n) :
    insertPrice p (cut p) h F (flat n) ≤
      ((1+weight p)*K+unit*charge p)*(n:Rat)^3 := by
  obtain ⟨lo,hi,lim⟩ := ratio_cap big
  have a := flat_upper big nn lo hi lim bound n h hn
  have b := insert_upper (by omega : 1 < p) (cut_lt big) n h F (flat_pure big n)
  rw [Rat.add_mul, Rat.mul_assoc unit]
  exact Rat.le_trans b (Rat.add_le_add_right.mpr a)

#print axioms cube_insert
end Seven.Far
