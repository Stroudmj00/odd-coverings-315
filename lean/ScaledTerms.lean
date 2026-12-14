import Gain
namespace Seven.Prices
open Tower Convex Mix Pieces Grid
set_option maxHeartbeats 1500000

def beta (p i : Nat) := 1-((p-1:Nat):Rat)⁻¹*(i:Rat)

theorem beta_mul {p i : Nat} (hp : 1 < p) (hi : i ≤ p-1) :
    ((p-1:Nat):Rat)*beta p i = ((p-1-i:Nat):Rat) := by
  have y := Rat.natCast_pos.mpr (by omega : 0 < p-1)
  rw [beta,cast_sub hi]
  have z := Rat.mul_inv_cancel ((p-1:Nat):Rat) (by grind only)
  have e : ((p-1:Nat):Rat)*(((p-1:Nat):Rat)⁻¹*(i:Rat)) = (i:Rat) := by
    rw [←Rat.mul_assoc,z,Rat.one_mul]
  grind only

theorem beta_nn {p i : Nat} (hp : 1 < p) (hi : i ≤ p-1) : 0 ≤ beta p i := by
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (by omega : 0 < p-1))
  rw [beta_mul hp hi,Rat.mul_zero]
  exact Rat.natCast_nonneg

theorem scaled_le {x : Rat} {n : Nat} (e : (S:Rat)*x ≤ (n:Rat)) : x ≤ scaled n := by
  apply Rat.le_of_mul_le_mul_left _ pos
  rw [scale_eq];exact e

theorem product_up (q a : Nat) {x : Rat} (e : (S:Rat)*x ≤ (a:Rat)) :
    scaled q*x ≤ scaled (ceil (q*a) S) := by
  apply scaled_le
  apply to_ceil (by decide)
  rw [←Rat.mul_assoc (S:Rat) (scaled q),scale_eq,move_mul _ (q:Rat),Rat.natCast_mul]
  exact Rat.mul_le_mul_of_nonneg_left e Rat.natCast_nonneg

theorem beta_eq {p i : Nat} (hp : 1 < p) (hi : i ≤ p-1) (q a : Nat) :
    ((S*(p-1):Nat):Rat)*((S:Rat)*(scaled q*beta p i*scaled a)) =
      ((q*(p-1-i)*a:Nat):Rat) := by
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_mul,←beta_mul hp hi,
    ←scale_eq a,←scale_eq q]
  grind only

theorem beta_up {p i : Nat} (hp : 1 < p) (hi : i ≤ p-1) (q a : Nat) :
    scaled q*beta p i*scaled a ≤ scaled (ceil (q*(p-1-i)*a) (S*(p-1))) := by
  apply scaled_le
  apply to_ceil (Nat.mul_pos (by decide) (by omega))
  rw [beta_eq hp hi];exact Rat.le_refl

theorem beta_le {p i q s t : Nat} (hp : 1 < p) (hi : i ≤ p-1)
    (e : q*(p-1-i)*s ≤ S*(p-1)*t) :
    scaled q*beta p i*scaled s ≤ scaled t := by
  apply Rat.le_of_mul_le_mul_left _ pos
  apply Rat.le_of_mul_le_mul_left _
    (Rat.natCast_pos.mpr (Nat.mul_pos (by decide : 0 < S) (by omega : 0 < p-1)))
  rw [scale_eq,beta_eq hp hi,←Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr e

theorem power_le {p j q s t : Nat} (hp : 0 < p)
    (e : q*s ≤ S*p^j*t) : scaled q*powW p j*scaled s ≤ scaled t := by
  apply Rat.le_of_mul_le_mul_left _ pos
  apply Rat.le_of_mul_le_mul_left _
    (Rat.natCast_pos.mpr (Nat.mul_pos (by decide : 0 < S) (Nat.pow_pos (n:=j) hp)))
  rw [scale_eq,←Rat.natCast_mul]
  have eq : ((S*p^j:Nat):Rat)*((S:Rat)*(scaled q*powW p j*scaled s)) = ((q*s:Nat):Rat) := by
    rw [Rat.natCast_mul,Rat.natCast_mul,←scale_eq q,←scale_eq s]
    have h := powW_cancel hp j
    rw [show ∀ a b c d f : Rat, a*b*(a*(c*d*f)) = b*d*((a*c)*(a*f))
      from fun _ _ _ _ _ => by grind only,h,Rat.one_mul]
  rw [eq];exact Rat.natCast_le_natCast.mpr e

theorem fare_val (u : Vec) (a : Nat) : fare u a = scaled (valN u a) := by
  apply rmul_cancel pos
  rw [Rat.mul_comm,Rat.mul_comm _ (S:Rat),scale_eq,val_eq]

theorem end_slope (u : Vec) {n : Nat} (h : u.size ≤ n) :
    delta (fare u) n = scaled (steep u) := by rw [fare_step,pref_after u h];rfl

#print axioms beta_up
end Seven.Prices
