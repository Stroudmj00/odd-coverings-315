import Midpoint
namespace Seven.Grid
open Tower Convex Mix Pieces Prices
set_option maxHeartbeats 1800000

theorem scaled_parts (q l p : Nat) (hp : 0 < p) (a b : Rat) :
    ((S*p:Nat):Rat)*((S:Rat)*(scaled q*a+scaled l*(p:Rat)⁻¹*b)) =
      ((q*p:Nat):Rat)*((S:Rat)*a) + (l:Rat)*((S:Rat)*b) := by
  rw [Rat.natCast_mul,Rat.natCast_mul,←scale_eq q,←scale_eq l]
  have e := Rat.mul_inv_cancel (p:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr hp))
  rw [show ∀ x y z t u v w : Rat, x*y*(x*(z*u+t*w*v)) =
      x*z*y*(x*u)+x*t*(x*v)*(y*w) from fun _ _ _ _ _ _ _ => by grind only,e,Rat.mul_one]

theorem parts_le {q l p x y : Nat} (hp : 0 < p) {a b : Rat}
    (u : (S:Rat)*a ≤ (x:Rat)) (v : (S:Rat)*b ≤ (y:Rat)) :
    ((S*p:Nat):Rat)*((S:Rat)*(scaled q*a+scaled l*(p:Rat)⁻¹*b)) ≤
      ((q*p*x + l*y:Nat):Rat) := by
  rw [scaled_parts q l p hp,Rat.natCast_add,Rat.natCast_mul (q*p),Rat.natCast_mul l]
  exact Rat.le_trans (Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_left u Rat.natCast_nonneg))
    (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left v Rat.natCast_nonneg))

theorem scaled_spill (x n : Nat) :
    (S:Rat)*(scaled x*(n:Rat)) = ((x*n:Nat):Rat) := by
  rw [←Rat.mul_assoc,scale_eq,Rat.natCast_mul]

theorem projection_upper {d : Plan} {A n H : Nat} {hp : 0 < d.spec.p}
    (big : 11 ≤ d.spec.p) {R : Price} {u : Nat → Nat} (a : Enclosed A u R)
    (D : Nat) (hn : 1 ≤ n) :
    (S:Rat)*projected d hp H (line R) n ≤ (afterPlan d A D u n:Rat) := by
  have z := bump_bound (H:=H) (hp:=hp) big hn a D
  rw [Prices.projected,Prices.maximum,Rat.mul_add,scaled_spill,afterPlan,Rat.natCast_add]
  apply Rat.add_le_add_right.mpr
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (Nat.mul_pos (by decide : 0 < S) hp))
  apply Rat.le_trans (parts_le hp (a.upper _ hn) z)
  rw [←Rat.natCast_mul]
  apply Rat.natCast_le_natCast.mpr
  rw [Nat.mul_add]
  apply Nat.add_le_add
  · rw [Nat.mul_comm _ d.spec.p,Nat.mul_assoc,Nat.mul_comm S,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Diagonal.ceil_spec _ _ (by decide))
  exact Diagonal.ceil_spec _ _ (Nat.mul_pos (by decide) hp)

theorem projection_cube {d : Plan} {A n H : Nat} {hp : 0 < d.spec.p}
    (ok : soundPlan d A = true) {f : Table} (a : Cubes A f) (hn : 1 ≤ n) :
    (S:Rat)*projected d hp H f n ≤ ((8*A*n^3:Nat):Rat) := by
  obtain ⟨big,s,t⟩ := of_decide_eq_true ok
  have z := rough (H:=H) (hp:=hp) big hn a
  rw [Prices.projected,Prices.maximum,Rat.mul_add,scaled_spill,show 8*A*n^3=7*(A*n^3)+A*n^3 by
    rw [show (8:Nat)=7+1 by decide,Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.mul_assoc],
    Rat.natCast_add]
  have le : d.spill*n ≤ A*n^3 := by
    have eq : n^3 = n*n*n := by simp [Nat.pow_succ]
    rw [eq];exact Nat.mul_le_mul s (Nat.le_trans (Nat.le_mul_of_pos_right _ hn)
      (Nat.le_mul_of_pos_right _ hn))
  apply Rat.le_trans _ (Rat.add_le_add_left.mpr (Rat.natCast_le_natCast.mpr le))
  apply Rat.add_le_add_right.mpr
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (Nat.mul_pos (by decide : 0 < S) hp))
  apply Rat.le_trans (parts_le hp (a _ hn) z)
  rw [←Rat.natCast_mul]
  apply Rat.natCast_le_natCast.mpr
  rw [←Nat.mul_assoc d.spec.last 32,←Nat.add_mul,←Nat.mul_assoc (S*d.spec.p) 7,Nat.mul_comm (S*d.spec.p) 7]
  exact Nat.mul_le_mul_right _ t

theorem run_plan {d : Plan} {b H B A : Nat} {us : List Vec} {R : Price} {u : Nat → Nat}
    (big : 32 ≤ H) (x : Portfolio (b*d.spec.p) H B us R)
    (test : planTest d B us = true) (a : Enclosed A u R)
    (ok : soundPlan d A = true) (D : Nat) :
    ∃ U, Portfolio b H d.spec.base d.out U ∧ Enclosed (8*A) (afterPlan d A D u) U := by
  have l := (of_decide_eq_true ok).1
  have hp : 0 < d.spec.p := by omega
  obtain ⟨U,p,y⟩ := use_plan big x test hp
  exact ⟨U,p,fun n h => Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (y n) (Rat.le_of_lt pos))
      (projection_cube ok a.cubes h),
    fun n h => Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (y n) (Rat.le_of_lt pos))
      (projection_upper l a D h)⟩

#print axioms run_plan
end Seven.Grid
