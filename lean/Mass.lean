import Close

/-! A finite geometric distribution has exact upper-tail probabilities
up to and including its last atom. The last atom carries all the tail. -/
namespace Seven.Prices
open Tower Convex Mix Grid Pieces
set_option maxHeartbeats 1300000

def powW (p j : Nat) : Rat := ((p:Rat)⁻¹)^j

theorem powW_zero (p : Nat) : powW p 0 = 1 := by rw [powW,Rat.pow_zero]

theorem powW_succ (p j : Nat) : powW p (j+1) = (p:Rat)⁻¹*powW p j := by
  rw [powW,powW,Rat.pow_succ,Rat.mul_comm]

theorem powW_pos {p : Nat} (hp : 0 < p) (j : Nat) : 0 < powW p j :=
  Rat.pow_pos (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hp))

theorem powW_cancel {p : Nat} (hp : 0 < p) (j : Nat) :
    ((p^j:Nat):Rat)*powW p j = 1 := by
  have v := Rat.natCast_pos.mpr hp
  induction j with
  | zero => rw [powW_zero,Nat.pow_zero];decide +kernel
  | succ j ih =>
    rw [Nat.pow_succ,Rat.natCast_mul,powW_succ,Rat.mul_assoc,
      ←Rat.mul_assoc (p:Rat),Rat.mul_inv_cancel _ (by grind only),Rat.one_mul,ih]

theorem tail_value {p : Nat} (hp : 0 < p) (a d h : Nat) (z : Rat) (le : d ≤ h) :
    mean (fun k => if a+d ≤ k then z else 0) (geom p hp a h) = powW p d*z := by
  induction d generalizing a h with
  | zero =>
    rw [powW_zero,Rat.one_mul,←const_mean (geom p hp a h) z]
    apply on_eq (support p hp a h)
    intro k hk;rw [if_pos (show a+0 ≤ k from hk.1),const_mean]
  | succ d ih =>
    cases h with
    | zero => omega
    | succ h =>
      have e := ih (a+1) h (by omega)
      rw [show a+d.succ=a+1+d by omega,geom,coin,mean,mean,
        if_neg (by omega : ¬a+1+d ≤ a),e,powW_succ]
      grind only

def weighted (p : Nat) (hp : 0 < p) (H : Nat) (f : Table) :=
  (p:Rat)⁻¹ * mean f (sample p hp H)

theorem weighted_le {p H : Nat} {hp : 0 < p} {f g : Table}
    (h : ∀ k, 1 ≤ k → k ≤ H+1 → f k ≤ g k) :
    weighted p hp H f ≤ weighted p hp H g :=
  Rat.mul_le_mul_of_nonneg_left
    (on_mean (support p hp 1 H) (fun k u => h _ u.1 (by omega)))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hp)))

theorem tail_weight {p : Nat} (hp : 0 < p) {H j : Nat} (lo : 1 ≤ j) (hi : j ≤ H+1) (a : Rat) :
    weighted p hp H (fun k => if j ≤ k then a else 0) = powW p j * a := by
  cases j with
  | zero => omega
  | succ j =>
    rw [weighted,sample,powW_succ,show j+1=1+j by omega,tail_value hp 1 j H a (by omega)]
    grind only

theorem weight_sum (p : Nat) (hp : 0 < p) (H : Nat) (f : Nat → Table) (J : Nat) :
    weighted p hp H (fun k => tally (fun j => f j k) J) =
      tally (fun j => weighted p hp H (f j)) J := by
  unfold weighted
  rw [tally_left,tally_mean]

theorem split_tally (f : Table) (a b : Nat) :
    tally f (a+b) = tally f a + tally (fun i => f (a+i)) b := by
  induction b with
  | zero => rw [Nat.add_zero,tally,Rat.add_zero]
  | succ b ih => rw [Nat.add_succ,tally,ih,tally.eq_2 (fun i => f (a+i)),Rat.add_assoc]

theorem geo_sum {p : Nat} (hp : 1 < p) (J n : Nat) :
    tally (fun i => powW p (J+i+1)) n ≤ powW p J * ((p-1:Nat):Rat)⁻¹ := by
  have pos := Nat.zero_lt_of_lt hp
  have inv := Rat.mul_inv_cancel (p:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr pos))
  have eq (k : Nat) : ((p-1:Nat):Rat)*powW p (k+1) = powW p k - powW p (k+1) := by
    rw [pred_cast pos,powW_succ]
    have a : (p:Rat)*((p:Rat)⁻¹*powW p k) = powW p k := by
      rw [←Rat.mul_assoc,inv,Rat.one_mul]
    grind only
  have slope : ((p-1:Nat):Rat)*tally (fun i => powW p (J+i+1)) n =
      powW p J - powW p (J+n) := by
    induction n with
    | zero => rw [Nat.add_zero,tally];grind only
    | succ n ih => rw [tally,Rat.mul_add,ih,eq,Nat.add_succ];grind only
  have pn := Rat.natCast_pos.mpr (by omega : 0 < p-1)
  apply Rat.le_of_mul_le_mul_left _ pn
  rw [slope,move_mul,Rat.mul_inv_cancel _ (by grind only),Rat.mul_one]
  have := powW_pos pos (J+n);grind only

#print axioms geo_sum
end Seven.Prices
