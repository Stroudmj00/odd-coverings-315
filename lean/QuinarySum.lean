import BlockGain

namespace Seven.Five
open Convex Mix Prices Tower 
set_option maxHeartbeats 1500000

def rho (M r : Nat) := (if r+1=M then (5:Rat) else 4)*powW 5 (r+2)

theorem rho_pos (M r : Nat) : 0 ≤ rho M r := by
  apply Rat.mul_nonneg _ (Rat.le_of_lt (powW_pos (by decide : 0<5) _))
  split <;> decide +kernel

theorem five_w (r : Nat) : 5*powW 5 (r+2) = powW 5 (r+1) :=
  peel_weight (by decide) _

theorem rho_inner {m r : Nat} (l : r<m) :
    rho (m+1) r = 4*powW 5 (r+2) := by rw [rho,if_neg (by omega)]
theorem rho_edge (m : Nat) : rho (m+1) m = powW 5 (m+1) := by
  rw [rho,if_pos rfl,five_w]

theorem collect_steps (b : Table) (m : Nat) :
    tally (fun j => powW 5 (j+1)*(b (j+1)-b j)) (m+1) =
      tally (fun r => 4*powW 5 (r+2)*b (r+1)) m +
      powW 5 (m+1)*b (m+1) - powW 5 1*b 0 := by
  induction m with
  | zero => rw [tally,tally,tally];grind only
  | succ m ih =>
    rw [tally,ih,tally.eq_2 (fun r => 4*powW 5 (r+2)*b (r+1))]
    rw [←five_w m]
    grind only

theorem reweight (b : Table) {m : Nat} (l : 0 < m) :
    tally (fun j => powW 5 (j+1)*(b (j+1)-b j)) m =
      tally (fun r => rho m r*b (r+1)) m - powW 5 1*b 0 := by
  cases m with
  | zero => omega
  | succ m =>
    rw [collect_steps,tally.eq_2 (fun r => rho _ r*b (r+1)),rho_edge,
      tally_eq (g:=fun r => rho (m+1) r*b (r+1)) (f:=fun r => 4*powW 5 (r+2)*b (r+1))
        (e:=m) (fun r h => by simp only [rho_inner h])]

def rate (M r : Nat) := rho M r * ((r+1:Nat):Rat)⁻¹

theorem rate_pos (M r : Nat) : 0 ≤ rate M r :=
  Rat.mul_nonneg (rho_pos _ _) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.succ_pos _))))

theorem avg_credit {f : Table} (v : Vex f) (M a : Nat) (n : Nat → Nat) (r : Nat) :
    rho M r*seriesAt f a n (r+1) ≤
    rate M r*tally (fun j => f (a+(r+1)*n j)) (r+1) := by
  have e := Rat.mul_le_mul_of_nonneg_left (average_count v a n (r+1)) (rate_pos M r)
  rw [rate, Rat.mul_assoc (rho M r),←Rat.mul_assoc ((r+1:Nat):Rat)⁻¹,
    Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos r))),Rat.one_mul] at e
  exact e

theorem integrated {α : Type} (x : Measure α) {f : Table} (v : Vex f)
    (a : Nat) (n : Nat → Nat) (z : α → Nat → Nat) {m : Nat} (big : 0 < m)
    (pos : ∀ j, 0 < n j) (le : ∀ i j, z i j ≤ n j)
    (c : ∀ j, j<m → x (fun i => (z i j:Rat)) ≤ powW 5 (j+1)*(n j:Rat)) :
    x (fun i => f (a+count (z i) m)) ≤ (x.mass-powW 5 1)*f a +
      tally (fun r => rate m r*tally (fun j => f (a+(r+1)*n j)) (r+1)) m := by
  have e := block_sum x v a n z m pos le c
  rw [reweight (seriesAt f a n) big,show seriesAt f a n 0 = f a by rfl] at e
  have h := tally_mono (e:=m) (fun r _ => avg_credit v m a n r)
  grind only

#print axioms integrated
end Seven.Five
