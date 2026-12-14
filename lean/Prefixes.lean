import Preserve
namespace Seven.Tower
open Nesting Diagonal

def flat (m : Nat) : Counts := fun _ => m

theorem cap_flat (p n h : Nat) : capacity p (flat n) h = flat ((h+1)*n) := by
  induction h with
  | zero => simp [capacity]
  | succ h ih =>
    funext m; rw [capacity,ih]
    simp only [plus,layer,flat,Nat.succ_mul]

theorem flat_penalty {p : Nat} (hp : 1 < p) (n t h : Nat) :
    penalty p t h (flat n) ≤ (n-t)*p^h := by
  have eq (i : Nat) : (p-1)*pureWeight p (flat n) i + n = n*p^i := by
    induction i with
    | zero => simp [pureWeight]
    | succ i ih =>
      rw [pureWeight,Nat.mul_add,Nat.mul_left_comm (p-1) p,flat,Nat.pow_succ,
        ←Nat.mul_assoc n (p^i),←ih,Nat.add_mul,Nat.sub_mul p 1 n,Nat.one_mul]
      have z := Nat.le_mul_of_pos_left n (show 0 < p by omega)
      rw [Nat.mul_comm p n] at z
      rw [Nat.mul_comm p n,Nat.mul_comm p]
      omega
  rw [penalty,Nat.sub_mul n t]
  have := eq h
  omega

def pre (p t n : Nat) (V : Nat → Nat) : Nat → Nat
  | 0 => ((p-1-t)*p-(p-1))*V n
  | j+1 => p*pre p t n V j + (p-1)^2*V ((j+2)*n)

theorem pre_fixed (p t n : Nat) (V : Nat → Nat) :
    p*pre p t n V 23 + scale*(n-t)*p^25 = fixed p t n V := by
  have eq (j : Nat) (hj : j ≤ 23) :
      p^(24-j) * pre p t n V j =
      ((p-1-t)*p-(p-1))*p^24*V n + terms p n V j := by
    induction j with
    | zero =>
      simp only [pre,terms,Nat.sub_zero,Nat.add_zero]
      ac_rfl
    | succ j ih =>
      rw [pre,Nat.mul_add,terms,←Nat.add_assoc,←ih (by omega)]
      have exp : p^(24-j) = p^(24-(j+1))*p := by
        rw [←Nat.pow_succ,show (24-(j+1)).succ=24-j by omega]
      rw [exp,show 23-j=24-(j+1) by omega]
      ac_rfl
  have z := eq 23 (by decide)
  rw [show 24-23=1 by decide,Nat.pow_one] at z
  rw [z,fixed]; ac_rfl

theorem tail_step (p n : Nat) (V : Nat → Nat) (x k : Nat) :
    tailNum p n V x (k+1) = p*tailNum p n V x k + p*V ((x+k)*n) := by
  induction k generalizing x with
  | zero => simp [tailNum,Nat.mul_comm]
  | succ k ih =>
    rw [tailNum,ih,tailNum,Nat.mul_add,Nat.pow_succ,show x+1+k=x+(k+1) by omega]
    ac_rfl

theorem combine_partial (p t n : Nat) (V : Nat → Nat) (k : Nat) :
    partialNum p t n V k = p*pre p t n V (23+k) + scale*(n-t)*p^(25+k) := by
  induction k with
  | zero => simp only [partialNum,tailNum,Nat.pow_zero,Nat.mul_one,Nat.mul_zero,Nat.add_zero,
      pre_fixed]
  | succ k ih =>
    unfold partialNum at ih ⊢
    rw [tail_step,Nat.mul_add ((p-1)^2),Nat.pow_succ,←Nat.mul_assoc (fixed _ _ _ _)]
    rw [show 23+(k+1)=23+k+1 by omega,pre,show 23+k+2=25+k by omega,
      show 25+(k+1)=25+k+1 by omega,Nat.pow_succ]
    have a := congrArg (fun z : Nat => z*p) ih
    simp only [Nat.add_mul] at a
    rw [Nat.mul_add p]
    grind only

theorem head_upper {p t : Nat} (ht : t < p-1) {V : Nat → Nat} {F : Price}
    (bound : ∀ n, 0 < n → F (flat n) ≤ (V n : Rat)) (m j : Nat) (hm : 0 < m) :
    headPart p t (j+1) F (flat m) ≤ (pre p t m V j : Rat) := by
  induction j with
  | zero =>
    rw [head_start ht,pre,Rat.natCast_mul]
    exact Rat.mul_le_mul_of_nonneg_left (bound _ hm) Rat.natCast_nonneg
  | succ j ih =>
    have hp : ((p-1 : Nat):Rat)+1 = (p:Rat) := by
      have z := Rat.natCast_add (p-1) 1
      rw [Nat.sub_add_cancel (show 1 ≤ p by omega)] at z
      exact z.symm
    have z := Rat.mul_le_mul_of_nonneg_left ih (Rat.natCast_nonneg (a:=p))
    have r := Rat.mul_le_mul_of_nonneg_left (bound ((j+2)*m) (Nat.mul_pos (by omega) hm))
      (Rat.natCast_nonneg (a:=(p-1)^2))
    have e : (((p-1)^2 : Nat):Rat) = ((p-1 : Nat):Rat)*((p:Rat)-1) := by
      rw [Nat.pow_two,Rat.natCast_mul,show (p:Rat)-1=((p-1 : Nat):Rat) by grind only]
    rw [head_succ,cap_flat,pre,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul,e]
    rw [e] at r
    exact Rat.le_trans (Rat.add_le_add_right.mpr z) (Rat.add_le_add_left.mpr r)
end Seven.Tower
