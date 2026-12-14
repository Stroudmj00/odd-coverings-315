import Subsets

namespace Seven.Five
open Convex Mix Prices Tower 
set_option maxHeartbeats 1500000

def counting (M : Nat) : Measure Nat :=
  ⟨fun f => tally f M,(fun f g => tally_add f g _),(fun c f => tally_left f c _),
    fun h => tally_mono (fun i _ => h i)⟩

def uniform (p : Nat) (hp : 0 < p) (M : Nat) : Measure Nat :=
  (counting (p^M)).times (powW p M) (Rat.le_of_lt (powW_pos hp _))

theorem uniform_mass (p : Nat) (hp : 0 < p) (M : Nat) : (uniform p hp M).mass = 1 := by
  change powW p M * tally (fun _ => 1) (p^M) = 1
  rw [tally_const,Rat.mul_one,Rat.mul_comm,powW_cancel hp]

theorem tally_test (P : Nat → Bool) (m : Nat) :
    tally (fun i => ind (P i = true)) m = ((List.range m).countP P:Rat) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [tally,ih,List.range_succ,List.countP_append,Rat.natCast_add,ind_eq]
    cases e : P m <;> simp [e]

def Digit (p k : Nat) (u : Int) (x : Nat) := matchAt (p^k) u x = true

theorem uniform_cap (p : Nat) (hp : 0 < p) {M k : Nat} (h : k ≤ M) (u : Int) :
    uniform p hp M (fun i => ind (Digit p k u i)) ≤ powW p k := by
  have e := Tower.cap (Nat.pow_pos (n:=k) hp) u (p^(M-k))
  rw [Tower.grid,Tower.sum_nat,←Nat.pow_add,Nat.sub_add_cancel h] at e
  change powW p M * tally (fun i => ind (matchAt (p^k) u i = true)) (p^M) ≤ _
  rw [tally_test]
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left e (Rat.le_of_lt (powW_pos hp _)))
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (Nat.pow_pos (n:=k) hp))
  rw [Rat.mul_assoc,←Rat.natCast_mul,←Nat.pow_add,Nat.sub_add_cancel h,Rat.mul_comm,
    powW_cancel hp,Rat.mul_comm,powW_cancel hp]
  exact Rat.le_refl

structure Capped (p M : Nat) (x : Measure Nat) : Prop where
  size : x.mass ≤ 1
  cap : ∀ k, k ≤ M → ∀ u, x (fun i => ind (Digit p k u i)) ≤ powW p k

theorem Capped.down {p M : Nat} {x y : Measure Nat} (h : Capped p M x) (s : y.Smaller x) :
    Capped p M y :=
  ⟨Rat.le_trans s.mass h.size,fun k a u =>
    Rat.le_trans (s _ (fun _ => ind_pos _)) (h.cap k a u)⟩

theorem standard (p : Nat) (hp : 0 < p) (M : Nat) : Capped p M (uniform p hp M) :=
  ⟨by rw [uniform_mass];exact Rat.le_refl, fun _ h u => uniform_cap p hp h u⟩

theorem constant_meas {x : Measure Nat} (hx : x.mass ≤ 1) {f : Nat → Rat} {c : Rat}
    (h : ∀ i, f i ≤ c) (nn : 0 ≤ c) : x f ≤ c := by
  have z := x.mono h
  rw [x.const] at z
  have r := Rat.mul_le_mul_of_nonneg_left hx nn
  rw [Rat.mul_one] at r;exact Rat.le_trans z r

theorem cap_mul {p M : Nat} {x : Measure Nat} (h : Capped p M x) {k : Nat} (le : k ≤ M)
    (P : Prop) (u : Int) :
    x (fun i => ind (P ∧ Digit p k u i)) ≤ ind P * powW p k := by
  simp only [ind_and,x.left]
  exact Rat.mul_le_mul_of_nonneg_left (h.cap k le u) (ind_pos P)

theorem hit_exists {f : Table} {m j : Nat} (nn : ∀ i, i<m → 0 ≤ f i) (e : j<m) :
    f j ≤ tally f m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [tally]
    have r : 0 ≤ tally f m := tally_nonneg (fun i hi => nn i (by omega))
    by_cases t : j=m
    · subst j;grind only
    have a := ih (fun i hi => nn i (by omega)) (by omega)
    have b := nn m (by omega)
    grind only

#print axioms uniform_cap
end Seven.Five
