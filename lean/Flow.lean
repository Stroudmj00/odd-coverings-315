import FlowCode
import Exact
namespace Seven.Grid
open Convex Pieces
set_option maxHeartbeats 1200000

theorem count_slope (u : Row) (i : Nat) : (atCount u i).2 = pref u i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [atCount,pref,ih]

theorem val_step (u : Row) (i : Nat) : valN u (i+1) = valN u i + pref u i := by
  simp only [valN,atCount,count_slope]

theorem val_eq (u : Row) (i : Nat) : (valN u i:Rat) = (S:Rat)*fare u i := by
  induction i with
  | zero => rw [fare_zero,Rat.mul_zero];rfl
  | succ i ih =>
    have e := fare_step u i
    unfold delta at e
    have d := scale_eq (pref u i)
    rw [val_step,Rat.natCast_add,ih,←d,←e]
    grind only

theorem beyond_val {u : Row} {N i : Nat} (b : u.size ≤ N) (e : N ≤ i) :
    valN u i = valN u N + (i-N)*steep u := by
  induction i with
  | zero => rw [show N=0 by omega];simp
  | succ i ih =>
    by_cases h : N=i+1
    · subst N;simp
    rw [val_step,ih (by omega),pref_after u (by omega : u.size ≤ i),show i+1-N=i-N+1 by omega,
      Nat.add_mul,Nat.one_mul,Nat.add_assoc]
    rfl

def Finite (N : Nat) (xs : Blend) := ∀ a ∈ xs, a.2.size ≤ N

theorem scatter_small {N : Nat} {vs : List Row} (h : ∀ v ∈ vs, v.size ≤ N)
    (a : Split) (j : Nat) : Finite N (scatter a j vs) := by
  induction vs generalizing j with
  | nil => intro t tmem;contradiction
  | cons v vs ih =>
    have r := ih (fun u e => h u (List.mem_cons_of_mem _ e)) (j+1)
    rw [scatter]
    split
    · exact r
    intro u mem
    rcases List.mem_cons.mp mem with eq|e
    · rw [eq];exact h _ List.mem_cons_self
    exact r _ e

theorem dot_long {N n : Nat} {xs : Blend} (h : Finite N xs) (e : N ≤ n) :
    dotN (fun v => valN v n) xs =
      dotN (fun v => valN v N) xs + (n-N)*dotN steep xs := by
  induction xs with
  | nil => simp [dotN]
  | cons a xs ih =>
    rcases a with ⟨x,v⟩
    have y : v.size ≤ N := h _ List.mem_cons_self
    have b := ih (fun z t => h z (List.mem_cons_of_mem _ t))
    rw [dotN,dotN,dotN,b,beyond_val y e]
    grind only

theorem row_inequality {N : Nat} {u : Row} {xs : Blend} (f : Finite N xs)
    (a : rowTest N u xs = true) (i : Nat) :
    S*valN u i ≤ dotN (fun v => valN v i) xs := by
  simp only [rowTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Nat.lt_succ_iff] at a
  rcases Nat.le_total i N with h|h
  · exact a.2 _ h
  have s := Nat.mul_le_mul_left (i-N) a.1.2
  rw [dot_long f h,beyond_val a.1.1 h,Nat.mul_add,
    show S*((i-N)*steep u)=(i-N)*(S*steep u) by ac_rfl]
  exact Nat.add_le_add (a.2 N (Nat.le_refl _)) s

def rates : Blend → Table
  | [] => fun _ => 0
  | (x,v)::xs => fun i => scaled x*fare v i + rates xs i

theorem dot_eq (xs : Blend) (i : Nat) :
    (dotN (fun v => valN v i) xs:Rat) = (S:Rat)*((S:Rat)*rates xs i) := by
  induction xs with
  | nil => simp only [dotN,rates];grind only
  | cons a xs ih =>
    rcases a with ⟨x,v⟩
    simp only [dotN,rates,Rat.natCast_add,Rat.natCast_mul,ih,val_eq]
    have e := scale_eq x
    rw [←e];grind only

theorem row_valid {N : Nat} {u : Row} {xs : Blend} (f : Finite N xs)
    (a : rowTest N u xs = true) (i : Nat) : fare u i ≤ rates xs i := by
  have h := Rat.natCast_le_natCast.mpr (row_inequality f a i)
  rw [Rat.natCast_mul,val_eq,dot_eq] at h
  exact Rat.le_of_mul_le_mul_left (Rat.le_of_mul_le_mul_left h pos) pos

#print axioms row_valid
end Seven.Grid
