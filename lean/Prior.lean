import PriorCode
import Portfolio
import Close
namespace Seven.Grid
open Tower Convex Mix Pieces Prices
set_option maxHeartbeats 1500000

def Cubes (A : Nat) (v : Table) :=
  ∀ n : Nat, 1 ≤ n → (S:Rat)*v n ≤ ((A*n^3:Nat):Rat)

theorem cubic_grid {g : Mesh} {u : Row} {v : Table} {A : Nat} (h : Holds g u v)
    (test : cubeTest g u A = true) (start : g.spot 0 = 1) : Cubes A v := by
  simp only [cubeTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at test
  intro n hn
  by_cases hi : g.top ≤ n
  · apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (Nat.pow_pos (n:=3) g.positive))
    apply Rat.le_trans (h.above n hi)
    have e := Nat.mul_le_mul_right (n^3) test.1.2
    rw [←Rat.natCast_mul,←Rat.natCast_mul]
    apply Rat.natCast_le_natCast.mpr
    apply Nat.le_trans e
    rw [Nat.mul_comm A,Nat.mul_assoc];exact Nat.le_refl _
  suffices ∀ i, i ≤ g.last → n ≤ g.spot i → (S:Rat)*v n ≤ ((A*n^3:Nat):Rat) from
    this g.last (Nat.le_refl _) (by rw [g.high];omega)
  intro i
  induction i with
  | zero =>
    intro l b
    rw [start] at b
    have m := h.knots 0 l
    rw [start] at m
    rw [show n=1 by omega,Nat.one_pow,Nat.mul_one]
    exact Rat.le_trans m (Rat.natCast_le_natCast.mpr test.1.1)
  | succ i ih =>
    intro l b
    by_cases le : n ≤ g.spot i
    · exact ih (by omega) le
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (h.vex.mono b) (Rat.le_of_lt pos))
    apply Rat.le_trans (h.knots _ l)
    exact Rat.natCast_le_natCast.mpr (Nat.le_trans (test.2 i l)
      (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) 3)))

theorem full_val (us : List Row) (i : Nat) :
    (fullN i us:Rat) = (S:Rat)*allCost (us.map fare) i := by
  induction us with
  | nil => simp only [fullN,List.map_nil,allCost,Rat.mul_zero];rfl
  | cons u us ih =>
    rw [fullN,Rat.natCast_add,val_eq,ih,List.map_cons,allCost,Rat.mul_add]

theorem full_after {N i : Nat} {us : List Row} (ok : ∀ u ∈ us, u.size ≤ N) (hi : N ≤ i) :
    fullN i us = fullN N us + (i-N)*sumRate us := by
  induction us with
  | nil => simp only [fullN,sumRate,Nat.mul_zero,Nat.add_zero]
  | cons u us ih =>
    rw [fullN,fullN,sumRate,Nat.mul_add,beyond_val (ok _ List.mem_cons_self) hi,
      ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))]
    omega

theorem bill_exact {N : Nat} {us : List Row} (ok : ∀ u ∈ us, u.size ≤ N) (i : Nat) :
    (costs us N).bill i = fullN i us := by
  have b : min i N < (costs us N).sums.size := by simp only [costs,Array.size_ofFn];omega
  change atN (costs us N).sums (min i N) + (i-N)*sumRate us = _
  rw [atN,Array.getElem?_eq_getElem b]
  simp only [costs,Array.getElem_ofFn,Option.getD_some]
  rcases Nat.le_total N i with l|l
  · rw [Nat.min_eq_right l,full_after ok l]
  rw [Nat.min_eq_left l,Nat.sub_eq_zero_of_le l,Nat.zero_mul,Nat.add_zero]

theorem over_residual {s : Phase} {g : Mesh} {F R : Price} {N : Nat} {us : List Row}
    (v : Holds g s.hi (line (total F R))) (l : Lower g s.lo (line (total F R)))
    (a : Exact us F) (ok : ∀ u ∈ us, u.size ≤ N)
    {n : Nat} (h : 1 ≤ n) :
    (S:Rat)*line (residue R) n ≤ (over g s (costs us N) n:Rat) := by
  have b := v.query_bound n
  have t := l.hint v 1
  have e : line F 1 = 0 := by rw [a.line,costs_one]
  have u : padCounts (flat n)=flat n := funext fun _ => Nat.max_eq_right h
  have i : (fullN n us:Rat) = (S:Rat)*line F n := by rw [a.line,full_val]
  have y := Rat.natCast_le_natCast.mpr (show query g s.hi n ≤
    query g s.hi n-floorHint g s.lo s.hi 1-fullN n us + floorHint g s.lo s.hi 1+fullN n us by omega)
  rw [Rat.natCast_add,Rat.natCast_add,i] at y
  rw [over,bill_exact ok]
  change _ * (line F n + line R n) ≤ _ at b
  change _ ≤ _ * (line F 1 + line R 1) at t
  change _ * (R (padCounts (flat n))-R (flat 1)) ≤ _
  rw [u]
  rw [e] at t
  generalize query g s.hi n - floorHint g s.lo s.hi 1 - fullN n us = z at y ⊢
  unfold line at *
  grind only

#print axioms over_residual
end Seven.Grid
