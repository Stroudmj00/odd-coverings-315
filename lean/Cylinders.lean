import Hinges

/-! Unnormalized counting measure on a full period. The bound on a
single event is proved by disjoint blocks, even for signed residues. -/
namespace Seven.Tower
open Nesting

def grid (n : Nat) : Space Nat := (List.range n).map fun i => (i,(1 : Rat))

theorem nonnegative (n : Nat) : ∀ s ∈ grid n, 0 ≤ s.2 := by
  intro s hs
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
  exact (by decide +kernel : (0 : Rat) ≤ 1)

theorem sum_nat (f : Nat → Bool) (xs : List Nat) :
    total (fun i => if f i then 1 else 0) (xs.map fun i => (i,(1 : Rat))) =
      (xs.countP f : Rat) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,total,ih,List.countP_cons,Rat.natCast_add,Rat.one_mul]
    cases h : f i <;> simp only [Bool.false_eq_true,if_false,if_true] <;> rw [Rat.add_comm] <;> rfl

theorem size (n : Nat) : Nesting.mass (grid n) = (n : Rat) := by
  have e := sum_nat (fun _ => true) (List.range n)
  simpa [Nesting.mass,grid] using e

def matchAt (q : Nat) (y : Int) (x : Nat) : Bool := decide ((x : Int) % q = y % q)

theorem sparse {q : Nat} (_hq : 0 < q) (y : Int) (start : Nat) (xs : List Nat)
    (nd : xs.Nodup) (small : ∀ a ∈ xs, a < q) :
    (xs.map (fun i => start + i)).countP (matchAt q y) ≤ 1 := by
  rw [List.countP_map]
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at nd
    have prev := ih nd.2 (fun i h => small i (List.mem_cons_of_mem _ h))
    rw [List.countP_cons]
    split
    · rename_i h
      have z : xs.countP (matchAt q y ∘ fun i => start+i) = 0 := by
        apply List.countP_eq_zero.mpr
        intro b hb h'
        simp only [Function.comp_apply,matchAt,decide_eq_true_eq] at h h'
        have d := Int.dvd_of_emod_eq_zero
          (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (h.trans h'.symm))
        rw [Int.natCast_add,Int.natCast_add,show (start:Int)+a-(start+b)=(a:Int)-b by omega] at d
        have ha := small a List.mem_cons_self
        have hbb := small b (List.mem_cons_of_mem _ hb)
        have dab := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr d)
        have e : a = b := by
          apply Classical.byContradiction
          intro he
          have := Nat.le_of_dvd (show 0 < ((a:Int)-b).natAbs by omega) dab
          omega
        exact nd.1 (e ▸ hb)
      omega
    · omega

theorem cap {q : Nat} (hq : 0 < q) (y : Int) (k : Nat) :
    total (fun i => if matchAt q y i then 1 else 0) (grid (k*q)) ≤ (k : Rat) := by
  rw [grid,sum_nat]
  apply Rat.natCast_le_natCast.mpr
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,List.range_add,List.countP_append]
    exact Nat.add_le_add ih (sparse hq y _ _ List.nodup_range
      (fun _ h => List.mem_range.mp h))

theorem monotone {F : Price} (g : Good F) {a b : Counts} (h : below a b) : F a ≤ F b := by
  let d := fun i => b i - a i
  have e : plus a d = b := by funext i; exact Nat.add_sub_of_le (h i)
  have z := g.inc a d
  rw [gain,e] at z
  grind only

def column (q : Nat) (R : System) : System :=
  (R.filter fun r => decide (q ∣ r.1)).map (fun r => (r.1/q,r.2))

theorem column_exact {q : Nat} (hq : 0 < q) (R : System) (m : Nat) :
    counts (column q R) m = counts R (q*m) := by
  unfold counts column
  rw [List.countP_map,List.countP_filter]
  apply List.countP_congr
  intro r _
  simp only [Function.comp_apply,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨rfl,d⟩
    exact (Nat.mul_div_cancel' d).symm
  · intro e
    rw [e,Nat.mul_div_cancel_left _ hq]
    exact ⟨rfl,Nat.dvd_mul_right _ _⟩

def selected (q : Nat) (R : System) (x : Nat) : System :=
  R.filter (fun r => matchAt q r.2 x)

def singleton (r : Row) : Counts := fun m => if r.1 = m then 1 else 0

def events (q k : Nat) (R : System) : List (Event Nat Nat) :=
  R.map fun r => ⟨singleton r,matchAt q r.2,(k : Rat)⟩

theorem caps {q : Nat} (hq : 0 < q) (R : System) (k : Nat) :
    ValidCaps (grid (k*q)) (events q k R) := by
  intro e he
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
  exact cap hq r.2 k

theorem cons_counts (r : Row) (R : System) :
    counts (r::R) = plus (counts R) (singleton r) := by
  funext m
  simp [counts,List.countP_cons,plus,singleton]

theorem assoc (x y z : Counts) : plus (plus x y) z = plus x (plus z y) := by
  funext i; simp only [plus]; omega

theorem run_eq (q k : Nat) (R : System) (n : Nat → Counts) (x : Nat) :
    run n (events q k R) x = plus (n x) (counts (selected q R x)) := by
  induction R generalizing n with
  | nil => funext i; simp [events,run,selected,plus,counts]
  | cons r R ih =>
    change run (advance n ⟨singleton r,matchAt q r.2,(k:Rat)⟩) (events q k R) x = _
    rw [ih]
    cases h : matchAt q r.2 x <;>
      simp [advance,h,selected,cons_counts,assoc]

theorem cost_eq (q k : Nat) (R : System) (F : Price) (a : Counts) :
    cost F a (events q k R) = (k : Rat) * (F (plus a (counts R)) - F a) := by
  induction R generalizing a with
  | nil =>
    have e : plus a (counts []) = a := by funext i; simp [plus,counts]
    rw [e]
    change (0:Rat) = _
    grind only
  | cons r R ih =>
    change (k:Rat)*gain F a (singleton r) + cost F (plus a (singleton r)) (events q k R) = _
    rw [ih,assoc,cons_counts,gain]
    grind only

theorem cylinder_step {q : Nat} (hq : 0 < q) (R : System) (k : Nat)
    {F : Price} (good : Good F) (n : Nat → Counts) (a v : Counts)
    (bound : ∀ x, below (n x) a) (room : below (counts R) v) :
    total (fun x => F (plus (n x) (counts (selected q R x)))) (grid (k*q)) ≤
    total (fun x => F (n x)) (grid (k*q)) + (k : Rat)*(F (plus a v)-F a) := by
  have h := nested good _ (nonnegative _) _ (caps hq R k) n a bound
  simp only [run_eq,cost_eq] at h
  have le := monotone good (show below (plus a (counts R)) (plus a v) from
    fun i => Nat.add_le_add_left (room i) _)
  have m := Rat.mul_le_mul_of_nonneg_left le
    (show (0:Rat) ≤ k from Rat.natCast_le_natCast.mpr (Nat.zero_le _))
  grind only

#print axioms cylinder_step
end Seven.Tower
