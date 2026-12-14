import Branches
import Diagonals
import Primes

namespace Seven.Branches
open Seven.Nesting

def special (C : System) (i : Int) (m : Nat) :=
  ∃ r ∈ C, r.1 = 3*m ∧ r.2 % 3 = i % 3

noncomputable def extra (C : System) (i : Int) (m : Nat) : Nat := by
  classical
  exact if special C i m then 1 else 0

theorem disjoint {C : System} (v : Valid C) {i j : Int} (ne : i%3 ≠ j%3)
    (m : Nat) : extra C i m + extra C j m ≤ 1 := by
  have no : special C i m → special C j m → False := by
    rintro ⟨r,hr,er,hi⟩ ⟨s,hs,es,hj⟩
    have same := uniq v.1 hr hs (er.trans es.symm)
    subst s
    exact ne (hi.symm.trans hj)
  unfold extra
  split <;> split <;> first | omega | exact False.elim (no (by assumption) (by assumption))

theorem single (C : System) (nd : (C.map Prod.fst).Nodup)
    (m : Nat) : counts C m ≤ 1 := by
  induction C with
  | nil => simp [counts]
  | cons r C ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    unfold counts
    rw [List.countP_cons]
    by_cases h : r.1 = m
    · have no : C.countP (fun s => s.1 == m) = 0 := by
        apply List.countP_eq_zero.mpr
        intro s hs
        simp
        exact fun e => nd.1 (List.mem_map.mpr ⟨s,hs,e.trans h.symm⟩)
      rw [no]
      split <;> omega
    · simp [h]
      exact ih nd.2

theorem split_count (C : System) (i : Int) (m : Nat) :
    counts (rows C i) m ≤ counts C m +
      C.countP (fun r => decide (r.1 = 3*m ∧ r.2%3 = i%3)) := by
  unfold counts rows
  rw [List.countP_map,List.countP_filter]
  induction C with
  | nil => simp
  | cons r C ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons]
    simp only [Function.comp_apply,Bool.and_eq_true,beq_iff_eq,live,decide_eq_true_eq] at ih ⊢
    unfold trim at *
    split <;> split <;> split <;> split <;> omega

theorem private_count (C : System) (nd : (C.map Prod.fst).Nodup) (i : Int) (m : Nat) :
    C.countP (fun r => decide (r.1 = 3*m ∧ r.2%3 = i%3)) ≤ extra C i m := by
  unfold extra
  split
  · apply Nat.le_trans _ (single C nd (3*m))
    unfold counts
    clear nd
    have mono (L : System) : L.countP (fun r => decide (r.1 = 3*m ∧ r.2%3 = i%3)) ≤
        L.countP (fun r => r.1 == 3*m) := by
      induction L with
      | nil => simp
      | cons r L ih =>
        rw [List.countP_cons,List.countP_cons]
        simp only [decide_eq_true_eq,beq_iff_eq]
        split <;> split <;> omega
    exact mono C
  · rename_i h
    apply Nat.le_of_eq
    apply List.countP_eq_zero.mpr
    intro r hr
    have no : ¬ (r.1 = 3*m ∧ r.2%3 = i%3) := fun e => h ⟨r,hr,e⟩
    simp [no]

def one : Counts := fun _ => 1
def twice : Counts := fun _ => 2

theorem upper {C : System} (v : Valid C) (i : Int) :
    below (counts (rows C i)) (plus one (extra C i)) :=
  fun m => Nat.le_trans (split_count C i m)
    (Nat.add_le_add (single C v.1 m) (private_count C v.1 i m))

/-- Restrict to counts in [1,2]. An infinite price series need not take
a finite value on arbitrary, unbounded input sequences. -/
structure OnCube (F : Price) : Prop where
  inc : ∀ a v, below one a → below (plus a v) twice → 0 ≤ gain F a v
  diff : ∀ a b v, below one a → below a b → below (plus b v) twice →
    gain F a v ≤ gain F b v

theorem smaller {F : Price} (h : Good F) : OnCube F :=
  ⟨fun a v _ _ => h.inc a v,fun a b v _ le _ => h.diff a b v le⟩

/-- An increasing cost with increasing differences needs only two
diagonal evaluations to exclude the simultaneous covers. -/
theorem pair_bound {F : Price} (good : OnCube F) (x y : Counts)
    (d : ∀ m, x m + y m ≤ 1) :
    F (plus one x) + F (plus one y) ≤ F one + F twice := by
  have h := good.diff one (plus one x) y (fun _ => Nat.le_refl _)
    (fun m => Nat.le_add_right _ _) (by
      intro m; have := d m; simp only [plus,one,twice]; omega)
  let rem : Counts := fun m => 1-(x m+y m)
  have r : plus (plus (plus one x) y) rem = twice := by
    funext m
    have := d m
    simp only [plus,one,twice,rem]
    omega
  have e := good.inc (plus (plus one x) y) rem
    (by intro m; simp only [plus,one]; omega) (by rw [r]; exact fun _ => Nat.le_refl _)
  unfold gain at h e
  rw [r] at e
  grind only

#print axioms pair_bound
end Seven.Branches
