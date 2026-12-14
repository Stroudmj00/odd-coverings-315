import Std

/-! A finite discrete convex minorant and the contact property.
The bound U is allowed to be an arbitrary table of rationals. -/
namespace Seven.Convex
set_option maxHeartbeats 900000
abbrev Table := Nat → Rat
def delta (f : Table) (i : Nat) := f (i+1) - f i

structure Shape (N : Nat) (f : Table) : Prop where
  nn : 0 ≤ f 0
  inc : ∀ i, i < N → 0 ≤ delta f i
  bend : ∀ i, i+2 ≤ N → delta f i ≤ delta f (i+1)

def Under (N : Nat) (f g : Table) := ∀ i, i ≤ N → f i ≤ g i

theorem Shape.steps {N : Nat} {f : Table} (h : Shape N f) {a b : Nat}
    (ab : a ≤ b) (big : b < N) : delta f a ≤ delta f b := by
  induction b with
  | zero => rw [show a=0 by omega]; exact Rat.le_refl
  | succ b ih =>
    by_cases q : a = b+1
    · rw [q]; exact Rat.le_refl
    exact Rat.le_trans (ih (by omega) (by omega)) (h.bend b (by omega))

theorem Shape.mono {N : Nat} {f : Table} (h : Shape N f) {a b : Nat}
    (ab : a ≤ b) (big : b ≤ N) : f a ≤ f b := by
  induction b with
  | zero => rw [show a=0 by omega]; exact Rat.le_refl
  | succ b ih =>
    by_cases q : a = b+1
    · rw [q]; exact Rat.le_refl
    have z := ih (by omega) (by omega)
    have i := h.inc b (by omega)
    unfold delta at i; grind only

theorem Shape.nonneg {N : Nat} {f : Table} (h : Shape N f) {a : Nat}
    (big : a ≤ N) : 0 ≤ f a := Rat.le_trans h.nn (h.mono (Nat.zero_le _) big)

theorem Shape.line {N : Nat} {f : Table} (h : Shape N f) {i j : Nat}
    (ij : i ≤ j) (big : j ≤ N) :
    f i + ((j:Rat)-(i:Rat))*delta f i ≤ f j := by
  induction j with
  | zero => rw [show i=0 by omega]; grind only
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e]; grind only
    have a := ih (by omega) (by omega)
    have b := h.steps (a:=i) (b:=j) (by omega) (by omega)
    rw [Rat.natCast_add]
    unfold delta at *
    grind only

theorem minimizer (f : Table) {l r : Nat} (le : l ≤ r) :
    ∃ k, l ≤ k ∧ k ≤ r ∧ ∀ j, l ≤ j → j ≤ r → f k ≤ f j := by
  induction r with
  | zero =>
    exact ⟨0,le,Nat.le_refl _,fun j _ h => by rw [show j=0 by omega]; exact Rat.le_refl⟩
  | succ r ih =>
    by_cases e : l = r+1
    · exact ⟨l,Nat.le_refl _,le,fun j a b => by rw [show j=l by omega];exact Rat.le_refl⟩
    obtain ⟨k,lo,hi,h⟩ := ih (by omega)
    rcases @Rat.le_total (f k) (f (r+1)) with x|x
    · refine ⟨k,lo,by omega,fun j a b => ?_⟩
      by_cases z : j=r+1
      · rw [z]; exact x
      exact h j a (by omega)
    · refine ⟨r+1,le,Nat.le_refl _,fun j a b => ?_⟩
      by_cases z : j=r+1
      · rw [z]; exact Rat.le_refl
      exact Rat.le_trans x (h j a (by omega))

noncomputable def low (f : Table) (l r : Nat) : Rat :=
  if h : l ≤ r then f (minimizer f h).choose else 0

theorem attains (f : Table) {l r : Nat} (le : l ≤ r) :
    (∀ j, l ≤ j → j ≤ r → low f l r ≤ f j) ∧
    ∃ j, l ≤ j ∧ j ≤ r ∧ low f l r = f j := by
  rw [low,dif_pos le]
  have h := (minimizer f le).choose_spec
  exact ⟨h.2.2,_,h.1,h.2.1,rfl⟩

noncomputable def slope (U : Table) (N i : Nat) (x : Rat) : Rat :=
  low (fun j => (U j-x)/((j:Rat)-(i:Rat))) (i+1) N

theorem step_spec (U : Table) {N i : Nat} (hi : i < N) (x : Rat) :
    (∀ j, i < j → j ≤ N → x+((j:Rat)-(i:Rat))*slope U N i x ≤ U j) ∧
    ∃ j, i < j ∧ j ≤ N ∧ x+((j:Rat)-(i:Rat))*slope U N i x = U j := by
  unfold slope
  obtain ⟨all,j,lo,up,att⟩ := attains (fun j => (U j-x)/((j:Rat)-(i:Rat))) hi
  have n (k : Nat) (h : i < k) : 0 < (k:Rat)-(i:Rat) := by
    have := Rat.natCast_lt_natCast.mpr h; grind only
  constructor
  · intro k h b
    have t := Rat.mul_le_mul_of_nonneg_right (all _ h b) (Rat.le_of_lt (n k h))
    have z := n k h
    rw [Rat.div_mul_cancel (by grind only)] at t
    grind only
  · refine ⟨j,lo,up,?_⟩
    have z := n j lo
    rw [att,Rat.mul_comm ((j:Rat)-(i:Rat)),Rat.div_mul_cancel (by grind only)]
    grind only

noncomputable def minor (U : Table) (N : Nat) : Table
  | 0 => low U 0 N
  | i+1 => minor U N i + slope U N i (minor U N i)

def Incoming (U : Table) (N i : Nat) (b : Rat) : Prop :=
  ∀ j, i ≤ j → j ≤ N → minor U N i + ((j:Rat)-(i:Rat))*b ≤ U j

theorem tight (U : Table) {N i : Nat} (hi : i ≤ N) :
    let b := if i=0 then 0 else delta (minor U N) (i-1)
    Incoming U N i b ∧ ∃ j, i ≤ j ∧ j ≤ N ∧
      minor U N i + ((j:Rat)-(i:Rat))*b = U j := by
  cases i with
  | zero =>
    obtain ⟨all,j,lo,up,att⟩ := attains U (Nat.zero_le N)
    simp only [if_pos,Incoming,minor,Rat.mul_zero,Rat.add_zero]
    exact ⟨all,j,lo,up,att⟩
  | succ i =>
    obtain ⟨all,j,lo,up,att⟩ := step_spec U hi (minor U N i)
    have e : delta (minor U N) i = slope U N i (minor U N i) := by
      rw [delta,minor]; grind only
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,e,Incoming]
    constructor
    · intro k a b
      have z := all k a b
      rw [minor,Rat.natCast_add]
      grind only
    · refine ⟨j,lo,up,?_⟩
      rw [minor,Rat.natCast_add]
      grind only


theorem floor_le (U : Table) {N i : Nat} (hi : i ≤ N) : minor U N i ≤ U i := by
  have h := (tight U hi).1 i (Nat.le_refl _) hi
  grind only

theorem segment (U : Table) {N i : Nat} (hi : i < N) :
    let b := if i=0 then 0 else delta (minor U N) (i-1)
    b ≤ delta (minor U N) i ∧
    (minor U N i < U i → b = delta (minor U N) i) := by
  let g := minor U N
  let b := if i=0 then 0 else delta g (i-1)
  have e : delta g i = slope U N i (g i) := by
    unfold delta g; rw [minor]; grind only
  obtain ⟨prev,k,kl,ku,pk⟩ := tight U (Nat.le_of_lt hi)
  obtain ⟨next,j,jl,ju,nj⟩ := step_spec U hi (g i)
  have a : b ≤ delta g i := by
    rw [e]
    apply Rat.le_of_mul_le_mul_left _ (show 0 < (j:Rat)-(i:Rat) from by
      have := Rat.natCast_lt_natCast.mpr jl; grind only)
    have v := prev j (Nat.le_of_lt jl) ju
    change g i + ((j:Rat)-(i:Rat))*b ≤ U j at v
    grind only
  refine ⟨a,?_⟩
  intro ne
  change g i + ((k:Rat)-(i:Rat))*b = U k at pk
  have lt : i < k := by
    by_cases q : i=k
    · subst k
      change g i < U i at ne
      grind only
    omega
  have u := next k lt ku
  have rev : delta g i ≤ b := by
    rw [e]
    apply Rat.le_of_mul_le_mul_left _ (show 0 < (k:Rat)-(i:Rat) from by
      have := Rat.natCast_lt_natCast.mpr lt; grind only)
    grind only
  exact Rat.le_antisymm a rev

theorem dominates {N : Nat} {V U : Table} (h : Shape N V) (le : Under N V U) :
    Under N V (minor U N) := by
  intro i hi
  induction i with
  | zero =>
    obtain ⟨j,lo,up,att⟩ := (attains U (Nat.zero_le N)).2
    rw [minor,att]
    exact Rat.le_trans (h.mono lo up) (le j up)
  | succ i ih =>
    have z := ih (by omega)
    obtain ⟨j,lo,up,att⟩ := (step_spec U hi (minor U N i)).2
    have a := Rat.le_trans (h.line (Nat.le_of_lt lo) up) (le j up)
    rw [minor]
    apply Rat.le_of_mul_le_mul_left _ (show 0 < (j:Rat)-(i:Rat) from by
      have := Rat.natCast_lt_natCast.mpr lo; grind only)
    have q : 1 ≤ (j:Rat)-(i:Rat) := by
      have s := Rat.natCast_le_natCast.mpr (show i+1 ≤ j from lo)
      rw [Rat.natCast_add] at s; grind only
    have u := Rat.mul_nonneg (show 0 ≤ (j:Rat)-(i:Rat)-1 by grind only)
      (show 0 ≤ minor U N i-V i by grind only)
    unfold delta at a; grind only

theorem bend_minor (U : Table) {N : Nat} {i : Nat} (h : i+2 ≤ N) :
    delta (minor U N) i ≤ delta (minor U N) (i+1) :=
  (segment U (show i+1 < N from h)).1

theorem minor_shape {N : Nat} {V U : Table} (h : Shape N V) (le : Under N V U) :
    Shape N (minor U N) := by
  refine ⟨Rat.le_trans h.nn (dominates h le _ (Nat.zero_le _)),?_, fun _ a => bend_minor U a⟩
  intro i hi
  induction i with
  | zero => exact (segment U hi).1
  | succ i ih => exact Rat.le_trans (ih (by omega)) (bend_minor U hi)

theorem dichotomy (x y : Rat) : x < y ∨ y ≤ x := by
  by_cases h : x < y
  · exact .inl h
  exact .inr (Rat.not_lt.mp h)

theorem residual {N : Nat} {W f : Table} (hw : Shape N W) (hf : Shape N f) :
    let U := fun i => W i - f i
    Shape N (fun i => W i - minor U N i) := by
  let U := fun i => W i - f i
  let g := minor U N
  have cap (i : Nat) (hi : i ≤ N) : g i ≤ W i - f i := floor_le U hi
  have a (i : Nat) (hi : i < N) : delta g i ≤ delta W i := by
    induction i with
    | zero =>
      rcases dichotomy (g 0) (U 0) with e|e
      · have eq : 0 = delta g 0 := (segment U hi).2 e
        rw [←eq]; exact hw.inc _ hi
      · have s := cap 1 hi
        have z := hf.inc 0 hi
        change W 0 - f 0 ≤ g 0 at e
        unfold delta at *; grind only
    | succ i ih =>
      rcases dichotomy (g (i+1)) (U (i+1)) with e|e
      · have eq : delta g i = delta g (i+1) := (segment U hi).2 e
        exact Rat.le_trans (eq ▸ ih (by omega) : delta g (i+1) ≤ delta W i) (hw.bend _ hi)
      · have s := cap (i+2) hi
        have z := hf.inc (i+1) hi
        change W (i+1) - f (i+1) ≤ g (i+1) at e
        unfold delta at *; grind only
  change Shape N (fun i => W i - g i)
  constructor
  · have s := cap 0 (Nat.zero_le _)
    have := hf.nn
    grind only
  · intro i hi
    have z := a i hi
    unfold delta at *; grind only
  · intro i hi
    rcases dichotomy (g (i+1)) (U (i+1)) with e|e
    · have eq : delta g i = delta g (i+1) := (segment U hi).2 e
      have z := hw.bend i hi
      unfold delta at *; grind only
    · have r := cap i (by omega)
      have s := cap (i+2) hi
      have z := hf.bend i hi
      change W (i+1) - f (i+1) ≤ g (i+1) at e
      unfold delta at *; grind only

/-- Prescribe a larger total diagonal without weakening either summand.
This permits outward rounding at a whole table of common inputs. -/
theorem divide {N : Nat} {W f g : Table} (hw : Shape N W) (hf : Shape N f)
    (hg : Shape N g) (le : Under N (fun i => f i + g i) W) :
    ∃ a b : Table, Shape N a ∧ Shape N b ∧ Under N f a ∧ Under N g b ∧
       ∀ i, a i + b i = W i := by
  let U := fun i => W i-f i
  have c : Under N g U := by
    intro i hi
    have := le i hi
    unfold U; grind only
  refine ⟨_,_,residual hw hf,minor_shape hg c,?_,dominates hg c,?_⟩
  · intro i hi
    have z := floor_le U hi
    change f i ≤ W i - minor U N i
    change minor U N i ≤ W i - f i at z
    grind only
  · intro i; grind only

#print axioms divide
end Seven.Convex
