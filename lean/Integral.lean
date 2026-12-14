import Draw

namespace Seven.Five
open Convex Mix Prices Tower 
set_option maxHeartbeats 1500000

/-- A positive linear functional. We use it only on finite sums and
their restrictions and rescalings. No countable additivity is needed. -/
structure Measure (α : Type) where
  value : (α → Rat) → Rat
  add : ∀ f g, value (fun i => f i+g i) = value f + value g
  left : ∀ (c : Rat) f, value (fun i => c*f i) = c*value f
  mono : ∀ {f g}, (∀ i, f i ≤ g i) → value f ≤ value g

variable {α β : Type}

instance : CoeFun (Measure α) (fun _ => (α → Rat) → Rat) := ⟨Measure.value⟩

namespace Measure
variable (x : Measure α)

def mass := x (fun _ => 1)

theorem zero : x (fun _ => 0) = 0 := by
  have a := x.left 0 (fun _ => 1)
  simp only [Rat.zero_mul] at a
  exact a

theorem const (c : Rat) : x (fun _ => c) = c*x.mass := by
  have a := x.left c (fun _ => 1)
  simp only [Rat.mul_one] at a
  exact a

theorem right (f : α → Rat) (c : Rat) : x (fun i => f i*c) = x f*c := by
  simp only [Rat.mul_comm _ c,x.left]

theorem sub (f g : α → Rat) : x (fun i => f i-g i) = x f - x g := by
  have h := x.add (fun i => f i-g i) g
  simp only [show ∀ a b : Rat, a-b+b=a from fun _ _ => by grind only] at h
  grind only

theorem nonneg {f : α → Rat} (h : ∀ i, 0 ≤ f i) : 0 ≤ x f := by
  have a := x.mono (f:=fun _ => 0) h
  rw [x.zero] at a;exact a

theorem pos : 0 ≤ x.mass := x.nonneg (fun _ => by decide +kernel)

theorem over_mean (w : Law β) (f : α → β → Rat) :
    x (fun i => mean (f i) w) = mean (fun j => x (fun i => f i j)) w := by
  induction w with
  | point j => rfl
  | mix a b _ _ _ s t ih jh => simp only [mean,x.add,x.left,ih,jh]

theorem over_tally (f : α → Nat → Rat) (m : Nat) :
    x (fun i => tally (f i) m) = tally (fun j => x (fun i => f i j)) m := by
  induction m with
  | zero => exact x.zero
  | succ m ih => simp only [tally,x.add,ih]

theorem tally_of (f : Nat → α → Rat) (m : Nat) :
    x (fun i => tally (fun j => f j i) m) = tally (fun j => x (f j)) m :=
  x.over_tally (fun i j => f j i) m

def Smaller (y : Measure α) := ∀ f : α → Rat, (∀ i, 0 ≤ f i) → x f ≤ y f
def Supported (P : α → Prop) :=
  ∀ f g : α → Rat, (∀ i, P i → f i ≤ g i) → x f ≤ x g

def times (s : Rat) (h : 0 ≤ s) : Measure α :=
  ⟨fun f => s*x f,(fun f g => by dsimp only;rw [x.add,Rat.mul_add]),
    (fun c f => by dsimp only;rw [x.left];grind only),fun a => Rat.mul_le_mul_of_nonneg_left (x.mono a) h⟩

def compose (y : α → Measure β) : Measure (α × β) :=
  ⟨fun f => x (fun i => y i (fun j => f (i,j))),
    fun _ _ => by simp only [Measure.add],
    fun _ _ => by simp only [Measure.left],
    fun h => x.mono (fun i => (y i).mono (fun j => h (i,j)))⟩

noncomputable def keep (P : α → Prop) : Measure α := by
  classical
  refine ⟨fun f => x (fun i => if P i then f i else 0),?_,?_,?_⟩
  · intro f g
    rw [←x.add]
    dsimp only;congr 1;funext i;split <;> grind only
  · intro c f
    rw [←x.left]
    dsimp only;congr 1;funext i;split <;> grind only
  intro f g h
  apply x.mono;intro i
  split;exact h i;exact Rat.le_refl

theorem keep_small (P : α → Prop) : (x.keep P).Smaller x := by
  classical
  intro f h
  apply x.mono;intro i
  try dsimp only
  split;exact Rat.le_refl;exact h _

theorem keep_supported (P : α → Prop) : (x.keep P).Supported P := by
  classical
  intro f g h
  apply x.mono;intro i
  try dsimp only
  split
  · next e => exact h i e
  exact Rat.le_refl

theorem keep_loss (P : α → Prop) (f : α → Rat)
    (h : ∀ i, 0 ≤ f i) (z : ∀ i, ¬P i → 1 ≤ f i) :
    x.mass - x f ≤ (x.keep P).mass := by
  classical
  rw [mass,←x.sub]
  apply x.mono;intro i
  try dsimp only
  split
  · have := h i;grind only
  · next e => have := z i e;grind only

end Measure

#print axioms Measure.keep_loss
end Seven.Five
