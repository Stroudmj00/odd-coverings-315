import Std

/-! Finite prime fibres with arbitrary rational weights. Events may overlap
in any way. No assumption on the cardinality of the set of coordinates. -/
namespace Seven.Nesting

abbrev Vec (ι : Type) := ι → Nat
variable {ι α : Type}

def below (a b : Vec ι) : Prop := ∀ i, a i ≤ b i
def plus (a v : Vec ι) : Vec ι := fun i => a i + v i
def gain (F : Vec ι → Rat) (a v : Vec ι) : Rat := F (plus a v) - F a

structure Good (F : Vec ι → Rat) : Prop where
  inc : ∀ a v, 0 ≤ gain F a v
  diff : ∀ a b v, below a b → gain F a v ≤ gain F b v

structure Event (ι α : Type) where
  v : Vec ι
  hit : α → Bool
  cap : Rat

abbrev Space (α : Type) := List (α × Rat)

def total (f : α → Rat) : Space α → Rat
  | [] => 0
  | (x,w)::xs => w * f x + total f xs

def mass (xs : Space α) := total (fun _ => 1) xs

def advance (n : α → Vec ι) (e : Event ι α) (x : α) : Vec ι :=
  if e.hit x then plus (n x) e.v else n x

def run (n : α → Vec ι) : List (Event ι α) → α → Vec ι
  | [] => n
  | e::es => run (advance n e) es

def cost (F : Vec ι → Rat) (a : Vec ι) : List (Event ι α) → Rat
  | [] => 0
  | e::es => e.cap * gain F a e.v + cost F (plus a e.v) es

def ValidCaps (xs : Space α) (es : List (Event ι α)) : Prop :=
  ∀ e ∈ es, total (fun x => if e.hit x then 1 else 0) xs ≤ e.cap

theorem one_step {F : Vec ι → Rat} (good : Good F)
    (n : α → Vec ι) (a : Vec ι) (e : Event ι α)
    (bound : ∀ x, below (n x) a) (xs : Space α)
    (nn : ∀ s ∈ xs, 0 ≤ s.2) :
    total (fun x => F (advance n e x)) xs ≤ total (fun x => F (n x)) xs +
      total (fun x => if e.hit x then 1 else 0) xs * gain F a e.v := by
  induction xs with
  | nil => simp [total,Rat.add_zero]
  | cons s xs ih =>
    obtain ⟨x,w⟩ := s
    have prev := ih fun s h => nn s (List.mem_cons_of_mem _ h)
    have hw : 0 ≤ w := nn (x,w) List.mem_cons_self
    have h : F (advance n e x) ≤ F (n x) + (if e.hit x then 1 else 0) * gain F a e.v := by
      cases he : e.hit x with
      | false => simp [advance,he,Rat.add_zero]
      | true =>
        have d := good.diff (n x) a e.v (bound x)
        simp only [advance,he,if_true,Rat.one_mul]
        unfold gain at d ⊢
        grind only
    have step := Rat.mul_le_mul_of_nonneg_left h hw
    simp only [total]
    grind only

theorem nested {F : Vec ι → Rat} (good : Good F)
    (xs : Space α) (nn : ∀ s ∈ xs, 0 ≤ s.2)
    (es : List (Event ι α)) (caps : ValidCaps xs es)
    (n : α → Vec ι) (a : Vec ι) (bound : ∀ x, below (n x) a) :
    total (fun x => F (run n es x)) xs ≤
      total (fun x => F (n x)) xs + cost F a es := by
  induction es generalizing n a with
  | nil => simp [run,cost,Rat.add_zero]
  | cons e es ih =>
    have next : ∀ x, below (advance n e x) (plus a e.v) := by
      intro x i
      have h := bound x i
      cases he : e.hit x <;> simp [advance,he,plus] <;> omega
    have last := ih (fun z h => caps z (List.mem_cons_of_mem _ h)) (advance n e) (plus a e.v) next
    have first := one_step good n a e bound xs nn
    have pay := Rat.mul_le_mul_of_nonneg_right (caps e List.mem_cons_self) (good.inc a e.v)
    rw [run,cost]
    grind only

theorem lower (xs : Space α) (f : α → Rat)
    (h : ∀ s ∈ xs, 0 ≤ s.2 ∧ 1 ≤ f s.1) :
    mass xs ≤ total f xs := by
  unfold mass
  induction xs with
  | nil => exact Rat.le_refl
  | cons s xs ih =>
    obtain ⟨x,w⟩ := s
    have hi := h (x,w) List.mem_cons_self
    have prev := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    have step : w * 1 ≤ w * f x := Rat.mul_le_mul_of_nonneg_left hi.2 hi.1
    simp only [total]
    grind only

theorem const_total (xs : Space α) (c : Rat) :
    total (fun _ => c) xs = mass xs * c := by
  unfold mass
  induction xs with
  | nil => simp [total]
  | cons s xs ih =>
    obtain ⟨x,w⟩ := s
    simp only [total]
    grind only

/-- The deficit bound with unnormalized surviving mass. The cap is for
each individual event, with respect to the original measure. -/
theorem deficit {F : Vec ι → Rat} (good : Good F) (xs : Space α)
    (es : List (Event ι α)) (caps : ValidCaps xs es)
    (a : Vec ι) (pure : Rat) (survive : 1-pure ≤ mass xs) (small : F a ≤ 1)
    (cover : ∀ s ∈ xs, 0 ≤ s.2 ∧ 1 ≤ F (run (fun _ => a) es s.1)) :
    (1-pure)*(1-F a) ≤ cost F a es := by
  have h := nested good xs (fun s hs => (cover s hs).1) es caps (fun _ => a) a
    (fun _ _ => Nat.le_refl _)
  rw [const_total] at h
  have l := lower xs (fun x => F (run (fun _ => a) es x)) cover
  have m := Rat.mul_le_mul_of_nonneg_right survive (show 0 ≤ 1-F a by grind only)
  grind only

#print axioms deficit
end Seven.Nesting
