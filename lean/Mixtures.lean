import Reduction

/-! Finite rational laws. The last three coordinates can have any joint law. -/
namespace Seven.Mix

inductive Law (α : Type) where
  | point (a : α)
  | mix (s t : Rat) (hs : 0 ≤ s) (ht : 0 ≤ t) (sum : s+t=1) (x y : Law α)

variable {α β : Type}

def mean (f : α → Rat) : Law α → Rat
  | .point a => f a
  | .mix s t _ _ _ x y => s * mean f x + t * mean f y

theorem const_mean (x : Law α) (q : Rat) : mean (fun _ => q) x = q := by
  induction x with
  | point => rfl
  | mix s t _ _ sum _ _ l r =>
    rw [mean,l,r,← Rat.add_mul,sum,Rat.one_mul]

theorem mean_add (x : Law α) (f g : α → Rat) :
    mean (fun a => f a + g a) x = mean f x + mean g x := by
  induction x with
  | point => rfl
  | mix _ _ _ _ _ _ _ l r =>
    simp only [mean,l,r]
    grind only

theorem left (x : Law α) (f : α → Rat) (q : Rat) :
    mean (fun a => q * f a) x = q * mean f x := by
  induction x with
  | point => rfl
  | mix _ _ _ _ _ _ _ l r =>
    simp only [mean,l,r]
    grind only

theorem right (x : Law α) (f : α → Rat) (q : Rat) :
    mean (fun a => f a * q) x = mean f x * q := by
  induction x with
  | point => rfl
  | mix _ _ _ _ _ _ _ l r =>
    simp only [mean,l,r]
    grind only

abbrev Joint := Root × Cell × Cell
def point (l : Layout) (u : Cell) (j : Joint) : Point := ⟨l,u,j.1,j.2.1,j.2.2⟩

#print axioms mean_add
end Seven.Mix
