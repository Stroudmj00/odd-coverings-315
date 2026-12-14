import Spread
import Insertion

namespace Seven.Mix
variable {α β : Type}
set_option maxHeartbeats 1200000

def On (P : α → Prop) : Law α → Prop
  | .point a => P a
  | .mix _ _ _ _ _ x y => On P x ∧ On P y

theorem on_mono {P Q : α → Prop} {x : Law α} (h : On P x) (le : ∀ i, P i → Q i) :
    On Q x := by
  induction x with
  | point i => exact le i h
  | mix _ _ _ _ _ _ _ l r => exact ⟨l h.1,r h.2⟩

theorem on_mean {P : α → Prop} {x : Law α} (h : On P x)
    {f g : α → Rat} (le : ∀ a, P a → f a ≤ g a) : mean f x ≤ mean g x := by
  induction x with
  | point a => exact le a h
  | mix s t hs ht _ _ _ l r =>
    rw [mean,mean]
    exact Rat.le_trans (Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_left (l h.1) hs))
      (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left (r h.2) ht))

theorem mean_le {x : Law α} {f g : α → Rat} (le : ∀ a, f a ≤ g a) :
    mean f x ≤ mean g x := by
  have e : On (fun _ => True) x := by
    induction x with
    | point => exact True.intro
    | mix _ _ _ _ _ _ _ l r => exact ⟨l,r⟩
  exact on_mean e (fun a _ => le a)

theorem on_eq {P : α → Prop} {x : Law α} (h : On P x)
    {f g : α → Rat} (e : ∀ a, P a → f a = g a) : mean f x = mean g x :=
  Rat.le_antisymm (on_mean h (fun a z => by rw [e a z];exact Rat.le_refl))
    (on_mean h (fun a z => by rw [e a z];exact Rat.le_refl))

theorem mean_sub (x : Law α) (f g : α → Rat) :
    mean (fun a => f a - g a) x = mean f x - mean g x := by
  induction x with
  | point => rfl
  | mix _ _ _ _ _ _ _ l r => simp only [mean,l,r]; grind only

theorem swap (x : Law α) (y : Law β) (f : α → β → Rat) :
    mean (fun a => mean (f a) y) x = mean (fun b => mean (fun a => f a b) x) y := by
  induction x with
  | point => rfl
  | mix _ _ _ _ _ _ _ l r =>
    simp only [mean,l,r,mean_add,left]

def map (f : α → β) : Law α → Law β
  | .point a => .point (f a)
  | .mix s t hs ht h x y => .mix s t hs ht h (map f x) (map f y)

theorem map_mean (x : Law α) (f : α → β) (u : β → Rat) :
    mean u (map f x) = mean (fun a => u (f a)) x := by
  induction x with
  | point => rfl
  | mix _ _ _ _ _ _ _ l r => rw [map,mean,mean,l,r]

open Tower

def coin (p : Nat) (hp : 0 < p) (x y : Law α) : Law α :=
  .mix (1-(p:Rat)⁻¹) (p:Rat)⁻¹ (by
    have pos := Rat.natCast_pos.mpr hp
    have inv := Rat.inv_pos.mpr pos
    have a := Rat.natCast_le_natCast.mpr (show 1 ≤ p from hp)
    have b := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt inv)
    rw [Rat.inv_mul_cancel _ (by grind only)] at b
    grind only) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hp)))
    (by grind only) x y

def geom (p : Nat) (hp : 0 < p) (k : Nat) : Nat → Law Nat
  | 0 => .point k
  | h+1 => coin p hp (.point k) (geom p hp (k+1) h)

theorem support (p : Nat) (hp : 0 < p) (k h : Nat) :
    On (fun i => k ≤ i ∧ i ≤ k+h) (geom p hp k h) := by
  induction h generalizing k with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ h ih =>
    exact ⟨⟨Nat.le_refl _,by omega⟩,on_mono (ih (k+1)) (by intros; omega)⟩

theorem coin_eq (p : Nat) (hp : 0 < p) (x y : Law α) (f : α → Rat) :
    (p:Rat)*mean f (coin p hp x y) = ((p-1:Nat):Rat)*mean f x + mean f y := by
  have pos := Rat.natCast_pos.mpr hp
  have iv := Rat.mul_inv_cancel (p:Rat) (by grind only)
  rw [coin,mean,pred_cast hp]
  grind only

theorem roll_eq (p : Nat) (hp : 0 < p) (k h : Nat) (f : Nat → Rat) :
    ((p^h:Nat):Rat)*mean f (geom p hp k h) = roll p f k h := by
  induction h generalizing k with
  | zero => change 1*f k=f k; rw [Rat.one_mul]
  | succ h ih =>
    rw [geom,roll,Nat.pow_succ,Rat.natCast_mul,Rat.mul_assoc,coin_eq,mean,←ih]; grind only

open Convex

theorem sampled (x : Law Nat) {f : Table} (v : Vex f) :
    ∃ xs : Family, ∀ n, Convex.cost n xs = mean (fun i => f (n i)) x := by
  induction x with
  | point i =>
    refine ⟨[⟨i,f,v⟩],fun n => ?_⟩
    simp only [Convex.cost,Rat.add_zero,mean]
  | mix s t hs ht eq _ _ l r =>
    obtain ⟨xs,a⟩ := l
    obtain ⟨ys,b⟩ := r
    refine ⟨times s hs xs ++ times t ht ys, fun n => ?_⟩
    rw [cost_cat,times_cost,times_cost,mean,a,b]

#print axioms roll_eq
end Seven.Mix
