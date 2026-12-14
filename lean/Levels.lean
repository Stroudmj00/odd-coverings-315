import Cylinders
namespace Seven.Tower
open Nesting

def layer (p e : Nat) (n : Counts) : Counts := fun m => n (p^e*m)

def capacity (p : Nat) (n : Counts) : Nat → Counts
  | 0 => n
  | e+1 => plus (capacity p n e) (layer p (e+1) n)

def tailRows (p : Nat) (R : System) (x : Nat) : Nat → System
  | 0 => []
  | e+1 => tailRows p R x e ++ selected (p^(e+1)) (column (p^(e+1)) R) x

def atLevel (p : Nat) (n : Counts) (R : System) (e x : Nat) :=
  plus n (counts (tailRows p R x e))

theorem append_counts (A B : System) :
    counts (A++B) = plus (counts A) (counts B) := by
  funext i; exact List.countP_append

theorem zero_level (p : Nat) (n : Counts) (R : System) (x : Nat) :
    atLevel p n R 0 x = n := by
  funext i; simp [atLevel,tailRows,counts,plus]

theorem next_level (p : Nat) (n : Counts) (R : System) (e x : Nat) :
    atLevel p n R (e+1) x = plus (atLevel p n R e x)
      (counts (selected (p^(e+1)) (column (p^(e+1)) R) x)) := by
  funext i; simp only [atLevel,tailRows,append_counts,plus,Nat.add_assoc]

theorem subcounts (R : System) (f : Row → Bool) :
    below (counts (R.filter f)) (counts R) := by
  intro i
  induction R with
  | nil => simp [counts]
  | cons r R ih =>
    unfold counts at *
    cases e : f r <;> simp [e,List.countP_cons] <;> omega

theorem room {p : Nat} (hp : 0 < p) (e : Nat) {n : Counts} {R : System}
    (cap : below (counts R) n) :
    below (counts (column (p^e) R)) (layer p e n) := by
  intro m
  rw [column_exact (Nat.pow_pos hp)]
  exact cap _

theorem level_le {p : Nat} (hp : 0 < p) (e x : Nat) {n : Counts} {R : System}
    (cap : below (counts R) n) : below (atLevel p n R e x) (capacity p n e) := by
  induction e with
  | zero => rw [zero_level,capacity]; exact fun _ => Nat.le_refl _
  | succ e ih =>
    rw [next_level,capacity]
    intro m
    exact Nat.add_le_add (ih m)
      (Nat.le_trans (subcounts _ _ m) (room hp (e+1) cap m))

def increment (p : Nat) (n : Counts) (F : Price) : Nat → Rat
  | 0 => 0
  | e+1 => (p : Rat) * increment p n F e +
      (F (capacity p n (e+1)) - F (capacity p n e))

theorem period_sum {p : Nat} (hp : 0 < p) (e k : Nat)
    {n : Counts} {R : System} (cap : below (counts R) n)
    {F : Price} (g : Good F) :
    total (fun x => F (atLevel p n R e x)) (grid (k*p^e)) ≤
      ((k*p^e : Nat) : Rat) * F n + (k:Rat)*increment p n F e := by
  induction e generalizing k with
  | zero =>
    simp only [zero_level,const_total,size,increment,Rat.mul_zero,Rat.add_zero]
    exact Rat.le_refl
  | succ e ih =>
    have prev := ih (k*p)
    rw [Nat.mul_assoc,Nat.mul_comm p (p^e),← Nat.pow_succ,Rat.natCast_mul k p] at prev
    have last := cylinder_step (Nat.pow_pos (n:=e+1) hp) (column (p^(e+1)) R)
      k g (atLevel p n R e) (capacity p n e) (layer p (e+1) n) (fun x => level_le hp e x cap) (room hp _ cap)
    simp only [next_level,increment,capacity]
    grind only

theorem average {p : Nat} (hp : 0 < p) (h : Nat)
    {n : Counts} {R : System} (cap : below (counts R) n)
    {F : Price} (g : Good F) (b : Rat)
    (valid : ∀ x, b ≤ F (atLevel p n R h x)) :
    ((p^h : Nat) : Rat)*(b-F n) ≤ increment p n F h := by
  have a := period_sum hp h 1 cap g
  rw [Nat.one_mul,show ((1:Nat):Rat)=1 by rfl,Rat.one_mul] at a
  have low : Nesting.mass (grid (p^h)) * b ≤
      total (fun x => F (atLevel p n R h x)) (grid (p^h)) := by
    rw [← const_total]
    generalize he : grid (p^h) = xs
    have nn := nonnegative (p^h)
    rw [he] at nn
    clear he a
    induction xs with
    | nil => exact Rat.le_refl
    | cons s xs ih =>
      obtain ⟨x,w⟩ := s
      have z := Rat.mul_le_mul_of_nonneg_left (valid x)
        (show 0 ≤ w from nn (x,w) List.mem_cons_self)
      have u := ih fun x hx => nn x (List.mem_cons_of_mem _ hx)
      simp only [total]
      grind only
  rw [size] at low
  grind only

#print axioms average
end Seven.Tower
