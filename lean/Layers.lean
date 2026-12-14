import Young

/-! Assign one increment of each level to each of the columns, in
order. For equal counts this incurs no loss. -/
namespace Seven.Convex
set_option maxHeartbeats 800000

def tally (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | j+1 => tally f j + f j

def count (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => count f j + f j

theorem tally_mono {f g : Nat → Rat} {e : Nat} (h : ∀ j, j < e → f j ≤ g j) :
    tally f e ≤ tally g e := by
  induction e with
  | zero => exact Rat.le_refl
  | succ e ih =>
    rw [tally,tally]
    exact Rat.le_trans (Rat.add_le_add_right.mpr (ih (fun j lt => h j (by omega))))
      (Rat.add_le_add_left.mpr (h e (by omega)))

theorem tally_eq {f g : Nat → Rat} {e : Nat} (h : ∀ j, j < e → f j = g j) :
    tally f e = tally g e := by
  induction e with
  | zero => rfl
  | succ e ih => rw [tally,tally,ih (fun j lt => h j (by omega)),h e (by omega)]

theorem tally_add (f g : Nat → Rat) (e : Nat) :
    tally (fun j => f j+g j) e = tally f e+tally g e := by
  induction e with
  | zero => change 0=0+0;grind only
  | succ e ih =>
    simp only [tally,ih]
    grind only

theorem tally_left (f : Nat → Rat) (c : Rat) (e : Nat) :
    tally (fun j => c*f j) e = c*tally f e := by
  induction e with
  | zero => change 0=c*0;grind only
  | succ e ih => rw [tally,tally,ih,Rat.mul_add]

theorem count_eq {f g : Nat → Nat} {e : Nat} (h : ∀ j, j < e → f j = g j) :
    count f e = count g e := by
  induction e with
  | zero => rfl
  | succ e ih => rw [count,count,ih (fun j lt => h j (by omega)),h e (by omega)]

theorem count_const (m e : Nat) : count (fun _ => m) e = e*m := by
  induction e with
  | zero => rw [count,Nat.zero_mul]
  | succ e ih => rw [count,ih,Nat.succ_mul]

def part (f : Table) (e j : Nat) : Table := stairs (fun m => delta f (e*m+j))

theorem part_step (f : Table) (e j : Nat) {m : Nat} (hm : 1 ≤ m) :
    delta (part f e j) m = delta f (e*m+j) := prefix_delta _ hm

theorem part_sum (f : Table) (e j m : Nat) :
    tally (fun i => delta f (e*m+i)) j = f (e*m+j) - f (e*m) := by
  induction j with
  | zero => rw [tally,Nat.add_zero]; grind only
  | succ j ih => rw [tally,ih,delta,Nat.add_succ]; grind only

theorem full_parts (f : Table) (e : Nat) {n : Nat} (hn : 1 ≤ n) :
    f e + tally (fun j => part f e j n) e = f (e*n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases q : n=0
    · subst n
      have z (j) : tally (fun i => part f e i 1) j = 0 := by
        induction j with
        | zero => rfl
        | succ j ih => rw [tally,ih,part,prefix_one,Rat.add_zero]
      change f e + tally (fun j => part f e j 1) e = f (e*1)
      rw [z,Nat.mul_one,Rat.add_zero]
    have a := ih (by omega)
    have eq (j) : part f e j (n+1) = part f e j n + delta f (e*n+j) :=
      increment_prefix _ (by omega)
    simp only [eq,tally_add,part_sum,Nat.mul_succ]
    grind only

def upto (x : Nat → Nat) (k : Nat) (j : Nat) := min (x j) k

def selected (x : Nat → Nat) (k : Nat) (j : Nat) :=
  if k < x j then 1 else 0

theorem upto_le (x : Nat → Nat) (k e : Nat) : count (upto x k) e ≤ e*k := by
  induction e with
  | zero => simp [count]
  | succ e ih => rw [count,Nat.succ_mul]; exact Nat.add_le_add ih (Nat.min_le_right _ _)

theorem selected_le (x : Nat → Nat) (k j : Nat) : count (selected x k) j ≤ j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => rw [count,selected];split <;> omega

theorem upto_step (x : Nat → Nat) (k e : Nat) :
    count (upto x (k+1)) e = count (upto x k) e + count (selected x k) e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [count,ih]
    unfold upto selected at *
    split <;> omega

theorem part_advance {f : Table} (v : Vex f) (e : Nat) (x : Nat → Nat) {k : Nat} (hk : 1 ≤ k)
    (j : Nat) :
    f (count (upto x k) e + count (selected x k) j) -
      f (count (upto x k) e) ≤
    tally (fun i => part f e i (upto x (k+1) i)) j -
      tally (fun i => part f e i (upto x k i)) j := by
  induction j with
  | zero =>
    rw [count,Nat.add_zero,tally,tally];grind only
  | succ j ih =>
    rw [count,tally,tally]
    rw [show selected x k j = (if k < x j then 1 else 0) by rfl]
    split
    · next h =>
      have a := v.steps (Nat.add_le_add (upto_le x k e) (selected_le x k j))
      rw [show upto x (k+1) j=k+1 by unfold upto; omega,show upto x k j=k by unfold upto; omega]
      have b := part_step f e j hk
      rw [←Nat.add_assoc]
      unfold delta at *
      grind only
    · next h =>
      have a : upto x (k+1) j = upto x k j := by unfold upto; omega
      rw [a,Nat.add_zero]
      grind only


theorem bound_parts {f : Table} (v : Vex f) (e : Nat) (x : Nat → Nat)
    (ones : ∀ i, i < e → 1 ≤ x i) :
    f (count x e) ≤ f e + tally (fun j => part f e j (x j)) e := by
  have cut (n : Nat) (hn : 1 ≤ n) :
      f (count (upto x n) e) ≤ f e + tally (fun j => part f e j (upto x n j)) e := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : n=0
      · subst n
        have t (i) (hi : i < e) : upto x (0+1) i = 1 := Nat.min_eq_right (ones i hi)
        rw [count_eq (g:=fun _ => 1) t,tally_eq (g:=fun j => part f e j 1)
          (fun j hj => congrArg _ (t j hj)),count_const,full_parts f e (by decide)]
        exact Rat.le_refl
      have a := ih (by omega)
      have b := part_advance v e x (by omega : 1 ≤ n) e
      rw [upto_step]
      grind only
  have big (j) (hj : j < e) : x j ≤ count x e := by
    clear cut ones
    induction e with
    | zero => omega
    | succ e ih =>
      rw [count]
      by_cases h : j=e
      · subst j; omega
      have := ih (by omega)
      omega
  have t (i) (hi : i < e) : upto x (count x e+1) i = x i :=
    Nat.min_eq_left (Nat.le_succ_of_le (big i hi))
  have a := cut (count x e+1) (by omega)
  rw [count_eq t,tally_eq (g:=fun j => part f e j (x j))
    (fun j hj => congrArg _ (t j hj))] at a
  exact a

#print axioms bound_parts
end Seven.Convex
