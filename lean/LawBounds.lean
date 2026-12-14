import Uniform

namespace Seven.Five
open Convex Mix Prices Tower 
set_option maxHeartbeats 1500000

variable {α β γ : Type}

def asMeasure (x : Law α) : Measure α :=
  ⟨fun f => mean f x,mean_add x,fun c f => left x f c,fun h => mean_le h⟩

theorem mean_nn {f : α → Rat} (x : Law α) (a : ∀ i, 0 ≤ f i) : 0 ≤ mean f x :=
  (asMeasure x).nonneg a

theorem mean_limits {f : α → Rat} (x : Law α) {a b : Rat} (h : ∀ i, a ≤ f i ∧ f i ≤ b) :
    a ≤ mean f x ∧ mean f x ≤ b := by
  have l := mean_le (x:=x) (f:=fun _ => a) (g:=f) (fun i => (h i).1)
  have u := mean_le (x:=x) (f:=f) (g:=fun _ => b) (fun i => (h i).2)
  rw [const_mean] at l u
  exact ⟨l,u⟩

def chain (f : α → Law β) : Law α → Law β
  | .point a => f a
  | .mix s t hs ht h x y => .mix s t hs ht h (chain f x) (chain f y)

theorem chain_mean (x : Law α) (f : α → Law β) (g : β → Rat) :
    mean g (chain f x) = mean (fun i => mean g (f i)) x := by
  induction x with
  | point i => rfl
  | mix s t hs ht h l r a b => rw [chain,mean,mean,a,b]

def paired (f : α → β → γ) (x : Law α) (y : Law β) :=
  chain (fun i => Mix.map (f i) y) x

theorem paired_mean (f : α → β → γ) (x : Law α) (y : Law β) (g : γ → Rat) :
    mean g (paired f x y) = mean (fun i => mean (fun j => g (f i j)) y) x := by
  simp only [paired,chain_mean,map_mean]

def three (M : Nat) := geom 3 (by decide) 0 M
def five (M : Nat) := geom 5 (by decide) 0 M

theorem peel_weight {p : Nat} (hp : 0 < p) (i : Nat) :
    (p:Rat)*powW p (i+1) = powW p i := by
  rw [powW_succ,←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hp)),
    Rat.one_mul]

theorem geom_credit (p : Nat) (hp : 0 < p) (k m : Nat) {f : Table} (nn : ∀ i, 0 ≤ f i) :
    ((p-1:Nat):Rat)*tally (fun j => powW p (j+1)*f (k+j)) m ≤ mean f (geom p hp k m) := by
  induction m generalizing k with
  | zero => rw [tally,Rat.mul_zero];exact nn k
  | succ m ih =>
    have e := ih (k+1)
    apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr hp)
    rw [geom,coin_eq,mean,move_mul,Pieces.tally_head,Rat.mul_add,←tally_left,←Rat.mul_assoc,
      peel_weight hp 0,powW_zero,Rat.one_mul,Nat.add_zero]
    have d : tally (fun j => (p:Rat)*(powW p (j+1+1)*f (k+(j+1)))) m =
        tally (fun j => powW p (j+1)*f (k+1+j)) m := by
      apply tally_eq
      intro j _
      rw [←Rat.mul_assoc,peel_weight hp,show k+(j+1)=k+1+j by omega]
    rw [d]
    grind only

def partSum (p m : Nat) (f : Table) := tally (fun j => powW p (j+1)*f j) m

theorem third (m : Nat) {f : Table} (h : ∀ j, 0 ≤ f j) :
    2*partSum 3 m f ≤ mean f (three m) := by
  have z := geom_credit 3 (by decide) 0 m h
  simp only [Nat.zero_add] at z
  exact z

theorem fifth (m : Nat) {f : Table} (h : ∀ j, 0 ≤ f j) :
    4*partSum 5 m f ≤ mean f (five m) := by
  have z := geom_credit 5 (by decide) 0 m h
  simp only [Nat.zero_add] at z
  exact z

theorem bound_sum {p : Nat} (x : Measure α) (m : Nat) (f : Nat → α → Rat)
    (g : Table) (h : ∀ i, i<m → x (f i) ≤ powW p (i+1)*g i) :
    x (fun a => tally (fun i => f i a) m) ≤ partSum p m g := by
  rw [x.tally_of]
  exact tally_mono h

#print axioms geom_credit
end Seven.Five
