import Prefixes

namespace Seven.Tower
open Nesting Diagonal

theorem bounded_powers {p : Nat} (hp : 1 < p) {u v : Rat}
    (h : ∀ k : Nat, ((p^(24+k) : Nat):Rat)*u ≤ v) : u ≤ 0 := by
  apply Classical.byContradiction
  intro ne
  have hu : 0 < u := by grind only
  let a := (v/u).floor + 1
  let k := a.toNat
  have b : k < p^(24+k) :=
    Nat.lt_of_le_of_lt (by omega : k ≤ 24+k) (Nat.lt_pow_self hp)
  have c : a ≤ ((p^(24+k):Nat) : Int) := by omega
  have e := Rat.intCast_le_intCast.mpr c
  rw [Rat.intCast_natCast] at e
  have d : v/u < (a : Rat) := Rat.lt_floor_add_one _
  have r := Rat.div_lt_iff hu |>.mp (show v/u < ((p^(24+k):Nat):Rat) by grind only)
  have hh := h k
  grind only

theorem grow (p h j : Nat) (n : Counts) : below (capacity p n h) (capacity p n (h+j)) := by
  induction j with
  | zero => exact fun _ => Nat.le_refl _
  | succ j ih =>
    intro i
    rw [Nat.add_succ,capacity]
    exact Nat.le_trans (ih _) (Nat.le_add_right _ _)

theorem extend {p : Nat} (hp : 1 < p) (t h j : Nat) {F : Price} (g : Good F) (n : Counts) :
    ((p^j : Nat):Rat) * (headPart p t h F n +
        ((p-1 : Nat):Rat) * F (capacity p n h)) ≤
    headPart p t (h+j) F n + ((p-1 : Nat):Rat) * F (capacity p n h) := by
  induction j with
  | zero => simp [Rat.one_mul]
  | succ j ih =>
    have a := Rat.mul_le_mul_of_nonneg_left ih (Rat.natCast_nonneg (a:=p))
    have b := Rat.natCast_le_natCast.mpr (show 1 ≤ p by omega)
    rw [show ((1:Nat):Rat)=1 by rfl] at b
    have z := Rat.mul_le_mul_of_nonneg_left (monotone g (grow p h j n))
      (Rat.mul_nonneg (Rat.natCast_nonneg (a:=p-1)) (show (0:Rat) ≤ (p:Rat)-1 by grind only))
    rw [show h+(j+1)=h+j+1 by omega,head_succ,Nat.pow_succ,Rat.natCast_mul]
    grind only

theorem pad {p : Nat} (hp : 1 < p) (t h j : Nat) {F : Price} (g : Good F) (n : Nat) :
    ((p^j : Nat):Rat)*raw p t h F (flat n) ≤
    headPart p t (h+j) F (flat n) +
    ((scale*(n-t)*p^(h+j) : Nat):Rat) +
    ((p-1 : Nat):Rat)*F (capacity p (flat n) h) := by
  have a := extend hp t h j g (flat n)
  have r : scale * penalty p t h (flat n) * p^j ≤ scale*(n-t)*p^(h+j) := by
    rw [Nat.pow_add,←Nat.mul_assoc (scale*(n-t)),Nat.mul_assoc scale (n-t)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (flat_penalty hp n t h))
  have y := Rat.natCast_le_natCast.mpr r
  rw [Rat.natCast_mul,Rat.natCast_mul] at y
  unfold raw unit
  unfold headPart at a ⊢
  grind only

theorem partial_upper {p t : Nat} (ht : t < p-1) {V : Nat → Nat} {F : Price}
    (bound : ∀ n, 0 < n → F (flat n) ≤ (V n : Rat)) (n k : Nat) (hn : 0 < n) :
    (p:Rat)*(headPart p t (24+k) F (flat n) + ((scale*(n-t)*p^(24+k) : Nat):Rat)) ≤
      (partialNum p t n V k : Rat) := by
  have a := Rat.mul_le_mul_of_nonneg_left (head_upper ht bound n (23+k) hn)
    (Rat.natCast_nonneg (a:=p))
  rw [show 23+k+1=24+k by omega] at a
  have e : scale*(n-t)*p^(25+k) = p*(scale*(n-t)*p^(24+k)) := by
    rw [show 25+k=24+k+1 by omega,Nat.pow_succ]
    ac_rfl
  rw [combine_partial,e,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul]
  grind only

theorem diagonal_insert {p t : Nat} (hp : 1 < p) (ht : t < p-1)
    {V : Nat → Nat} {F : Price} (g : Good F)
    (bound : ∀ n, 0 < n → F (flat n) ≤ (V n : Rat)) (n h : Nat) (hn : 0 < n) :
    Below p t n V (insertPrice p t h F (flat n)) := by
  intro x hx
  have pp := Rat.natCast_pos.mpr (show 0 < p by omega)
  apply Rat.le_of_mul_le_mul_right _ (positive_denom ht h)
  rw [insert_eq ht]
  have step (j : Nat) :
      ((p^(24+j) : Nat):Rat)*(p:Rat) * (raw p t h F (flat n) - x*(denom p t h : Rat))
        ≤ (p:Rat) * (((p-1 : Nat):Rat)*F (capacity p (flat n) h)) := by
    have a := pad hp t h (24+j) g n
    rw [show h+(24+j)=24+(h+j) by omega] at a
    have c := Rat.mul_le_mul_of_nonneg_left a (Rat.natCast_nonneg (a:=p))
    have z := Rat.le_trans (partial_upper ht bound n (h+j) hn) (hx (h+j))
    have e : denominator p t * p^(h+j) = p^(24+j)*p*denom p t h := by
      rw [denominator,denom,show 25=24+1 by decide,Nat.pow_succ,Nat.pow_add,Nat.pow_add p 24]
      ac_rfl
    rw [e,Rat.natCast_mul,Rat.natCast_mul] at z
    grind only
  have z := bounded_powers hp (u:=raw p t h F (flat n) - x*(denom p t h : Rat))
    (v:=((p-1 : Nat):Rat)*F (capacity p (flat n) h)) (by
      intro j
      apply Rat.le_of_mul_le_mul_left _ pp
      have := step j
      rw [Rat.mul_comm ((p^(24+j) : Nat):Rat) (p:Rat),Rat.mul_assoc] at this
      exact this)
  grind only

#print axioms diagonal_insert
end Seven.Tower
