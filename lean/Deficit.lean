import Sections
namespace Seven.Tower
open Nesting

def unit : Rat := (Diagonal.scale : Rat)

def Adequate (b H : Nat) (F : Price) := ∀ R, Allowed b H R → Covers R →
  ∀ n, below (counts R) n → below Branches.one n → unit ≤ F n

def supplement (F : Price) (n : Counts) (w : Rat) : Price :=
  fun a => F a + w*((a 1 : Rat)-(n 1 : Rat))

theorem supplement_good {F : Price} (good : Good F) (n : Counts) {w : Rat}
    (nw : 0 ≤ w) : Good (supplement F n w) := by
  constructor
  · intro a v
    have i := good.inc a v
    have j := Rat.mul_nonneg nw (Rat.natCast_nonneg (a:=v 1))
    unfold gain supplement
    have e : ((plus a v 1 : Nat) : Rat) = (a 1 : Rat)+(v 1 : Rat) := Rat.natCast_add _ _
    rw [e]
    unfold gain at i
    grind only
  · intro a b v le
    have i := good.diff a b v le
    have e (x : Counts) : ((plus x v 1 : Nat) : Rat) = (x 1 : Rat)+(v 1 : Rat) :=
      Rat.natCast_add _ _
    unfold gain supplement
    rw [e,e]
    unfold gain at i
    grind only

def pureWeight (p : Nat) (n : Counts) : Nat → Nat
  | 0 => 0
  | h+1 => p*pureWeight p n h + n (p^(h+1))

theorem supplement_increment (p h : Nat) (F : Price) (n : Counts) (w : Rat) :
    increment p n (supplement F n w) h = increment p n F h + w*(pureWeight p n h : Rat) := by
  induction h with
  | zero => simp only [increment,pureWeight,show ((0 : Nat) : Rat) = 0 by rfl]; grind only
  | succ h ih =>
    rw [increment,increment,ih,pureWeight,Rat.natCast_add,Rat.natCast_mul]
    have z : ((capacity p n (h+1) 1 : Nat) : Rat) =
        (capacity p n h 1 : Rat) + (n (p^(h+1)) : Rat) := by
      simp only [capacity,plus,layer,Nat.mul_one,Rat.natCast_add]
    unfold supplement
    rw [z]
    grind only

theorem actual_deficit {p b H : Nat} (hp : Prime p) {R : System} (ok : Allowed b H R)
    (cover : Covers R) {n : Counts} (cap : below (counts R) n) (ones : below Branches.one n)
    {F : Price} (good : Good F) (need : Adequate (b*p) H F) (small : F n ≤ unit) :
    (((p^H : Nat) : Rat) - (pureWeight p n H : Rat)) * (unit-F n) ≤ increment p n F H := by
  have w : 0 ≤ unit-F n := by grind only
  have point (x : Nat) : unit ≤ supplement F n (unit-F n) (atLevel p n R H x) := by
    have inc : below n (atLevel p n R H x) := fun _ => Nat.le_add_right _ _
    have z : ((atLevel p n R H x 1 : Nat) : Rat) =
        (n 1 : Rat) + (counts (tailRows p R x H) 1 : Rat) := Rat.natCast_add _ _
    rw [supplement,z]
    by_cases free : counts (tailRows p R x H) 1 = 0
    · have le := need _ (transferred ok x free) (projected hp ok cover x) _
        (counts_le cap x) (fun i => Nat.le_trans (ones i) (inc i))
      rw [free,show ((0:Nat):Rat)=0 by rfl]
      grind only
    · have pos := Rat.natCast_le_natCast.mpr
        (show 1 ≤ counts (tailRows p R x H) 1 by omega)
      rw [show ((1:Nat):Rat)=1 by rfl] at pos
      have a := Rat.mul_le_mul_of_nonneg_left pos w
      have h := monotone good inc
      grind only
  have bound := average (Nat.lt_trans (by decide) hp.1) H cap
    (supplement_good good n w) unit point
  rw [supplement_increment,supplement] at bound
  grind only

theorem inc_pos {F : Price} (g : Good F) (p h : Nat) (n : Counts) :
    0 ≤ increment p n F h := by
  induction h with
  | zero => exact Rat.le_refl
  | succ h ih =>
    have z := Rat.mul_nonneg (Rat.natCast_nonneg (a:=p)) ih
    have d := g.inc (capacity p n h) (layer p (h+1) n)
    rw [increment,capacity]
    unfold gain at d
    grind only

def penalty (p t H : Nat) (n : Counts) := (p-1)*pureWeight p n H - t*p^H

def denom (p t H : Nat) := (p-1-t)*p^H

def raw (p t H : Nat) (F : Price) (n : Counts) : Rat :=
  (denom p t H : Rat) * F n + ((p-1 : Nat) : Rat)*increment p n F H +
    unit*(penalty p t H n : Rat)

def insertPrice (p t H : Nat) (F : Price) : Price :=
  fun n => raw p t H F n / (denom p t H : Rat)

theorem positive_denom {p t : Nat} (ht : t < p-1) (H : Nat) :
    0 < (denom p t H : Rat) :=
  Rat.natCast_pos.mpr (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))

theorem insert_eq {p t : Nat} (ht : t < p-1) (H : Nat) (F : Price) (n : Counts) :
    insertPrice p t H F n * (denom p t H : Rat) = raw p t H F n := by
  have := positive_denom ht H
  exact Rat.div_mul_cancel (by grind only)

theorem penalty_ge {p t : Nat} (ht : t < p-1) (H : Nat) (n : Counts) :
    (denom p t H : Rat) ≤
      ((p-1 : Nat):Rat)*(((p^H : Nat) : Rat) - (pureWeight p n H : Rat)) +
      (penalty p t H n : Rat) := by
  have h : denom p t H + (p-1)*pureWeight p n H ≤ (p-1)*p^H + penalty p t H n := by
    rw [denom,penalty,Nat.sub_mul]
    have z := Nat.mul_le_mul_right (p^H) (Nat.le_of_lt ht)
    omega
  have a := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_add,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul] at a
  grind only

theorem adequate_insert {p t b H : Nat} (hp : Prime p) (ht : t < p-1)
    {F : Price} (g : Good F) (nn : ∀ n, 0 ≤ F n) (need : Adequate (b*p) H F) :
    Adequate b H (insertPrice p t H F) := by
  intro R ok hc n cap ones
  apply Rat.le_of_mul_le_mul_right _ (positive_denom ht H)
  rw [insert_eq ht,raw]
  have ln := Rat.natCast_nonneg (a:=p-1)
  have pn := Rat.natCast_nonneg (a:=penalty p t H n)
  have dn := Rat.natCast_nonneg (a:=denom p t H)
  rcases @Rat.le_total unit (F n) with hi|lo
  · have a := Rat.mul_le_mul_of_nonneg_left hi dn
    have b1 := Rat.mul_nonneg ln (inc_pos g p H n)
    have b2 := Rat.mul_nonneg (show 0 ≤ unit from Rat.natCast_nonneg) pn
    grind only
  · have a := Rat.mul_le_mul_of_nonneg_left (actual_deficit hp ok hc cap ones g need lo) ln
    have y := Rat.mul_le_mul_of_nonneg_right (penalty_ge ht H n)
      (show 0 ≤ unit-F n by grind only)
    have z := Rat.mul_nonneg (nn n) pn
    grind only

#print axioms adequate_insert
end Seven.Tower
