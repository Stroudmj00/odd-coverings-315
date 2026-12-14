import Deficit
namespace Seven.Tower
open Nesting

theorem sum_built {F G : Price} (f : Built F) (g : Built G) :
    Built (fun n => F n + G n) := by
  induction g generalizing F with
  | constant a =>
    induction f with
    | constant b => exact Built.constant (b+a)
    | @weighted f _ t L w hw ih =>
      have e : (fun n => f n + w*hingePrice t L n + a) =
          (fun n => (f n + a) + w*hingePrice t L n) := by funext n; grind only
      rw [e]; exact .weighted ih t L w hw
  | @weighted g _ t L w hw ih =>
    simp only [← Rat.add_assoc]
    exact .weighted (ih f) t L w hw

theorem scale_built {F : Price} (f : Built F) {q : Rat} (hq : 0 ≤ q) :
    Built (fun n => q * F n) := by
  induction f with
  | constant a => exact .constant _
  | @weighted f _ t L w hw ih =>
    simp only [Rat.mul_add,← Rat.mul_assoc]
    exact .weighted ih t L (q*w) (Rat.mul_nonneg hq hw)

theorem dot_append (x : Counts) (a b : Linear) :
    dot x (a++b) = dot x a + dot x b := by
  induction a with
  | nil => simp [dot]
  | cons z zs ih => cases z; simp [dot,ih,Nat.add_assoc]

def expand (p : Nat) (L : Linear) : Nat → Linear
  | 0 => L
  | h+1 => expand p L h ++ L.map fun z => (p^(h+1)*z.1,z.2)

theorem dot_expand (p : Nat) (L : Linear) (h : Nat) (n : Counts) :
    dot n (expand p L h) = dot (capacity p n h) L := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [expand,dot_append,ih,capacity,linear_add]
    congr 1
    clear ih
    induction L with
    | nil => rfl
    | cons z zs ih => cases z; simp only [List.map_cons,dot,ih,layer]

theorem subst_built {F : Price} (f : Built F) (p h : Nat) :
    Built (fun n => F (capacity p n h)) := by
  induction f with
  | constant a => exact .constant _
  | @weighted f _ t L w hw ih =>
    have e : (fun n => hingePrice t L (capacity p n h)) = hingePrice t (expand p L h) := by
      funext n; unfold hingePrice; rw [dot_expand]
    have d := Built.weighted ih t (expand p L h) w hw
    rw [←e] at d
    exact d

def powers (p : Nat) : Nat → Linear
  | 0 => []
  | h+1 => (p^(h+1),1) :: (powers p h).map (fun z => (z.1,p*z.2))

theorem dot_scale (n : Counts) (L : Linear) (c : Nat) :
    dot n (L.map fun z => (z.1,c*z.2)) = c*dot n L := by
  induction L with
  | nil => simp [dot]
  | cons z zs ih => cases z; simp [dot,ih,Nat.mul_add,Nat.mul_assoc]

theorem powers_eq (p h : Nat) (n : Counts) : dot n (powers p h) = pureWeight p n h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [powers,dot,dot_scale,ih,pureWeight,Nat.one_mul,Nat.add_comm]

def headPart (p t h : Nat) (F : Price) : Price :=
  fun n => (denom p t h : Rat)*F n + ((p-1 : Nat) : Rat)*increment p n F h -
    ((p-1 : Nat) : Rat)*F (capacity p n h)

theorem head_succ (p t h : Nat) (F : Price) (n : Counts) :
    headPart p t (h+1) F n = (p:Rat)*headPart p t h F n +
      ((p-1 : Nat):Rat)*((p:Rat)-1)*F (capacity p n h) := by
  have e : denom p t (h+1) = p*denom p t h := by
    unfold denom; rw [Nat.pow_succ,Nat.mul_comm p,Nat.mul_assoc]
  unfold headPart
  rw [e,Rat.natCast_mul,increment]
  grind only

theorem head_start {p t : Nat} (ht : t < p-1) (F : Price) (n : Counts) :
    headPart p t 1 F n = ((((p-1-t)*p-(p-1) : Nat) : Rat))*F n := by
  have hp : p-1 ≤ (p-1-t)*p :=
    Nat.le_trans (Nat.sub_le p 1) (Nat.le_mul_of_pos_left p (by omega))
  have e := congrArg (fun z : Nat => (z:Rat)) (Nat.sub_add_cancel hp)
  change (((p-1-t)*p-(p-1)+(p-1) : Nat) : Rat) = (((p-1-t)*p : Nat) : Rat) at e
  rw [Rat.natCast_add] at e
  have z := congrArg (fun a : Rat => a*F n) e
  rw [headPart,denom,Nat.pow_one,increment,increment,show capacity p n 0 = n by rfl]
  grind only

theorem head_built {p t : Nat} (ht : t < p-1) {F : Price} (f : Built F) (h : Nat) :
    Built (headPart p t (h+1) F) := by
  induction h with
  | zero =>
    rw [show headPart p t (0+1) F = _ from funext (head_start ht F)]
    exact scale_built f Rat.natCast_nonneg
  | succ h ih =>
    have hp := Rat.natCast_le_natCast.mpr (show 1 ≤ p by omega)
    rw [show ((1:Nat):Rat)=1 by rfl] at hp
    rw [show headPart p t (h+1+1) F = _ from funext (head_succ p t (h+1) F)]
    exact sum_built (scale_built ih Rat.natCast_nonneg)
      (scale_built (subst_built f p _) (Rat.mul_nonneg Rat.natCast_nonneg (by grind only)))

theorem insert_built {p t : Nat} (ht : t < p-1) {F : Price} (f : Built F)
    {h : Nat} (hh : 0 < h) : Built (insertPrice p t h F) := by
  cases h with
  | zero => omega
  | succ k =>
    let h := k+1
    have a := sum_built (head_built ht f k) (scale_built (subst_built f p h)
      (Rat.natCast_nonneg (a:=p-1)))
    let L := (powers p h).map (fun z => (z.1,(p-1)*z.2))
    have z := Built.weighted a (t*p^h) L unit Rat.natCast_nonneg
    have e (n : Counts) : hingePrice (t*p^h) L n = (penalty p t h n : Rat) := by
      unfold hingePrice L
      rw [dot_scale,powers_eq]
      rfl
    simp only [e,headPart] at z
    dsimp only [h] at z
    simp only [Rat.sub_add_cancel] at z
    have pos := Rat.inv_pos.mpr (positive_denom ht h)
    have y := scale_built z (show 0 ≤ (denom p t h : Rat)⁻¹ by grind only)
    change Built (fun n => (denom p t h : Rat)⁻¹ * raw p t h F n) at y
    have same : insertPrice p t h F = (fun n => (denom p t h : Rat)⁻¹ * raw p t h F n) := by
      funext n; rw [insertPrice,Rat.div_def,Rat.mul_comm]
    rw [←same] at y
    exact y

theorem insert_nn {p t : Nat} (ht : t < p-1) {F : Price} (g : Good F)
    (nn : ∀ n, 0 ≤ F n) (h : Nat) (n : Counts) : 0 ≤ insertPrice p t h F n := by
  apply Rat.le_of_mul_le_mul_right _ (positive_denom ht h)
  rw [insert_eq ht,raw]
  have a := Rat.mul_nonneg (Rat.natCast_nonneg (a:=denom p t h)) (nn n)
  have b := Rat.mul_nonneg (Rat.natCast_nonneg (a:=p-1)) (inc_pos g p h n)
  have c := Rat.mul_nonneg (show 0 ≤ unit from Rat.natCast_nonneg)
    (Rat.natCast_nonneg (a:=penalty p t h n))
  grind only

#print axioms insert_built
end Seven.Tower
