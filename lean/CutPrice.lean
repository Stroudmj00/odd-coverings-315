import NineReady
import BankCode

namespace Seven.Five
open Convex Mix Grid Pieces Prices Tower
set_option maxHeartbeats 1600000

theorem singles_get (u : Vec) (n i : Nat) :
    coeff (singles u n) i = if i < n then atN u i else 0 := by
  have cat (xs ys : List Vec) : coeff (xs++ys) i = coeff xs i + coeff ys i := by
    induction xs with
    | nil => rw [List.nil_append,coeff,Nat.zero_add]
    | cons x xs ih => rw [List.cons_append,coeff,ih,coeff,Nat.add_assoc]
  induction n with
  | zero => rw [singles,coeff,if_neg (by omega : ¬i < 0)]
  | succ n ih =>
    rw [singles,cat,coeff,coeff,spike_get (Nat.lt_succ_self n),ih]
    by_cases e : i=n
    · subst i;simp
    split <;> split <;> omega

theorem split_rows {w : Reserve} {R : Price} (r : Realized R) (s : Shield w R)
    {m : Nat} (h : m ≤ w.row.size) :
    ∃ F Y, Exact (singles w.row m) F ∧ Realized Y ∧ R = total F Y := by
  induction m with
  | zero => exact ⟨zero,R,.nil,r,funext fun n => (Rat.zero_add (R n)).symm⟩
  | succ m ih =>
    obtain ⟨F,Y,f,y,e⟩ := ih (by omega)
    have prev : bend (line F) m = 0 := by rw [f.line,coeff_eq,singles_get,if_neg (by omega),scaled_zero]
    have next : bend (line R) m = scaled (atN w.row m) := by
      have t : bend (line R) m = bend (gift w) m := by
        unfold bend delta
        simp only [s.small _ (by unfold Reserve.cut;omega : m+1+1 ≤ w.cut),
          s.small _ (by unfold Reserve.cut;omega : m+1 ≤ w.cut),
          s.small _ (by unfold Reserve.cut;omega : m ≤ w.cut)]
      rw [t,←fare_bend]
      unfold bend delta gift;grind only
    rw [e,bend_sum,prev,Rat.zero_add] at next
    obtain ⟨xs,rfl⟩ := y
    obtain ⟨p,Z,z,d⟩ := detach xs m (scaled_nonneg (atN w.row m)) (by change _ ≤ bend (line (lead xs)) m; rw [next]; exact Rat.le_refl)
    rw [←spike_fare (Nat.lt_succ_self m)] at d
    exact ⟨_,Z,f.cat (Exact.one p _),z,by rw [e,d,Pieces.assoc]⟩

theorem singles_total (u : Vec) :
    allCost ((singles u u.size).map fare) = fare u := by
  let f := allCost ((singles u u.size).map fare)
  have step (i : Nat) : bend f i = bend (fare u) i := by
    rw [fare_bend];unfold f;rw [coeff_eq,singles_get]
    split
    · rfl
    · next h => rw [at_after u (by omega)]
  have h (i : Nat) : delta f i = delta (fare u) i := by
    induction i with
    | zero =>
      have a (xs : List Vec) : allCost (xs.map fare) 0 = 0 := by
        induction xs with
        | nil => rfl
        | cons x xs ih => simp only [List.map_cons,allCost,fare_zero,ih,Rat.zero_add]
      unfold f;rw [delta,delta,costs_one,a,fare_zero,fare_one]
    | succ i ih =>
      have y := step i
      unfold bend at y;grind only
  funext i
  have b : f 1 = fare u 1 := by rw [fare_one];exact costs_one _
  change f i = _
  cases i with
  | zero =>
    have z := h 0
    unfold delta at z;grind only
  | succ i => exact uniq b (fun m _ => h m) _ (Nat.succ_pos _)

structure Late (Q : Nat) (R : Price) : Prop where
  real : Realized R
  none : ∀ i, i ≤ Q → line R i = 0
  major : ∀ i, 0 < i → line R i ≤ 8*((i^3:Nat):Rat)

theorem withdraw {b H B : Nat} {us : List Vec} {F R : Price} {w : Reserve}
    (f : Exact us F) (r : Realized R) (s : Shield w R)
    (v : Meets b H (put B (total F R))) :
    ∃ G T, Exact (us ++ singles w.row w.row.size) G ∧ Late w.cut T ∧
      Meets b H (put (B+w.capital) (total G T)) := by
  obtain ⟨P,Y,p,y,e⟩ := split_rows r s (Nat.le_refl _)
  have small (i : Nat) (h : i ≤ w.cut) : line Y i = scaled w.capital := by
    have a := s.small i h
    rw [e] at a
    change line P i + line Y i = scaled w.capital+fare w.row i at a
    rw [p.line,singles_total] at a;grind only
  have one : line Y 1 = scaled w.capital := small 1 (Nat.succ_pos _)
  refine ⟨total F P,residue Y,f.cat p,⟨residue_real y,?_,?_⟩,?_⟩
  · intro i h
    have a := small (max 1 i) (Nat.max_le.mpr ⟨Nat.succ_pos _,h⟩)
    change line Y (max 1 i)-line Y 1 = 0
    rw [a,one,Rat.sub_self]
  · intro i h
    apply Rat.le_of_mul_le_mul_left _ pos
    have z := s.large i h
    rw [e,Rat.natCast_mul,Rat.natCast_mul] at z
    have nn := Rat.mul_nonneg (Rat.le_of_lt pos) (real_nn p.real (flat i))
    have cc := Rat.mul_nonneg (Rat.le_of_lt pos) (real_nn y (flat 1))
    change (S:Rat)*(line Y (max 1 i)-line Y 1) ≤ _
    rw [Nat.max_eq_right h]
    simp only [line,total] at z ⊢
    grind only
  · apply v.more
    intro n ones
    have eq : padCounts n=n := funext fun i => Nat.max_eq_right (ones i)
    rw [e,put,put]
    simp only [total,fixed,scaled_add,residue,eq]
    unfold line at one;grind only

attribute [local irreducible] reserve list11 base11

theorem fees_ready (ok : Confirmed) {H : Nat} (big : 32 ≤ H) :
    ∃ F T, Exact tariffs F ∧ Late reserve.cut T ∧
      Meets 210 H (put sum11 (total F T)) := by
  obtain ⟨F,R,f,r,s,v⟩ := price_ready ok big
  exact withdraw f r s v

#print axioms fees_ready
end Seven.Five
