import Restore

namespace Seven.Pieces
open Convex Tower Mix Grid Nesting
set_option maxHeartbeats 1200000

def Meets (b H : Nat) (F : Price) := ∀ R, Allowed b H R → Covers R →
  ∀ n, below (counts R) n → below Branches.one n → 1 ≤ F n

theorem Meets.more {b H : Nat} {F G : Price} (v : Meets b H F)
    (e : ∀ n, below Branches.one n → F n ≤ G n) : Meets b H G :=
  fun R ok hc n le ones => Rat.le_trans (v R ok hc n le ones) (e n ones)

theorem Meets.pad {b H : Nat} {F : Price} (v : Meets b H F) :
    Meets b H (fun n => F (padCounts n)) := v.more (fun n ones => by
  have e : padCounts n = n := funext fun d => Nat.max_eq_right (ones d)
  rw [e];exact Rat.le_refl)

theorem pad_kept {us : List Vec} {F : Price} (v : Kept us F) :
    Kept us (fun n => F (padCounts n)) := by
  induction us generalizing F with
  | nil => exact .nil (padded_real (Packed.real v))
  | cons u us ih =>
    change Packed (fare u :: us.map fare) F at v
    cases v with
    | @cons _ _ R w h rest =>
      have z (n : Counts) : across (fare u) w (padCounts n) = across (fare u) w n := by
        unfold across
        congr 1;funext i
        rw [padCounts]
        by_cases e : n i=0
        · rw [e,show max 1 0 = 1 by decide,fare_one,fare_zero]
        rw [Nat.max_eq_right (by omega : 1 ≤ n i)]
      have e : (fun n => total (across (fare u) w) R (padCounts n)) =
          total (across (fare u) w) (fun n => R (padCounts n)) := by
        funext n;unfold total;rw [z]
      rw [e];exact .cons w h (ih rest)

structure Moves (p : Nat) (q : Table) (x : Law Nat) (F G : Price) : Prop where
  bound : ∀ n, below Branches.one n → ∀ i, 1 ≤ i →
    F n + q i*(mean (pathAt p n F) x-F n) ≤ G n + transfer q (wide x (line F)) i
  exactAt : ∀ i, 1 ≤ i → line F i + q i*wide x (line F) i =
    line G i + transfer q (wide x (line F)) i

theorem Moves.add {p : Nat} {q : Table} {x : Law Nat} {F G R S' : Price}
    (a : Moves p q x F G) (b : Moves p q x R S') :
    Moves p q x (total F R) (total G S') := by
  have w : wide x (line (total F R)) = fun i => wide x (line F) i + wide x (line R) i := by
    funext i;rw [width_look,width_look,width_look]
    simp only [look,line,total,mean_add];grind only
  constructor
  · intro n ones i hi
    have u := a.bound n ones i hi
    have v := b.bound n ones i hi
    have z : pathAt p n (total F R) = fun k => pathAt p n F k + pathAt p n R k := rfl
    rw [z,mean_add,w,transfer_add]
    unfold total;grind only
  · intro i hi
    have u := a.exactAt i hi
    have v := b.exactAt i hi
    rw [w,transfer_add]
    change line F i+line R i + _ = line G i+line S' i + _
    grind only

theorem residual_move {p : Nat} {q : Table} (r : Rate q) (x : Law Nat)
    {F : Price} (h : Realized F) : ∃ G, Packed [] G ∧ Moves p q x F G := by
  obtain ⟨xs,rfl⟩ := h
  exact ⟨lead (transport p r x xs),.nil ⟨_,rfl⟩,fun n ones _ hi => via_le p r x xs n ones hi,
    fun _ hi => via_flat p r x xs hi⟩

theorem apply_move {p t b H : Nat} {F G : Price} (hp : Prime p) (fit : Fit p t)
    (f : Realized F) (g : Realized G) (need : Meets (b*p) H F)
    (m : Moves p (qrate p t) (sample p (Nat.zero_lt_of_lt hp.1) H) F G)
    (safe : Permit p t (wide (sample p (Nat.zero_lt_of_lt hp.1) H) (line F))) :
    let x := sample p (Nat.zero_lt_of_lt hp.1) H
    let h := pureCharge p t (wide x (line F))
    let R := total (across h (pureLaw p (Nat.zero_lt_of_lt hp.1) H)) G
    Meets b H R ∧ Vex h ∧ ∀ i, 1 ≤ i →
      line R i = nextAt p t i (line F i) (look x (line F) i) := by
  obtain ⟨xs,rfl⟩ := f
  obtain ⟨ys,rfl⟩ := g
  let pp := Nat.zero_lt_of_lt hp.1
  let x := sample p pp H
  let h := pureCharge p t (wide x (line (lead xs)))
  let w := pureLaw p pp H
  have v : Vex h := fit.charge_shape (wide_rising (diag_vex xs) x) (wide_pos (diag_vex xs) x) safe
  have k : Cond p pp H xs (ramp p t) h (lead ys) := by
    intro n ones i lo _
    have a := fit.end_charge (cost_nonneg xs n) i (rise p pp H n (lead xs))
    have u := m.bound n ones i lo
    apply Rat.le_trans a
    change tax p t i + lead xs n + ramp p t i*((p:Rat)⁻¹*
      (mean (pathAt p n (lead xs)) x - lead xs n)) ≤
      tax p t i + transfer (qrate p t) (wide x (line (lead xs))) i + lead ys n
    rw [←Rat.mul_assoc (ramp p t i),show ramp p t i*(p:Rat)⁻¹=qrate p t i by rfl]
    grind only
  obtain ⟨zs,z,e⟩ := apply_grid hp need v (l:=ramp p t)
    (fun i _ _ => fit.ramp_nn i) (fun i _ _ => fit.ramp_le (Nat.le_succ i)) k
  refine ⟨?_,v,?_⟩
  · intro R ok hc n le ones
    have a := z R ok hc n le ones
    rw [cost_cat] at a
    change 1 ≤ lead zs n + lead ys n at a
    rw [e] at a;exact a
  · intro i hi
    change line (across h w) i + line (lead ys) i =
      nextAt p t i (line (lead xs) i) (look x (line (lead xs)) i)
    have a := m.exactAt _ hi
    rw [across_flat,nextAt,←width_look]
    unfold h pureCharge
    unfold x at *
    grind only

#print axioms apply_move
end Seven.Pieces
