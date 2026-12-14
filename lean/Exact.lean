import Mass

/-! Exact lists have a probability distribution on labels for each
entry. The unused portion of a packed price is kept separately. -/
namespace Seven.Prices
open Convex Tower Mix Grid Pieces
set_option maxHeartbeats 1200000

def zero : Price := fun _ => 0
def fixed (a : Rat) : Price := fun _ => a

inductive Exact : List Vec → Price → Prop
  | nil : Exact [] zero
  | cons {u : Vec} {us : List Vec} {F : Price} (w : Law Nat)
    (h : Exact us F) : Exact (u::us) (total (across (fare u) w) F)

variable {us vs : List Vec} {F G R : Price}

theorem Exact.pack (h : Exact us F) : Kept us F := by
  induction h with
  | nil => exact .nil ⟨[],rfl⟩
  | cons w _ ih => exact .cons w (fare_vex _) ih

theorem Exact.real (h : Exact us F) : Realized F := Packed.real h.pack

theorem Exact.line (h : Exact us F) : Pieces.line F = allCost (us.map fare) := by
  induction h with
  | nil => rfl
  | cons w _ ih =>
    funext n
    change Pieces.line (across _ w) n + Pieces.line _ n = _
    rw [across_flat,ih,List.map_cons,allCost]

theorem Exact.one (w : Law Nat) (u : Vec) : Exact [u] (across (fare u) w) := by
  have e : across (fare u) w = total (across (fare u) w) zero := by
    funext n;exact (Rat.add_zero _).symm
  rw [e];exact .cons w .nil

theorem Exact.cat (a : Exact us F) (b : Exact vs G) : Exact (us++vs) (total F G) := by
  induction a with
  | nil =>
    have e : total zero G = G := funext fun _ => Rat.zero_add _
    rw [List.nil_append,e];exact b
  | cons w _ ih => rw [List.cons_append,Pieces.assoc];exact .cons w ih

theorem unpack (k : Kept us F) :
    ∃ G R, Exact us G ∧ Realized R ∧ F = total G R := by
  induction us generalizing F with
  | nil => exact ⟨zero,F,.nil,Packed.real k,funext (fun _ => (Rat.zero_add _).symm)⟩
  | cons u us ih =>
    change Packed (fare u :: us.map fare) F at k
    cases k with
    | cons w _ rest =>
      obtain ⟨G,R,g,r,e⟩ := ih rest
      exact ⟨_,R,.cons w g,r,by rw [e,Pieces.assoc]⟩

theorem fixed_real {a : Rat} (h : 0 ≤ a) : Realized (fixed a) := by
  refine ⟨[⟨2,fun _ => a,Vex.const h⟩],?_⟩
  funext n;exact Rat.add_zero _

theorem real_scale {a : Rat} (h : 0 ≤ a) (r : Realized R) : Realized (fun n => a*R n) := by
  obtain ⟨xs,rfl⟩ := r
  exact ⟨times a h xs,funext (fun n => times_cost h n xs)⟩

theorem real_nn (r : Realized R) (n : Counts) : 0 ≤ R n := by
  obtain ⟨xs,rfl⟩ := r
  exact cost_nonneg xs n

def centered (f : Table) (n : Nat) := f (max 1 n)-f 1
def residue (F : Price) (n : Counts) := F (padCounts n)-F (flat 1)

theorem centered_vex {f : Table} (v : Vex f) : Vex (centered f) := by
  have e {i : Nat} (h : 1 ≤ i) : delta (centered f) i = delta f i := by
    rw [delta,centered,centered,Nat.max_eq_right h,Nat.max_eq_right (by omega : 1 ≤ i+1),delta]
    grind only
  refine from_deltas ?_ rfl (fun i hi => ?_) (fun i hi => ?_)
  · unfold centered;grind only
  · rw [e hi];exact v.inc i
  rw [e hi,e (by omega)];exact v.steps (Nat.le_succ i)

theorem residue_real (a : Realized F) : Realized (residue F) := by
  obtain ⟨xs,rfl⟩ := a
  induction xs with
  | nil =>
    refine ⟨[],?_⟩
    funext n;change 0=(0:Rat)-0;grind only
  | cons x xs ih =>
    have e : residue (lead (x::xs)) =
        total (lead [⟨x.d,centered x.f,centered_vex x.vex⟩]) (residue (lead xs)) := by
      funext n
      change x.f (max 1 (n x.d))+lead xs (padCounts n)-(x.f 1+lead xs (flat 1)) =
        x.f (max 1 (n x.d))-x.f 1+0+(lead xs (padCounts n)-lead xs (flat 1))
      grind only
    rw [e];exact (show Realized (lead [_]) from ⟨_,rfl⟩).sum ih

theorem costs_one (us : List Vec) : allCost (us.map fare) 1 = 0 := by
  induction us with
  | nil => rfl
  | cons u us ih => simp only [List.map_cons,allCost,fare_one,ih,Rat.add_zero]

#print axioms unpack
end Seven.Prices
