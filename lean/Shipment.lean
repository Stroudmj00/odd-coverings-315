import Moves

namespace Seven.Pieces
open Convex Tower Mix
set_option maxHeartbeats 1250000

def slot (q f : Table) (j k : Nat) : Table :=
  if j=0 then column q f k k else if j ≤ k then column q f k (j-1) else fun _ => 0

def blended (q f : Table) (x : Law Nat) (j : Nat) : Table :=
  fun i => mean (fun k => slot q f j k i) x

def movedLaw (p j : Nat) (w : Law Nat) := Mix.map (fun d => p^j*d) w

def series (a : Nat → Price) (N : Nat) : Price := fun n => tally (fun j => a j n) N

theorem mean_vex {α : Type} {f : α → Table} (v : ∀ k, Vex (f k)) (x : Law α) :
    Vex (fun i => mean (fun k => f k i) x) := by
  induction x with
  | point i => exact v i
  | mix s t hs ht _ _ _ l r => exact (l.scale hs).add (r.scale ht)

theorem slot_vex {q f : Table} (r : Rate q) (v : Vex f) (j k : Nat) :
    Vex (slot q f j k) := by
  unfold slot
  split
  · exact column_shape r v _ _
  split
  · exact column_shape r v _ _
  exact Vex.const Rat.le_refl

theorem blended_vex {q f : Table} (r : Rate q) (v : Vex f) (x : Law Nat) (j : Nat) :
    Vex (blended q f x j) := mean_vex (slot_vex r v j) x

theorem series_kept {a : Nat → Table} (w : Nat → Law Nat) (v : ∀ i, Vex (a i)) (N : Nat) :
    Packed ((List.range N).map a) (series (fun j => across (a j) (w j)) N) := by
  induction N with
  | zero => exact .nil ⟨[],rfl⟩
  | succ N ih =>
    rw [List.range_succ,List.map_append]
    exact ih.cat (single (w N) (v N))

theorem tally_mean {α : Type} (x : Law α) (f : Nat → α → Rat) (N : Nat) :
    tally (fun j => mean (f j) x) N = mean (fun i => tally (fun j => f j i) N) x := by
  induction N with
  | zero => simp only [tally,const_mean]
  | succ N ih => simp only [tally,ih,mean_add]

theorem tally_head (f : Nat → Rat) (k : Nat) :
    tally f (k+1) = tally (fun j => f (j+1)) k + f 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tally,ih,tally.eq_2 (fun j => f (j+1))];grind only

theorem tally_after {f : Nat → Rat} {N k : Nat} (h : k ≤ N) (z : ∀ i, k ≤ i → f i = 0) :
    tally f N = tally f k := by
  induction N with
  | zero => rw [show k=0 by omega]
  | succ N ih =>
    by_cases e : N+1=k
    · rw [e]
    rw [tally,z _ (by omega),Rat.add_zero,ih (by omega)]

theorem slot_tally (q f : Table) (p d : Nat) (n : Counts) {k N : Nat} (h : k < N) :
    tally (fun j => slot q f j k (n (p^j*d))) N =
      tally (fun j => column q f k j (n (loadAt p d k j))) (k+1) := by
  rw [tally_after h (fun i le => by
    rw [slot,if_neg (by omega : i≠0),if_neg (by omega : ¬i≤k)]),
    tally_head,tally.eq_2 (fun j => column q f k j (n (loadAt p d k j)))]
  have e : tally (fun j => slot q f (j+1) k (n (p^(j+1)*d))) k =
      tally (fun j => column q f k j (n (loadAt p d k j))) k := by
    apply tally_eq
    intro j lt
    rw [slot,if_neg (by omega : j+1≠0),if_pos (by omega : j+1≤k),
      Nat.add_sub_cancel,loadAt,if_neg (by omega : j≠k)]
  rw [e,slot,if_pos rfl,Nat.pow_zero,Nat.one_mul,loadAt,if_pos rfl]

def shipment (p : Nat) (q f : Table) (x w : Law Nat) (N : Nat) : Price :=
  series (fun j => across (blended q f x j) (movedLaw p j w)) N

theorem shipment_kept {q f : Table} (r : Rate q) (v : Vex f) (p : Nat) (x w : Law Nat)
    (N : Nat) : Packed ((List.range N).map (blended q f x)) (shipment p q f x w N) :=
  series_kept (fun j => movedLaw p j w) (blended_vex r v x) _

theorem shipment_eq (p : Nat) (q f : Table) (x w : Law Nat) {N : Nat}
    (h : On (fun k => k < N) x) (n : Counts) :
    shipment p q f x w N n = mean (fun k => mean (fun d =>
      tally (fun j => column q f k j (n (loadAt p d k j))) (k+1)) w) x := by
  simp only [shipment,series,across,movedLaw,map_mean,blended]
  rw [tally_mean w (fun j d => mean (fun k => slot q f j k (n (p^j*d))) x),swap x w
    (fun k d => tally (fun j => column q f k j (n (loadAt p d k j))) (k+1))]
  congr 1
  funext d
  rw [tally_mean x (fun j k => slot q f j k (n (p^j*d)))]
  exact on_eq h (fun k hk => slot_tally q f p d n hk)
end Seven.Pieces
