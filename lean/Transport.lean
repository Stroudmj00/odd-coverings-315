import Columns

namespace Seven.Convex
open Tower Mix
set_option maxHeartbeats 1200000

def gather {α : Type} (f : α → Family) : Law α → Family
  | .point a => f a
  | .mix s t hs ht _ x y => times s hs (gather f x) ++ times t ht (gather f y)

theorem gather_cost {α : Type} (f : α → Family) (x : Law α) (n : Counts) :
    cost n (gather f x) = mean (fun a => cost n (f a)) x := by
  induction x with
  | point => rfl
  | mix _ _ _ _ _ _ _ l r =>
    rw [gather,cost_cat,times_cost,times_cost,mean,l,r]

def loadAt (p d k j : Nat) := if j=k then d else p^(j+1)*d

def pieces (p : Nat) (a : Atom) {q : Table} (r : Rate q) (k : Nat) : Nat → Family
  | 0 => []
  | i+1 => ⟨loadAt p a.d k i,column q a.f k i,column_shape r a.vex k i⟩::pieces p a r k i

theorem cost_pieces (p : Nat) (a : Atom) {q : Table} (r : Rate q) (k i : Nat)
    (n : Counts) :
    cost n (pieces p a r k i) =
      tally (fun j => column q a.f k j (n (loadAt p a.d k j))) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pieces,cost,tally,ih,Rat.add_comm]

theorem count_on (p k d : Nat) (n : Counts) :
    count (fun j => n (loadAt p d k j)) (k+1) = capacity p n k d := by
  have a (m : Nat) :
      count (fun j => n (p^(j+1)*d)) m + n d = capacity p n m d := by
    induction m with
    | zero => change 0 + n d = n d;omega
    | succ m ih =>
      rw [count,capacity,Nesting.plus,layer,←ih]
      omega
  rw [count,count_eq (g:=fun j => n (p^(j+1)*d)) (fun j hj => by
    rw [loadAt,if_neg (by omega : j ≠ k)]),loadAt,if_pos rfl]
  exact a k

def batch (p : Nat) {q : Table} (r : Rate q) (k : Nat) : Family → Family
  | [] => []
  | a::xs => pieces p a r k (k+1) ++ batch p r k xs

theorem transfer_zero (q : Table) (i : Nat) : transfer q (fun _ => 0) i = 0 := by
  have z := tally_transfer q (fun _ _ => 0) i 0
  exact z.symm

theorem batch_estimate (p : Nat) {q : Table} (r : Rate q) (k : Nat) (xs : Family)
    (n : Counts) (ones : Nesting.below Branches.one n) {i : Nat} (hi : 1 ≤ i) :
    cost n xs + q i * (cost (capacity p n k) xs - cost n xs) ≤
      cost n (batch p r k xs) + transfer q (width (diag xs) k) i := by
  induction xs with
  | nil =>
    have e : width (diag []) k = fun _ => 0 := by funext m; rw [width,diag,diag,cost,cost,Rat.sub_self]
    rw [batch,cost,cost,e,transfer_zero]
    grind only
  | cons a xs ih =>
    have m := one_block r a.vex k (fun j => n (loadAt p a.d k j)) (fun _ _ => ones _) hi
    dsimp only at m
    rw [count_on,←cost_pieces p a r k (k+1) n,loadAt,if_pos rfl] at m
    have e : width (diag (a::xs)) k = fun j => width a.f k j + width (diag xs) k j := by
      funext j
      simp only [width,diag,cost,flat];grind only
    rw [batch,cost_cat,e,transfer_add,cost,cost]
    grind only

theorem batch_flat (p : Nat) {q : Table} (r : Rate q) (k : Nat) (xs : Family)
    {m : Nat} (hm : 1 ≤ m) :
    diag xs m + q m * width (diag xs) k m =
      diag (batch p r k xs) m + transfer q (width (diag xs) k) m := by
  induction xs with
  | nil =>
    have e : width (diag []) k = fun _ => 0 := by funext m; rw [width,diag,diag,cost,cost,Rat.sub_self]
    rw [batch,e,transfer_zero]; grind only
  | cons a xs ih =>
    have c := one_flat a.f q k hm
    have v : cost (flat m) (pieces p a r k (k+1)) =
        tally (fun j => column q a.f k j m) (k+1) := cost_pieces p a r k (k+1) (flat m)
    have e : width (diag (a::xs)) k = fun j => width a.f k j + width (diag xs) k j := by
      funext j
      simp only [width,diag,cost,flat];grind only
    rw [batch,e,transfer_add,diag,diag,cost,cost_cat,v]
    change a.f m + diag xs m + _ = _ + diag (batch p r k xs) m + _
    grind only

def wide (x : Law Nat) (f : Table) : Table := fun i => mean (fun k => width f k i) x

def transport (p : Nat) {q : Table} (r : Rate q) (x : Law Nat) (xs : Family) :=
  gather (fun k => batch p r k xs) x

theorem via_le (p : Nat) {q : Table} (r : Rate q) (x : Law Nat) (xs : Family)
    (n : Counts) (ones : Nesting.below Branches.one n) {i : Nat} (hi : 1 ≤ i) :
    cost n xs + q i * (mean (pathAt p n (lead xs)) x - cost n xs) ≤
      cost n (transport p r x xs) + transfer q (wide x (diag xs)) i := by
  have a := mean_le (x:=x)
    (f:=fun k => cost n xs + q i * (cost (capacity p n k) xs - cost n xs))
    (g:=fun k => cost n (batch p r k xs) + transfer q (width (diag xs) k) i)
    (fun k => batch_estimate p r k xs n ones hi)
  rw [mean_add,const_mean,left,mean_sub,const_mean,mean_add,←transfer_mean x q (width (diag xs))] at a
  rw [transport,gather_cost];exact a

theorem via_flat (p : Nat) {q : Table} (r : Rate q) (x : Law Nat) (xs : Family)
    {m : Nat} (hm : 1 ≤ m) :
    diag xs m + q m * wide x (diag xs) m =
      diag (transport p r x xs) m + transfer q (wide x (diag xs)) m := by
  have a := congrArg (fun g : Table => mean g x) (funext (fun k => batch_flat p r k xs hm))
  dsimp only at a
  rw [mean_add,const_mean,left,mean_add,←transfer_mean x q (width (diag xs))] at a
  simp only [diag,transport,gather_cost]
  exact a

#print axioms via_le
#print axioms via_flat
end Seven.Convex
