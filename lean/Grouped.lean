import Shipment

namespace Seven.Pieces
open Convex Tower Mix
set_option maxHeartbeats 1500000

theorem batch_across {q f : Table} (r : Rate q) (v : Vex f) (p : Nat) (w : Law Nat)
    (n : Counts) (ones : Nesting.below Branches.one n) {i : Nat} (hi : 1 ≤ i) (k : Nat) :
    across f w n + q i*(pathAt p n (across f w) k - across f w n) ≤
      mean (fun d => tally (fun j => column q f k j (n (loadAt p d k j))) (k+1)) w +
        transfer q (width f k) i := by
  have step (d : Nat) : f (n d) + q i*(f (capacity p n k d)-f (n d)) ≤
      tally (fun j => column q f k j (n (loadAt p d k j))) (k+1) +
      transfer q (width f k) i := by
    have h := one_block r v k (fun j => n (loadAt p d k j)) (fun j _ => ones _) hi
    dsimp only at h
    rw [count_on,loadAt,if_pos rfl] at h
    exact h
  have z := mean_le (x:=w) step
  rw [mean_add,left,mean_sub,mean_add,const_mean] at z
  exact z

theorem shipment_moves {q f : Table} (r : Rate q) (v : Vex f) (p : Nat)
    (x w : Law Nat) {N : Nat} (h : On (fun k => k < N) x) :
    Moves p q x (across f w) (shipment p q f x w N) := by
  constructor
  · intro n ones i hi
    have a := mean_le (x:=x) (batch_across r v p w n ones hi)
    rw [mean_add,const_mean,left,mean_sub,const_mean,mean_add,←transfer_mean x q (width f)] at a
    rw [shipment_eq _ _ _ _ _ h,across_flat];exact a
  · intro i hi
    have a := congrArg (fun g : Table => mean g x) (funext (fun k => one_flat f q k hi))
    dsimp only at a
    rw [mean_add,const_mean,left,mean_add,←transfer_mean x q (width f)] at a
    rw [across_flat,line,shipment_eq _ _ _ _ _ h]
    simp only [flat,const_mean];exact a

theorem trim_shipment {q f : Table} (r : Rate q) (v : Vex f) (p : Nat)
    (x w : Law Nat) {N J : Nat} (le : J ≤ N) :
    Packed ((List.range J).map (blended q f x)) (shipment p q f x w N) := by
  have b := (shipment_kept r v p x w N).take J
  rw [←List.map_take,List.take_range,Nat.min_eq_left le] at b
  exact b

theorem truncate_rows {f : Nat → Table} {u : Nat → Vec} {F : Price} {is : List Nat}
    (pack : Packed (is.map f) F)
    (e : ∀ j ∈ is, ∀ i, Grid.scaled (Grid.atN (u j) i) ≤ bend (f j) i) :
    Kept (is.map u) F := by
  induction is generalizing F with
  | nil => exact pack
  | cons j js ih =>
    rw [List.map_cons] at pack
    cases pack with
    | cons w v r =>
      have b := ih r (fun k h => e k (List.mem_cons_of_mem _ h))
      apply (Packed.cons w v b).shrink (fare_vex (u j))
      apply vex_sub v (fare_zero _) (fare_one _)
      intro i;rw [fare_bend];exact e j List.mem_cons_self i

#print axioms shipment_moves
end Seven.Pieces
