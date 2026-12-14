import Carry

namespace Seven.Pieces
open Grid Convex Mix Tower
set_option maxHeartbeats 1200000

theorem move_packets {p t : Nat} (h : Fit p t) (hp : 0 < p) {K N J H : Nat}
    (enough : K ≤ H) (legs : J ≤ H+2) {us : List Vec} {F : Price}
    (k : Kept us F) :
    ∃ G, Kept (mixedList p t K N J us) G ∧ Moves p (qrate p t) (sample p hp H) F G := by
  induction us generalizing F with
  | nil => exact residual_move h.rate (sample p hp H) (Packed.real k)
  | cons u us ih =>
    change Packed (fare u :: us.map fare) F at k
    cases k with
    | cons w v rest =>
      obtain ⟨G,g,z⟩ := ih rest
      let x := sample p hp H
      let A := shipment p (qrate p t) (fare u) x w (H+2)
      have supportX : On (fun j => j < H+2) x :=
        on_mono (support p hp 1 H) (by intro i a;omega)
      have m : Moves p (qrate p t) x (across (fare u) w) A :=
        shipment_moves h.rate v p x w supportX
      have a : Kept (mixedRows p t K N J u) A :=
        truncate_rows (trim_shipment h.rate v p x w legs)
          (fun j _ i => carry_bound h hp u j N i enough)
      refine ⟨_,?_,m.add z⟩
      rw [mixedList,List.flatMap_cons,Kept,List.map_append]
      exact Packed.cat a g

theorem kept_single {u : Vec} {f : Table} (h : Vex f) (w : Law Nat)
    (e : ∀ j, scaled (atN u j) ≤ bend f j) :
    Kept [u] (across f w) := by
  apply (single w h).shrink (fare_vex _)
  apply vex_sub h (fare_zero _) (fare_one _)
  intro j;rw [fare_bend];exact e j

#print axioms move_packets
end Seven.Pieces
