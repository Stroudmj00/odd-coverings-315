import Detach
import RestoreCode

namespace Seven.Grid
open Convex Tower
set_option maxHeartbeats 1200000

def FlatStart (f : Table) := f 0 = f 1

theorem Lower.bend_bound {g : Mesh} {v : Table} {l u : Row} (a : Lower g l v)
    (b : Holds g u v) (start : FlatStart v) (j : Nat) :
    scaled (lowerBend g l u j) ≤ Pieces.bend v j := by
  have x := a.hint b (j+2)
  have y := a.hint b (max 1 j)
  have e : v (max 1 j) = v j := by
    cases j with
    | zero => exact start.symm
    | succ j => rw [Nat.max_eq_right (by omega)]
  rw [e] at y
  have t := b.query_bound (j+1)
  rw [lowerBend]
  by_cases le : 2*query g u (j+1) ≤ floorHint g l u (j+2)+floorHint g l u (max 1 j)
  · apply Rat.le_of_mul_le_mul_left _ pos
    rw [scale_eq,cast_sub le,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    unfold Pieces.bend delta;grind only
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge le),Pieces.scaled_zero]
  exact Pieces.bend_under b.vex _

theorem coeff_append (us vs : List Row) (j : Nat) :
    coeff (us++vs) j = coeff us j + coeff vs j := by
  induction us with
  | nil => rw [List.nil_append,coeff,Nat.zero_add]
  | cons u us ih => rw [List.cons_append,coeff,ih,coeff,Nat.add_assoc]

theorem later (g : Mesh) (l u : Row) (us : List Row) {N n i : Nat} (a : n ≤ N) (b : n ≤ i) :
    coeff (restore g l u N us n) i = coeff us i := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [restore]
    split
    · exact ih (by omega) (by omega)
    rw [coeff_append,coeff,coeff,spike_get (by omega : j<N),if_neg (by omega : i≠j)]
    simpa only [Nat.zero_add,Nat.add_zero] using ih (by omega) (by omega)

end Seven.Grid

namespace Seven.Pieces
open Convex Tower Grid
set_option maxHeartbeats 1200000

theorem restore_ok {g : Mesh} {F : Price} {l u : Vec} {us : List Vec} {N n : Nat}
    (a : Lower g l (line F)) (b : Holds g u (line F)) (start : FlatStart (line F))
    (k : Kept us F) (hn : n ≤ N) : Kept (restore g l u N us n) F := by
  induction n with
  | zero => exact k
  | succ j ih =>
    have le : j < N := hn
    have pre := ih (by omega)
    rw [restore]
    split
    · exact pre
    · next nz =>
      let z := lowerBend g l u j - coeff us j
      let xs := restore g l u N us j
      have t : scaled (coeff xs j+z) ≤ bend (line F) j := by
        rw [show coeff xs j=coeff us j from later _ _ _ _ (by omega) (Nat.le_refl _),
          show coeff us j + z = lowerBend g l u j by unfold z; omega]
        exact a.bend_bound b start j
      exact (recover pre le (Or.inl t)).perm ((List.perm_append_singleton _ _).symm.map fare)

theorem padded_real {F : Price} (v : Realized F) : Realized (fun n => F (padCounts n)) := by
  obtain ⟨xs,rfl⟩ := v
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons a xs ih =>
    have u : Vex (fun i => a.f (max 1 i)) := by
      refine from_deltas (g:=fun i => a.f (max 1 i)) (a.vex.nn _) rfl ?_ ?_
      · intro i hi
        simpa only [delta,Nat.max_eq_right hi,Nat.max_eq_right (by omega : 1 ≤ i+1)] using a.vex.inc i
      · intro i hi
        simpa only [delta,Nat.max_eq_right hi,Nat.max_eq_right (by omega : 1 ≤ i+1),
          Nat.max_eq_right (by omega : 1 ≤ i+1+1)] using a.vex.steps (Nat.le_succ i)
    obtain ⟨ys,e⟩ := ih
    refine ⟨⟨a.d,_,u⟩::ys,?_⟩
    funext n
    change a.f (max 1 (n a.d)) + lead ys n = a.f (max 1 (n a.d)) + lead xs (padCounts n)
    rw [e]

#print axioms restore_ok
end Seven.Pieces
