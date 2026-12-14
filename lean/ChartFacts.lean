import ChartCode
import SharedChoice

namespace Seven.Five
open Convex Mix Prices Tower Grid Pieces
set_option maxHeartbeats 1500000

namespace Check

theorem cache_eq {α : Type} (n : Nat) (f : Nat → α) (i : Nat) :
    get (cache n f) i = f i := by
  unfold get cache
  split
  · simp
  rfl

theorem cell_eq {α : Type} (f : Cell → α) (i : Cell) :
    get (byCell f) i.val=f i := by
  simp [byCell,get,i.isLt]

theorem fork : ∀ r : Root, r=0 ∨ r=1 := by decide +kernel

theorem key_eq {α : Type} (f : Pair → α) (k : Pair) :
    keyed (byKey f) k=f k := by
  obtain ⟨r,i⟩ := k
  unfold keyed byKey
  dsimp only
  split
  · next h => rw [h,cell_eq]
  · next h =>
    have r1 : r=1 := (fork r).resolve_left h
    rw [r1,cell_eq]

theorem hits_eq (a : Pair) (i : Cell) : hits a i = base a i := by
  rw [hits,counts,key_eq,cell_eq,mark,base,bit_eq,bit_eq]

theorem max5_le (f : Cell → Nat) (i : Cell) : f i ≤ max5 f := by
  refine (show ∀ j, f j ≤ max5 f from ?_) i
  unfold max5
  refine Fin.cases ?_ ?_
  · omega
  refine Fin.cases ?_ ?_
  · change f 1 ≤ _
    omega
  refine Fin.cases ?_ ?_
  · change f 2 ≤ _
    omega
  refine Fin.cases ?_ ?_
  · change f 3 ≤ _
    omega
  refine Fin.cases ?_ ?_
  · change f 4 ≤ _
    omega
  exact fun i => Fin.elim0 i

theorem max10_le (f : Pair → Nat) (a : Pair) : f a ≤ max10 f := by
  obtain ⟨r,i⟩ := a
  rcases fork r with rfl|rfl
  · exact Nat.le_trans (max5_le (fun j => f (0,j)) i) (Nat.le_max_left _ _)
  exact Nat.le_trans (max5_le (fun j => f (1,j)) i) (Nat.le_max_right _ _)

theorem read_eq (u : Grid.Row) (j a b : Nat) :
    read (chart u) j a b = cluster (cache 17 (charge u a b)) j 17 := by
  simp only [read,chart,cache_eq]

end Check

theorem freq_nn (F : Frame) (P : Marks) (j : Nat) (i : Cell) (M : Nat) :
    0 ≤ freq F P j i M := mean_nn _ (fun _ => ind_pos _)

def factor : Rat := 1800*(S:Rat)

theorem factor_pos : 0 < factor := Rat.mul_pos (by decide +kernel) Grid.pos

#print axioms Check.read_eq
end Seven.Five
