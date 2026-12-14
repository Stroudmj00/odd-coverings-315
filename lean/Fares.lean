import Bend
import Rows

namespace Seven.Grid

theorem at_after (u : Grid.Row) {i : Nat} (h : u.size ≤ i) : atN u i = 0 := by
  rw [atN,Array.getElem?_eq_none h];rfl

theorem pref_after (u : Grid.Row) {i : Nat} (h : u.size ≤ i) :
    pref u i = pref u u.size := by
  induction i with
  | zero => rw [show u.size=0 by omega]
  | succ i ih =>
    by_cases eq : i+1=u.size
    · rw [eq]
    rw [pref,at_after u (by omega),Nat.add_zero,ih (by omega)]

theorem slopes_get (u : Grid.Row) (i : Nat) : readSlope (slopes u) i = pref u i := by
  rw [readSlope,show (slopes u).size = u.size+1 by simp [slopes],Nat.add_sub_cancel]
  have le : min i u.size < (slopes u).size := by simp [slopes];omega
  rw [atN,Array.getElem?_eq_getElem le]
  simp only [slopes,Array.getElem_ofFn,Option.getD_some]
  rcases Nat.le_total i u.size with h|h
  · rw [Nat.min_eq_left h]
  rw [Nat.min_eq_right h,pref_after u h]

theorem spike_get {N j : Nat} (h : j < N) (z i : Nat) :
    atN (spike N j z) i = if i=j then z else 0 := by
  by_cases b : i < (spike N j z).size
  · rw [atN,Array.getElem?_eq_getElem b];simp [spike]
  simp only [spike,Array.size_ofFn] at b
  rw [at_after _ (by simp [spike];omega),if_neg (by omega)]

theorem clip_get (u : Grid.Row) (N i : Nat) :
    atN (clipTo N u) i = if i<N then atN u i else 0 := by
  have eq : (clipTo N u).size = N := by simp [clipTo]
  split
  · rw [atN,Array.getElem?_eq_getElem (by omega : i < (clipTo N u).size)]
    simp [clipTo]
  · rw [at_after _ (by omega)]
end Seven.Grid

namespace Seven.Pieces
abbrev Vec := Grid.Row
open Grid Convex Tower
set_option maxHeartbeats 1200000

def fare (u : Grid.Row) : Table := stairs (fun i => scaled (pref u i))

theorem fare_zero (u : Grid.Row) : fare u 0 = 0 := rfl
theorem fare_one (u : Grid.Row) : fare u 1 = 0 := prefix_one _

theorem fare_step (u : Grid.Row) (i : Nat) : delta (fare u) i = scaled (pref u i) := by
  cases i with
  | zero =>
    rw [delta,fare_one,fare_zero,pref,scaled_zero,Rat.sub_self]
  | succ n => exact prefix_delta _ (Nat.succ_pos _)

theorem fare_bend (u : Grid.Row) (i : Nat) : bend (fare u) i = scaled (atN u i) := by
  rw [bend,fare_step,fare_step,pref,scaled_add];grind only

theorem fare_vex (u : Grid.Row) : Vex (fare u) := by
  intro n
  refine ⟨by rw [fare_zero];exact Rat.le_refl,fun i _ => ?_,fun i _ => ?_⟩
  · rw [fare_step];exact scaled_nonneg _
  · rw [fare_step,fare_step,pref];exact scaled_mono (Nat.le_add_right _ _)

theorem spike_fare {N j : Nat} (h : j < N) (z : Nat) :
    fare (spike N j z) = ray j (scaled z) := by
  have e (i : Nat) : bend (fare (spike N j z)) i = bend (ray j (scaled z)) i := by
    rw [fare_bend,ray_bend,spike_get h]
    split
    · rfl
    exact scaled_zero
  have u : fare (spike N j z) 1 = ray j (scaled z) 1 := by
    rw [fare_one,ray_small _ _ (by decide)]
  have v : fare (spike N j z) 0 = ray j (scaled z) 0 := by
    rw [fare_zero,ray_small _ _ (by decide)]
  have b (i : Nat) : delta (fare (spike N j z)) i = delta (ray j (scaled z)) i := by
    induction i with
    | zero => rw [delta,delta,u,v]
    | succ i ih =>
      have t := e i
      unfold bend at t;grind only
  funext i
  cases i with
  | zero => exact v
  | succ i => exact uniq u (fun m _ => b m) (i+1) (Nat.succ_pos _)

theorem coeff_eq (us : List Grid.Row) (i : Nat) :
    bend (allCost (us.map fare)) i = scaled (coeff us i) := by
  induction us with
  | nil => simp only [List.map_nil,allCost,coeff,bend,delta,scaled_zero];grind only
  | cons u us ih => rw [List.map_cons,allCost,bend_plus,fare_bend,ih,coeff,scaled_add]

def Kept (us : List Grid.Row) := Packed (us.map fare)

theorem kept_best {us : List Grid.Row} {F : Price} (v : Kept us F) (k : Nat) :
    Kept (best k us) F := by
  have e := (List.mergeSort_perm (us.map (fun x => (score x,x)))
    (fun a b => decide (a.1 ≥ b.1))).symm.map Prod.snd
  simp only [List.map_map,Function.comp_def] at e
  rw [show us.map (fun x => x) = us from List.map_id us] at e
  unfold Kept best
  rw [List.map_take,List.map_take]
  exact (Packed.perm v (e.map fare)).take k

theorem kept_clipped {us : List Grid.Row} {F : Price} (v : Kept us F) (N : Nat) :
    Kept (us.map (clipTo N)) F := by
  induction us generalizing F with
  | nil => exact v
  | cons u us ih =>
    have r : Vex (fun i => fare u i - fare (clipTo N u) i) := by
      apply vex_sub (fare_vex _) (fare_zero _) (fare_one _)
      intro i
      rw [fare_bend,fare_bend,clip_get]
      apply scaled_mono
      split <;> omega
    have a := Packed.shrink (f:=fare u) (fs:=us.map fare) v (fare_vex (clipTo N u)) r
    cases a with
    | cons w h rest => exact .cons w h (ih rest)

#print axioms kept_clipped
end Seven.Pieces
