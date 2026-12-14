import MarkCounts

namespace Seven.Five
open Convex Mix Prices Tower Slots
set_option maxHeartbeats 1500000

theorem counted {F : Frame} {h x y : Nat} {i : Cell} {z : Int}
    (d : CRT F (width h) i x y z) {D : System} (ok : marked (15^h) D) :
    hits D z ≤ allHits F (marksOf D) (width h) i x y := by
  let P := marksOf D
  let q := Cross F P i x y
  let M := width h
  rw [hits,List.countP_eq_length_filter]
  apply Nat.le_trans (m:=(markedRows P q M).length)
  · apply sub_length
    · have nd := ok.1
      unfold distinct List.Nodup at nd
      rw [List.pairwise_map] at nd
      apply List.Pairwise.filter
      exact nd.imp (fun ne eq => ne (congrArg Prod.fst eq))
    intro r hr
    obtain ⟨hr,e⟩ := List.mem_filter.mp hr
    have hit : Hit z r := by unfold Hit;exact of_decide_eq_true e
    obtain ⟨a,j,l,b,rfl⟩ := complete ok hr
    exact noted (by omega) b (cross_of_hit d (by omega) b hit)
  simp only [markedRows,List.length_append,scan_size,recorded_size]
  exact Nat.add_le_add_right (active_le F P M i x y 0) _

theorem marks_bound (C : System) (z : Int) (v : Nat) :
    marks C z v ≤ hits (atLabel C v) z := by
  classical
  unfold marks activeRows hits atLabel
  rw [List.countP_filter,List.countP_map,List.countP_filter]
  apply List.countP_mono_left
  intro r _ h
  simp only [Bool.and_eq_true,beq_iff_eq,Function.comp_apply,decide_eq_true_eq,Active] at h ⊢
  exact ⟨h.2.2,h.1⟩

noncomputable def tallies (C : System) (F : Frame) (i : Cell) (x y : Nat) : Counts :=
  fun v => allHits F (marksOf (atLabel C v)) (width (height C)) i x y

theorem tallies_large {C : System} (v : Valid C) {F : Frame} {x y : Nat} {i : Cell}
    {z : Int} (d : CRT F (width (height C)) i x y z) :
    Nesting.below (counts (fiber C z)) (tallies C F i x y) ∧
    Nesting.below Branches.one (tallies C F i x y) := by
  rw [fiber_counts]
  exact ⟨fun m => Nat.le_trans (marks_bound C z m) (counted d (unique_mark v m)),
    fun _ => Nat.le_trans (column_pos _ _ _ _ _ _) (Nat.le_add_right _ _)⟩

def CleanX (F : Frame) (P : Marks) (M : Nat) (i : Cell) (x : Nat) :=
  ∀ k, k < M → ¬higher F P 0 i x k

def CleanY (F : Frame) (P : Marks) (M : Nat) (i : Cell) (y : Nat) :=
  ∀ a, a < 3 → ∀ j, j < M → ¬ Cross F P i 0 y a (j+1)

def CleanPair (F : Frame) (P : Marks) (M : Nat) (i : Cell) (x y : Nat) :=
  ∀ k, k < M → ∀ j, j < M → ¬ Cross F P i x y (k+3) (j+1)

theorem clear_of_erase {F : Frame} {D : System} {h : Nat} (ok : smooth (15^h) D)
    (fr : FreeBase F (marksOf D)) {x y i z}
    (cx : CleanX F (marksOf D) (width h) i x) (cy : CleanY F (marksOf D) (width h) i y)
    (cp : CleanPair F (marksOf D) (width h) i x y)
    (d : CRT F (width h) i x y z) : ∀ r ∈ D, ¬Hit z r := by
  intro r hr m
  have b := ok.2 r hr
  obtain ⟨a,j,l,t,rfl⟩ := complete ok.1 hr
  obtain ⟨u,v⟩ := detach_pair d (by omega) t m
  have w := cross_of_hit d (by omega) t m
  cases j with
  | zero =>
    match a with
    | 0 => exact (by decide : ¬1 < (1:Nat)) b
    | 1 =>
      change (3:Int) ∣ _ at u
      exact (fr i).1 (by omega)
    | 2 =>
      change (9:Int) ∣ _ at u
      exact (fr i).2 (by omega)
    | k+3 => exact cx k (by omega) w.1
  | succ j =>
    match a with
    | 0 => exact cy 0 (by decide) j t w
    | 1 => exact cy 1 (by decide) j t w
    | 2 => exact cy 2 (by decide) j t w
    | k+3 => exact cp k (by omega) j t w

theorem need_at {C : System} (v : Valid C) (hc : Covers C) (free : Free C)
    {F : Frame} (fr : FreeBase F (marksOf (eraseRows C))) {x y i}
    (cx : CleanX F (marksOf (eraseRows C)) (width (height C)) i x)
    (cy : CleanY F (marksOf (eraseRows C)) (width (height C)) i y)
    (cp : CleanPair F (marksOf (eraseRows C)) (width (height C)) i x y)
    {f : Price} (need : Pieces.Meets 210 (height C+32) f) :
    1 ≤ f (tallies C F i x y) := by
  obtain ⟨z,d⟩ := crt_point F (width (height C)) i x y
  have s : Survives C z :=
    (survive z).mpr (clear_of_erase (erase_ok v) fr cx cy cp d)
  obtain ⟨l,r⟩ := tallies_large v d
  refine need _ ?_ (projected_cover v hc s) _ l r
  intro a h
  obtain ⟨b,u,c⟩ := allowed_fiber v free z _ h
  exact ⟨b,by omega,c⟩

#print axioms need_at
end Seven.Five
