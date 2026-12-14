import Slots
namespace Seven.Slots
open Tower

def catalogue : Nat → System
  | 0 => []
  | h+1 => catalogue h ++ (List.range (h+1)).map (fun i : Nat => (h+1,(i : Int)))

theorem in_catalogue (h : Nat) (r : Row) :
    r ∈ catalogue h ↔ r.1 ≤ h ∧ 0 ≤ r.2 ∧ r.2 < r.1 := by
  induction h with
  | zero => simp [catalogue]; omega
  | succ h ih =>
    rw [catalogue,List.mem_append,ih,List.mem_map]
    constructor
    · rintro (a|⟨i,hi,rfl⟩)
      · omega
      · have := List.mem_range.mp hi
        simp only; omega
    · intro e
      by_cases hx : r.1 ≤ h
      · exact Or.inl ⟨hx,e.2⟩
      · right
        exact ⟨r.2.toNat,List.mem_range.mpr (by omega),Prod.ext (by simp; omega) (by simp; omega)⟩

theorem no_repeat (h : Nat) : (catalogue h).Nodup := by
  induction h with
  | zero => simp [catalogue]
  | succ h ih =>
    rw [catalogue,List.nodup_append]
    refine ⟨ih,?_,?_⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact List.nodup_range.imp (by
        intro a b ne eq
        have := congrArg Prod.snd eq
        simp only at this
        omega)
    · intro a ha b hb eq
      have le := ((in_catalogue h a).mp ha).1
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      subst a
      simp at le; omega

def standard (r : Row) : Row := (r.1,r.2 % (r.1:Int))

def reduced (H : Nat) (R : System) : System :=
  (catalogue H).filter (fun r => decide (r ∈ R.map standard))

theorem sub_length {A B : System} (nd : A.Nodup) (sub : A ⊆ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons r R ih =>
    rw [List.nodup_cons] at nd
    have mem : r ∈ B := sub List.mem_cons_self
    have l : R ⊆ B.erase r := by
      intro s hs
      have ne : s ≠ r := by intro e; subst s; exact nd.1 hs
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hs))
    have z := ih nd.2 l
    rw [List.length_erase_of_mem mem] at z
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

theorem reduce_counts (H : Nat) (R : System) : Nesting.below (counts (reduced H R)) (counts R) := by
  intro m
  have eq : counts (R.map standard) m = counts R m := by
    unfold counts
    rw [List.countP_map]
    rfl
  rw [←eq]
  unfold counts
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  refine sub_length ((no_repeat H).filter _ |>.filter _) ?_
  intro s hs
  obtain ⟨mem,e⟩ := List.mem_filter.mp hs
  exact List.mem_filter.mpr ⟨of_decide_eq_true (List.mem_filter.mp mem).2,e⟩

theorem reduce_allowed {b H : Nat} {R : System} (ok : Allowed b H R) :
    Allowed b H (reduced H R) := by
  intro r hr
  have m : r ∈ R.map standard := of_decide_eq_true (List.mem_filter.mp hr).2
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp m
  exact ok s hs

theorem reduce_cover {b H : Nat} {R : System} (ok : Allowed b H R) (c : Covers R) :
    Covers (reduced H R) := by
  intro i
  obtain ⟨r,hr,e⟩ := c i
  obtain ⟨big,le,_⟩ := ok _ hr
  refine ⟨standard r,List.mem_filter.mpr ⟨(in_catalogue _ _).mpr ?_,
    decide_eq_true (List.mem_map.mpr ⟨r,hr,rfl⟩)⟩,?_⟩
  · exact ⟨le,Int.emod_nonneg _ (by omega),
      Int.emod_lt_of_pos _ (by omega)⟩
  · simp only [standard,Int.emod_emod,e]

#print axioms reduce_cover
end Seven.Slots
