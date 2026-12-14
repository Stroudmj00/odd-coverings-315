import LawBounds

namespace Seven.Five
open Convex Mix Prices Tower 
set_option maxHeartbeats 1500000

abbrev Marks := Nat → Nat → Int

/-- The five surviving base cells, with arbitrary values allowed for
the decoding functions outside the five representatives. -/
structure Frame where
  tag : Cell → Nat
  cell : Int → Cell
  group : Int → Root
  decode : ∀ i t, (tag i:Int)%9 = t%9 → cell t = i
  parent : ∀ i t, (tag i:Int)%3 = t%3 → group t = root i
  small : ∀ i, tag i < 9

def FreeBase (F : Frame) (P : Marks) :=
  ∀ i, (F.tag i:Int)%3 ≠ P 1 0 % 3 ∧ (F.tag i:Int)%9 ≠ P 2 0 % 9

def Align (F : Frame) (P : Marks) (l : Layout) :=
  layout l = ((F.group (P 1 1)).val,(F.cell (P 2 1)).val,(F.cell (P 3 0)).val)

def groupA (a : Fin 3) (b : Fin 9) :=
  if b.val%3=a.val then (a.val+1)%3 else b.val%3
def groupB (a : Fin 3) (b : Fin 9) := 3-a.val-groupA a b
def baseTag (a : Fin 3) (b : Fin 9) (i : Cell) :=
  if i.val < 2 then groupA a b + 3*((b.val/3+1+i.val)%3) else groupB a b+3*(i.val-2)
def cellAt (a : Fin 3) (b t : Fin 9) : Cell :=
  if t.val%3=groupA a b then ⟨(t.val/3+2-b.val/3)%3,by omega⟩
  else ⟨t.val/3+2,by omega⟩
def rootAt (a : Fin 3) (b : Fin 9) (t : Fin 3) : Root :=
  if t.val=groupA a b then 0 else 1

theorem tag_check : ∀ (a : Fin 3) (b : Fin 9) (i : Cell),
    baseTag a b i < 9 ∧ baseTag a b i % 3 ≠ a.val ∧ baseTag a b i ≠ b.val ∧
    cellAt a b ⟨baseTag a b i % 9,by omega⟩ = i ∧
    rootAt a b ⟨baseTag a b i % 3,by omega⟩ = root i := by decide +kernel

def r9 (t : Int) : Fin 9 := ⟨(t%9).toNat,by omega⟩
def r3 (t : Int) : Fin 3 := ⟨(t%3).toNat,by omega⟩

def initial (a : Fin 3) (b : Fin 9) : Frame where
  tag := baseTag a b
  cell t := cellAt a b (r9 t)
  group t := rootAt a b (r3 t)
  decode i t e := by
    have z : r9 t = ⟨baseTag a b i%9,by omega⟩ := by apply Fin.ext;unfold r9;simp only;omega
    rw [z];exact (tag_check a b i).2.2.2.1
  parent i t e := by
    have z : r3 t = ⟨baseTag a b i%3,by omega⟩ := by apply Fin.ext;unfold r3;simp only;omega
    rw [z];exact (tag_check a b i).2.2.2.2
  small i := (tag_check a b i).1

theorem initial_free (P : Marks) : FreeBase (initial (r3 (P 1 0)) (r9 (P 2 0))) P := by
  intro i
  simp only [initial]
  have k := tag_check (r3 (P 1 0)) (r9 (P 2 0)) i
  unfold r3 r9 at k ⊢
  simp only at k
  omega

theorem arrange (P : Marks) : ∃ F l, FreeBase F P ∧ Align F P l := by
  let q := initial (r3 (P 1 0)) (r9 (P 2 0))
  let b := q.cell (P 2 1)
  let c := q.cell (P 3 0)
  obtain ⟨l,lay,pr,_,onto⟩ := representative (q.group (P 1 1)) b c
  let inv := fun i => Classical.choose (onto i)
  have spec (i) : perm b c (inv i)=i := Classical.choose_spec (onto i)
  let F : Frame :=
    { tag := fun i => q.tag (inv i)
      cell := fun t => perm b c (q.cell t)
      group := q.group
      small := fun i => q.small (inv i)
      decode := by
        intro i t e
        rw [q.decode (inv i) t e,spec]
      parent := by
        intro i t e
        exact (q.parent _ _ e).trans ((pr _).symm.trans (congrArg root (spec i))) }
  exact ⟨F,l,fun i => initial_free P (inv i),lay⟩

#print axioms arrange
end Seven.Five
