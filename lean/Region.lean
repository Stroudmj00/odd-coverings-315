import MixedLoss

namespace Seven.Five
open Convex Mix Prices Tower 
set_option maxHeartbeats 1500000

variable {F : Frame} {P : Marks} {l : Layout} {M : Nat}

structure Region (M : Nat) (q : Field) (i : Cell) where
  x : Measure Nat
  y : Nat → Measure Nat
  tern : Capped 3 M x
  quin : ∀ u, Capped 5 M (y u)
  span : x.mass=q.span i
  ceiling : ∀ u, (y u).mass ≤ q.ceiling i
  area : x (fun u => (y u).mass)=q.area i

def Region.total {q : Field} {i : Cell} (E : Region M q i) : Measure (Nat × Nat) :=
  E.x.compose E.y

def surviving (F : Frame) (P : Marks) (M : Nat) (i : Cell) (w : Nat × Nat) :=
  CleanX F P M i w.1 ∧ CleanY F P M i w.2 ∧ CleanPair F P M i w.1 w.2

theorem Region.mass {q : Field} {i : Cell} (E : Region M q i) :
    E.total.mass=q.area i := E.area

theorem pair_support {i : Cell} {x y : Measure Nat} (a : x.Supported (CleanX F P M i))
    (b : y.Supported (CleanY F P M i)) {s : Rat} (nn : 0 ≤ s) :
    (x.compose (fun u => (y.keep (CleanPair F P M i u)).times s nn)).Supported
      (surviving F P M i) := by
  classical
  intro f g r
  apply a
  intro u ok
  apply Rat.mul_le_mul_of_nonneg_left _ nn
  apply b
  intro v good
  try dsimp only
  split
  · next c => exact r (u,v) ⟨ok,good,c⟩
  exact Rat.le_refl

theorem region_exists (e : Align F P l) (m : 0 < M) (i : Cell) :
    ∃ E : Region M (fitField F P M l) i, E.total.Supported (surviving F P M i) := by
  obtain ⟨x,a,xm,cx⟩ := ternary_supply e m i
  obtain ⟨y,b,ym,cy⟩ := quinary_supply e m i
  let z := fun u => y.keep (CleanPair F P M i u)
  let w := x.compose z
  have cap : (fitField F P M l).area i ≤ w.mass := pair_supply a b xm ym
  obtain ⟨s,nn,up,eq⟩ := w.rescale (Field.area_nn _ _) cap
  let t := fun u => (z u).times s nn
  have sm (u : Nat) : (t u).Smaller y := by
    apply Measure.Smaller.trans _ (y.keep_small (CleanPair F P M i u))
    intro f h
    have r := Rat.mul_le_mul_of_nonneg_right up ((z u).nonneg h)
    rw [Rat.one_mul] at r;exact r
  have area : x (fun u => (t u).mass) = (fitField F P M l).area i := by
    change x (fun u => s*(z u).mass) = _
    rw [x.left];exact eq
  exact ⟨⟨x,t,a,fun u => b.down (sm u),xm,fun u => by rw [←ym];exact (sm u).mass,area⟩,
    pair_support cx cy nn⟩

structure Patch (M : Nat) where
  field : Field
  frame : Frame
  site : ∀ i, Region M field i

theorem cells_exist {D : System} (m : 0 < M) :
    ∃ A : Patch M, FreeBase A.frame (marksOf D) ∧
      ∀ i, (A.site i).total.Supported (surviving A.frame (marksOf D) M i) := by
  obtain ⟨F,l,ok,z⟩ := arrange (marksOf D)
  let q := fitField F (marksOf D) M l
  let site := fun i => Classical.choose (region_exists z m i)
  exact ⟨⟨q,F,site⟩,ok,fun i => Classical.choose_spec (region_exists z m i)⟩

noncomputable def testing (C : System) (A : Patch (width (height C))) (i : Cell) (w : Nat × Nat) :=
  tallies C A.frame i w.1 w.2

theorem covering_offer {C : System} (v : Valid C) (hc : Covers C) (fr : Free C) :
    ∃ A : Patch (width (height C)), ∀ f : Price, Pieces.Meets 210 (height C+32) f →
      ∀ i, A.field.area i ≤ (A.site i).total (fun w => f (testing C A i w)) := by
  obtain ⟨A,free,s⟩ := cells_exist (D:=Slots.eraseRows C)
    (show 0 < width (height C) from Nat.succ_pos _)
  refine ⟨A,fun f need i => ?_⟩
  rw [←(A.site i).mass]
  exact s i (fun _ => 1) _ (fun w k => need_at v hc fr free k.1 k.2.1 k.2.2 need)

#print axioms covering_offer
end Seven.Five
