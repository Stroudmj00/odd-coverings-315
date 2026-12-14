import PureBounds

namespace Seven.Grid
open Tower Convex Mix Pieces
set_option maxHeartbeats 1500000

theorem pure_bound {p t D H : Nat} {hp : 0 < p} {g : Mesh} {l u : Row} {v : Table}
    (a : Lower g l v) (b : Holds g u v) (d : D ≤ H) (h : Fit p t) (big : 17 ≤ p)
    (top : t ≤ g.top) (N i : Nat) (ok : Vex (pureCharge p t (wide (sample p hp H) v))) :
    scaled (atN (pureRow g l u p t D N) i) ≤
      bend (pureCharge p t (wide (sample p hp H) v)) i := by
  by_cases e : i < (pureRow g l u p t D N).size
  · have x := encloses (hp:=hp) a b d h big top i
    have y := encloses (hp:=hp) a b d h big top (i+1)
    apply Rat.le_of_mul_le_mul_left _ pos
    rw [scale_eq,atN,Array.getElem?_eq_getElem e]
    simp only [pureRow,Array.getElem_ofFn,Option.getD_some]
    rw [bend,show ∀ a b c : Rat, a*(b-c)=a*b-a*c from fun _ _ _ => by grind only]
    exact sub_floor (Rat.mul_le_mul_of_nonneg_left (ok.steps (Nat.le_succ i)) (Rat.le_of_lt pos))
      (from_floor y.posDen y.le) (to_ceil x.posDen x.ge)
  rw [at_after _ (Nat.le_of_not_lt e),scaled_zero]
  exact bend_under ok _

def Tracks (b H : Nat) (g : Mesh) (s : Phase) : Prop :=
  ∃ F, Meets b H F ∧ Kept s.data F ∧ Holds g s.hi (line F) ∧ Lower g s.lo (line F) ∧
    FlatStart (line F)

theorem tracked {b H : Nat} {g : Mesh} {s : Phase} {F : Price} (a : Meets b H F)
    (k : Kept s.data F) (v : Holds g s.hi (line F)) (l : Lower g s.lo (line F)) :
    Tracks b H g s := by
  let G : Price := fun n => F (padCounts n)
  have e (i : Nat) (hi : 1 ≤ i) : line G i = line F i := by
    have z : padCounts (flat i) = flat i := funext (fun _ => Nat.max_eq_right hi)
    exact congrArg F z
  have flat0 : FlatStart (line G) := by
    exact congrArg F (show padCounts (flat 0) = padCounts (flat 1) by funext j;rfl)
  refine ⟨G,a.pad,pad_kept k,⟨(Packed.real (pad_kept k)).line_vex,?_,?_⟩,?_,flat0⟩
  · intro i le;rw [e _ (g.place i).1];exact v.knots i le
  · intro n le;rw [e _ (Nat.le_trans g.positive le)];exact v.above n le
  · intro i le;rw [e _ (g.place i).1];exact l _ le

theorem Tracks.step {b H p t D N K J keep : Nat} {g : Mesh} {s : Phase}
    (prev : Tracks (b*p) H g s) (pr : Prime p)
    (test : accept g s.hi p t D = true)
    (d : D ≤ H) (e : K ≤ H) (j : J ≤ H+2) :
    Tracks b H g (turn g s p t D K N J keep) := by
  obtain ⟨F,f,k,hi,lo,start⟩ := prev
  have pp := Nat.zero_lt_of_lt pr.1
  obtain ⟨big,x,y,two,_⟩ := of_decide_eq_true test
  have fit : Fit p t := ⟨x,y⟩
  have safe := permits (H:=H) (hp:=pp) hi test
  have more := restore_ok lo hi start k (Nat.le_refl N)
  obtain ⟨G,v,m⟩ := move_packets (N:=N) fit pp e j more
  obtain ⟨need,shape,outEq⟩ := apply_move pr fit (Packed.real k) (Packed.real v) f m safe
  have h := kept_single (u:=pureRow g s.lo s.hi p t D N) shape (pureLaw p pp H)
    (fun i => pure_bound lo hi d fit big (by omega) N i shape)
  have combined := Packed.cat h v
  have pack := kept_best
    (us:=pureRow g s.lo s.hi p t D N :: mixedList p t K N J (restore g s.lo s.hi N s.data N))
    combined keep
  refine tracked need pack ?_ ?_
  · exact evolves hi test combined.real.line_vex outEq
  exact lo.step hi fit d outEq

#print axioms Tracks.step
end Seven.Grid
