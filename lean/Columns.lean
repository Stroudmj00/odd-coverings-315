import Layers

namespace Seven.Convex
open Tower Mix
set_option maxHeartbeats 1100000

/-- Within a level assign the positive exponents first, then exponent
zero. The last position already pays its undiluted basic price. -/
def anchor (f : Table) (k j : Nat) : Table :=
  fun m => if j=k then f (max 1 m) else 0

def addOn (f : Table) (k j : Nat) : Table :=
  fun m => part f (k+1) j m + (if j=k then f (k+1) else 0) - anchor f k j m

def column (q f : Table) (k j : Nat) : Table :=
  fun m => anchor f k j m + pay q (addOn f k j) m

def width (f : Table) (k : Nat) : Table := fun m => f ((k+1)*m) - f m

structure Rate (q : Table) : Prop where
  rising : Rising q
  pos : ∀ i, 1 ≤ i → 0 ≤ q i
  cap : ∀ i, 1 ≤ i → q i ≤ 1

theorem anchor_delta (f : Table) (k j : Nat) {i : Nat} (hi : 1 ≤ i) :
    delta (anchor f k j) i = if j=k then delta f i else 0 := by
  rw [delta,anchor,anchor,Nat.max_eq_right hi,Nat.max_eq_right (by omega : 1 ≤ i+1)]
  split
  · rfl
  · grind only

theorem addOn_delta (f : Table) (k j : Nat) {i : Nat} (hi : 1 ≤ i) :
    delta (addOn f k j) i = delta f ((k+1)*i+j) - delta (anchor f k j) i := by
  have z := part_step f (k+1) j hi
  unfold delta at *
  unfold addOn
  grind only

theorem addOn_rise {f : Table} (v : Vex f) (k j : Nat) : Rising (addOn f k j) := by
  intro i hi
  rw [addOn_delta _ _ _ hi,anchor_delta _ _ _ hi]
  split
  · exact sub_nn (v.steps (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
      (Nat.le_add_right _ _)))
  · have a := v.inc ((k+1)*i+j);grind only

theorem column_step (q f : Table) (k j : Nat) {i : Nat} (hi : 1 ≤ i) :
    delta (column q f k j) i = delta (anchor f k j) i + q i * delta (addOn f k j) i := by
  have z := pay_step q (addOn f k j) hi
  unfold delta at *
  unfold column
  grind only

theorem column_shape {q f : Table} (r : Rate q) (v : Vex f) (k j : Nat) :
    Vex (column q f k j) := by
  apply from_deltas
  · simp only [column,pay,prefix_one,Rat.add_zero,anchor]
    split
    · exact v.nn _
    · exact Rat.le_refl
  · have e : ∀ g : Table, stairs g 0 = stairs g 1 := fun a => (prefix_one a).symm
    simp only [column,pay,e,anchor,show max 1 0 = 1 by decide,show max 1 1 = 1 by decide]
  · intro i hi
    rw [column_step _ _ _ _ hi,anchor_delta _ _ _ hi]
    have a := Rat.mul_nonneg (r.pos _ hi) (addOn_rise v k j i hi)
    split
    · exact Rat.add_nonneg (v.inc i) a
    · rw [Rat.zero_add]; exact a
  · intro i hi
    have h2 : 1 ≤ i+1 := by omega
    have ma : delta (anchor f k j) i ≤ delta (anchor f k j) (i+1) := by
      rw [anchor_delta _ _ _ hi,anchor_delta _ _ _ h2]
      split
      · exact v.steps (Nat.le_succ _)
      · exact Rat.le_refl
    have inc := v.steps (Nat.add_le_add_right (Nat.mul_le_mul_left (k+1) (Nat.le_succ i)) j)
    have s := Rat.mul_le_mul_of_nonneg_left ma (sub_nn (r.cap _ hi))
    have u := Rat.mul_le_mul_of_nonneg_left inc (r.pos _ hi)
    have c := Rat.mul_nonneg (r.rising _ hi) (addOn_rise v k j _ h2)
    rw [addOn_delta _ _ _ h2] at c
    rw [column_step _ _ _ _ hi,column_step _ _ _ _ h2,addOn_delta _ _ _ hi,addOn_delta _ _ _ h2]
    rw [show delta q i=q (i+1)-q i by rfl] at c
    grind only

theorem tally_zero (k : Nat) : tally (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tally,ih,Rat.add_zero]

theorem tally_sub (f g : Table) (e : Nat) :
    tally (fun j => f j - g j) e = tally f e - tally g e := by
  induction e with
  | zero => change 0=0-0;grind only
  | succ e ih => simp only [tally,ih]; grind only

theorem tally_end (h : Table) (k : Nat) :
    tally (fun j => if j=k then h j else 0) (k+1) = h k := by
  rw [tally,if_pos rfl,tally_eq (g:=fun _ => 0)
    (fun i hi => if_neg (by omega : i ≠ k)),tally_zero,Rat.zero_add]

theorem title_total (f : Table) (k : Nat) (x : Nat → Nat) (hx : 1 ≤ x k) :
    tally (fun j => anchor f k j (x j)) (k+1) = f (x k) := by
  unfold anchor
  rw [tally_end (fun j => f (max 1 (x j))),Nat.max_eq_right hx]

theorem addOn_total (f : Table) (k : Nat) (x : Nat → Nat) (hx : 1 ≤ x k) :
    tally (fun j => addOn f k j (x j)) (k+1) =
    tally (fun j => part f (k+1) j (x j)) (k+1) + f (k+1) - f (x k) := by
  unfold addOn
  rw [tally_sub,tally_add,tally_end (fun _ => f (k+1)),title_total f k x hx]

theorem addOn_flat (f : Table) (k : Nat) {m : Nat} (hm : 1 ≤ m) :
    tally (fun j => addOn f k j m) (k+1) = width f k m := by
  rw [addOn_total f k (fun _ => m) hm,Rat.add_comm,full_parts _ _ hm];rfl

theorem tally_transfer (q : Table) (g : Nat → Table) (m e : Nat) :
    tally (fun j => transfer q (g j) m) e = transfer q (fun i => tally (fun j => g j i) e) m := by
  induction e with
  | zero =>
    simp only [tally,transfer,pay,delta,Rat.sub_self,Rat.mul_zero]
    have z (k : Nat) : stairs (fun _ => 0) k = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [stairs,ih];split <;> grind only
    rw [z];grind only
  | succ e ih => simp only [tally,ih,transfer_add]


theorem transfer_congr {f g : Table} (q : Table)
    (e : ∀ i, 1 ≤ i → f i = g i) (m : Nat) : transfer q f m = transfer q g m := by
  have u (i : Nat) (hi : 1 ≤ i) : delta (pay q f) i = delta (pay q g) i := by
    rw [pay_step _ _ hi,pay_step _ _ hi,delta,delta,e _ hi,e (i+1) (by omega)]
  have b : pay q f 1 = pay q g 1 := by rw [pay,pay,prefix_one,prefix_one]
  rw [transfer,transfer,e _ (Nat.le_max_left _ _),uniq b u _ (Nat.le_max_left _ _)]

theorem width_tally (q f : Table) (k i : Nat) :
    tally (fun j => transfer q (addOn f k j) i) (k+1) = transfer q (width f k) i := by
  rw [tally_transfer]
  exact transfer_congr q (fun _ hm => addOn_flat f k hm) i

theorem one_block {f q : Table} (r : Rate q) (v : Vex f) (k : Nat) (x : Nat → Nat)
    (hx : ∀ j, j < k+1 → 1 ≤ x j) {i : Nat} (hi : 1 ≤ i) :
    f (x k) + q i*(f (count x (k+1))-f (x k)) ≤
      tally (fun j => column q f k j (x j)) (k+1) + transfer q (width f k) i := by
  have a := Rat.mul_le_mul_of_nonneg_left (bound_parts v (k+1) x hx) (r.pos _ hi)
  have b := tally_mono (e:=k+1) (f:=fun j => q i * addOn f k j (x j))
    (g:=fun j => pay q (addOn f k j) (x j) + transfer q (addOn f k j) i)
    (fun j hj => young r.rising (addOn_rise v k j) hi (hx j hj))
  rw [tally_left,addOn_total _ _ _ (hx k (by omega)),tally_add,width_tally] at b
  unfold column
  rw [tally_add,title_total _ _ _ (hx k (by omega))]
  grind only

theorem one_flat (f q : Table) (k : Nat) {m : Nat} (hm : 1 ≤ m) :
    f m + q m*width f k m =
      tally (fun j => column q f k j m) (k+1) + transfer q (width f k) m := by
  rw [←width_tally,←tally_add]
  have eq (j) : column q f k j m + transfer q (addOn f k j) m =
      anchor f k j m + q m*addOn f k j m := by
    rw [column,transferred _ _ hm];grind only
  simp only [eq]
  rw [tally_add,tally_left,addOn_flat _ _ hm,title_total f k (fun _ => m) hm]

#print axioms one_block
#print axioms one_flat
end Seven.Convex
