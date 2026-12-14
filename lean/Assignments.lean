import Credits

namespace Seven.Five
open Convex Mix Prices Tower Grid Pieces
set_option maxHeartbeats 1500000

noncomputable section

variable (F : Frame) (P : Marks) (j : Nat) (i : Cell)

def slotAt (k : Nat) := F.cell (P (k+3) j)
def selected (k : Nat) := ind (i=slotAt F P j k)
def allocated (k : Nat) := count (fun a => bit (i=slotAt F P j a)) k
def selector (M : Nat) := Mix.map (slotAt F P j) (three M)
def freq (M : Nat) := mean (fun e => ind (i=e)) (selector F P j M)

theorem selected_le (M : Nat) : 2*partSum 3 M (selected F P j i) ≤ freq F P j i M := by
  rw [freq,selector,map_mean]
  exact third M (fun _ => ind_pos _)

theorem allocated_bound (k x : Nat) : extraHits F P j k i x ≤ allocated F P j i k :=
  count_mono fun a _ =>
    Rat.natCast_le_natCast.mp (ind_le (P:=higher F P j i x a) (fun h => h.1))

def atDepth (D n : Nat) (k x : Nat) := n+D*extraHits F P j k i x
def upperN (D n k : Nat) := n+D*allocated F P j i k

theorem depth_step {f : Table} (v : Vex f) (D n k x : Nat) :
    f (atDepth F P j i D n (k+1) x) ≤ f (atDepth F P j i D n k x) +
      ind (higher F P j i x k)*(f (upperN F P j i D n k+D)-f (upperN F P j i D n k)) := by
  by_cases h : higher F P j i x k
  · have e := v.gain (show atDepth F P j i D n k x ≤ upperN F P j i D n k from
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (allocated_bound F P j i k x)) _) D
    have a : atDepth F P j i D n (k+1) x=atDepth F P j i D n k x+D := by
      rw [atDepth,atDepth,extraHits,count,bit_one h,Nat.mul_succ,←Nat.add_assoc];rfl
    rw [a,ind_one h,Rat.one_mul]
    grind only
  rw [ind_zero h,Rat.zero_mul,Rat.add_zero,atDepth,atDepth,extraHits,count,bit_zero h,
    Nat.add_zero]
  exact Rat.le_refl

def acc (x : Measure Nat) (f : Table) (D n k : Nat) :=
  x (fun z => f (atDepth F P j i D n k z))

theorem acc_step {M : Nat} {x : Measure Nat} (cap : Capped 3 M x) {k : Nat} (le : k<M)
    {f : Table} (v : Vex f) (D n : Nat) :
    acc F P j i x f D n (k+1) ≤ acc F P j i x f D n k +
      powW 3 (k+1)*(f (upperN F P j i D n k + D)-f (upperN F P j i D n k)) := by
  have a := x.mono (depth_step F P j i v D n k)
  rw [x.add,x.right] at a
  exact Rat.le_trans a (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_right
    (marker_bound cap le) (sub_nn (v.mono (Nat.le_add_right _ _)))))

theorem acc_same {k : Nat} (a : i≠slotAt F P j k) (x : Measure Nat)
    (f : Table) (D n : Nat) :
    acc F P j i x f D n (k+1) = acc F P j i x f D n k := by
  unfold acc
  congr 1;funext z
  have h : ¬higher F P j i z k := fun t => a t.1
  rw [atDepth,atDepth,extraHits,count,bit_zero h,Nat.add_zero];rfl

theorem credit_base (u : Vec) {D : Nat} (h : 0 < D) (n k : Nat) :
    credit u D n ≤ credit u D (n+D*k) := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero];exact Rat.le_refl
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact Rat.le_trans ih (credit_inc u h _)

end

#print axioms acc_step
end Seven.Five
