import JointFee

namespace Seven.Five
open Convex Mix Prices Tower Grid Pieces Check
set_option maxHeartbeats 1500000

theorem exchange (f : Nat → Table) (m n : Nat) :
    tally (fun r => tally (f r) n) m = tally (fun j => tally (fun r => f r j) m) n := by
  induction m with
  | zero => simp only [tally,tally_zero]
  | succ m ih => simp only [tally,ih,tally_add]

theorem triangle (f : Nat → Table) (L : Nat) :
    tally (fun r => tally (f r) (r+1)) L =
    tally (fun j => tally (fun r => if j≤r then f r j else 0) L) L := by
  rw [←exchange (fun r j => if j≤r then f r j else 0) L L]
  apply tally_eq;intro r h
  rw [tally_after (f:=fun j => if j≤r then f r j else 0) (N:=L) (k:=r+1) h
    (fun i hi => if_neg (by omega))]
  exact tally_eq (fun j l => (if_pos (by omega : j≤r)).symm)

theorem pay_add (x y : Charges3) (e g : Rat) (p : Point) (i : Cell) :
    jointPay (Check.add x y) e g p i = jointPay x e g p i + jointPay y e g p i := by
  simp only [jointPay,Check.add,Rat.natCast_add];grind only

theorem sum_pay (u : Vec) (j a b : Nat) (e g : Rat) (p : Point) (i : Cell) (n : Nat) :
    tally (fun r => if j≤r then jointPay (charge u a b r) e g p i else 0) n =
      jointPay (cluster (cache 17 (charge u a b)) j n) e g p i := by
  induction n with
  | zero => simp [cluster,jointPay,tally,Rat.add_zero]
  | succ n ih =>
    simp only [tally,ih,cluster,cache_eq]
    split
    · rw [pay_add]
    rw [Rat.add_zero]

theorem regroup (u : Vec) (a : Nat) (b : Nat → Nat) (e : Rat)
    (g : Table) (p : Point) (i : Cell) :
    tally (fun r => tally (fun j => jointPay (charge u a (b j) r) e (g j) p i) (r+1)) 17 =
    tally (fun j => jointPay (Check.read (chart u) j a (b j)) e (g j) p i) 17 := by
  rw [triangle (fun r j => jointPay (charge u a (b j) r) e (g j) p i)]
  exact tally_eq fun j _ => by rw [read_eq,sum_pay]

#print axioms regroup
end Seven.Five
