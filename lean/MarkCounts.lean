import Coordinates

namespace Seven.Five
open Convex Mix Prices Tower 
set_option maxHeartbeats 1500000

noncomputable section

abbrev Key := Root × Cell

def base (a : Key) (i : Cell) :=
  1 + bit (root i = a.1) + bit (i = a.2)

theorem base_range (a : Key) (i : Cell) : 1 ≤ base a i ∧ base a i ≤ 3 := by
  have := bit_max (root i = a.1)
  have := bit_max (i = a.2)
  unfold base;omega

def key (F : Frame) (P : Marks) (j : Nat) : Key :=
  (F.group (P 1 j),F.cell (P 2 j))

def higher (F : Frame) (P : Marks) (j : Nat) (i : Cell) (x k : Nat) :=
  i = F.cell (P (k+3) j) ∧ Digit 3 (k+1) (P (k+3) j/9) x

def extraHits (F : Frame) (P : Marks) (j M : Nat) (i : Cell) (x : Nat) :=
  count (fun k => bit (higher F P j i x k)) M

def columnN (F : Frame) (P : Marks) (M : Nat) (i : Cell) (x j : Nat) :=
  base (key F P j) i + extraHits F P j M i x

def activeN (F : Frame) (P : Marks) (M : Nat) (i : Cell) (x y j : Nat) :=
  count (fun a => bit (Cross F P i x y a j)) (M+3)

def allHits (F : Frame) (P : Marks) (M : Nat) (i : Cell) (x y : Nat) :=
  columnN F P M i x 0 + count (fun j => activeN F P M i x y (j+1)) M

theorem column_pos (F : Frame) (P : Marks) (M : Nat) (i : Cell) (x j : Nat) :
    1 ≤ columnN F P M i x j := Nat.le_trans (base_range _ _).1 (Nat.le_add_right _ _)

theorem column_count (F : Frame) (P : Marks) (M : Nat) (i : Cell) (x j : Nat) :
    count (fun a => bit (Tern F i x (P a j) a)) (M+3) = columnN F P M i x j := by
  induction M with
  | zero =>
    simp only [columnN,base,key,extraHits,count,Tern,bit_one True.intro,Nat.zero_add,
      Nat.add_zero]
  | succ M ih =>
    rw [show M+1+3=M+3+1 by omega,count,ih,columnN,columnN,extraHits,extraHits,count,←Nat.add_assoc]
    rfl

theorem active_le (F : Frame) (P : Marks) (M : Nat) (i : Cell) (x y j : Nat) :
    activeN F P M i x y j ≤ columnN F P M i x j := by
  rw [←column_count,activeN]
  generalize M+3=n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [count,count]
    apply Nat.add_le_add ih
    exact Rat.natCast_le_natCast.mp (ind_le (P:=Cross F P i x y n j) (fun a => a.1))

theorem active_cap (F : Frame) (P : Marks) {M : Nat} (i : Cell) (x : Nat) {j : Nat}
    (l : j ≤ M) {y : Measure Nat} (h : Capped 5 M y) :
    y (fun z => (activeN F P M i x z j:Rat)) ≤ powW 5 j*(columnN F P M i x j:Rat) := by
  simp only [activeN,←column_count,←tally_nat]
  rw [y.over_tally (fun z a => (bit (Cross F P i x z a j):Rat)),←tally_left]
  apply tally_mono
  intro a _
  rw [Rat.mul_comm]
  exact cap_mul h l (Tern F i x (P a j) a) (P a j)

def record (P : Marks) (q : Nat → Nat → Prop) (a j : Nat) : System := by
  classical
  exact if q a j then [entry P a j] else []

def recorded (P : Marks) (q : Nat → Nat → Prop) (M j : Nat) :=
  scan (fun a => record P q a j) (M+3)

def markedRows (P : Marks) (q : Nat → Nat → Prop) (M : Nat) :=
  recorded P q M 0 ++ scan (fun j => recorded P q M (j+1)) M

theorem recorded_size (P : Marks) (q : Nat → Nat → Prop) (M j : Nat) :
    (recorded P q M j).length = count (fun a => bit (q a j)) (M+3) := by
  classical
  rw [recorded,scan_size]
  apply count_eq
  intro a _
  rw [record,bit_eq];split <;> rfl

theorem noted {P : Marks} {q : Nat → Nat → Prop} {M a j : Nat} (u : a ≤ M+2)
    (v : j ≤ M) (h : q a j) : entry P a j ∈ markedRows P q M := by
  have k : entry P a j ∈ recorded P q M j := by
    apply scan_in (i:=a) (by omega)
    rw [record,if_pos h];exact List.mem_cons_self
  rw [markedRows,List.mem_append]
  cases j with
  | zero => exact Or.inl k
  | succ j => exact Or.inr (scan_in (i:=j) v k)

end

#print axioms active_cap
end Seven.Five
