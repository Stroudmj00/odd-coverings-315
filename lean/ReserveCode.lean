import BudgetCode
import Diagonals
namespace Seven.Grid

structure Reserve where
  capital : Nat
  row : Row

def Reserve.cut (w : Reserve) := w.row.size+1
def Reserve.value (w : Reserve) (n : Nat) := w.capital + valN w.row n
def reserve : Reserve :=
  match numbers (include_str "data/reserve.txt") with
  | a::b::_ => ⟨atN a 0,b⟩
  | _ => ⟨0,#[]⟩

def reserveTest (w : Reserve) (u : Nat → Nat) :=
  (List.range w.cut).all (fun i => decide (u (i+1) ≤ w.value (i+1))) &&
  decide (w.capital+steep w.row ≤ 8*S)

def quota (w : Reserve) (us : List Row) (B : Nat) :=
  decide (B+sumRate us ≤ 4*S ∧ 160 ≤ w.cut) &&
  (List.range 160).all fun i =>
    let n := i+1
    decide (Diagonal.scale*(B+fullN n us+w.value n) ≤ S*Diagonal.upper11 n)

def base11 := plan11.spec.base
def sum11 := base11+reserve.capital
def auditCaps := startTest && ratesOK && reserveTest reserve residual2 &&
  quota reserve list11 base11

end Seven.Grid
