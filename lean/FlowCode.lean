import Rows
namespace Seven.Grid

/-! The price and its forward difference are computed together. -/
def atCount (u : Row) : Nat → Nat × Nat
  | 0 => (0,0)
  | i+1 =>
    let a := atCount u i
    (a.1+a.2,a.2+atN u i)

def valN (u : Row) (i : Nat) := (atCount u i).1
def steep (u : Row) := pref u u.size

abbrev Split := List (Nat × Nat)
abbrev Graph := List Split
abbrev Blend := List (Nat × Row)

def assigned (j : Nat) : Split → Nat
  | [] => 0
  | (i,x)::xs => (if i=j then x else 0) + assigned j xs

def incoming (j : Nat) : Graph → Nat
  | [] => 0
  | a::as => assigned j a + incoming j as

def scatter (e : Split) (j : Nat) : List Row → Blend
  | [] => []
  | v::vs =>
    let n := assigned j e
    let r := scatter e (j+1) vs
    if n=0 then r else (n,v)::r

def dotN (f : Row → Nat) : Blend → Nat
  | [] => 0
  | (i,v)::vs => i * f v + dotN f vs

def rowTest (N : Nat) (u : Row) (xs : Blend) :=
  decide (u.size ≤ N ∧ S*steep u ≤ dotN steep xs) &&
    (List.range (N+1)).all (fun n => decide (S*valN u n ≤ dotN (fun v => valN v n) xs))

def sendTest (N : Nat) (vs : List Row) : List Row → Graph → Bool
  | [],[] => true
  | u::us,e::es => rowTest N u (scatter e 0 vs) && sendTest N vs us es
  | _,_ => false

def replaces (N : Nat) (us vs : List Row) (es : Graph) :=
  vs.all (fun v => decide (v.size ≤ N)) &&
  (List.range vs.length).all (fun j => decide (incoming j es ≤ S)) &&
  sendTest N vs us es

end Seven.Grid
