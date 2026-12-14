import Menus
namespace Seven.Grid

def sumRate : List Row → Nat
  | [] => 0
  | u::us => steep u + sumRate us

def totalPay (i : Nat) : List Menu → Nat
  | [] => 0
  | b::bs => atN b.profit i + totalPay i bs

def tests (c : Terms) : List Row → List Menu → Bool
  | [],[] => true
  | u::us,b::bs => menuTest c u b && tests c us bs
  | _,_ => false

def termsOK (c : Terms) :=
  prime c.p && decide (1 ≤ c.m) &&
  (List.range c.L).all fun a =>
    let i := a+1
    decide (c.rate i ≤ c.last ∧ (i < c.L → c.rate i ≤ c.rate (i+1)) ∧
      c.rate i*(c.p*(c.L-i)) ≤ c.rate i*c.L + c.factor*c.p*c.L)

structure Plan where
  spec : Terms
  jobs : List Menu
  finalRow : Row
  spill : Nat

def Plan.out (d : Plan) := d.jobs.flatMap Menu.out ++ [d.finalRow]

def balance (c : Terms) (baseIn : Nat) (bs : List Menu) (u : Row) :=
  decide (baseIn ≤ S ∧ S ≤ c.base + valN u c.L) &&
  (List.range c.L).all fun a =>
    let i := a+1
    decide ((S+totalPay i bs)*S*c.L ≤
      (c.base+valN u i)*S*c.L + c.rate i*(c.L-i)*(S-baseIn))

def planTest (d : Plan) (baseIn : Nat) (us : List Row) :=
  let c := d.spec
  termsOK c && tests c us d.jobs && balance c baseIn d.jobs d.finalRow &&
  decide (c.last*sumRate us ≤ S*c.L*c.p^3*d.spill) && decide (c.K ≤ 32)

end Seven.Grid
