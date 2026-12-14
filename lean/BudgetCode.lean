import PriorCode
namespace Seven.Grid

def bump (p A D : Nat) (u : Nat → Nat) (n : Nat) :=
  backward p (fun j => u ((j+1)*n)) (2*(A*n^3)) 1 D

def afterPlan (d : Plan) (A D : Nat) (u : Nat → Nat) (n : Nat) :=
  ceil (d.spec.factor*u n) S +
  ceil (d.spec.last*bump d.spec.p A D u n) (S*d.spec.p) + d.spill*n

def soundPlan (d : Plan) (A : Nat) :=
  decide (11 ≤ d.spec.p ∧ d.spill ≤ A ∧ d.spec.factor*d.spec.p + d.spec.last*32 ≤
    7*(S*d.spec.p))

def cube1 := 8*cube0
def cube2 := 8*cube1
def residual1 := afterPlan plan13 cube0 24 residual0
def residual2 := afterPlan plan11 cube1 24 residual1
def ratesOK := soundPlan plan13 cube0 && soundPlan plan11 cube1

end Seven.Grid
