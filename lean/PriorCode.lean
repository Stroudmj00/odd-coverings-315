import TransferData

namespace Seven.Grid
/-! All integer bounds are in units of 1/S. -/
def cubeTest (g : Mesh) (u : Row) (A : Nat) :=
  decide (atN u 0 ≤ A ∧ atN u g.last ≤ A*g.top^3) &&
  (List.range g.last).all (fun i => decide (atN u (i+1) ≤ A*(g.spot i + 1)^3))

def fullN (i : Nat) : List Row → Nat
  | [] => 0
  | u::us => valN u i + fullN i us

structure Costs where
  sums : Row
  more : Nat
  width : Nat

def costs (us : List Row) (N : Nat) : Costs :=
  ⟨Array.ofFn (fun i : Fin (N+1) => fullN i.val us), sumRate us,N⟩

def Costs.bill (z : Costs) (n : Nat) :=
  atN z.sums (min n z.width) + (n-z.width)*z.more

def over (g : Mesh) (s : Phase) (z : Costs) (n : Nat) :=
  query g s.hi n - floorHint g s.lo s.hi 1 - z.bill n

def cube0 : Nat := 10000000000000000

def startTest :=
  cubeTest thick stage.hi cube0 && decide (query thick stage.hi 1 ≤ firstSum)

def residual0 := over thick stage (costs (clipped stage) 25)

end Seven.Grid
