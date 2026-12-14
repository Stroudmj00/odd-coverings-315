import GridCode

/-! Integer lower estimates. An invalid hint discards the estimate. -/
namespace Seven.Grid

def floorHint (g : Mesh) (l u : Row) (n : Nat) :=
  let i := min g.last (g.pick n)
  let a := g.spot (i-1)
  let b := g.spot i
  if b ≤ n then atN l i + (n-b)*(atN l i-atN u (i-1))/(b-a)
  else 0

def down (p : Nat) (a : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | D+1 => ((p-1)*a k + down p a (k+1) D)/p

def behind (g : Mesh) (l u : Row) (p D n : Nat) :=
  down p (fun j => floorHint g l u ((j+1)*n)) 1 D

def pushLow (p t n a b : Nat) :=
  let d := den p t n
  ((d-(p-1))*a+(p-1)*b)/d + S*(n-t)/(p-1-t)

def evolveLow (g : Mesh) (l u : Row) (p t D : Nat) : Row :=
  Array.ofFn (fun i : Fin (g.last+1) => pushLow p t (g.spot i.val)
    (atN l i.val) (behind g l u p D (g.spot i.val)))

end Seven.Grid
