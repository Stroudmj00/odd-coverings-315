import FlowCode
namespace Seven.Grid

/-! Integer verifier for a variable-multiplier step. All currency values
and all multipliers have denominator S. Slot 0 is used for the unchanged
label and slots 1, 2 and 3 for its next three positive exponents. -/
structure Terms where
  p : Nat
  m : Nat
  mult : Row
  factor : Nat
  base : Nat
  K : Nat

def Terms.L (c : Terms) := c.p-1
def Terms.rate (c : Terms) (i : Nat) := atN c.mult i
def Terms.last (c : Terms) := c.rate c.L

structure Menu where
  rows : Array Row
  profit : Row

def Menu.row (b : Menu) (i : Nat) := b.rows[i]?.getD #[]
def Menu.out (b : Menu) := (List.range 4).map b.row

def cacheV (u : Row) (r : Nat) := Array.ofFn (fun i : Fin (r+1) => valN u i.val)
def lookup (u v : Row) (i : Nat) := if i < v.size then atN v i else valN u i

def gainNum (c : Terms) (u v : Row) (s j a z k : Nat) : Nat → Nat
  | 0 => s*z
  | r+1 =>
    let inc := if j < k then ceil (lookup u v (a+k*z)-lookup u v a) k else 0
    ceil ((c.p-1)*inc + gainNum c u v s j a z (k+1) r) c.p

def gainVal (c : Terms) (u v : Row) (s j a z : Nat) :=
  ceil (gainNum c u v s j a z 1 c.K) c.p

def gainRows (c : Terms) (u v : Row) (s a j : Nat) :=
  Array.ofFn (fun z : Fin (c.m+1) => gainVal c u v s j a z.val)

def maxTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => max (maxTo f n) (f (n+1))

def armPrice (q : Nat) (g y : Row) (m : Nat) :=
  maxTo (fun z => ceil (q*atN y z) S - atN g z) m

def allowedCost (c : Terms) (u v : Row) (b : Menu) (gs : Array Row)
    (y : Nat → Row) (a i : Nat) :=
  let q := c.rate i
  let price := fun j => armPrice q (gs[j+1]?.getD #[]) (y j) c.m
  decide (ceil (q*(c.L-i)*lookup u v a) (S*c.L) + price 0 + price 1 + price 2 ≤
    atN (gs[0]?.getD #[]) a + atN b.profit i)

def slopeTest (c : Terms) (u : Row) (b : Menu) :=
  let s := steep u
  let v := steep (b.row 0)
  ((List.range 4).all (fun j => decide ((b.row j).size ≤ c.m))) &&
  decide (c.last*s ≤ S*c.p*v) &&
  (List.range c.L).all (fun i => decide (c.rate (i+1)*(c.L-(i+1))*s ≤ S*c.L*v)) &&
  (List.range 3).all (fun j => decide (c.last*s ≤ S*c.p^(j+1)*steep (b.row (j+1))))

def outputs (c : Terms) (b : Menu) : Array Row :=
  Array.ofFn (fun j : Fin 4 => cacheV (b.row j.val) c.m)

def menuTest (c : Terms) (u : Row) (b : Menu) :=
  let f := cacheV u ((c.K+1)*c.m)
  let gs := outputs c b
  let s := steep u
  slopeTest c u b &&
  (List.range c.m).all fun r =>
    let a := r+1
    let y0 := gainRows c u f s a 0
    let y1 := gainRows c u f s a 1
    let y2 := gainRows c u f s a 2
    let y := fun j => if j=0 then y0 else if j=1 then y1 else y2
    (List.range c.L).all (fun i => allowedCost c u f b gs y a (i+1))

end Seven.Grid
