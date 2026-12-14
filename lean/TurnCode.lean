import CarryCode
namespace Seven.Grid

structure RangeQ where
  small : Nat
  big : Nat
  denom : Nat

def pureRange (g : Mesh) (l u : Row) (p t D i : Nat) : RangeQ :=
  if i=0 then ⟨0,0,1⟩
  else if i<t then
    let j := i+1
    ⟨(p-1)*(behind g l u p D j-query g u j),
     (p-1)*(ahead g u p D j-floorHint g l u j),
     den p t i*(p-1-min j t)⟩
  else ⟨S,S,p-1-t⟩

def pureRow (g : Mesh) (l u : Row) (p t D N : Nat) : Row :=
  Array.ofFn (fun i : Fin N =>
    let y := pureRange g l u p t D (i.val+1)
    let x := pureRange g l u p t D i.val
    y.small/y.denom-ceil x.big x.denom)

structure Phase where
  lo : Row
  hi : Row
  data : List Row

def turn (g : Mesh) (s : Phase) (p t D K N J keep : Nat) : Phase :=
  let us := restore g s.lo s.hi N s.data N
  let z := pureRow g s.lo s.hi p t D N
  ⟨evolveLow g s.lo s.hi p t D, evolve g s.hi p t D,
    best keep (z :: mixedList p t K N J us)⟩

def retained (g : Mesh) (s : Phase) (N M : Nat) :=
  (restore g s.lo s.hi N s.data N).map (clipTo M)

end Seven.Grid
