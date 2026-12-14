import Rows
namespace Seven.Grid

def lowerBend (g : Mesh) (l u : Row) (j : Nat) :=
  floorHint g l u (j+2) + floorHint g l u (max 1 j) - 2*query g u (j+1)

def restore (g : Mesh) (l u : Row) (N : Nat) (us : List Row) : Nat → List Row
  | 0 => us
  | j+1 =>
    let xs := restore g l u N us j
    let z := lowerBend g l u j - coeff us j
    if z = 0 then xs else xs ++ [spike N j z]

end Seven.Grid
