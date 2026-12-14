import TurnCode
import HighData

namespace Seven.Grid

def descend (g : Mesh) (lo : Nat) : Nat → Phase → Option Phase
  | 0,s => some s
  | n+1,s =>
    let p := lo+n+1
    if prime p then
      let t := threshold p
      if accept g s.hi p t 32 then
        descend g lo n (turn g s p t 32 8 52 5 940)
      else none
    else descend g lo n s

def finish (g : Mesh) (s : Phase) : Phase :=
  ⟨s.lo,s.hi,retained g s 52 45⟩

def inputs : Option Phase :=
  (descend thick 16 195 ⟨caps,caps,[]⟩).map (finish thick)

end Seven.Grid
