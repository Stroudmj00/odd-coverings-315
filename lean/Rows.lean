import LowerCode

namespace Seven.Grid

def pref (u : Row) : Nat → Nat
  | 0 => 0
  | n+1 => pref u n + atN u n

def slopes (u : Row) : Row :=
  Array.ofFn (fun i : Fin (u.size+1) => pref u i.val)
def readSlope (v : Row) (i : Nat) := atN v (min i (v.size-1))

def spike (N j z : Nat) : Row :=
  Array.ofFn (fun i : Fin N => if i.val = j then z else 0)

def coeff : List Row → Nat → Nat
  | [], _ => 0
  | u::us, i => atN u i + coeff us i

def score (u : Row) : Nat :=
  (List.range u.size).foldl (fun n i => n + atN u i/(i+1)) 0

def best (k : Nat) (xs : List Row) :=
  (((xs.map (fun x => (score x,x))).mergeSort
    (fun a b => decide (a.1 ≥ b.1))).take k).map Prod.snd

def clipTo (N : Nat) (u : Row) : Row :=
  Array.ofFn (fun j : Fin N => atN u j.val)

end Seven.Grid
