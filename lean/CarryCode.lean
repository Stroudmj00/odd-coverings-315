import RestoreCode

namespace Seven.Grid

/-! Prices are in integer units of 1/S. First truncate whole geometric
layers, then round their nonnegative hinge coefficients down. -/
def marginal (p t : Nat) (a : Row) (j k m : Nat) :=
  let d := den p t m
  if m=0 then 0 else
  if j=0 then
    (d-(p-1))*readSlope a m + (p-1)*readSlope a ((k+1)*m+k)
  else if j ≤ k then (p-1)*readSlope a ((k+1)*m+(j-1)) else 0

def changeAt (p t : Nat) (a : Row) (j k i : Nat) :=
  marginal p t a j k (i+1)/den p t (i+1) - ceil (marginal p t a j k i) (den p t i)

def carry (p t K N : Nat) (a : Row) (j : Nat) : Row :=
  Array.ofFn (fun i : Fin N => down p (fun k => changeAt p t a j k i.val) 1 K)

def mixedRows (p t K N J : Nat) (u : Row) :=
  let a := slopes u
  (List.range J).map (carry p t K N a)

def mixedList (p t K N J : Nat) (us : List Row) :=
  us.flatMap (mixedRows p t K N J)

end Seven.Grid
