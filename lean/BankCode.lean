import ReserveCode
namespace Seven.Grid

def singles (u : Row) : Nat → List Row
  | 0 => []
  | j+1 => singles u j ++ [spike (j+1) j (atN u j)]

def tariffs := list11 ++ singles reserve.row reserve.row.size

end Seven.Grid
