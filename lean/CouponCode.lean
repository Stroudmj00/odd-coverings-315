import BankCode
namespace Seven.Grid

def rewardNum (D n t : Nat) := 3*D - 2*((t-n)%D)
def rewardDen (D n t : Nat) := 6*3^((t-n)/D)

def rewardSum (u : Row) (D n : Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let a := atN u i
    rewardSum u D n i +
      if a=0 then 0 else ceil (a*rewardNum D n (i+1)) (rewardDen D n (i+1))

def reward (u : Row) (D n : Nat) := rewardSum u D n u.size

end Seven.Grid
