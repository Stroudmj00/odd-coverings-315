/-! Executable integer part of the high-prime computation. -/
namespace Seven.Grid

def S : Nat := 1000000000000000000
def ceil (n d : Nat) := (n+d-1)/d

structure Mesh where
  width : Nat
  large : 1 ≤ width
  levels : Nat

namespace Mesh
def top (g : Mesh) := g.width * 2^g.levels
def last (g : Mesh) := g.width * (g.levels+1)
def spot (g : Mesh) (i : Nat) :=
  if i ≥ g.last then g.top else
  let m := g.width
  min g.top (max 1 (if i < m then i else (m+i%m)*2^(i/m-1)))

def pick (g : Mesh) (n : Nat) :=
  if n < g.width then n else
    let h := (n/g.width).log2
    g.width*(h+1) + (n/2^h-g.width)

end Mesh

abbrev Row := Array Nat
def atN (u : Row) (i : Nat) := u[i]?.getD 0

def pack (g : Mesh) (f : Nat → Nat) : Row :=
  Array.ofFn (fun i : Fin (g.last+1) => f (g.spot i.val))

def query (g : Mesh) (u : Row) (n : Nat) :=
  if g.top ≤ n then ceil (atN u g.last*n^3) (g.top^3)
  else
    let i := g.pick n
    let a := g.spot i
    let b := g.spot (i+1)
    if i ≤ g.last ∧ a=n then atN u i else
      if i+1 ≤ g.last ∧ a<n ∧ n<b then ceil ((b-n)*atN u i+(n-a)*atN u (i+1)) (b-a)
      else atN u g.last

def blend (p a b : Nat) := a + ceil (b-a) p

def backward (p : Nat) (a : Nat → Nat) (z k : Nat) : Nat → Nat
  | 0 => 2*z*(k+1)^3
  | D+1 => blend p (a k) (backward p a z (k+1) D)

def ahead (g : Mesh) (u : Row) (p D n : Nat) :=
  backward p (fun j => query g u ((j+1)*n)) (atN u g.last) 1 D

def den (p t n : Nat) := p*(p-1-min n t)
def advance (p t n a b : Nat) :=
  let d := den p t n
  ceil ((d-(p-1))*a+(p-1)*b) d + ceil (S*(n-t)) (p-1-t)

def evolve (g : Mesh) (u : Row) (p t D : Nat) : Row :=
  Array.ofFn (fun i : Fin (g.last+1) => advance p t (g.spot i.val)
    (atN u i.val) (ahead g u p D (g.spot i.val)))

def accept (g : Mesh) (u : Row) (p t D : Nat) : Bool :=
  decide (17 ≤ p ∧ 1 ≤ t ∧ t < p-1 ∧ 2*t ≤ g.top ∧
    (p-1)*ahead g u p D t ≤ S * den p t t)

def first (g : Mesh) := pack g (fun i => ceil (3*S*i^3) (g.top^2))

def trial (n : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | fuel+1,d => if n < d*d then true else if n%d = 0 then false else trial n fuel (d+1)

def prime (n : Nat) : Bool :=
  decide (1 < n) && trial n n 2

def sweep (g : Mesh) (t D : Nat → Nat) (lo : Nat) : Nat → Row → Option Row
  | 0,u => some u
  | n+1,u =>
    let p := lo+n+1
    if prime p then
      if accept g u p (t p) (D p)
      then sweep g t D lo n (evolve g u p (t p) (D p))
      else none
    else sweep g t D lo n u

def recast (g g' : Mesh) (u : Row) := pack g' (query g u)

def thick : Mesh := ⟨128,by decide,13⟩
def thin : Mesh := ⟨8,by decide,17⟩
def schedule : List (Nat × Nat) :=
  [(11,3),
    (17,4),
    (19,6),
    (29,8),
    (37,12),
    (47,16),
    (59,18),
    (67,24),
    (89,32),
    (113,36),
    (127,48),
    (163,54),
    (167,64),
    (211,72),
    (229,80),
    (239,96),
    (311,108),
    (313,112),
    (317,120),
    (331,128),
    (389,144),
    (439,160),
    (457,180),
    (461,192),
    (593,216),
    (601,224),
    (607,240),
    (617,256),
    (739,288),
    (839,320),
    (877,336),
    (881,384),
    (1129,432),
    (1163,450),
    (1171,480),
    (1201,510),
    (1259,513),
    (1423,573),
    (1459,577),
    (1613,597),
    (1619,637),
    (1637,641),
    (1693,671),
    (1697,716),
    (1699,721),
    (1709,766),
    (1931,771),
    (2179,837),
    (2203,861),
    (2213,867),
    (2251,897),
    (2267,960),
    (2333,1016),
    (2371,1023),
    (2591,1030),
    (2729,1142),
    (2767,1150),
    (2953,1158),
    (3137,1266),
    (3163,1275),
    (3191,1284),
    (3271,1294),
    (3299,1354),
    (3301,1425),
    (3307,1436),
    (3313,1447),
    (3323,1524),
    (3433,1535),
    (3907,1546),
    (4217,1594),
    (4219,1606),
    (4229,1718),
    (4271,1731),
    (4349,1744),
    (4373,1783),
    (4391,1796),
    (4409,1908),
    (4421,1922),
    (4547,2027),
    (4597,2042),
    (4903,2057),
    (5227,2073),
    (5273,2185),
    (5279,2270),
    (5297,2287),
    (5437,2304),
    (5843,2322),
    (6091,2394),
    (6101,2543),
    (6163,2562),
    (6311,2582),
    (6367,2602),
    (6373,2622),
    (6379,2682),
    (6421,2872),
    (6449,2894),
    (6473,3029),
    (6521,3052),
    (6823,3075),
    (7717,3099),
    (8167,3171),
    (8171,3195),
    (8179,3319),
    (8191,3422),
    (8231,3448),
    (8363,3474),
    (8501,3555),
    (8513,3582),
    (8543,3609),
    (8563,3637),
    (8573,3808),
    (8597,3837),
    (8779,3866),
    (8831,4017),
    (8837,4048),
    (8923,4079),
    (9391,4110),
    (9973,4142)]

def threshold (p : Nat) :=
  if 2097152 < p then (p-1)/4 else if 10000 < p then (p-1)/3
  else schedule.foldl (fun t q => if q.1 ≤ p then q.2 else t) 1

def depth (p : Nat) := if 100000 ≤ p then 6 else if 10000 < p then 9 else if 211 ≤ p then 16 else 32

def bigS : Nat := 10^32

def cubicStep (p z : Nat) :=
  let d := p-1
  z + ceil (11*z*d^2 + 2*bigS) (d^3)

def cubicScan (lo : Nat) : Nat → Nat → Nat
  | 0,z => z
  | n+1,z =>
    let p := lo+n+1
    cubicScan lo n (if prime p then cubicStep p z else z)

def outer : Nat := 16777216
def startC := ceil (3*bigS) (outer^2)
def targetC : Nat := 17700000000000000000
def coarse (g : Mesh) (z : Nat) :=
  pack g (fun n => ceil (S*z*n^3) bigS)

def highResult (stop : Nat) : Option Row := do
  let u ← sweep thin threshold depth 10000 (1048576-10000) (coarse thin targetC)
  sweep thick threshold depth stop (10000-stop) (recast thin thick u)

end Seven.Grid
