import Plans
import TurnCode
namespace Seven.Grid

def parseN (s : String) := ((s.splitOn " ").map (fun a => a.toNat?.getD 0)).toArray
def numbers (s : String) :=
  ((s.trimAscii.toString.splitOn "\n").map fun line => parseN line.trimAscii.toString)

def pairUp : List Nat → Split
  | i::a::xs => (i,a) :: pairUp xs
  | _ => []

def graph (s : String) := (numbers s).map fun u => pairUp u.toList
def stage : Phase :=
  match numbers (include_str "data/computed17.txt") with
  | l::u::xs => ⟨l,u,xs⟩
  | _ => ⟨#[],#[],[]⟩

def stageTest (s : Phase) (a : Option Phase) :=
  match a with
  | some b => decide (b.lo = s.lo) && decide (b.hi = s.hi) && decide (b.data = s.data)
  | none => false

def group : List Row → List Row → List Menu
  | a::b::c::d::vs, z::zs => ⟨#[a,b,c,d],z⟩ :: group vs zs
  | _,_ => []

def list17 := numbers (include_str "data/clients.txt")
def list11 := numbers (include_str "data/bundles.txt")
def send17 := graph (include_str "data/map17.txt")
def send11 := graph (include_str "data/map11.txt")
def detail (i : Nat) := (numbers (include_str "data/steps.txt"))[i]?.getD #[]
def firstSum := atN (detail 0) 0

def makePlan (p m i : Nat) (s z : String) : Plan :=
  let r := detail i
  let g := numbers s
  ⟨⟨p,m,detail (i+1),atN r 1,atN r 0,8⟩,group g (numbers z),g.getLast?.getD #[],atN r 2⟩

def plan13 := makePlan 13 25 1 (include_str "data/goods13.txt") (include_str "data/z13.txt")
def plan11 := makePlan 11 19 3 (include_str "data/goods11.txt") (include_str "data/z11.txt")

def clipped (s : Phase) := s.data.map (clipTo 25)

def jobsOK :=
  replaces 45 (clipped stage) list17 send17 &&
  planTest plan13 firstSum list17 &&
  planTest plan11 plan13.spec.base plan13.out &&
  replaces 19 plan11.out list11 send11

end Seven.Grid
