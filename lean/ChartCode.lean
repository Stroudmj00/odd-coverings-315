import Vertices
import CouponCode

/-! Integer upper bounds for the entry column and the first 17 mixed terms.
Every rounding is upward. The same action is used for all depths in a column. -/
namespace Seven.Five.Check
open Grid

abbrev Pair := Root × Cell

def mark (a : Pair) (i : Cell) : Nat :=
  1 + (if root i=a.1 then 1 else 0) + (if i=a.2 then 1 else 0)

-- A cache carries the original function for out-of-range arguments.
structure Cache (α : Type) where
  table : Array α
  orig : Nat → α

def cache {α : Type} (n : Nat) (f : Nat → α) : Cache α :=
  ⟨Array.ofFn (fun k : Fin n => f k.val),f⟩

@[inline] def get {α : Type} (x : Cache α) (j : Nat) : α :=
  if h : j < x.table.size then x.table[j] else x.orig j

def sum5 (f : Cell → Nat) := f 0 + f 1 + f 2 + f 3 + f 4
def max5 (f : Cell → Nat) := max (max (max (f 0) (f 1)) (max (f 2) (f 3))) (f 4)
def max10 (f : Pair → Nat) := max (max5 (fun i => f (0,i))) (max5 (fun i => f (1,i)))

structure Charges3 where
  value : Nat
  anchor : Nat
  other : Nat

def add (x y : Charges3) : Charges3 :=
  ⟨x.value+y.value,x.anchor+y.anchor,x.other+y.other⟩

def charge (u : Grid.Row) (a b r : Nat) : Charges3 :=
  let D := r+2
  let n := a + (r+1)*b
  let p := 5^D
  let h := 4*reward u D n
  ⟨ceil (4*valN u n) (p*(r+1)),ceil h (p*(r+1)*D),ceil h (p*D)⟩

def cluster (v : Cache Charges3) (j : Nat) : Nat → Charges3
  | 0 => ⟨0,0,0⟩
  | r+1 =>
    let prev := cluster v j r
    if j≤r then add prev (get v r) else prev

structure Chart where
  first : Cache Nat
  bonus : Cache Nat
  sums : Cache (Cache (Cache Charges3))

def chart (u : Grid.Row) : Chart :=
  ⟨cache 4 (valN u),cache 4 (reward u 1),
    cache 4 fun a => cache 4 fun b =>
      let raw := cache 17 (charge u a b)
      cache 17 fun j => cluster raw j 17⟩

@[inline] def read (t : Chart) (j a b : Nat) : Charges3 :=
  get (get (get t.sums a) b) j

-- Discard the generating closure so intermediate alternatives can be
-- reclaimed as soon as all five entries have been computed.
def byCell {α : Type} (f : Cell → α) : Cache α :=
  let t := Array.ofFn f
  ⟨t,fun _ => t[0]'(by simp [t])⟩

def byKey {α : Type} (f : Pair → α) :=
  (byCell fun i => f (0,i), byCell fun i => f (1,i))

@[inline] def keyed {α : Type} (t : Cache α × Cache α) (k : Pair) :=
  get (if k.1=0 then t.1 else t.2) k.2.val

def anchorSize (p : Point) (i : Cell) := area1800 p i - 60*s6 p i
def headroom (p : Point) (i : Cell) := 90*(a20 p i-4)
def spanSize (p : Point) (i : Cell) := 300*s6 p i

def counts := byKey fun a => byCell (mark a)
@[inline] def hits (a : Pair) (i : Cell) := get (keyed counts a) i.val

/-- For one partner choice, evaluate all five anchor cells together. -/
def alternatives (t : Chart) (p : Point) (j : Nat) (a b : Pair) : Cache Nat :=
  let v := byCell fun i => read t j (hits a i) (hits b i)
  let initial := sum5 fun i => weight p.l i * spanSize p i * (get v i.val).value
  let other := max5 fun i => weight p.l i * 1800 * (get v i.val).other
  byCell fun e => initial + other + weight p.l e * 1800 * (get v e.val).anchor

def best (t : Chart) (p : Point) (j : Nat) (a : Pair) : Cache Nat :=
  let scores := byKey (alternatives t p j a)
  byCell fun e => max10 fun b => get (keyed scores b) e.val

def collected (t : Chart) (p : Point) (a : Pair) : Nat → Cache Nat
  | 0 => byCell fun _ => 0
  | j+1 =>
    let soFar := collected t p a j
    let next := best t p j a
    byCell fun e => get soFar e.val + get next e.val

structure Menu where
  table : Chart
  choices : Cache (Cache Nat) × Cache (Cache Nat)

def seed (l : Layout) (u : Cell) : Point := ⟨l,u,0,0,0⟩

def prepare (l : Layout) (u : Cell) (t : Chart) : Menu :=
  ⟨t,byKey fun a => collected t (seed l u) a 17⟩

def price (p : Point) (m : Menu) :=
  max10 fun a =>
    let first := sum5 fun i =>
      weight p.l i * anchorSize p i * get m.table.first (hits a i)
    let bonus := max5 fun e =>
      weight p.l e * headroom p e * get m.table.bonus (hits a e)
        + get (keyed m.choices a) e.val
    first + bonus

def bill (p : Point) : List Menu → Nat
  | [] => 0
  | m::ms => price p m + bill p ms

def hurdle (p : Point) := (S-sum11)*mass p
def fixup (l : Layout) := 1800*(S/40000)*sum5 (weight l)

def batch (l : Layout) (u : Cell) (ts : List Chart) : Bool :=
  let ms := ts.map (prepare l u)
  (List.finRange 2).all fun r =>
    (List.finRange 5).all fun d =>
      (List.finRange 5).all fun h =>
        let p : Point := ⟨l,u,r,d,h⟩
        decide (bill p ms + fixup l < hurdle p)

def sweepAll (ts : List Chart) :=
  (List.finRange 12).all fun l => (List.finRange 5).all fun u => batch l u ts

def parameters :=
  decide (sum11 < S ∧ sumRate tariffs ≤ 12*S ∧ 226 ≤ reserve.cut)

def test := parameters && sweepAll (tariffs.map chart)
end Seven.Five.Check
