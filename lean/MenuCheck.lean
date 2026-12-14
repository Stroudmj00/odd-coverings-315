import ScaledTerms
namespace Seven.Prices
open Tower Convex Mix Pieces Grid
set_option maxHeartbeats 1700000

theorem all_succ {m : Nat} {f : Nat → Bool}
    (h : (List.range m).all (fun i => f (i+1)) = true) {n : Nat}
    (lo : 1 ≤ n) (hi : n ≤ m) : f n = true := by
  cases n with
  | zero => omega
  | succ n => exact List.all_eq_true.mp h n (List.mem_range.mpr (by omega))

theorem get_output (c : Terms) (b : Menu) {j : Nat} (le : j < 4) :
    (outputs c b)[j]?.getD #[] = cacheV (b.row j) c.m := by
  have y : j < (outputs c b).size := by simpa only [outputs,Array.size_ofFn]
  rw [Array.getElem?_eq_getElem y]
  simp [outputs]

def prices (c : Terms) (u : Vec) (b : Menu) (i a j : Nat) : Nat :=
  armPrice (c.rate i) (cacheV (b.row (j+1)) c.m)
    (gainRows c u (cacheV u ((c.K+1)*c.m)) (steep u) a j) c.m

theorem price_bound (c : Terms) (u : Vec) (b : Menu) (i a j z : Nat) (lo : 1 ≤ z)
    (hi : z ≤ c.m) (leg : j < 3) {H : Nat} (fits : c.K ≤ H) (hp : 0 < c.p) :
    scaled (c.rate i) * armMean c.p hp H (fare u) (scaled (steep u)) 3 c.K j a z ≤
      fare (b.row (j+1)) z + scaled (prices c u b i a j) := by
  let v := cacheV u ((c.K+1)*c.m)
  let y := gainRows c u v (steep u) a j
  have e : atN y z = gainVal c u v (steep u) j a z := by
    have l : z < y.size := by simp only [y,gainRows,Array.size_ofFn];omega
    rw [atN,Array.getElem?_eq_getElem l];simp [y,gainRows]
  have w := maxTo_le (fun n => ceil (c.rate i*atN y n) S -
    atN (cacheV (b.row (j+1)) c.m) n) lo hi
  dsimp only at w
  rw [e,cache_get _ hi] at w
  have x : ceil (c.rate i*gainVal c u v (steep u) j a z) S ≤
      valN (b.row (j+1)) z + prices c u b i a j := by
    unfold prices armPrice y v at *
    omega
  rw [fare_val,←scaled_add]
  exact Rat.le_trans (product_up _ _ (gain_scaled c u _ j a z H hp leg fits)) (scaled_mono x)

theorem cost_bound (c : Terms) (u : Vec) (b : Menu) (pr : 1 < c.p)
    (test : menuTest c u b = true) {i a : Nat} (one : 1 ≤ i) (top : i ≤ c.L)
    (lo : 1 ≤ a) (hi : a ≤ c.m) :
    scaled (c.rate i) * beta c.p i * fare u a +
      tally (fun j => scaled (prices c u b i a j)) 3 ≤
      fare (b.row 0) a + scaled (atN b.profit i) := by
  simp only [menuTest,Bool.and_eq_true] at test
  have check := test.2
  cases a with
  | zero => omega
  | succ t =>
    cases i with
    | zero => omega
    | succ k =>
      have e := List.all_eq_true.mp (List.all_eq_true.mp check t
        (List.mem_range.mpr (by omega))) k (List.mem_range.mpr (by omega))
      simp only [allowedCost,decide_eq_true_eq,lookup_eq,
        get_output c b (show 0<4 by decide),cache_get _ hi] at e
      simp only [show 0+1=1 by decide,show 1+1=2 by decide,show 2+1=3 by decide,
        get_output c b (show 1<4 by decide),get_output c b (show 2<4 by decide),
        get_output c b (show 3<4 by decide),if_true,if_false,
        show ¬(1:Nat)=0 by decide,show ¬(2:Nat)=0 by decide,show ¬(2:Nat)=1 by decide] at e
      let i := k+1
      let a := t+1
      have r : ceil (c.rate i*(c.L-i)*valN u a) (S*c.L) + prices c u b i a 0 +
          prices c u b i a 1 + prices c u b i a 2 ≤ valN (b.row 0) a + atN b.profit i := e
      have q := scaled_mono r
      simp only [scaled_add] at q
      have z := beta_up pr top (c.rate i) (valN u a)
      rw [fare_val,fare_val]
      change scaled (c.rate i)*beta c.p i*scaled (valN u a) +
        tally (fun j => scaled (prices c u b i a j)) 3 ≤ _
      simp only [tally]
      unfold Terms.L at *
      unfold i a at *
      grind only

#print axioms cost_bound
end Seven.Prices
