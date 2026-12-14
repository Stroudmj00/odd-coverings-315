import Limits
/-! Two additional primes with no independent lower-prime hypothesis.
The same finite high-prime price is used on both branches. -/
namespace Seven.Tower
open Nesting Diagonal Branches

theorem prime5 : Prime 5 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have t : ∀ i : Fin 6, i.val ∣ 5 → i.val = 1 ∨ i.val = 5 := by decide
  have := Nat.le_of_dvd (by decide : 0 < 5) hd
  exact t ⟨d,by omega⟩ hd

theorem prime7 : Prime 7 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have t : ∀ i : Fin 8, i.val ∣ 7 → i.val = 1 ∨ i.val = 7 := by decide
  have := Nat.le_of_dvd (by decide : 0 < 7) hd
  exact t ⟨d,by omega⟩ hd

theorem odd_two {m : Nat} (odd : m%2=1) : m.Coprime 2 := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  rw [Nat.gcd_comm,Nat.gcd_rec,odd]
  decide

theorem later_allowed {R : System} (ok : Later R) {H : Nat} (bound : height R ≤ H) :
    Allowed 6 H R := by
  intro r hr
  obtain ⟨big,od,c⟩ := ok _ hr
  exact ⟨big,Nat.le_trans (below_height hr) bound,(odd_two od).mul_right c⟩

/-- Diagonal upper bounds in millionths. Needed only at positive inputs.
For fixed H the price need only handle moduli up to H. -/
structure High (book : Nat → Price) : Prop where
  built : ∀ H, 0 < H → Built (book H)
  nonneg : ∀ H, 0 < H → ∀ n, 0 ≤ book H n
  adequate : ∀ H, 0 < H → Adequate 210 H (book H)
  diagonal : ∀ H, 0 < H → ∀ n, 0 < n → book H (flat n) ≤ (upper11 n : Rat)

theorem toFive {book : Nat → Price} (high : High book) : FiniteFive := by
  intro R S r s
  let H := height R + height S + 1
  have hp : 0 < H := by unfold H; omega
  have b := high.built H hp
  have nn := high.nonneg H hp
  have ok := high.adequate H hp
  let G := insertPrice 7 2 H (book H)
  let F := insertPrice 5 1 H G
  have bg : Built G := insert_built (by decide : 2 < 7-1) b hp
  have bf : Built F := insert_built (by decide : 1 < 5-1) bg hp
  have ng : ∀ n, 0 ≤ G n := insert_nn (by decide : 2 < 7-1) (built_good b) nn H
  have ag : Adequate 30 H G :=
    adequate_insert (b:=30) prime7 (by decide : 2 < 7-1) (built_good b) nn ok
  have af : Adequate 6 H F :=
    adequate_insert (b:=6) prime5 (by decide : 1 < 5-1) (built_good bg) ng ag
  have dg : ∀ m, 0 < m → G (flat m) ≤ (upper7 m : Rat) := fun m hm =>
    seven (diagonal_insert prime7.1 (by decide : 2 < 7-1) (built_good b)
      (high.diagonal H hp) m H hm)
  have df := fun m hm => diagonal_insert prime5.1 (by decide : 1 < 5-1)
    (built_good bg) dg m H hm
  refine ⟨F,bf,?_,?_,df 1 (by decide),df 2 (by decide)⟩
  · intro cr n a l _
    exact af R (later_allowed r (by unfold H; omega)) cr n a l
  · intro cs n a l _
    exact af S (later_allowed s (by unfold H; omega)) cs n a l

theorem forcesNine {book : Nat → Price} (high : High book) : Forces 9 :=
  finite_nine (toFive high)

def padCounts (n : Counts) : Counts := fun m => max 1 (n m)

theorem allowed_fiber {C : System} (v : Valid C) (fr : Free C) (x : Int) :
    Allowed 210 (height C + 1) (fiber C x) := by
  intro s hs
  obtain ⟨big,od,c15,c7⟩ := projected_exterior v fr x s hs
  have cp := ((odd_two od).mul_right c15).mul_right (Digits.cop7 c7)
  refine ⟨big,?_,cp⟩
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  have mem := ((active_iff _ _ _).mp hr).1
  have d : high (stride C) r.1 ∣ r.1 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have pos := (v.2 r mem).1
  exact Nat.le_trans (Nat.le_of_dvd (by omega : 0 < r.1) d) (Nat.le_succ_of_le (below_height mem))

#print axioms toFive
#print axioms forcesNine
end Seven.Tower
