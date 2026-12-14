import Lower

namespace Seven.Grid
open Convex Tower
set_option maxHeartbeats 1200000

theorem from_floor {x : Rat} {a d : Nat} (hd : 0 < d) (b : (a:Rat) ≤ (d:Rat)*x) :
    ((a/d:Nat):Rat) ≤ x := by
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr hd)
  rw [←Rat.natCast_mul]
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr (Nat.mul_div_le _ _)) b

theorem step_low {p t : Nat} (h : Fit p t) (n a b : Nat)
    {x y : Rat} (u : (a:Rat) ≤ (S:Rat)*x) (v : (b:Rat) ≤ (S:Rat)*y) :
    (pushLow p t n a b:Rat) ≤ (S:Rat)*nextAt p t n x y := by
  let d := den p t n
  have big : p-1 ≤ d := Nat.le_trans (Nat.sub_le p 1) (den_big h n)
  have aa := Rat.mul_le_mul_of_nonneg_left u (sub_nn (Rat.natCast_le_natCast.mpr big))
  have bb := Rat.mul_le_mul_of_nonneg_left v (Rat.natCast_nonneg (a:=p-1))
  have eq : (d:Rat)*qrate p t n = ((p-1:Nat):Rat) := den_eq h n
  have s : ((((d-(p-1))*a+(p-1)*b)/d:Nat):Rat) ≤
      (S:Rat)*(x+qrate p t n*(y-x)) := by
    apply from_floor (den_pos h n)
    rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul,cast_sub big,move_mul (d:Rat) (S:Rat),
      Rat.mul_add,←Rat.mul_assoc (d:Rat),eq]
    grind only
  have taxL : ((S*(n-t)/(p-1-t):Nat):Rat) ≤ (S:Rat)*tax p t n := by
    have := h.lt
    apply from_floor (by omega)
    have z : 0 < ((p-1-t:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
    rw [move_mul,tax,Rat.mul_comm ((p-1-t:Nat):Rat),Rat.div_mul_cancel (by grind only),
      Rat.natCast_mul];exact Rat.le_refl
  rw [pushLow,Rat.natCast_add,nextAt,Rat.mul_add]
  exact Rat.le_trans (Rat.add_le_add_right.mpr s) (Rat.add_le_add_left.mpr taxL)

theorem low_get (g : Mesh) (l u : Row) (p t D i : Nat) (hi : i ≤ g.last) :
    atN (evolveLow g l u p t D) i =
    pushLow p t (g.spot i) (atN l i) (behind g l u p D (g.spot i)) := by
  have b : i < (evolveLow g l u p t D).size := by simp only [evolveLow,Array.size_ofFn];omega
  rw [atN,Array.getElem?_eq_getElem b]
  simp [evolveLow,atN]

theorem Lower.step {g : Mesh} {l u : Row} {v w : Table} (a : Lower g l v) (b : Holds g u v)
    {p t : Nat} {hp : 0 < p} (h : Fit p t) {D H : Nat} (enough : D ≤ H)
    (eq : ∀ i, 1 ≤ i → w i = nextAt p t i (v i) (look (sample p hp H) v i)) :
    Lower g (evolveLow g l u p t D) w := by
  intro i le
  rw [low_get _ _ _ _ _ _ _ le,eq _ (g.place _).1]
  exact step_low h _ _ _ (a _ le) (a.behind_le b enough _)

#print axioms Lower.step
end Seven.Grid
