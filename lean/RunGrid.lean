import Knots

/-! A checked update of the entire knot table. -/
namespace Seven.Grid
open Tower Convex
set_option maxHeartbeats 1200000

theorem evolve_get (g : Mesh) (u : Row) (p t D i : Nat) (hi : i ≤ g.last) :
    atN (evolve g u p t D) i =
    advance p t (g.spot i) (atN u i) (ahead g u p D (g.spot i)) := by
  have b : i < (evolve g u p t D).size := by simp only [evolve,Array.size_ofFn];omega
  rw [atN,Array.getElem?_eq_getElem b]
  simp [evolve,atN]

theorem permits {g : Mesh} {u : Row} {v : Table} (ok : Holds g u v)
    {p t D H : Nat} {hp : 0 < p} (ck : accept g u p t D = true) :
    Permit p t (wide (sample p hp H) v) := by
  obtain ⟨big,lo,hi,l,e⟩ := of_decide_eq_true ck
  have a := ok.ahead_le big (hp:=hp) D H (by omega : t ≤ g.top)
  have fit : Fit p t := ⟨lo,hi⟩
  apply fit.permit ok.vex (Rat.le_refl (a:=look (sample p hp H) v t))
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (den_pos fit t))
  rw [←Rat.mul_assoc,den_eq fit,Rat.mul_one]
  apply Rat.le_of_mul_le_mul_left _ pos
  rw [move_mul]
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left a Rat.natCast_nonneg)
  rw [←Rat.natCast_mul,←Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr e

theorem evolves {p t D H : Nat} {hp : 0 < p} {g : Mesh} {u : Row} {v w : Table}
    (ok : Holds g u v) (ck : accept g u p t D = true) (vw : Vex w)
    (eq : ∀ i, 1 ≤ i → w i = nextAt p t i (v i) (look (sample p hp H) v i)) :
    Holds g (evolve g u p t D) w := by
  obtain ⟨big,lo,hi,l,_⟩ := of_decide_eq_true ck
  have fit : Fit p t := ⟨lo,hi⟩
  refine ⟨vw,?_,?_⟩
  · intro i le
    obtain ⟨a,b⟩ := g.place i
    rw [evolve_get _ _ _ _ _ _ le,eq _ a]
    exact calc_bound fit _ _ _ (ok.knots _ le) (ok.ahead_le big D H b)
  · intro n le
    rw [evolve_get _ _ _ _ _ _ (Nat.le_refl _),g.high,eq n (Nat.le_trans g.positive le)]
    exact calc_top fit l le (ok.above n le) (ok.ahead_top big D H le)

def Available (b H : Nat) (g : Mesh) (u : Row) :=
  ∃ xs, Needed b H xs ∧ Holds g u (diag xs)

theorem Available.step {p t D H b : Nat} {g : Mesh} {u : Row}
    (h : Available (b*p) H g u) (hp : Prime p) (ck : accept g u p t D = true) :
    Available b H g (evolve g u p t D) := by
  obtain ⟨xs,need,ok⟩ := h
  obtain ⟨_,lo,hi,_⟩ := of_decide_eq_true ck
  obtain ⟨ys,n,eq⟩ := next_exists need hp ⟨lo,hi⟩ (permits ok ck)
  exact ⟨ys,n,evolves ok ck (diag_vex ys) eq⟩

theorem first_upper (g : Mesh) (n : Nat) :
    (S:Rat)*((3/(g.top:Rat)^2)*(n:Rat)^3) ≤ (ceil (3*S*n^3) (g.top^2):Rat) := by
  have h := Rat.pow_pos (n:=2) (Rat.natCast_pos.mpr g.positive)
  apply to_ceil (Nat.pow_pos g.positive)
  rw [Rat.natCast_pow,move_mul _ (S:Rat),←Rat.mul_assoc ((g.top:Rat)^2),
    Rat.mul_comm ((g.top:Rat)^2),Rat.div_mul_cancel (by grind only)]
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat];grind only

theorem initial {g : Mesh} {H b j : Nat} (posH : 0 < H) (large : 22 ≤ j)
    (top : g.top = 2^j) (scr : Screen b g.top) :
    Available b H g (first g) := by
  rw [top] at scr
  obtain ⟨F,s,cap⟩ := Far.exterior posH large scr
  obtain ⟨xs,need,e⟩ := scalarize s
  rw [←top] at cap
  have u (n) (lo : 1 ≤ n) : (S:Rat)*diag xs n ≤ (S:Rat)*((3/(g.top:Rat)^2)*(n:Rat)^3) := by
    apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt pos)
    apply Rat.le_of_mul_le_mul_left _ Far.unitpos
    rw [e,←Rat.mul_assoc]
    exact cap _ lo
  refine ⟨xs,need,diag_vex xs,?_,?_⟩
  · intro i hi
    rw [first,get_pack _ _ _ hi]
    exact Rat.le_trans (u _ (g.place i).1) (first_upper _ _)
  · intro n le
    have a := Rat.mul_le_mul_of_nonneg_left (u n (Nat.le_trans g.positive le))
      (Rat.natCast_nonneg (a:=g.top^3))
    have x := Rat.mul_le_mul_of_nonneg_right (first_upper g g.top) (Rat.natCast_nonneg (a:=n^3))
    rw [first,get_pack _ _ _ (Nat.le_refl _),g.high]
    rw [Rat.natCast_pow] at a x
    rw [Rat.natCast_pow,Rat.natCast_pow]
    exact Rat.le_trans a (Rat.le_trans (by
      rw [show ∀ d A b : Rat, d*(A*b)=(A*d)*b from fun _ _ _ => by grind only] <;> grind only) x)

#print axioms initial
#print axioms Available.step
end Seven.Grid
