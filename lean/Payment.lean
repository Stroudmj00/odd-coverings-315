import MenuLocal

namespace Seven.Prices
open Tower Convex Mix Grid Pieces
set_option maxHeartbeats 1500000

def Wins (c : Terms) (hp : 0 < c.p) (H : Nat) (F G : Price) (z : Table) :=
  ∀ n, Nesting.below Branches.one n → ∀ i, 1 ≤ i → i ≤ c.L →
    lam c i*(beta c.p i*F n + rise c.p hp H n F) ≤ G n + z i

theorem add_wins {c : Terms} {hp : 0 < c.p} {H : Nat} {F G U V : Price} {z y : Table}
    (f : Wins c hp H F G z) (g : Wins c hp H U V y) :
    Wins c hp H (total F U) (total G V) (fun i => z i+y i) := by
  intro n ones i l h
  have a := f n ones i l h
  have b := g n ones i l h
  have e : rise c.p hp H n (total F U) = rise c.p hp H n F + rise c.p hp H n U := by
    have e : pathAt c.p n (total F U) = fun k => pathAt c.p n F k + pathAt c.p n U k := rfl
    unfold rise;rw [e,mean_add,total];grind only
  rw [e,total,total];grind only

theorem mean_real {α : Type} (x : Law α) {f : α → Price} (v : ∀ i, Realized (f i)) :
    Realized (fun n => mean (fun i => f i n) x) := by
  induction x with
  | point i => exact v i
  | mix a b ha hb _ _ _ l r => exact (real_scale ha l).sum (real_scale hb r)

theorem series_real {a : Nat → Price} (v : ∀ j, Realized (a j)) (m : Nat) :
    Realized (series a m) := by
  induction m with
  | zero => exact ⟨[],rfl⟩
  | succ m ih => exact ih.sum (v m)

theorem linear_real (d : Nat) : Realized (fun n => (n d:Rat)) := by
  have v : Vex (fun n : Nat => (n:Rat)) := by
    intro m
    refine ⟨Rat.natCast_nonneg,?_,?_⟩
    · intro i _;simp only [delta];rw [Rat.natCast_add];grind only
    intro i _;simp only [delta];rw [Rat.natCast_add,Rat.natCast_add];grind only
  exact across_real v (.point d)

def tailBill (p H J d : Nat) (s : Rat) : Price := fun n =>
  tally (fun i => powW p (J+i+1)*(s*(n (p^(J+i+1)*d):Rat))) (H+1-J)

def extra (c : Terms) (H : Nat) (u : Vec) (w : Law Nat) : Price := fun n =>
  maximum c * mean (fun d => tailBill c.p H 3 d (scaled (steep u)) n) w

theorem tail_real {p : Nat} (hp : 0 < p) (H J d : Nat) {s : Rat} (nn : 0 ≤ s) :
    Realized (tailBill p H J d s) :=
  series_real (a:=fun i n => powW p (J+i+1)*(s*(n (p^(J+i+1)*d):Rat)))
    (fun _ => real_scale (Rat.le_of_lt (powW_pos hp _)) (real_scale nn (linear_real _))) _

theorem extra_real {c : Terms} (r : Regular c) (H : Nat) (u : Vec) (w : Law Nat) :
    Realized (extra c H u w) :=
  real_scale (scaled_nonneg c.last)
    (mean_real w (f:=fun d => tailBill c.p H 3 d (scaled (steep u)))
      (fun _ => tail_real r.pos _ _ _ (scaled_nonneg _)))

def spillRate (c : Terms) := maximum c * (powW c.p 3 * (c.L:Rat)⁻¹)

theorem extra_upper {c : Terms} (r : Regular c) (H : Nat) (u : Vec) (w : Law Nat) (n : Nat) :
    line (extra c H u w) n ≤ spillRate c * scaled (steep u) * (n:Rat) := by
  have z := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right
    (geo_sum r.prime.1 3 (H+1-3)) (Rat.mul_nonneg (scaled_nonneg (steep u))
      (Rat.natCast_nonneg (a:=n)))) (scaled_nonneg c.last)
  unfold line extra tailBill spillRate maximum
  simp only [flat,tally_right,const_mean]
  unfold Terms.L
  grind only

theorem cap_eq (p d : Nat) (n : Counts) (k : Nat) :
    capacity p n k d = n d + count (fun i => n (p^(i+1)*d)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [capacity,Nesting.plus,layer,ih,count,Nat.add_assoc]

def seriesOut (p : Nat) (b : Menu) (w : Law Nat) :=
  series (fun j => across (fare (b.row j)) (movedLaw p j w)) 4

theorem exact_series (p : Nat) (b : Menu) (w : Law Nat) (N : Nat) :
    Exact ((List.range N).map b.row) (series (fun j => across (fare (b.row j)) (movedLaw p j w)) N) := by
  induction N with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ,List.map_append]
    exact ih.cat (Exact.one (movedLaw p n w) (b.row n))

theorem series_value (p : Nat) (b : Menu) (w : Law Nat) (n : Counts) :
    seriesOut p b w n = mean (fun d =>
      fare (b.row 0) (n d) + tally (fun j => fare (b.row (j+1)) (n (p^(j+1)*d))) 3) w := by
  simp only [seriesOut,series,across,movedLaw,map_mean]
  rw [tally_mean w (fun j d => fare (b.row j) (n (p^j*d)))]
  congr 1;funext d;rw [show (4:Nat)=3+1 by decide,tally_head,Nat.pow_zero,Nat.one_mul,Rat.add_comm]

theorem change_eq (p : Nat) (hp : 0 < p) (H : Nat) (n : Counts) (f : Table) (w : Law Nat) :
    rise p hp H n (across f w) = mean (fun d =>
      changeMean p hp H f (n d) (fun j => n (p^(j+1)*d))) w := by
  unfold rise pathAt
  simp only [across,cap_eq,changeMean,weighted,mean_sub,const_mean,left]
  rw [swap (sample p hp H) w (fun k d => f (n d+count (fun i => n (p^(i+1)*d)) k))]

theorem single_win {c : Terms} (r : Regular c) {H : Nat} (legs : 3 ≤ H+1)
    (h : c.K ≤ H) {u : Vec} {b : Menu} (test : menuTest c u b = true) (w : Law Nat) :
    Wins c r.pos H (across (fare u) w) (total (seriesOut c.p b w) (extra c H u w))
      (fun i => scaled (atN b.profit i)) := by
  intro n ones i l a
  dsimp only
  rw [change_eq,total,series_value,extra,across,←left,←mean_add,←left,←left,←mean_add,
    ←const_mean w (scaled (atN b.profit i)),←mean_add]
  apply mean_le
  intro d
  have z := (local_test r legs h test l a).unbounded (a:=n d)
    (ones d) (fun j => n (c.p^(j+1)*d)) (fun _ => ones _)
  have y := Rat.mul_le_mul_of_nonneg_right (r.high _ l a)
    (real_nn (tail_real r.pos H 3 d (scaled_nonneg (steep u))) n)
  change _ ≤ _ + _ + lam c i * tailBill c.p H 3 d (scaled (steep u)) n at z
  grind only

#print axioms single_win
end Seven.Prices
