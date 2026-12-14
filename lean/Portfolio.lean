import EvenOut
namespace Seven.Prices
open Tower Convex Mix Grid Pieces
set_option maxHeartbeats 1800000

def put (B : Nat) (F : Price) := total (fixed (scaled B)) F

theorem put_real (B : Nat) {F : Price} (f : Realized F) : Realized (put B F) :=
  (fixed_real (scaled_nonneg B)).sum f

theorem put_rise (p : Nat) (hp : 0 < p) (H : Nat) (n : Counts) (B : Nat) (F : Price) :
    rise p hp H n (put B F) = rise p hp H n F := by
  have e : pathAt p n (put B F) = fun k => scaled B + pathAt p n F k := rfl
  rw [rise,e,mean_add,const_mean,rise,put,total,fixed]
  grind only

theorem ticket_apply {c : Terms} (r : Regular c) {B H b : Nat} {bs : List Menu}
    {u : Vec} {F G : Price} (f : Realized F) (g : Realized G)
    (need : Meets (b*c.p) H (put B F)) (bal : balance c B bs u = true)
    (w : Wins c r.pos H F G (fun i => scaled (totalPay i bs)+0)) :
    Meets b H (put c.base (total (across (fare u) (pureLaw c.p r.pos H)) G)) := by
  obtain ⟨xs,sx⟩ := put_real B f
  obtain ⟨ys,sy⟩ := g
  have cond : Cond c.p r.pos H xs (lam c) (ticket c u) (lead ys) := by
    intro n one i l h
    rw [sx,sy,put_rise,loss]
    have s := w n one i l h
    have t := ticket_value r bal l h
    change 1+lam c i*(rise c.p r.pos H n F-beta c.p i*(1-(scaled B + F n))) ≤ _
    grind only
  have v := (Vex.const (scaled_nonneg c.base)).add (fare_vex u)
  have a : Needed (b*c.p) H xs := by
    change Meets (b*c.p) H (lead xs);rw [sx];exact need
  obtain ⟨zs,z,e⟩ := apply_grid r.prime a (h:=ticket c u) v (l:=lam c)
    (fun i _ _ => scaled_nonneg _) r.rising cond
  intro R ok hc n le ones
  have y := z R ok hc n le ones
  rw [cost_cat] at y
  change 1 ≤ lead zs n + lead ys n at y
  rw [sy,e] at y
  simp only [ticket,mean_add,const_mean,Rat.add_assoc] at y
  exact y

def Portfolio (b H B : Nat) (us : List Vec) (R : Price) : Prop :=
  Realized R ∧ ∃ F, Exact us F ∧ Meets b H (put B (total F R))

theorem replace {b H B N : Nat} {us vs : List Vec} {R : Price} {es : Graph}
    (x : Portfolio b H B us R) (test : replaces N us vs es = true) :
    Portfolio b H B vs R := by
  obtain ⟨r,F,f,h⟩ := x
  obtain ⟨G,g,y⟩ := dominate f test
  refine ⟨r,G,g,h.more (fun n _ => ?_)⟩
  exact Rat.add_le_add_left.mpr (Rat.add_le_add_right.mpr (y n))

def projected (d : Plan) (hp : 0 < d.spec.p) (H : Nat) (f : Table) (m : Nat) :=
  scaled d.spec.factor * f m + maximum d.spec * (d.spec.p:Rat)⁻¹ *
    look (sample d.spec.p hp H) f m + scaled d.spill*(m:Rat)

theorem use_plan {d : Plan} {b H B : Nat} {us : List Vec} {R : Price}
    (big : 32 ≤ H) (x : Portfolio (b*d.spec.p) H B us R)
    (test : planTest d B us = true) (hp : 0 < d.spec.p) :
    ∃ U, Portfolio b H d.spec.base d.out U ∧
      ∀ m, line U m ≤ projected d hp H (line R) m := by
  obtain ⟨a,F,f,need⟩ := x
  simp only [planTest,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨reg,jobs⟩,bal⟩,spill⟩,K⟩ := test
  have r := read_terms reg
  obtain ⟨G,T,g,t,ts,w⟩ := win_many r (by omega : 3 ≤ H+1) (Nat.le_trans K big) f jobs
  let q := sample d.spec.p hp H
  let V := remain d.spec q R
  have v : Realized V := remain_real r q a
  have y := ticket_apply (b:=b) r (f.real.sum a) ((g.real.sum t).sum v) need bal
    (add_wins w (remain_win r H a))
  let A := across (fare d.finalRow) (pureLaw d.spec.p hp H)
  refine ⟨total T V,⟨t.sum v,total G A,g.cat (Exact.one _ _),?_⟩,?_⟩
  · have e : total A (total (total G T) V) = total (total G A) (total T V) := by
      funext n;unfold total;grind only
    rw [←e];exact y
  intro m
  have h := Rat.le_trans (ts m) (Rat.mul_le_mul_of_nonneg_right (spill_ok r spill)
    Rat.natCast_nonneg)
  change line T m + (scaled d.spec.factor * line R m +
    maximum d.spec*(d.spec.p:Rat)⁻¹ * line (pool d.spec.p q R) m) ≤ _
  rw [pool_flat,projected]
  unfold q
  grind only

#print axioms use_plan
end Seven.Prices
