import Weigh

namespace Seven.Five
open Convex Mix Prices Tower Grid Pieces Check
set_option maxHeartbeats 1500000

theorem sum_weight (l : Layout) (f : Cell → Nat) (g : Cell → Nat) :
    weigh l (fun i => (f i:Rat)*(g i:Rat)) =
      (sum5 (fun i => weight l i*f i*g i):Rat) := by
  have h := weigh_nat l (fun i => f i*g i)
  simp only [Rat.natCast_mul,Nat.mul_assoc] at h ⊢
  exact h

theorem select_weight (l : Layout) (x : Law Cell) (f g : Cell → Nat) :
    weigh l (fun i => share x i*(f i:Rat)*(g i:Rat)) =
      mean (fun e => ((weight l e*f e*g e:Nat):Rat)) x := by
  simp only [Rat.natCast_mul,Rat.mul_assoc,select_mean]

theorem partner_price (p : Point) (v : Cell → Charges3) (x y : Law Cell) :
    weigh p.l (fun i => jointPay (v i) (share x i) (share y i) p i) ≤
    mean (fun e => ((sum5 (fun i => weight p.l i * spanSize p i * (v i).value) +
        max5 (fun i => weight p.l i * 1800 * (v i).other) +
        weight p.l e * 1800 * (v e).anchor:Nat):Rat)) x := by
  have h := mean_max y (fun i => weight p.l i * 1800 * (v i).other)
  have a := select_weight p.l x (fun _ => 1800) (fun i => (v i).anchor)
  have b := select_weight p.l y (fun _ => 1800) (fun i => (v i).other)
  have c := sum_weight p.l (spanSize p) (fun i => (v i).value)
  rw [show ((1800:Nat):Rat)=1800 by rfl] at a b
  unfold jointPay
  rw [(weigh _).add,(weigh _).add,a,b,c]
  simp only [Rat.natCast_add,mean_add,const_mean]
  grind only

theorem one_partner (p : Point) (t : Chart) (v : Pattern) (j : Nat) :
    weigh p.l (fun i => partnerPay t v p i j) ≤ mean (fun e : Cell =>
      ((Check.get (alternatives t p j v.a (v.b j)) e.val:Nat):Rat)) v.x := by
  simp only [alternatives,cell_eq]
  exact partner_price p (fun i => Check.read t j (hits v.a i) (hits (v.b j) i)) v.x (v.y j)

theorem best_upper (p : Point) (t : Chart) (j : Nat) (a b : Key) (e : Cell) :
    Check.get (alternatives t p j a b) e.val ≤
      Check.get (Check.best t (Check.seed p.l p.u) j a) e.val := by
  have z : alternatives t p j a b=alternatives t (Check.seed p.l p.u) j a b := rfl
  rw [z,Check.best,cell_eq]
  simp only [key_eq]
  apply max10_le (fun d => Check.get (alternatives t (Check.seed p.l p.u) j a d) e.val) b

theorem best_partner (p : Point) (t : Chart) (v : Pattern) (j : Nat) :
    weigh p.l (fun i => partnerPay t v p i j) ≤ mean (fun e : Cell =>
      ((Check.get (Check.best t (Check.seed p.l p.u) j v.a) e.val:Nat):Rat)) v.x :=
  Rat.le_trans (one_partner p t v j)
    (mean_le fun e => Rat.natCast_le_natCast.mpr (best_upper _ _ _ _ _ e))

theorem all_partners (p : Point) (t : Chart) (v : Pattern) (n : Nat) :
    weigh p.l (fun i => tally (partnerPay t v p i) n) ≤ mean (fun e : Cell =>
      ((Check.get (collected t (Check.seed p.l p.u) v.a n) e.val:Nat):Rat)) v.x := by
  induction n with
  | zero =>
    simp only [collected,tally,cell_eq,(weigh _).zero,const_mean];exact Rat.le_refl
  | succ n ih =>
    simp only [tally,(weigh _).add,collected,cell_eq,Rat.natCast_add,mean_add]
    exact sum_both ih (best_partner p t v n)

#print axioms all_partners
end Seven.Five
