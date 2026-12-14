import Partner

namespace Seven.Five
open Convex Mix Prices Tower Grid Pieces Check
set_option maxHeartbeats 1500000

theorem initial_weight (t : Chart) (p : Point) (a : Key) (x : Law Cell) :
    weigh p.l (fun i => entryPay t a (share x i) p i) =
      (sum5 (fun i => weight p.l i * anchorSize p i * Check.get t.first (hits a i)):Rat) +
        mean (fun e => ((weight p.l e * headroom p e * Check.get t.bonus (hits a e):Nat):Rat)) x := by
  unfold entryPay
  rw [(weigh _).add]
  rw [sum_weight p.l (anchorSize p) (fun i => Check.get t.first (hits a i)),
    select_weight p.l x (headroom p) (fun i => Check.get t.bonus (hits a i))]

def quoteAt (p : Point) (t : Chart) (a : Key) (e : Cell) :=
  weight p.l e * headroom p e * Check.get t.bonus (hits a e) +
    Check.get (collected t (Check.seed p.l p.u) a 17) e.val

def perKey (p : Point) (t : Chart) (a : Key) :=
  sum5 (fun i => weight p.l i * anchorSize p i * Check.get t.first (hits a i)) +
    max5 (quoteAt p t a)

def ceilingAt (t : Chart) (p : Point) := Check.price p (prepare p.l p.u t)

theorem key_upper (p : Point) (t : Chart) (a : Key) : perKey p t a ≤ ceilingAt t p := by
  simp only [ceilingAt,Check.price,prepare,key_eq]
  exact max10_le (perKey p t) a

theorem combined_price (p : Point) (t : Chart) (v : Pattern) :
    weigh p.l (fun i => cellPay t v p i) ≤ (ceilingAt t p:Rat) := by
  unfold cellPay
  rw [(weigh _).add,initial_weight]
  apply Rat.le_trans _ (Rat.natCast_le_natCast.mpr (key_upper p t v.a))
  rw [perKey,Rat.natCast_add,Rat.add_assoc]
  apply Rat.add_le_add_left.mpr
  have h := mean_max v.x (quoteAt p t v.a)
  simp only [quoteAt,Rat.natCast_add,mean_add] at h
  exact Rat.le_trans (Rat.add_le_add_left.mpr (all_partners p t v 17)) h

theorem Field.at_vertices (q : Field) {f g : Point → Rat}
    (h : ∀ p, p.l=q.l → f p ≤ g p) : q.avg f ≤ q.avg g := by
  rw [q.avg_eq,q.avg_eq]
  exact mean_le fun _ => mean_le fun _ => h _ rfl

theorem Field.weigh_avg (q : Field) (f : Cell → Point → Rat) :
    weigh q.l (fun i => q.avg (f i)) =
      q.avg (fun p => weigh q.l (fun i => f i p)) :=
  (weigh q.l).over_mean q.vertices f

theorem Field.charge_bound (q : Field) (t : Chart) (v : Pattern) :
    weigh q.l (fun i => q.avg (fun p => cellPay t v p i)) ≤
      q.avg (fun p => (ceilingAt t p:Rat)) := by
  rw [q.weigh_avg]
  apply q.at_vertices
  intro p eq
  rw [←eq];exact combined_price p t v

#print axioms Field.charge_bound
end Seven.Five
