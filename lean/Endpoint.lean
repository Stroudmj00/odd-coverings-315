import InputMean

namespace Seven.Convex
open Mix Nesting
set_option maxHeartbeats 1200000

theorem sub_nn {a b : Rat} (h : a ≤ b) : 0 ≤ b-a := by grind only

theorem Vex.support {f : Table} (h : Vex f) (i n : Nat) :
    f i + ((n:Rat)-(i:Rat))*delta f i ≤ f n := by
  rcases Nat.le_total i n with le|le
  · exact (h n).line le (Nat.le_refl n)
  induction i with
  | zero => rw [show n=0 by omega]; grind only
  | succ i ih =>
    by_cases q : n=i+1
    · rw [q]; grind only
    have a := (ih (by omega))
    have b : (n:Rat) ≤ (i:Rat) := Rat.natCast_le_natCast.mpr (by omega)
    have e := Rat.mul_nonneg (show 0 ≤ (i:Rat)+1-(n:Rat) by grind only)
      (show 0 ≤ delta f (i+1)-delta f i from
        sub_nn (h.steps (Nat.le_succ i)))
    rw [Rat.natCast_add]
    unfold delta at *
    grind only

theorem Vex.jensen {f : Table} (h : Vex f) {α : Type} (x : Law α) (a : α → Nat) (i : Nat) :
    f i + (mean (fun k => (a k:Rat)) x-(i:Rat))*delta f i ≤
      mean (fun k => f (a k)) x := by
  have v := mean_le (x:=x)
    (f:=fun k => f i + ((a k:Rat)-(i:Rat))*delta f i)
    (g:=fun k => f (a k)) (fun k => h.support i (a k))
  rw [mean_add,const_mean,right,mean_sub,const_mean] at v
  exact v

theorem Vex.mean_lower {f : Table} (h : Vex f) {α : Type} (x : Law α)
    (a : α → Nat) (i : Nat) (le : (i:Rat) ≤ mean (fun k => (a k:Rat)) x) :
    f i ≤ mean (fun k => f (a k)) x := by
  have t := h.jensen x a i
  have z := Rat.mul_nonneg (sub_nn le) (h.inc i)
  grind only

theorem between {L : Nat} {z : Rat} (lo : 1 ≤ z) (hi : z < (L:Rat)) :
    ∃ i : Nat, 1 ≤ i ∧ i < L ∧ (i:Rat) ≤ z ∧ z ≤ (i:Rat)+1 := by
  induction L with
  | zero => change z < 0 at hi; grind only
  | succ L ih =>
    rcases dichotomy z (L:Rat) with a|a
    · obtain ⟨i,h,r,u⟩ := ih a
      exact ⟨i,h,by omega,u⟩
    rw [Rat.natCast_add] at hi
    refine ⟨L,?_,by omega,a,by grind only⟩
    by_cases h : L=0
    · subst L
      change z < 0+1 at hi
      grind only
    omega

def loss (L : Nat) (u : Rat) (i : Nat) := (1-(L:Rat)⁻¹*(i:Rat))*(1-u)

theorem loss_order {L : Nat} {u : Rat} (hu : u ≤ 1) (hp : 0 < L) (i : Nat) :
    loss L u (i+1) ≤ loss L u i := by
  have z := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hp)))
    (sub_nn hu)
  rw [loss,loss,Rat.natCast_add]
  grind only

/-- Endpoint tilt on an arbitrary finite law. The scalar price includes
the charge of the mixed columns, which may be constant in the pure count. -/
theorem tilt {α : Type} {L : Nat} (hp : 0 < L)
    (x : Law α) (a : α → Nat) (one : ∀ k, 1 ≤ a k)
    {u b : Rat} (bn : 0 ≤ b) (need : u ≤ 1 →
      (1-(L:Rat)⁻¹*mean (fun k => (a k:Rat)) x)*(1-u) ≤ b)
    {f l : Table} (v : Vex f)
    (lp : ∀ i, 1 ≤ i → i ≤ L → 0 ≤ l i)
    (li : ∀ i, 1 ≤ i → i < L → l i ≤ l (i+1))
    (endp : ∀ i, 1 ≤ i → i ≤ L → 1+l i*(b-loss L u i) ≤ f i) :
    1 ≤ mean (fun k => f (a k)) x := by
  let m := mean (fun k => (a k:Rat)) x
  have lo : 1 ≤ m := by
    have z := mean_le (x:=x) (f:=fun _ => 1) (g:=fun k => (a k:Rat))
      (fun k => Rat.natCast_le_natCast.mpr (one k))
    rw [const_mean] at z; exact z
  have pos : 0 < (L:Rat) := Rat.natCast_pos.mpr hp
  rcases @Rat.le_total u 1 with small|big
  · rcases dichotomy m (L:Rat) with lt|ge
    · obtain ⟨i,p,hi,e,g⟩ := between lo lt
      let t := m-(i:Rat)
      let s := 1-t
      have hn : 0 ≤ t := sub_nn e
      have sn : 0 ≤ s := by unfold s t; grind only
      have eq : s+t=1 := by unfold s; grind only
      have z : s*loss L u i+t*loss L u (i+1) ≤ b := by
        have w : (1-(L:Rat)⁻¹*m)*(1-u) ≤ b := need small
        rw [loss,loss,Rat.natCast_add]
        unfold s t; grind only
      have f1 := interpolate s t _ _ _ _ _ _ _ sn hn eq (loss_order small hp i)
        (lp i p (by omega)) (li i p hi) z (endp i p (by omega)) (endp (i+1) (by omega) hi)
      have y := v.jensen x a i
      change f i + (m-(i:Rat))*delta f i ≤ _ at y
      apply Rat.le_trans f1
      unfold s t
      unfold delta at y
      grind only
    · have e := endp L hp (Nat.le_refl _)
      rw [loss,Rat.inv_mul_cancel _ (by grind only)] at e
      have z := Rat.mul_nonneg (lp L hp (Nat.le_refl _)) bn
      exact Rat.le_trans (show 1 ≤ f L by grind only) (v.mean_lower x a L ge)
  · have z := Rat.natCast_le_natCast.mpr (show 1 ≤ L from hp)
    have iv := Rat.mul_le_mul_of_nonneg_left z (Rat.le_of_lt (Rat.inv_pos.mpr pos))
    rw [Rat.inv_mul_cancel _ (by grind only)] at iv
    have v0 := Rat.mul_nonneg (sub_nn iv) (sub_nn big)
    have ll : loss L u 1 ≤ 0 := by unfold loss; grind only
    have zz := Rat.mul_nonneg (lp 1 (Nat.le_refl _) hp) (show 0 ≤ b-loss L u 1 by grind only)
    have e := endp 1 (Nat.le_refl _) hp
    exact Rat.le_trans (show 1 ≤ f 1 by grind only) (v.mean_lower x a 1 lo)

#print axioms tilt
end Seven.Convex
