import Arms
namespace Seven.Prices
open Convex Tower Mix Grid Pieces
set_option maxHeartbeats 1300000

theorem restricted_income {p : Nat} (hp : 0 < p) (H : Nat) {f : Table} {s : Rat} (b : slopeBound f s) (a t : Nat) (x : Nat → Nat) :
    changeMean p hp H f (a+t) x ≤ changeMean p hp H f a x +
      (p:Rat)⁻¹*(s*(t:Rat)-(f (a+t)-f a)) := by
  have q := mean_le (x:=sample p hp H)
    (f:=fun k => f (a+t+count x k)-f (a+t))
    (g:=fun k => f (a+count x k)-f a + (s*(t:Rat)-(f (a+t)-f a)))
    (fun k => by
      have w := lipschitz b (a+count x k) t
      dsimp only
      rw [show a+t+count x k=a+count x k+t by omega]
      grind only)
  rw [mean_add,const_mean] at q
  have y := Rat.mul_le_mul_of_nonneg_left q
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hp)))
  rw [Rat.mul_add] at y
  exact y

theorem total_lip {p : Nat} (hp : 0 < p) (H : Nat) {f : Table}
    {s c β lam : Rat} (v : Vex f) (b : slopeBound f s) (nn : 0 ≤ lam)
    (c₁ : lam*β*s ≤ c) (c₂ : lam*(p:Rat)⁻¹*s ≤ c) (a t : Nat) (x : Nat → Nat) :
    lam*(β*f (a+t)+changeMean p hp H f (a+t) x) ≤
      lam*(β*f a+changeMean p hp H f a x)+c*(t:Rat) := by
  have u := Rat.mul_le_mul_of_nonneg_left (restricted_income hp H b a t x) nn
  have l := v.mono (Nat.le_add_right a t)
  have h := lipschitz b a t
  rcases Rat.le_total (a:=lam*β) (b:=lam*(p:Rat)⁻¹) with e|e
  · have q := Rat.mul_le_mul_of_nonneg_right e (sub_nn l)
    have z := Rat.mul_le_mul_of_nonneg_right c₂ (Rat.natCast_nonneg (a:=t))
    grind only
  have q := Rat.mul_le_mul_of_nonneg_right e (show 0 ≤ s*(t:Rat)-(f (a+t)-f a) by grind only)
  have z := Rat.mul_le_mul_of_nonneg_right c₁ (Rat.natCast_nonneg (a:=t))
  grind only

theorem post_slope {f : Table} {M : Nat} {s : Rat} (h : ∀ i, M ≤ i → s ≤ delta f i)
    (n : Nat) : f M + s*(n:Rat) ≤ f (M+n) := by
  induction n with
  | zero => rw [Nat.add_zero];grind only
  | succ n ih =>
    have z := h (M+n) (by omega)
    unfold delta at z
    rw [Rat.natCast_add,←Nat.add_assoc]
    grind only

structure Local (p : Nat) (hp : 0 < p) (H J K M : Nat) (f : Table) (s : Rat)
    (g : Nat → Table) (lam β Z : Rat) (cost : Nat → Nat → Rat) : Prop where
  posM : 1 ≤ M
  enough : J ≤ H+1
  inShape : Vex f
  slope : slopeBound f s
  nonneg : 0 ≤ lam
  first : ∀ n, M ≤ n → lam*β*s ≤ delta (g 0) n
  second : ∀ n, M ≤ n → lam*(p:Rat)⁻¹*s ≤ delta (g 0) n
  other : ∀ j, j < J → ∀ n, M ≤ n → lam*powW p (j+1)*s ≤ delta (g (j+1)) n
  early : ∀ a, 1 ≤ a → a ≤ M →
    lam*β*f a + tally (cost a) J ≤ g 0 a + Z
  late : ∀ a, 1 ≤ a → a ≤ M → ∀ j, j < J → ∀ z, 1 ≤ z → z ≤ M →
    lam*armMean p hp H f s J K j a z ≤ g (j+1) z + cost a j

namespace Local
variable {p H J K M : Nat} {hp : 0 < p} {f : Table} {s : Rat} {g : Nat → Table}
  {lam β Z : Rat} {c : Nat → Nat → Rat} (h : Local p hp H J K M f s g lam β Z c)
include h

theorem late_all {j a z : Nat} (l : 1 ≤ a) (u : a ≤ M) (hj : j < J) (hz : 1 ≤ z) :
    lam*armMean p hp H f s J K j a z ≤ g (j+1) z + c a j := by
  rcases Nat.le_total z M with e|e
  · exact h.late a l u _ hj z hz e
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le e
  have w := h.enough
  have b := Rat.mul_le_mul_of_nonneg_left
    (arm_increase (J:=J) hp h.slope K a M r (by omega : j < H+1)) h.nonneg
  have y := post_slope (h.other j hj) r
  have v := h.late a l u j hj M h.posM (Nat.le_refl _)
  grind only

theorem base_all {a : Nat} (l : 1 ≤ a) (u : a ≤ M) (x : Nat → Nat) (ones : ∀ j, 1 ≤ x j) :
    lam*(β*f a+changeMean p hp H f a x) ≤
      g 0 a+tally (fun j => g (j+1) (x j)) J + Z +
      lam*tally (fun i => powW p (J+i+1)*(s*(x (J+i):Rat))) (H+1-J) := by
  have r := Rat.mul_le_mul_of_nonneg_left (sum_bound hp h.inShape h.slope a x K h.enough)
    h.nonneg
  have w := tally_mono (e:=J) (f:=fun j => lam*armMean p hp H f s J K j a (x j))
    (g:=fun j => g (j+1) (x j) + c a j)
    (fun j hj => h.late_all l u hj (ones j))
  rw [tally_left,tally_add] at w
  have e := h.early a l u
  grind only

theorem unbounded {a : Nat} (l : 1 ≤ a) (x : Nat → Nat) (ones : ∀ j, 1 ≤ x j) :
    lam*(β*f a+changeMean p hp H f a x) ≤
      g 0 a+tally (fun j => g (j+1) (x j)) J + Z +
      lam*tally (fun i => powW p (J+i+1)*(s*(x (J+i):Rat))) (H+1-J) := by
  rcases Nat.le_total a M with e|e
  · exact h.base_all l e x ones
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le e
  let q := if lam*β*s ≤ lam*(p:Rat)⁻¹*s then lam*(p:Rat)⁻¹*s else lam*β*s
  have q₁ : lam*β*s ≤ q := by unfold q;split <;> grind only
  have q₂ : lam*(p:Rat)⁻¹*s ≤ q := by unfold q;split <;> grind only
  have p₁ := total_lip hp H h.inShape h.slope h.nonneg q₁ q₂ M r x
  have p₂ := h.base_all h.posM (Nat.le_refl _) x ones
  have p₃ := post_slope (f:=g 0) (M:=M) (s:=q)
    (fun n b => by unfold q;split;exact h.second n b;exact h.first n b) r
  grind only

end Local
#print axioms Local.unbounded
end Seven.Prices
