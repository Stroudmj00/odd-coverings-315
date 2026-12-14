import Menus
import LocalTest

namespace Seven.Grid
open Tower Convex Mix Pieces Prices
set_option maxHeartbeats 1350000

theorem cache_get (u : Row) {i r : Nat} (h : i ≤ r) : atN (cacheV u r) i = valN u i := by
  have b : i < (cacheV u r).size := by simp [cacheV];omega
  rw [atN,Array.getElem?_eq_getElem b]
  simp [cacheV]

theorem lookup_eq (u : Row) (r i : Nat) : lookup u (cacheV u r) i = valN u i := by
  rw [lookup]
  split
  · next e => exact cache_get u (by simp [cacheV] at e;omega)
  rfl

theorem maxTo_le (f : Nat → Nat) {i m : Nat} (l : 1 ≤ i) (h : i ≤ m) :
    f i ≤ maxTo f m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [maxTo]
    by_cases t : i=m+1
    · rw [t];exact Nat.le_max_right _ _
    exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem draw_num (u : Row) (a z k : Nat) (hp : 0 < k) :
    (S:Rat)*draw (fare u) a z k ≤ (ceil (valN u (a+k*z) - valN u a) k:Rat) := by
  apply to_ceil hp
  rw [draw,move_mul _ (S:Rat),←Rat.mul_assoc (k:Rat),
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hp)),Rat.one_mul]
  have q := upper_gap (a:=valN u (a+k*z)) (b:=valN u a)
    (x:=(S:Rat)*fare u (a+k*z)) (y:=(S:Rat)*fare u a)
    (by rw [val_eq];exact Rat.le_refl) (by rw [val_eq];exact Rat.le_refl)
  grind only

theorem gain_le (c : Terms) (u : Row) (r j a z k D H : Nat) (hp : 0 < c.p)
    (hj : j < 3) (hk : 0 < k) (len : k+D = c.K+1) (fits : D ≤ H) :
    mean (fun m => (S:Rat)*arm (fare u) (scaled (steep u)) 3 c.K j a z m)
      (geom c.p hp k H) ≤ (gainNum c u (cacheV u r) (steep u) j a z k D:Rat) := by
  induction D generalizing k H with
  | zero =>
    have h := on_mean (support c.p hp k H)
      (f:=fun m => (S:Rat)*arm (fare u) (scaled (steep u)) 3 c.K j a z m)
      (g:=fun _ => ((steep u*z:Nat):Rat)) (by
        intro m hm
        simp only [arm]
        split
        · rw [if_neg (by omega : ¬(j<3 ∧ m≤c.K)),←Rat.mul_assoc,scale_eq,Rat.natCast_mul]
          exact Rat.le_refl
        rw [Rat.mul_zero];exact Rat.natCast_nonneg)
    rw [const_mean] at h;exact h
  | succ D ih =>
    cases H with
    | zero => omega
    | succ H =>
      have r1 := ih (k+1) H (by omega) (by omega) (by omega)
      rw [geom,gainNum,lookup_eq,lookup_eq]
      have z0 : (S:Rat)*arm (fare u) (scaled (steep u)) 3 c.K j a z k ≤
          ((if j<k then ceil (valN u (a+k*z) - valN u a) k else 0:Nat):Rat) := by
        rw [arm]
        split
        · rw [if_pos (show j<3 ∧ k≤c.K by omega)]
          exact draw_num _ _ _ _ hk
        rw [Rat.mul_zero];exact Rat.le_refl
      have cs := Diagonal.ceil_spec ((c.p-1)*(if j<k then ceil (valN u (a+k*z)-valN u a) k else 0)
        + gainNum c u (cacheV u r) (steep u) j a z (k+1) D) c.p hp
      have b := coin_bound hp (x:=Law.point k) (y:=geom c.p hp (k+1) H)
        (f:=fun m => (S:Rat)*arm (fare u) (scaled (steep u)) 3 c.K j a z m)
        (by decide +kernel : (0:Rat) ≤ 1) (by rw [Rat.one_mul];exact z0)
        (by rw [Rat.one_mul];exact r1) cs
      rw [Rat.one_mul] at b
      exact b

theorem gain_scaled (c : Terms) (u : Row) (r j a z H : Nat) (hp : 0 < c.p)
    (hj : j < 3) (fits : c.K ≤ H) :
    (S:Rat)*armMean c.p hp H (fare u) (scaled (steep u)) 3 c.K j a z ≤
      (gainVal c u (cacheV u r) (steep u) j a z:Rat) := by
  have b := gain_le c u r j a z 1 c.K H hp hj (by decide) (by omega) fits
  rw [left] at b
  apply to_ceil hp
  rw [armMean,Prices.weighted,move_mul _ (S:Rat),←Rat.mul_assoc (c.p:Rat),
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hp)),Rat.one_mul]
  exact b

#print axioms gain_scaled
end Seven.Grid
