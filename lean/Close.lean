import CloseCode
import Track
namespace Seven.Grid
open Pieces Tower Convex
set_option maxHeartbeats 1250000

def Through (m : Nat) (g : Mesh) (s : Phase) :=
  ∀ b H, 32 ≤ H → Screen b m → Tracks b H g s

theorem advance_ok {m : Nat} {g : Mesh} {s : Phase} (a : Through (m+1) g s)
    (pr : Prime (m+1)) {t : Nat} (ck : accept g s.hi (m+1) t 32 = true) :
    Through m g (turn g s (m+1) t 32 8 52 5 940) := by
  intro b H big scr
  have screen : Screen (b*(m+1)) (m+1) := by
    intro p pp le
    by_cases e : p=m+1
    · subst p;exact Nat.dvd_mul_left _ _
    exact Nat.dvd_trans (scr p pp (by omega)) (Nat.dvd_mul_right b _)
  exact (a _ H big screen).step pr ck big (by omega) (by omega)

theorem skip_ok {m : Nat} {g : Mesh} {s : Phase} (a : Through (m+1) g s)
    (pr : ¬ Prime (m+1)) : Through m g s := by
  intro b H big scr
  apply a b H big
  intro p pp le
  by_cases e : p=m+1
  · subst p;exact False.elim (pr pp)
  exact scr p pp (by omega)

theorem descend_ok (g : Mesh) (lo n : Nat) (s y : Phase)
    (a : Through (lo+n) g s) (e : descend g lo n s = some y) : Through lo g y := by
  induction n generalizing s with
  | zero =>
    rw [descend,Option.some.injEq] at e;subst y;exact a
  | succ n ih =>
    rw [descend] at e
    split at e
    · next pr =>
      dsimp only at e
      split at e
      · next ok => exact ih _ (advance_ok a ((prime_iff _).mp pr) ok) e
      contradiction
    · next skip => exact ih _ (skip_ok a (fun p => skip ((prime_iff _).mpr p))) e

theorem finish_ok {g : Mesh} {s : Phase} {H b : Nat} (a : Tracks b H g s) :
    Tracks b H g (finish g s) := by
  obtain ⟨F,v,k,hi,lo,z⟩ := a
  exact ⟨F,v,kept_clipped (restore_ok lo hi z k (Nat.le_refl 52)) 45,hi,lo,z⟩

theorem screen16 : Screen (210*11*13) 16 := by
  have small : ∀ p : Fin 17, prime p.val = true → p.val ∣ 210*11*13 := by decide +kernel
  intro p pp le;exact small ⟨p,by omega⟩ ((prime_iff _).mpr pp)

theorem start_ok (checked : Checked 211 thick caps) (supp : lines thick caps = true) :
    Through 211 thick ⟨caps,caps,[]⟩ := by
  intro b H big screen
  obtain ⟨xs,v,hi,lo⟩ := fill (checked H b (by omega) screen) supp
  exact tracked (F:=lead xs) v (.nil ⟨xs,rfl⟩) hi lo

theorem end_ok {a : Option Phase} {s : Phase} (h : ∀ y, a = some y → Through 16 thick y)
    (e : a.map (finish thick) = some s) {H : Nat} (big : 32 ≤ H) :
    Tracks (210*11*13) H thick s := by
  cases a with
  | none => contradiction
  | some y =>
    rw [Option.map_some,Option.some.injEq] at e
    subst s
    exact finish_ok (h y rfl _ H big screen16)

attribute [local irreducible] descend

theorem result_ok (checked : Checked 211 thick caps) (supp : lines thick caps = true)
    {s : Phase} (e : inputs = some s) {H : Nat} (big : 32 ≤ H) :
    Tracks (210*11*13) H thick s :=
  end_ok (a:=descend thick 16 195 ⟨caps,caps,[]⟩)
    (fun y => descend_ok thick 16 195 ⟨caps,caps,[]⟩ y (start_ok checked supp)) e big

#print axioms result_ok
end Seven.Grid
