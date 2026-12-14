import Rectangle

namespace Seven.Five
open Convex Mix Prices Tower 
set_option maxHeartbeats 1500000

def Tern (F : Frame) (i : Cell) (x : Nat) (u : Int) : Nat → Prop
  | 0 => True
  | 1 => root i = F.group u
  | 2 => i = F.cell u
  | k+3 => i = F.cell u ∧ Digit 3 (k+1) (u/9) x

def Cross (F : Frame) (P : Marks) (i : Cell) (x y a j : Nat) :=
  Tern F i x (P a j) a ∧ Digit 5 j (P a j) y

def CRT (F : Frame) (M : Nat) (i : Cell) (x y : Nat) (z : Int) :=
  ((3^(M+2):Nat):Int) ∣ z-((F.tag i:Int)+9*x) ∧ ((5^M:Nat):Int) ∣ z-y

theorem crt_point (F : Frame) (M : Nat) (i : Cell) (x y : Nat) :
    ∃ z, CRT F M i x y z :=
  Digits.combine _ _ ((show Nat.Coprime 3 5 by decide).pow _ _) _ _

theorem agree {m : Nat} {x y : Int} (h : (m:Int) ∣ x-y) : x%(m:Int) = y%(m:Int) :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)

theorem move_div {m n : Nat} {z x y : Int} (le : m ∣ n)
    (a : (n:Int) ∣ z-x) (b : (m:Int) ∣ z-y) : (m:Int) ∣ x-y := by
  have v := Int.dvd_trans (Int.natCast_dvd_natCast.mpr le) a
  rw [show x-y=(z-y)-(z-x) by omega]
  exact Int.dvd_sub b v

theorem decode_base {F : Frame} {i : Cell} {x : Nat} {u : Int}
    (h : (9:Int) ∣ ((F.tag i:Int)+9*x)-u) : (F.tag i:Int) = u%9 := by
  have s := F.small i
  omega

theorem digit_of_dvd {p k x : Nat} {u : Int} (div : ((p^k:Nat):Int) ∣ (x:Int)-u) :
    Digit p k u x := by rw [Digit,matchAt,decide_eq_true_eq];exact agree div

theorem ternary_of_dvd {F : Frame} {a x : Nat} {i : Cell} {u : Int}
    (h : ((3^a:Nat):Int) ∣ (F.tag i:Int)+9*x-u) : Tern F i x u a := by
  match a with
  | 0 => trivial
  | 1 =>
    change (3:Int) ∣ _ at h
    exact (F.parent i u (by omega)).symm
  | 2 =>
    change (9:Int) ∣ _ at h
    exact (F.decode i u (by omega)).symm
  | k+3 =>
    have eq : ((3^(k+3):Nat):Int) = 9*((3^(k+1):Nat):Int) := by
      rw [show k+3=2+(k+1) by omega,Nat.pow_add,Int.natCast_mul];rfl
    rw [eq] at h
    have a := decode_base (F:=F) (i:=i) (x:=x) (u:=u)
      (Int.dvd_trans (Int.dvd_mul_right _ _) h)
    have q := Int.emod_add_mul_ediv u 9
    refine ⟨(F.decode i u (by omega)).symm,digit_of_dvd ?_⟩
    rw [show (F.tag i:Int)+9*x-u=9*((x:Int)-u/9) by omega] at h
    exact Int.dvd_of_mul_dvd_mul_left (by decide : (9:Int)≠0) h

theorem detach_pair {F : Frame} {M x y : Nat} {i : Cell} {z : Int} {P : Marks} {a j : Nat}
    (d : CRT F M i x y z) (l : a ≤ M+2) (t : j ≤ M)
    (h : Hit z (entry P a j)) :
    ((3^a:Nat):Int) ∣ (F.tag i:Int)+9*x-(P a j) ∧ Digit 5 j (P a j) y := by
  change ((3^a*5^j:Nat):Int) ∣ z-P a j at h
  exact ⟨move_div (Nat.pow_dvd_pow _ l) d.1
      (Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_right _ _)) h),
    digit_of_dvd (move_div (Nat.pow_dvd_pow _ t) d.2
      (Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_left _ _)) h))⟩

theorem cross_of_hit {F : Frame} {M x y : Nat} {i : Cell} {z : Int} {P : Marks} {a j : Nat}
    (d : CRT F M i x y z) (l : a ≤ M+2) (t : j ≤ M)
    (h : Hit z (entry P a j)) :
    Cross F P i x y a j := by
  obtain ⟨b,r⟩ := detach_pair d l t h
  exact ⟨ternary_of_dvd b,r⟩

#print axioms cross_of_hit
end Seven.Five
