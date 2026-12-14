import Plans
import Payment

namespace Seven.Prices
open Tower Convex Mix Grid Pieces
set_option maxHeartbeats 2000000

theorem lam_tail {p i q f : Nat} (hp : 1 < p) (hi : i ≤ p-1)
    (test : q*(p*(p-1-i)) ≤ q*(p-1) + f*p*(p-1)) :
    scaled q * (beta p i-(p:Rat)⁻¹) ≤ scaled f := by
  have u := Rat.natCast_pos.mpr (by omega : 0 < p)
  have w := Rat.natCast_pos.mpr (by omega : 0 < p-1)
  have e : (p:Rat)*(p:Rat)⁻¹=1 := Rat.mul_inv_cancel _ (by grind only)
  have t := Rat.natCast_le_natCast.mpr test
  rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_mul,
    Rat.natCast_mul,←scale_eq q,←scale_eq f,←beta_mul hp hi] at t
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos pos (Rat.mul_pos u w))
  rw [show ∀ x y z a b v : Rat, x*(y*z)*(a*(b-v)) = x*a*(y*(z*b)) - x*a*z*(y*v)
    from fun _ _ _ _ _ _ => by grind only,e]
  grind only

theorem read_terms {c : Terms} (test : termsOK c = true) : Regular c := by
  simp only [termsOK,Bool.and_eq_true,prime_iff,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at test
  obtain ⟨⟨pr,m⟩,ok⟩ := test
  constructor
  · exact pr
  · exact m
  · intro i l h
    cases i with
    | zero => omega
    | succ i => exact scaled_mono ((ok i (by omega)).2.1 h)
  · intro i l h
    cases i with
    | zero => omega
    | succ i => exact scaled_mono (ok i (by omega)).1
  intro i l h
  cases i with
  | zero => omega
  | succ i => exact lam_tail pr.1 h (ok i (by omega)).2.2

theorem scaled_fare (u : Vec) (i : Nat) : scaled (valN u i) = fare u i := by
  apply Rat.le_antisymm
  · apply Rat.le_of_mul_le_mul_left _ pos
    rw [scale_eq,val_eq];exact Rat.le_refl
  exact scaled_le (by rw [val_eq];exact Rat.le_refl)

theorem scaled_S : scaled S = 1 := by
  rw [scaled,Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt pos)]

def ticket (c : Terms) (u : Vec) : Table := fun i => scaled c.base + fare u i

theorem ticket_value {c : Terms} {B : Nat} {bs : List Menu} {u : Vec}
    (r : Regular c) (a : balance c B bs u = true) {i : Nat} (l : 1 ≤ i) (h : i ≤ c.L) :
    1+scaled (totalPay i bs) ≤ ticket c u i + lam c i * beta c.p i * (1-scaled B) := by
  simp only [balance,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at a
  have t := a.2 (i-1) (by omega)
  rw [Nat.sub_add_cancel l] at t
  have trans : scaled (S-B)=1-scaled B := by
    have e := scaled_add (S-B) B
    rw [Nat.sub_add_cancel a.1.1,scaled_S] at e;grind only
  rw [ticket,←scaled_fare,←scaled_add,←trans,←scaled_S,←scaled_add,lam]
  apply Rat.le_of_mul_le_mul_left _ pos
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr
    (Nat.mul_pos (by decide : 0 < S) (by omega : 0 < c.L)))
  rw [scale_eq,Rat.mul_add (S:Rat),scale_eq,Rat.mul_add,
    show c.L=c.p-1 by rfl,beta_eq r.prime.1 h,←Rat.natCast_mul,←Rat.natCast_mul,
    ←Rat.natCast_add]
  rw [Nat.mul_comm (S*(c.p-1)),Nat.mul_comm (S*(c.p-1)),←Nat.mul_assoc,←Nat.mul_assoc]
  exact Rat.natCast_le_natCast.mpr t

theorem spill_ok {c : Terms} (r : Regular c) {s a : Nat}
    (h : c.last*s ≤ S*c.L*c.p^3*a) : spillRate c * scaled s ≤ scaled a := by
  have y := r.prime.1
  have z : 0 < c.L := by unfold Terms.L;omega
  have e := Rat.mul_inv_cancel (c.L:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr z))
  have f := powW_cancel r.pos 3
  apply Rat.le_of_mul_le_mul_left _ pos
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr
    (Nat.mul_pos (Nat.mul_pos (by decide : 0 < S) z) (Nat.pow_pos (n:=3) r.pos)))
  rw [scale_eq,←Rat.natCast_mul]
  apply Rat.le_trans _ (Rat.natCast_le_natCast.mpr h)
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_mul,←scale_eq c.last,←scale_eq s,
    spillRate,maximum]
  rw [show ∀ x y z u v a b : Rat, x*y*z*(x*(u*(a*b)*v)) = y*b*(z*a)*((x*u)*(x*v))
    from fun _ _ _ _ _ _ _ => by grind only,e,f,Rat.one_mul,Rat.one_mul]
  exact Rat.le_refl

theorem win_many {c : Terms} (r : Regular c) {H : Nat} (legs : 3 ≤ H+1)
    (h : c.K ≤ H) {us : List Vec} {bs : List Menu} {F : Price} (d : Exact us F)
    (test : tests c us bs = true) :
    ∃ G T, Exact (bs.flatMap Menu.out) G ∧ Realized T ∧
    (∀ m : Nat, line T m ≤ spillRate c * scaled (sumRate us) * (m:Rat)) ∧
    Wins c r.pos H F (total G T) (fun i => scaled (totalPay i bs)) := by
  induction d generalizing bs with
  | nil =>
    cases bs with
    | cons b bs => contradiction
    | nil =>
      refine ⟨zero,zero,.nil,⟨[],rfl⟩,?_,?_⟩
      · intro m;rw [sumRate,scaled_zero,Rat.mul_zero,Rat.zero_mul];exact Rat.le_refl
      intro n _ i _ _
      have eq : pathAt c.p n zero = fun _ => 0 := rfl
      simp only [rise,eq,const_mean,totalPay,scaled_zero,total,zero];grind only
  | @cons u us F w a ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      rw [tests,Bool.and_eq_true] at test
      obtain ⟨G,T,g,t,s,v⟩ := ih test.2
      refine ⟨_,_,(exact_series c.p b w 4).cat g,(extra_real r H u w).sum t,?_,?_⟩
      · intro m
        change line (extra c H u w) m + line T m ≤ _
        rw [sumRate,scaled_add]
        have a₁ := extra_upper r H u w m
        have a₂ := s m
        grind only
      have e := add_wins (single_win r legs h test.1 w) v
      intro n ones i l y
      have z := e n ones i l y
      change _ ≤ total (total (seriesOut c.p b w) G) (total (extra c H u w) T) n +
        scaled (atN b.profit i + totalPay i bs)
      rw [scaled_add]
      simp only [total] at z ⊢;grind only

#print axioms win_many
end Seven.Prices
