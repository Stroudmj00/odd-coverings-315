import Flow
namespace Seven.Prices
open Convex Tower Mix Grid Pieces
set_option maxHeartbeats 1400000

abbrev Allocation := List (Split × Law Nat)

def emitted (j : Nat) (vs : List Vec) : Allocation → Price
  | [] => zero
  | (e,w)::a => total (across (rates (scatter e j vs)) w) (emitted j vs a)

def target (j : Nat) (v : Vec) : Allocation → Price
  | [] => zero
  | (e,w)::a => fun n => scaled (assigned j e)*across (fare v) w n + target j v a n

theorem emitted_nil (j : Nat) (a : Allocation) (n : Counts) :
    emitted j [] a n = 0 := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    cases c
    simp only [emitted,scatter,total,across,rates,const_mean,ih,Rat.add_zero]

theorem rate_scatter (e : Split) (j : Nat) (v : Vec) (vs : List Vec) :
    rates (scatter e j (v::vs)) =
      fun i => scaled (assigned j e)*fare v i + rates (scatter e (j+1) vs) i := by
  rw [scatter]
  split
  · next h => rw [h,scaled_zero];funext;grind only
  rfl

theorem split_emitted (j : Nat) (v : Vec) (vs : List Vec) (a : Allocation) (n : Counts) :
    emitted j (v::vs) a n = target j v a n + emitted (j+1) vs a n := by
  induction a with
  | nil => exact (Rat.zero_add _).symm
  | cons c a ih =>
    cases c
    simp only [emitted,total,target,across,rate_scatter,mean_add,left,ih]
    grind only

theorem mix_inputs {a b : Rat} (x y : Law Nat) (ha : 0 ≤ a) (hb : 0 ≤ b) (f : Table) :
    ∃ w : Law Nat, ∀ n, (a+b)*across f w n = a*across f x n + b*across f y n := by
  by_cases z : a+b=0
  · refine ⟨x,fun n => ?_⟩
    have h : a=0 := by grind only
    have g : b=0 := by grind only
    rw [h,g];grind only
  have posab : 0 < a+b := by grind only
  let c := (a+b)⁻¹
  have q := Rat.le_of_lt (Rat.inv_pos.mpr posab)
  have e : c*(a+b)=1 := Rat.inv_mul_cancel _ z
  refine ⟨.mix (c*a) (c*b) (Rat.mul_nonneg q ha) (Rat.mul_nonneg q hb)
    (by rw [←Rat.mul_add,e]) x y,fun n => ?_⟩
  rw [across,mean,across,across,show ∀ a b c x y : Rat,
    (a+b)*(c*a*x + c*b*y)=c*(a+b)*(a*x+b*y) from fun _ _ _ _ _ => by grind only,e,Rat.one_mul]

theorem collect (a : Allocation) (j : Nat) (v : Vec) :
    ∃ w, ∀ n, target j v a n = scaled (incoming j (a.map Prod.fst))*across (fare v) w n := by
  induction a with
  | nil => exact ⟨.point 2,fun n => by simp only [target,zero,List.map_nil,incoming,scaled_zero,Rat.zero_mul]⟩
  | cons c a ih =>
    obtain ⟨e,x⟩ := c
    obtain ⟨y,h⟩ := ih
    obtain ⟨w,b⟩ := mix_inputs x y (scaled_nonneg (assigned j e))
      (scaled_nonneg (incoming j (a.map Prod.fst))) (fare v)
    refine ⟨w,fun n => ?_⟩
    simp only [target,List.map_cons,incoming,scaled_add,b,h]

theorem gather_all {vs : List Vec} (a : Allocation) (j : Nat)
    (ok : ∀ k, j ≤ k → k < j+vs.length → incoming k (a.map Prod.fst) ≤ S) :
    ∃ G, Exact vs G ∧ ∀ n, emitted j vs a n ≤ G n := by
  induction vs generalizing j with
  | nil => exact ⟨_,.nil,fun n => by rw [emitted_nil];exact Rat.le_refl⟩
  | cons v vs ih =>
    have s := ok j (Nat.le_refl _) (by simp)
    have y : scaled (incoming j (a.map Prod.fst)) ≤ 1 := by
      apply Rat.le_of_mul_le_mul_left _ pos
      rw [scale_eq,Rat.mul_one];exact Rat.natCast_le_natCast.mpr s
    obtain ⟨w,b⟩ := collect a j v
    obtain ⟨G,e,l⟩ := ih (j+1) (fun k u t => ok k (by omega) (by simp;omega))
    refine ⟨_,.cons w e,fun n => ?_⟩
    have r := Rat.mul_le_mul_of_nonneg_right y (real_nn (across_real (fare_vex v) w) n)
    rw [split_emitted,b,total]
    have h := l n;grind only

theorem route {N : Nat} {us vs : List Vec} {es : Graph} {F : Price}
    (h : ∀ v ∈ vs, v.size ≤ N) (f : Exact us F) (test : sendTest N vs us es = true) :
    ∃ a : Allocation, a.map Prod.fst = es ∧ ∀ n, F n ≤ emitted 0 vs a n := by
  induction f generalizing es with
  | nil =>
    cases es with
    | nil => exact ⟨[],rfl,fun _ => Rat.le_refl⟩
    | cons => contradiction
  | @cons u us F w _ ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      simp only [sendTest,Bool.and_eq_true] at test
      obtain ⟨a,rfl,b⟩ := ih test.2
      refine ⟨(e,w)::a,rfl,fun n => ?_⟩
      have k := mean_le (x:=w) (f:=fun d => fare u (n d))
        (g:=fun d => rates (scatter e 0 vs) (n d)) (fun _ => row_valid (scatter_small h e 0) test.1 _)
      exact Rat.le_trans (Rat.add_le_add_right.mpr k) (Rat.add_le_add_left.mpr (b n))

theorem dominate {N : Nat} {us vs : List Vec} {es : Graph} {F : Price}
    (f : Exact us F) (test : replaces N us vs es = true) : ∃ G, Exact vs G ∧ ∀ n, F n ≤ G n := by
  simp only [replaces,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at test
  obtain ⟨a,rfl,b⟩ := route test.1.1 f test.2
  obtain ⟨G,g,x⟩ := gather_all (vs:=vs) a 0 (fun k _ h => test.1.2 k (by omega))
  exact ⟨G,g,fun n => Rat.le_trans (b n) (x n)⟩

#print axioms dominate
end Seven.Prices
