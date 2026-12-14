import Prior
namespace Seven.Grid
open Tower Convex Mix Pieces Prices
set_option maxHeartbeats 1800000

structure Enclosed (A : Nat) (u : Nat → Nat) (R : Price) : Prop where
  cubes : Cubes A (line R)
  upper : ∀ n, 1 ≤ n → (S:Rat)*line R n ≤ (u n:Rat)

theorem deposit {s : Phase} {b H B A : Nat}
    (a : Tracks b H thick s) (t : cubeTest thick s.hi A = true)
    (cap : query thick s.hi 1 ≤ B) :
    ∃ R, Portfolio b H B (clipped s) R ∧
      Enclosed A (over thick s (costs (clipped s) 25)) R := by
  obtain ⟨F,v,k,y,l,_⟩ := a
  have x : Kept (clipped s) F := kept_clipped k 25
  obtain ⟨G,R,g,r,rfl⟩ := unpack x
  have ok : ∀ u ∈ clipped s, u.size ≤ 25 := by
    intro u h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    simp [clipTo]
  have m : line G 1 = 0 := by rw [g.line,costs_one]
  refine ⟨residue R,⟨residue_real r,G,g,?_⟩,⟨?_,fun _ h => over_residual y l g ok h⟩⟩
  · apply v.more
    intro n ones
    have z := scaled_le (n:=B) (Rat.le_trans (y.query_bound 1) (Rat.natCast_le_natCast.mpr cap))
    have eq : padCounts n=n := funext fun d => Nat.max_eq_right (ones d)
    change line G 1 + line R 1 ≤ _ at z
    rw [m,Rat.zero_add,line] at z
    unfold put total fixed residue
    rw [eq];grind only
  intro n h
  have z := cubic_grid y t (by decide) n h
  have eq : padCounts (flat n)=flat n := funext fun _ => Nat.max_eq_right h
  apply Rat.le_trans _ z
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt pos)
  have e := real_nn r (flat 1)
  have d := real_nn g.real (flat n)
  simp only [line,residue,total,eq];grind only

theorem stage_eq {s : Phase} {x : Option Phase} (h : stageTest s x = true) :
    x = some s := by
  cases x with
  | none => contradiction
  | some y =>
    cases s;cases y
    simp only [stageTest,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl,rfl⟩,rfl⟩;rfl

attribute [local irreducible] inputs stage cube0 list17 firstSum send17

theorem starting {H : Nat} (big : 32 ≤ H) (checked : Checked 211 thick caps)
    (supp : lines thick caps = true) (got : stageTest stage inputs = true)
    (start : startTest = true) (ok : replaces 45 (clipped stage) list17 send17 = true) :
    ∃ R, Portfolio (210*11*13) H firstSum list17 R ∧ Enclosed cube0 residual0 R := by
  rw [startTest,Bool.and_eq_true,decide_eq_true_eq] at start
  obtain ⟨R,p,e⟩ := deposit (result_ok checked supp (stage_eq got) big) start.1 start.2
  exact ⟨R,Prices.replace p ok,e⟩

#print axioms starting
end Seven.Grid
