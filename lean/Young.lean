import SupportGrid

/-! Assigning mixed increments at integer heights. All tables here
are indexed by the actual count. The positive count floor is one. -/
namespace Seven.Convex
open Mix
set_option maxHeartbeats 1200000

def stairs (g : Table) : Table
  | 0 => 0
  | i+1 => stairs g i + if i = 0 then 0 else g i

@[simp] theorem prefix_one (g : Table) : stairs g 1 = 0 := by
  simp only [stairs,if_true,Rat.add_zero]

theorem increment_prefix (g : Table) {i : Nat} (hi : 1 ≤ i) :
    stairs g (i+1) = stairs g i + g i := by
  rw [stairs,if_neg (by omega : i ≠ 0)]

theorem prefix_delta (g : Table) {i : Nat} (hi : 1 ≤ i) :
    delta (stairs g) i = g i := by
  rw [delta,increment_prefix _ hi];grind only

theorem uniq {f g : Table} (hi : f 1=g 1) (step : ∀ m, 1 ≤ m → delta f m=delta g m)
    (n : Nat) (hn : 1 ≤ n) : f n = g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n=0
    · rw [z]; exact hi
    have a := ih (by omega)
    have b := step n (by omega)
    unfold delta at b;grind only

theorem from_deltas {g : Table} (init : 0 ≤ g 1) (z : g 0=g 1)
    (steps : ∀ m, 1 ≤ m → 0 ≤ delta g m)
    (bend : ∀ m, 1 ≤ m → delta g m ≤ delta g (m+1)) : Vex g := by
  intro N
  refine ⟨by rw [z]; exact init,?_,?_⟩
  · intro m _
    cases m with
    | zero => unfold delta; grind only
    | succ m => exact steps _ (by omega)
  · intro m _
    cases m with
    | zero =>
      have h := steps 1 (by decide)
      unfold delta at *; grind only
    | succ m => exact bend _ (by omega)

def pay (q d : Table) := stairs (fun m => q m * delta d m)

def transfer (q d : Table) (i : Nat) :=
  q (max 1 i)*d (max 1 i) - pay q d (max 1 i)

theorem pay_step (q d : Table) {i : Nat} (hi : 1 ≤ i) :
    delta (pay q d) i = q i * delta d i := prefix_delta _ hi

theorem transferred (q d : Table) {i : Nat} (hi : 1 ≤ i) :
    transfer q d i = q i*d i - pay q d i := by rw [transfer,Nat.max_eq_right hi]

theorem transfer_step (q d : Table) {i : Nat} (hi : 1 ≤ i) :
    delta (transfer q d) i = delta q i * d (i+1) := by
  have a := pay_step q d hi
  rw [delta,transferred _ _ (by omega),transferred _ _ hi]
  unfold delta at *; grind only

def Rising (g : Table) := ∀ i, 1 ≤ i → 0 ≤ delta g i

theorem Rising.mono {g : Table} (h : Rising g) {i j : Nat} (lo : 1 ≤ i) (le : i ≤ j) :
    g i ≤ g j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e];exact Rat.le_refl
    have a := ih (by omega)
    have b := h j (by omega)
    unfold delta at b; grind only

/-- Discrete Young inequality. The mixed count and pure count can be
different. The charged sum is exact whenever the counts agree. -/
theorem young {q d : Table} (qt : Rising q) (dd : Rising d)
    {i n : Nat} (hi : 1 ≤ i) (hn : 1 ≤ n) :
    q i*d n ≤ pay q d n + transfer q d i := by
  rcases Nat.le_total i n with le|le
  · induction n with
    | zero => omega
    | succ n ih =>
      by_cases e : i=n+1
      · rw [e,transferred _ _ hn];grind only
      have a := ih (by omega) (by omega)
      have b := Rat.mul_le_mul_of_nonneg_right (qt.mono hi (show i ≤ n by omega)) (dd n (by omega))
      have c := pay_step q d (show 1 ≤ n by omega)
      unfold delta at *; grind only
  · induction i with
    | zero => omega
    | succ i ih =>
      by_cases e : n=i+1
      · rw [e,transferred _ _ hi];grind only
      have a := ih (by omega) (by omega)
      have b := Rat.mul_le_mul_of_nonneg_left (dd.mono hn le) (qt i (by omega))
      have c := transfer_step q d (show 1 ≤ i by omega)
      unfold delta at *; grind only

theorem pay_add (q f g : Table) (m : Nat) :
    pay q (fun i => f i+g i) m = pay q f m + pay q g m := by
  induction m with
  | zero => change 0 = 0+0;grind only
  | succ m ih =>
    by_cases e : m=0
    · subst m; simp only [pay,stairs,if_true,Rat.add_zero]
    have z := pay_step q (fun i => f i+g i) (show 1 ≤ m by omega)
    have a := pay_step q f (show 1 ≤ m by omega)
    have b := pay_step q g (show 1 ≤ m by omega)
    unfold delta at *;grind only

theorem pay_mul (q f : Table) (c : Rat) (m : Nat) :
    pay q (fun i => c*f i) m = c*pay q f m := by
  induction m with
  | zero => change 0 = c*0;grind only
  | succ m ih =>
    by_cases e : m=0
    · subst m; simp only [pay,stairs,if_true,Rat.add_zero,Rat.mul_zero]
    have z := pay_step q (fun i => c*f i) (show 1 ≤ m by omega)
    have a := pay_step q f (show 1 ≤ m by omega)
    unfold delta at *;grind only

theorem pay_mean {α : Type} (x : Law α) (q : Table) (g : α → Table) (m : Nat) :
    pay q (fun i => mean (fun a => g a i) x) m = mean (fun a => pay q (g a) m) x := by
  induction x with
  | point => rfl
  | mix s t _ _ _ _ _ l r =>
    simp only [mean,pay_add,pay_mul,l,r]

theorem transfer_add (q f g : Table) (m : Nat) :
    transfer q (fun i => f i+g i) m = transfer q f m + transfer q g m := by
  simp only [transfer,pay_add];grind only

theorem transfer_mean {α : Type} (x : Law α) (q : Table) (g : α → Table) (m : Nat) :
    transfer q (fun i => mean (fun a => g a i) x) m = mean (fun a => transfer q (g a) m) x := by
  simp only [transfer,pay_mean,mean_sub,left]

#print axioms young
end Seven.Convex
