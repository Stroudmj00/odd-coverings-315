import LowUpdate

/-! A stored price is a finite convex combination of the same scalar
table on labels. Different prices need not use disjoint sets of labels. -/
namespace Seven.Pieces
open Tower Convex Mix
set_option maxHeartbeats 1200000

def total (F G : Price) : Price := fun n => F n + G n
def across (f : Table) (w : Law Nat) : Price := fun n => mean (fun d => f (n d)) w
def line (F : Price) : Table := fun m => F (flat m)
def Realized (F : Price) := ∃ xs, lead xs = F

theorem assoc (F G H : Price) : total (total F G) H = total F (total G H) := by
  funext n;exact Rat.add_assoc _ _ _

theorem comm (F G : Price) : total F G = total G F := by funext n;exact Rat.add_comm _ _

theorem across_sum (f g : Table) (w : Law Nat) :
    across (fun i => f i+g i) w = total (across f w) (across g w) := by
  funext n;exact mean_add w (fun d => f (n d)) (fun d => g (n d))

theorem across_flat (f : Table) (w : Law Nat) : line (across f w) = f := by
  funext i;exact const_mean w (f i)

theorem Realized.sum {F G : Price} (f : Realized F) (g : Realized G) :
    Realized (total F G) := by
  obtain ⟨xs,rfl⟩ := f
  obtain ⟨ys,rfl⟩ := g
  exact ⟨xs++ys,funext (fun n => cost_cat n xs ys)⟩

theorem Realized.line_vex {F : Price} (f : Realized F) : Vex (line F) := by
  obtain ⟨xs,rfl⟩ := f
  exact diag_vex xs

theorem across_real {f : Table} (v : Vex f) (w : Law Nat) : Realized (across f w) := by
  obtain ⟨xs,b⟩ := sampled w v
  exact ⟨xs,funext b⟩

inductive Packed : List Table → Price → Prop
  | nil {R : Price} (ok : Realized R) : Packed [] R
  | cons {f : Table} {fs : List Table} {R : Price} (w : Law Nat) (vex : Vex f)
      (rest : Packed fs R) : Packed (f::fs) (total (across f w) R)

variable {F G : Price} {fs gs : List Table} {f g : Table}

theorem Packed.real (h : Packed fs F) : Realized F := by
  induction h with
  | nil u => exact u
  | cons w v _ ih => exact (across_real v w).sum ih

theorem Packed.vex (h : Packed fs F) (i : f ∈ fs) : Vex f := by
  induction h with
  | nil => contradiction
  | cons _ v _ ih =>
    rcases List.mem_cons.mp i with rfl|t
    · exact v
    exact ih t

theorem Packed.more (h : Packed fs F) (g : Realized G) : Packed fs (total F G) := by
  induction h with
  | nil u => exact .nil (u.sum g)
  | cons w v _ ih => rw [assoc];exact .cons w v ih

theorem Packed.cat (a : Packed fs F) (b : Packed gs G) : Packed (fs++gs) (total F G) := by
  induction a with
  | nil u => rw [List.nil_append,comm];exact b.more u
  | cons w v _ ih => rw [List.cons_append,assoc];exact .cons w v ih

theorem single (w : Law Nat) (h : Vex f) : Packed [f] (across f w) := by
  let R := lead []
  have z : across f w = total (across f w) R := by
    funext n
    exact (Rat.add_zero _).symm
  rw [z]; exact .cons w h (.nil ⟨[],rfl⟩)

theorem Packed.perm (h : Packed fs F) (e : fs.Perm gs) : Packed gs F := by
  induction e generalizing F with
  | nil => exact h
  | cons _ _ ih =>
    cases h with
    | cons w v rest => exact .cons w v (ih rest)
  | swap a b r =>
    cases h with
    | cons w v q =>
      cases q with
      | cons y u s =>
        rw [←assoc,comm (across _ w),assoc]
        exact .cons y u (.cons w v s)
  | trans _ _ l r => exact r (l h)

theorem Packed.take (h : Packed fs F) (k : Nat) : Packed (fs.take k) F := by
  induction h generalizing k with
  | nil r => simp only [List.take_nil];exact .nil r
  | cons w v rest ih =>
    cases k with
    | zero => exact .nil ((across_real v w).sum rest.real)
    | succ k => exact .cons w v (ih k)

theorem Packed.shrink (h : Packed (f::fs) F) (v : Vex g)
    (rem : Vex (fun m => f m-g m)) : Packed (g::fs) F := by
  cases h with
  | cons w _ rest =>
    have eq : across f w = total (across g w) (across (fun m => f m-g m) w) := by
      rw [←across_sum];congr 1;funext m;grind only
    rw [eq,assoc,comm (across (fun m => f m-g m) w)]
    exact .cons w v (rest.more (across_real rem w))

def allCost : List Table → Table
  | [] => fun _ => 0
  | f::fs => fun m => f m + allCost fs m

theorem Packed.split (h : Packed fs F) :
    ∃ R G, Realized R ∧ Packed fs G ∧ F = total G R ∧ line G = allCost fs := by
  induction h with
  | nil r =>
    refine ⟨_,lead [],r,.nil ⟨[],rfl⟩,?_,rfl⟩
    funext n;exact (Rat.zero_add _).symm
  | cons w v _ ih =>
    obtain ⟨R,G,k,q,e,d⟩ := ih
    refine ⟨R,_,k,.cons w v q,by rw [assoc,e],?_⟩
    funext m
    change line (across _ w) m + line G m = _
    rw [across_flat,d,allCost]

#print axioms Packed.split
end Seven.Pieces
