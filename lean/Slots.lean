import Bridge

/-! Distinct integer moduli imply that any one exterior label has at
most one mark in each low slot. Every slot is a divisor of the same
power of 15. Smooth deletions and marks are separated exactly. -/
namespace Seven.Slots

def distinct (R : System) := (R.map Prod.fst).Nodup
def marked (q : Nat) (R : System) := distinct R ∧ ∀ r ∈ R, r.1 ∣ q
def smooth (q : Nat) (R : System) := marked q R ∧ ∀ r ∈ R, 1 < r.1

def eraseRows (C : System) := C.filter (fun r => decide (r.1 ∣ stride C))
def atLabel (C : System) (v : Nat) :=
  (C.filter fun r => high (stride C) r.1 == v).map
    (fun r => (low (stride C) r.1,r.2))

def hits (R : System) (i : Int) := R.countP (fun r => decide ((r.1:Int) ∣ i-r.2))

theorem erase_ok {C : System} (v : Valid C) : smooth (stride C) (eraseRows C) := by
  refine ⟨⟨?_,fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2⟩,
    fun _ hr => (v.2 _ (List.mem_filter.mp hr).1).1⟩
  have e := v.1
  unfold distinct List.Nodup
  unfold List.Nodup at e
  rw [List.pairwise_map] at e ⊢
  exact e.filter _

theorem survive {C : System} (i : Int) :
    Survives C i ↔ ∀ r ∈ eraseRows C, ¬ Hit i r := by
  simp [Survives,eraseRows]

theorem unique_mark {C : System} (ok : Valid C) (v : Nat) :
    marked (stride C) (atLabel C v) := by
  constructor
  · have nd := ok.1
    unfold distinct List.Nodup
    unfold List.Nodup at nd
    rw [List.pairwise_map] at nd
    rw [atLabel,List.pairwise_map,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (nd.filter (fun r => high (stride C) r.1 == v))
    intro r s hr hs ne eq
    have a := beq_iff_eq.mp (List.mem_filter.mp hr).2
    have b := beq_iff_eq.mp (List.mem_filter.mp hs).2
    change low (stride C) r.1 = low (stride C) s.1 at eq
    have x := mul_parts (stride C) r.1
    have y := mul_parts (stride C) s.1
    rw [eq,a] at x
    rw [b] at y
    exact ne (x.symm.trans y)
  · intro r hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    exact Nat.gcd_dvd_right _ _

theorem mark_hits {C : System} (ok : Valid C) (i : Int) {v : Nat} (big : 1 < v) :
    marks C i v = hits (atLabel C v) i := by
  classical
  unfold marks activeRows hits atLabel
  rw [List.countP_filter,List.countP_map,List.countP_filter]
  apply List.countP_congr
  intro r hr
  simp only [Bool.and_eq_true,beq_iff_eq,Function.comp_apply,decide_eq_true_eq,Active]
  have ne (e : high (stride C) r.1 = v) : ¬ r.1 ∣ stride C := by
    intro d
    have pos := (ok.2 r hr).1
    rw [high,low,Nat.gcd_eq_left d,Nat.div_self (by omega)] at e
    omega
  constructor
  · rintro ⟨a,_,b⟩
    exact ⟨b,a⟩
  · rintro ⟨b,a⟩
    exact ⟨a,ne a,b⟩

#print axioms unique_mark
#print axioms mark_hits
end Seven.Slots
