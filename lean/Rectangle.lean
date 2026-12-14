import Frame

namespace Seven.Five
open Convex Mix Prices Tower Slots
set_option maxHeartbeats 1500000

def width (h : Nat) := 15^h+20

theorem prime3 : Prime 3 := by
  refine ⟨by decide,?_⟩
  intro d h
  have t : ∀ i : Fin 4, i.val ∣ 3 → i.val = 1 ∨ i.val = 3 := by decide
  have := Nat.le_of_dvd (by decide : 0 < 3) h
  exact t ⟨d,by omega⟩ h

theorem factors {d h : Nat} (hd : d ∣ 15^h) :
    ∃ a j : Nat, a ≤ width h ∧ j ≤ width h ∧ d = 3^a*5^j := by
  have pos := Nat.pow_pos (n:=h) (by decide : 0 < 15)
  have le := Nat.le_of_dvd pos hd
  have p := Nat.pos_of_dvd_of_pos hd pos
  obtain ⟨a,e,l,r,c⟩ := factor prime3 d p
  have de : e ∣ d := by rw [r];exact Nat.dvd_mul_left _ _
  obtain ⟨j,u,k,s,b⟩ := factor prime5 e (Nat.pos_of_dvd_of_pos de p)
  have ue : u ∣ e := by rw [s];exact Nat.dvd_mul_left _ _
  have q : u.Coprime 15 := Nat.coprime_mul_iff_right.mpr
    (show u.Coprime 3 ∧ u.Coprime 5 from ⟨Nat.Coprime.coprime_dvd_left ue c,b⟩)
  have z := (q.pow_right h).eq_one_of_dvd (Nat.dvd_trans ue (Nat.dvd_trans de hd))
  have := Nat.le_of_dvd p de
  refine ⟨a,j,by unfold width;omega,by unfold width;omega,?_⟩
  rw [r,s,z,Nat.mul_one]

noncomputable def atMod (D : System) (m : Nat) : Int := by
  classical
  exact if t : ∃ r ∈ D, r.1=m then (Classical.choose t).2 else 0

noncomputable def marksOf (D : System) : Marks := fun a j => atMod D (3^a*5^j)

theorem atMod_get {D : System} (nd : Slots.distinct D) {r : Row} (h : r ∈ D) :
    atMod D r.1 = r.2 := by
  have e : ∃ s ∈ D, s.1=r.1 := ⟨r,h,rfl⟩
  rw [atMod,dif_pos e]
  exact congrArg Prod.snd (Branches.uniq nd (Classical.choose_spec e).1 h (Classical.choose_spec e).2)

def entry (P : Marks) (a j : Nat) : Row := (3^a*5^j,P a j)

theorem complete {D : System} {h : Nat} (d : Slots.marked (15^h) D)
    {r : Row} (mem : r ∈ D) :
    ∃ a j, a ≤ width h ∧ j ≤ width h ∧ r = entry (marksOf D) a j := by
  obtain ⟨a,j,b,c,e⟩ := factors (d.2 _ mem)
  refine ⟨a,j,b,c,Prod.ext e ?_⟩
  change r.2 = atMod D (3^a*5^j)
  rw [←e,atMod_get d.1 mem]

def scan (f : Nat → System) : Nat → System
  | 0 => []
  | n+1 => scan f n ++ f n

theorem scan_size (f : Nat → System) (n : Nat) :
    (scan f n).length = count (fun i => (f i).length) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scan,List.length_append,ih,count]

theorem scan_in {f : Nat → System} {i n : Nat} (lt : i < n) {r : Row} (h : r ∈ f i) :
    r ∈ scan f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan,List.mem_append]
    by_cases e : i=n
    · subst i;exact Or.inr h
    exact Or.inl (ih (by omega))

#print axioms complete
end Seven.Five
