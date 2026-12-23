import ThreePhases
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A fixed-period obstruction to the proposed rank-over-period estimate

Theorem `family` computes the exact minimum rank threshold on 5(m+2) points.
Theorem `gap` excludes every additive linear error, even at rank and period 3.
-/
namespace PeriodRanks.Serial

open CycleFold Gate Finset

variable {m : Nat}

def rank (m : Nat) (w : List Bool) : Nat :=
  (univ.image (fun x : Point m ↦ walk x w)).card

def slot : Gate → Nat
  | core => 0
  | one _ => 1
  | two _ => 2

theorem next_slot (g : Gate) (a : Bool) :
    slot (next g a) = (slot g + 1) % 3 := by cases g <;> simp [slot, next]

theorem slot_bound (g : Gate) : slot g < 3 := by cases g <;> decide +revert

theorem walk_slot (x : Point m) (w : List Bool) :
    slot (walk x w).1 = (slot x.1 + w.length) % 3 := by
  induction w generalizing x with
  | nil => exact (Nat.mod_eq_of_lt (slot_bound x.1)).symm
  | cons a w ih =>
    change slot (walk (action x a) w).1 = _
    rw [ih]
    simp only [action, next_slot, List.length_cons, Nat.mod_add_mod]
    congr 1
    omega

theorem same_slot (x y : Point m) (w : List Bool) (e : walk x w = walk y w) :
    slot x.1 = slot y.1 := by
  have b := congrArg (fun z : Point m ↦ slot z.1) e
  change slot (walk x w).1 = slot (walk y w).1 at b
  rw [walk_slot, walk_slot] at b
  have := slot_bound x.1
  have := slot_bound y.1
  omega

def seed (m : Nat) (w : List Bool) : Finset (Point m) :=
  {walk (core,0) w, walk (one false,0) w, walk (two false,0) w}

theorem seed_card (m : Nat) (w : List Bool) : (seed m w).card = 3 := by
  have a : walk (core,(0 : State m)) w ≠ walk (one false,0) w :=
    fun e ↦ absurd (same_slot _ _ w e) (by simp [slot])
  have b : walk (core,(0 : State m)) w ≠ walk (two false,0) w :=
    fun e ↦ absurd (same_slot _ _ w e) (by simp [slot])
  have c : walk (one false,(0 : State m)) w ≠ walk (two false,0) w :=
    fun e ↦ absurd (same_slot _ _ w e) (by simp [slot])
  simp [seed, a, b, c]

theorem seed_sub (m : Nat) (w : List Bool) :
    seed m w ⊆ univ.image (fun x : Point m ↦ walk x w) := by
  intro z hz
  simp only [seed, mem_insert, mem_singleton] at hz
  rcases hz with rfl|rfl|rfl <;> exact mem_image_of_mem _ (mem_univ _)

theorem at_least (m : Nat) (w : List Bool) : 3 ≤ rank m w :=
  (seed_card m w).symm.le.trans (card_le_card (seed_sub m w))

theorem at_most {w : List Bool} (c : rank m w ≤ 3) : solved m w := by
  have h := eq_of_subset_of_card_le (seed_sub m w) (c.trans (seed_card m w).symm.le)
  intro g hg
  refine ⟨(walk (g,(0 : State m)) w).2, ?_⟩
  intro x
  rw [←walk_data]
  have d : walk (g,x) w ∈ seed m w := h.symm ▸ mem_image_of_mem _ (mem_univ (g,x))
  simp only [seed, mem_insert, mem_singleton] at d
  rcases d with e|e|e
  all_goals
    have a := same_slot _ _ w e
    simp at hg
    rcases hg with rfl|rfl|rfl <;> simp [slot] at a
    exact congrArg Prod.snd e

def burst : Nat → List Bool
  | 0 => [false,true]
  | k+1 => [false,false,true] ++ burst k

def localAct (m k : Nat) (x : State m) :=
  CycleFold.step m (run m x (List.replicate k false)) true

theorem burst_step (k : Nat) (x : State m) :
    walk (one true,x) (burst k) = (core,localAct m k x) ∧
    walk (core,x) (burst k) = (two false,x) ∧
    walk (two false,x) (burst k) = (one true,x) := by
  induction k generalizing x with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    rw [burst, walk_cat, walk_cat, walk_cat]
    unfold localAct
    rw [List.replicate_succ]
    exact ⟨(ih (CycleFold.step m x false)).1,(ih x).2⟩

def triple (k : Nat) := burst k ++ burst k ++ burst k

def Ready (g : Gate) := g = core ∨ g = one true ∨ g = two false

theorem triple_step (g : Gate) (ok : Ready g) (k : Nat) (x : State m) :
    walk (g,x) (triple k) = (g,localAct m k x) := by
  rcases ok with rfl|rfl|rfl <;>
    simp only [triple, walk_cat, (burst_step k _).1, (burst_step k _).2.1,
      (burst_step k _).2.2]

def rounds (m : Nat) : Nat → List Bool
  | 0 => []
  | j+1 => triple (m+1) ++ rounds m j

theorem rounds_step (g : Gate) (ok : Ready g) (j : Nat) (x : State m) :
    walk (g,x) (rounds m j) = (g,run m x (repeatBlock m j)) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [rounds, walk_cat, triple_step g ok, ih, repeatBlock, run_append]
    simp [localAct, block, run]

def program (m : Nat) := [true] ++ (triple 0 ++ rounds m m)

theorem program_step (x : Point m) :
    walk x (program m) = (next x.1 true,0) := by
  have ok : Ready (next x.1 true) := by
    rcases x with ⟨g,y⟩
    cases g <;> simp [Ready, next]
  rw [program, walk_cat, walk_cat]
  change walk (walk (next x.1 true,data x.1 x.2 true) (triple 0)) (rounds m m) = _
  rw [triple_step _ ok, rounds_step _ ok]
  exact Prod.ext rfl ((word_spec m).2 _)

theorem program_rank (m : Nat) : rank m (program m) = 3 := by
  refine le_antisymm ?_ (at_least _ _)
  let C : Finset (Point m) := {(core,0),(one true,0),(two false,0)}
  have e : C.card = 3 := by simp [C]
  rw [← e]
  apply card_le_card
  intro z hz
  obtain ⟨⟨g,x⟩,_,rfl⟩ := mem_image.mp hz
  rw [program_step]
  cases g <;> simp [C,next]

theorem burst_length (k : Nat) : (burst k).length = 3*k + 2 := by
  induction k <;> simp_all [burst]; omega

theorem rounds_length (m j : Nat) : (rounds m j).length = j*(3*(3*(m+1)+2)) := by
  induction j with
  | zero => simp [rounds]
  | succ j ih => simp [rounds, ih, triple, burst_length]; ring

theorem program_length (m : Nat) : (program m).length = target m := by
  simp [program, target, triple, burst_length, rounds_length]
  ring
def spin : Nat → List Bool
  | 0 => []
  | k+1 => [true,false,false] ++ spin k

theorem spin_step (k : Nat) (x : State m) :
    walk (core,x) (spin k) = (core,run m x (List.replicate k false)) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [spin, walk_cat, List.replicate_succ]
    exact ih (CycleFold.step m x false)

theorem base_route (x y : State m) : ∃ w, walk (core,x) w = (core,y) := by
  refine ⟨spin (m+2 - x.val + y.val), ?_⟩
  rw [spin_step]
  congr 1
  apply Fin.ext
  rw [rotation, show x.val + (m+2-x.val+y.val) = y.val + (m+2) by
    have := x.isLt
    omega, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]

theorem connected (x y : Point m) : ∃ w, walk x w = y := by
  have home : ∃ v t, walk x v = (core,t) := by
    rcases x with ⟨g,t⟩
    cases g with
    | core => exact ⟨[],t,rfl⟩
    | one f => exact ⟨[false,false],_,rfl⟩
    | two f => exact ⟨[false],_,rfl⟩
  obtain ⟨u,t,h⟩ := home
  obtain ⟨v,e⟩ := base_route t y.2
  have there : ∃ w, walk (core,y.2) w = y := by
    rcases y with ⟨g,z⟩
    cases g with
    | core => exact ⟨[],rfl⟩
    | one f => exact ⟨[f],rfl⟩
    | two f => exact ⟨[f,false],by cases f <;> rfl⟩
  obtain ⟨w,a⟩ := there
  exact ⟨u ++ v ++ w, by rw [walk_cat, walk_cat, h, e, a]⟩

/-- Every closed walk has length divisible by 3, and a closed walk of length 3 exists. -/
def PeriodThree (m : Nat) :=
  (∀ (x : Point m) (w : List Bool), walk x w = x → 3 ∣ w.length) ∧
  ∃ (x : Point m) (w : List Bool), w.length = 3 ∧ walk x w = x

theorem period (m : Nat) : PeriodThree m := by
  refine ⟨?_, (core,0), [false,false,false], rfl, rfl⟩
  intro x w e
  have b := walk_slot x w
  rw [e] at b
  omega

theorem order (m : Nat) : Fintype.card (Point m) = 5*(m+2) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  have c : Fintype.card Gate = 5 := by decide
  rw [c]

def Profile (m : Nat) :=
  Fintype.card (Point m) = 5*(m+2) ∧
  (∀ x y : Point m, ∃ w, walk x w = y) ∧ PeriodThree m ∧
  (∀ w, 3 ≤ rank m w) ∧
  (∃ w, rank m w = 3 ∧ w.length = target m) ∧
  (∀ w, rank m w ≤ 3 → target m ≤ w.length)

/-- An explicit family of strongly connected, binary, rank-3 period-3 automata. -/
theorem family (m : Nat) : Profile m :=
  ⟨order m, connected, period m, at_least m, ⟨program m, program_rank m, program_length m⟩,
    fun w e ↦ solved_lower w (at_most e)⟩

/-- No coefficient K fits the proposed rank-over-period bound, even beyond any cutoff N. -/
theorem gap (K N : Nat) :
    ∃ m, Profile m ∧ N ≤ Fintype.card (Point m) ∧
      (Fintype.card (Point m)-3)^2 + 3*K*Fintype.card (Point m) < 3*target m := by
  let m := 15*(K+N+3)
  refine ⟨m, family m, ?_, ?_⟩
  · rw [order]
    unfold m
    omega
  · rw [order, show 5*(m+2)-3 = 5*m+7 by omega]
    unfold target m
    nlinarith


/-- Use the paper's parameter directly. The addition on the left avoids
truncated subtraction in the polynomial. The underlying type uses k = m - 2. -/
theorem exact_threshold (m : Nat) (hm : 2 ≤ m) :
    Profile (m-2) ∧ Fintype.card (Point (m-2)) = 5*m ∧
    target (m-2) + 21*m = 9*m^2 + 13 := by
  refine ⟨family _, ?_, ?_⟩
  · rw [order, Nat.sub_add_cancel hm]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left]
    unfold target
    ring

end PeriodRanks.Serial

#check PeriodRanks.Serial.family
#check PeriodRanks.Serial.exact_threshold
#check PeriodRanks.Serial.gap
#print axioms PeriodRanks.Serial.family
#print axioms PeriodRanks.Serial.exact_threshold
#print axioms PeriodRanks.Serial.gap
