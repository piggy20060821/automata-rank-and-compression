import OperationCost
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Three starting phases of a binary automaton

The control positions are core, one and two. A flag is true if the expected prefix
of the code has been seen. The codes 100 and 101 trigger rotation and folding.
-/
namespace PeriodRanks.Serial

open CycleFold

inductive Gate where
  | core
  | one (f : Bool)
  | two (g : Bool)
  deriving DecidableEq, Fintype

open Gate

abbrev Point (m : Nat) := Gate × State m

def next : Gate → Bool → Gate
  | core, a => one a
  | one f, a => two (f && !a)
  | two _, _ => core

def data {m : Nat} (g : Gate) (x : State m) (a : Bool) : State m :=
  if g = two true then CycleFold.step m x a else x

def action {m : Nat} (x : Point m) (a : Bool) : Point m :=
  (next x.1 a, data x.1 x.2 a)

def walk {m : Nat} (x : Point m) (w : List Bool) := w.foldl action x

theorem walk_cat {m : Nat} (x : Point m) (v w : List Bool) :
    walk x (v ++ w) = walk (walk x v) w := List.foldl_append

def read (g : Gate) : List Bool → List Bool
  | [] => []
  | a :: w =>
    let u := read (next g a) w
    if g = two true then a :: u else u

theorem walk_data {m : Nat} (g : Gate) (x : State m) (w : List Bool) :
    (walk (g,x) w).2 = run m x (read g w) := by
  induction w generalizing g x with
  | nil => rfl
  | cons a w ih =>
    change (walk (next g a, data g x a) w).2 = _
    rw [ih]
    by_cases c : g = two true <;> simp [data, read, c, run]

theorem walk_gate {m : Nat} (g : Gate) (x : State m) (w : List Bool) :
    (walk (g,x) w).1 = w.foldl next g := by
  induction w generalizing g x with
  | nil => rfl
  | cons a w ih => exact ih (next g a) (data g x a)

def lastOne : List Bool → Nat
  | [] => 0
  | a :: w => if w = [] then (if a then 1 else 0) else lastOne w

theorem lastOne_one (w : List Bool) : lastOne (w ++ [true]) = 1 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [lastOne, ih]

def tickets (f g : Bool) (w : List Bool) :=
  charge (read core w) + charge (read (one f) w) + charge (read (two g) w)

def value (f g : Bool) := (if f then 1 else 0) + (if g then 2 else 0)

theorem tickets_cons (f g a : Bool) (w : List Bool) :
    tickets f g (a :: w) =
      tickets a (f && !a) w + (if g then (if a then 2 else 3) else 0) := by
  cases g <;> simp [tickets, read, next, charge_cons] <;> omega

theorem ticket_bound (f g : Bool) (ok : ¬(f = true ∧ g = true)) (w : List Bool) :
    tickets f g w + lastOne w ≤ w.length + value f g := by
  induction w generalizing f g with
  | nil => simp [tickets, charge, read, lastOne]
  | cons a w ih =>
    have c := ih a (f && !a) (by cases a <;> simp)
    rw [tickets_cons, List.length_cons, lastOne]
    by_cases e : w = []
    · subst w
      cases a <;> cases f <;> cases g <;>
        simp [tickets, value, read, charge] at ok ⊢
    · rw [ite_eq_right e]
      cases a <;> cases f <;> cases g <;> simp [value] at c ok ⊢ <;> omega

def solved (m : Nat) (w : List Bool) : Prop :=
  ∀ g ∈ [core, one false, two false], ∃ t, ∀ x, run m x (read g w) = t

theorem rotation_inj {m : Nat} {x y : State m}
    (e : CycleFold.step m x false = CycleFold.step m y false) : x = y := by
  have z := congrArg Fin.val e
  rw [CycleFold.Optimal.rot_val, CycleFold.Optimal.rot_val] at z
  apply Fin.ext
  have := x.isLt
  have := y.isLt
  split at z <;> split at z <;> omega

theorem solved_drop {m : Nat} {w : List Bool} (s : solved m (w ++ [false])) :
    solved m w := by
  intro g hg
  obtain ⟨t, h⟩ := s g hg
  refine ⟨run m 0 (read g w), ?_⟩
  intro x
  have e := (h x).trans (h 0).symm
  rw [←walk_data, ←walk_data, walk_cat, walk_cat] at e
  rw [←walk_data, ←walk_data]
  simp only [walk, List.foldl_cons, List.foldl_nil, action, data] at e
  have a := walk_gate g x w
  have b := walk_gate g (0 : State m) w
  simp only [walk] at a b
  rw [a,b] at e
  split at e
  · exact rotation_inj e
  · exact e

def target (m : Nat) := 3*(2*(m+1)^2 + m*(m+1)) + 1

theorem solved_lower {m : Nat} (w : List Bool) (s : solved m w) :
    target m ≤ w.length := by
  induction w using List.reverseRecOn with
  | nil =>
    have c := charge_lower _ (s core (by simp))
    have e : 0 < (m+1)^2 := Nat.pow_pos (by omega)
    simp [read, charge] at c
    omega
  | append_singleton w a ih =>
    cases a
    · have e := ih (solved_drop s)
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · have b := ticket_bound false false (by simp) (w ++ [true])
      rw [lastOne_one] at b
      have h := charge_lower _ (s core (by simp))
      have j := charge_lower _ (s (one false) (by simp))
      have k := charge_lower _ (s (two false) (by simp))
      unfold tickets at b
      change _ ≤ _ + 0 at b
      unfold target
      omega

end PeriodRanks.Serial

#print axioms PeriodRanks.Serial.solved_lower
