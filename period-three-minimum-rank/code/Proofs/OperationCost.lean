import ClassicalOptimal

/-!
# A separate charge for rotations of the Černý automaton
The parameter m stands for a ground set of size m+2.
-/
namespace PeriodRanks.Serial

open CycleFold CycleFold.Optimal

def turns {m : Nat} : Interval m → Int
  | .empty => (m:Int)*(m+1) + (m+1)
  | .full => 0
  | .arc s l => ((m:Int)-(l.val:Int))*(m+1) + (s.val:Int)

theorem turn_step {m} (I : Interval m) (a : Bool) :
    turns I ≤ turns (back I a) + (if a then 0 else 1) := by
  cases I with
  | empty => simp [back, turns] <;> split <;> omega
  | full => simp [back, turns] <;> split <;> omega
  | arc s l =>
    have hs := s.isLt
    have hl := l.isLt
    cases a with
    | false => simp only [back, turns, pred_val]; split <;> grind
    | true =>
      simp only [back, ite_true]
      split <;> split <;> (repeat' first | split)
      all_goals simp [turns, last, Int.sub_mul, Int.mul_add, Int.add_mul] <;> try grind
      all_goals have e : ((l.val-1:Nat):Int) = (l.val:Int)-1 := by omega
      all_goals rw [e]; simp only [Int.sub_mul]; omega

def charge (w : List Bool) : Nat := 2*w.length + w.count false

theorem turn_trail {m} (I : Interval m) (w : List Bool) :
    turns I ≤ turns (trail I w) + (w.count false : Int) := by
  induction w generalizing I with
  | nil => simp [trail]
  | cons a w ih =>
    have one := turn_step I a
    have rest := ih (back I a)
    change turns I ≤ turns (trail (back I a) w) + ((a::w).count false : Int)
    cases a <;> simp at one ⊢ <;> omega

theorem charge_lower {m} (w : List Bool) (hr : ∃ t, ∀ q, run m q w = t) :
    2*(m+1)^2 + m*(m+1) ≤ charge w := by
  have h := (classical_threshold m).2 w hr
  obtain ⟨t, hr⟩ := hr
  have hf : trail (single t) w.reverse = .full := (all_inside _).mp (fun q ↦ by
    rw [trail_semantic, List.reverse_reverse, single_correct]
    exact hr q)
  have lb := turn_trail (single t) w.reverse
  rw [hf, List.count_reverse] at lb
  simp [turns, single] at lb
  have h' : m*(m+1) + t.val ≤ w.count false := by exact_mod_cast lb
  unfold charge
  omega

theorem charge_cons (b : Bool) (w : List Bool) :
    charge (b :: w) = charge w + (if b then 2 else 3) := by
  cases b <;> simp [charge] <;> omega

end PeriodRanks.Serial

#print axioms PeriodRanks.Serial.charge_lower
