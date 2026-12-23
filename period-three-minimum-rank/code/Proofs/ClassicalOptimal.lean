import ClassicalReset
namespace CycleFold.Optimal
open CycleFold

inductive Interval (m : Nat) where
  | empty | full
  | arc (start : State m) (extra : Fin (m+1))
  deriving DecidableEq

def last (m : Nat) : State m := ⟨m+1, by omega⟩
def predSite {m : Nat} (x : State m) : State m :=
  if x.val=0 then last m else ⟨x.val-1, by have := x.isLt; omega⟩

def inside {m : Nat} : Interval m → State m → Prop
  | .empty, _ => False
  | .full, _ => True
  | .arc s l, q => (s.val ≤ q.val ∧ q.val ≤ s.val+l.val) ∨ q.val+(m+2) ≤ s.val+l.val

def back {m : Nat} : Interval m → Bool → Interval m
  | .empty, _ => .empty
  | .full, _ => .full
  | .arc s l, false => .arc (predSite s) l
  | .arc s l, true =>
    if s.val=0 then
      if hg : l.val=m then .full
      else .arc (last m) ⟨l.val+1, by have := l.isLt; omega⟩
    else if s.val+l.val=m+1 then
      if l.val=0 then .empty
      else .arc s ⟨l.val-1, by have := l.isLt; omega⟩
    else .arc s l

theorem rot_val (m : Nat) (q : State m) :
    (step m q false).val = if q.val=m+1 then 0 else q.val+1 := by
  by_cases h : q.val=m+1
  · simp [step,h]
  · simp [step,h,Nat.mod_eq_of_lt (show q.val+1 < m+2 by have := q.isLt; omega)]

theorem pred_val {m} (q : State m) : (predSite q).val = if q.val=0 then m+1 else q.val-1 := by
  by_cases h : q.val=0 <;> simp [predSite,last,h]

theorem back_correct {m} (I : Interval m) (a : Bool) (q : State m) :
    inside (back I a) q ↔ inside I (step m q a) := by
  cases I with
  | empty => simp [back,inside]
  | full => simp [back,inside]
  | arc s l =>
    have hs := s.isLt
    have hl := l.isLt
    have hq := q.isLt
    have hzero : ((0 : State m) : Nat) = 0 := rfl
    cases a with
    | false => simp only [back, inside, pred_val, rot_val]; split <;> split <;> omega
    | true =>
      simp only [back,step,ite_true]
      split <;> split <;> (repeat' first | split)
      all_goals simp [inside,last] <;> omega

def cost {m} : Interval m → Int
  | .empty => (m:Int)*(m+2) + (m+2) + 1
  | .full => 0
  | .arc s l => ((m:Int)-(l.val:Int))*(m+2) + 1 + (s.val:Int)

def preferred {m} : Interval m → Bool
  | .arc s _ => s.val == 0
  | _ => false

theorem step_cost {m} (I : Interval m) (a : Bool) :
    cost I ≤ cost (back I a) + 1 ∧
      (cost I = cost (back I a) + 1 → a = preferred I) := by
  cases I with
  | empty => simp [back,cost] <;> omega
  | full => simp [back,cost]
  | arc s l =>
    have hs := s.isLt
    have hl := l.isLt
    cases a with
    | false => simp only [back,cost,pred_val,preferred]; split <;> grind
    | true =>
      simp only [back,preferred]
      split <;> split <;> (repeat' first | split)
      all_goals simp [cost,last,Int.sub_mul,Int.mul_add,Int.add_mul] <;> try grind
      all_goals have e : ((l.val-1:Nat):Int) = (l.val:Int)-1 := by omega
      all_goals rw [e]; simp only [Int.sub_mul]; omega

def single {m} (t : State m) : Interval m := .arc t ⟨0, by omega⟩

theorem single_correct {m} (t q : State m) : inside (single t) q ↔ q=t := by
  have ht := t.isLt
  have hq := q.isLt
  simp only [single,inside,Nat.add_zero,Fin.ext_iff]
  omega

theorem all_inside {m} (I : Interval m) : (∀ q, inside I q) ↔ I=.full := by
  cases I with
  | empty => simp [inside]
  | full => simp [inside]
  | arc s l =>
    have hs := s.isLt
    have hl := l.isLt
    suffices ¬inside (.arc s l) (predSite s) by grind
    simp only [inside,pred_val]; split <;> omega

def trail {m} (I : Interval m) (w : List Bool) := w.foldl back I

theorem trail_semantic {m} (I : Interval m) (w : List Bool) (q : State m) :
    inside (trail I w) q ↔ inside I (run m q w.reverse) := by
  induction w generalizing I with
  | nil => rfl
  | cons a w ih =>
    simpa [trail, List.reverse_cons, run_append, run] using
      ((ih (back I a)).trans (back_correct I a (run m q w.reverse)))

theorem trail_cost {m} (I : Interval m) (w : List Bool) :
    cost I ≤ cost (trail I w) + (w.length : Int) := by
  induction w generalizing I with
  | nil => simp [trail]
  | cons a w ih =>
    have one := (step_cost I a).1
    have rest := ih (back I a)
    change cost I ≤ cost (trail (back I a) w) + ((a::w).length : Int)
    simp only [List.length_cons, Int.natCast_add]
    omega

theorem target_lower {m} (t : State m) (w : List Bool) (hr : ∀ q, run m q w = t) :
    (m+1)^2 + t.val ≤ w.length := by
  have hf : trail (single t) w.reverse = .full := all_inside _ |>.mp (fun q => by
    rw [trail_semantic, List.reverse_reverse, single_correct]
    exact hr q)
  have lb := trail_cost (single t) w.reverse
  rw [hf, List.length_reverse] at lb
  simp [cost, single] at lb
  have eq : ((m+1)^2 : Nat) = m*(m+2)+1 := by grind
  rw [eq]
  exact_mod_cast lb

theorem classical_threshold (m : Nat) :
    ((word m).length = (m+1)^2 ∧ ∀ q, run m q (word m) = 0) ∧
    ∀ w : List Bool, (∃ t, ∀ q, run m q w = t) → (m+1)^2 ≤ w.length := by
  refine ⟨word_spec m, ?_⟩
  rintro w ⟨t, h⟩
  have lower := target_lower t w h
  omega

end CycleFold.Optimal
#print axioms CycleFold.Optimal.classical_threshold

