import Std

/- The classical two-letter automaton on m+2 states. false rotates and true
   identifies the last state with 0. All words below are over these letters. -/
namespace CycleFold

abbrev State (m : Nat) := Fin (m + 2)

def step (m : Nat) (q : State m) (a : Bool) : State m :=
  if a then
    if q.val = m+1 then 0 else q
  else
    ⟨(q.val+1) % (m+2), Nat.mod_lt _ (by omega)⟩

def run (m : Nat) (q : State m) (w : List Bool) : State m :=
  w.foldl (step m) q

def block (m : Nat) : List Bool := List.replicate (m+1) false ++ [true]

def repeatBlock (m : Nat) : Nat → List Bool
  | 0 => []
  | k+1 => block m ++ repeatBlock m k

def word (m : Nat) : List Bool := true :: repeatBlock m m

theorem rotation (m k : Nat) (q : State m) :
    (run m q (List.replicate k false)).val = (q.val + k) % (m+2) := by
  induction k generalizing q <;> simp_all [List.replicate_succ, run, step, Nat.mod_eq_of_lt q.isLt, Nat.add_mod_mod, Nat.add_comm, Nat.add_left_comm]

theorem blockEffect (m : Nat) (q : State m) :
    (run m q (block m)).val = q.val - 1 := by
  have turn := rotation m (m+1) q
  simp only [block, run, List.foldl_append, List.foldl_cons, List.foldl_nil, step, ite_true] at *
  have hmod : (q.val + (m+1)) % (m+2) = (if q.val = 0 then m+1 else q.val-1) := by
    by_cases h : q.val=0
    · simp [h, Nat.mod_eq_of_lt (show m+1 < m+2 by omega)]
    · simp only [h, ↓reduceIte]
      rw [show q.val + (m+1) = (q.val-1) + (m+2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := q.isLt; omega)]
  split <;> grind

theorem run_append (m) (q : State m) (v w : List Bool) :
    run m q (v ++ w) = run m (run m q v) w := List.foldl_append

theorem repeatsEffect (m k : Nat) (q : State m) :
    (run m q (repeatBlock m k)).val = q.val - k := by
  induction k generalizing q with
  | zero => simp [repeatBlock, run]
  | succ k ih => simp [repeatBlock, run_append, ih, blockEffect, Nat.sub_sub, Nat.add_comm]

theorem repeatsLength (m k : Nat) : (repeatBlock m k).length = (m+2)*k := by
  induction k <;> simp_all [repeatBlock, block, Nat.mul_succ] <;> omega

theorem firstFold (m : Nat) (q : State m) : (step m q true).val ≤ m := by
  simp only [step, ite_true]
  split <;> have := q.isLt <;> simp_all <;> omega

theorem word_spec (m : Nat) :
    (word m).length = (m+1)^2 ∧ ∀ q : State m, run m q (word m) = 0 := by
  constructor
  · simp [word, repeatsLength] <;> grind
  · intro q
    apply Fin.ext
    change (run m (step m q true) (repeatBlock m m)).val = 0
    rw [repeatsEffect, Nat.sub_eq_zero_of_le (firstFold m q)]

end CycleFold

#print axioms CycleFold.word_spec
