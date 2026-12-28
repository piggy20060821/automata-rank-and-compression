/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Powers149

/-!
# A compulsory block cannot absorb even one additional state
-/

@[expose] public section

noncomputable section

namespace Cerny149

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X S F : Finset Q} {x y z : Q} {u v w : List A}
    {n m k j t H L B J K : ℕ} {d b ε : ℝ} {f g h r : Q → ℝ}
    {I U : Type*} [Fintype I] [Fintype U] {p : I → ℝ} {q : U → ℝ}
    {W : I → List A} {V : U → List A}

/-- A single comparison law against a protected set. No condition on the
cardinality of S or on the number of keys is used. -/
theorem repeat_bound (mix : Spread δ (ones univ - b • ones X) L ε) (hb : 0 ≤ b)
    (hard : Hard δ X H) (req : Required δ S J) (away : x ∉ S)
    (col : collapse δ v S x) (loop : run δ v x = x)
    (price : L + (k-1)*v.length ≤ J) (wait : L + k*v.length ≤ H) :
    (k:ℝ) ≤ b + ε := by
  have a (w : List A) (c : w.length ≤ L) :
      k ≤ (sources δ univ w (pull δ (copies v k) x)).card := by
    rw [sources_pull]
    exact repeated req away col loop (by omega)
  have z (w : List A) (c : w.length ≤ L) :
      (sources δ X w (pull δ (copies v k) x)).card ≤ 1 := by
    rw [sources_pull]
    exact hard_upper hard (by rw [List.length_append,copies_length]; omega) _
  simpa using mix.compare a z hb

/-- The continuation returning to x costs at most n-1 real letters. -/
theorem maximal (sc : TransitiveAction δ)
    (mix : Spread δ (ones univ - b • ones X) L ε) (hb : 0 ≤ b)
    (hard : Hard δ X H) (req : Required δ S J)
    (enough : b + ε < (k:ℝ))
    (price : L + (k-1)*(v.length + (Fintype.card Q - 1)) ≤ J)
    (wait : L + k*(v.length + (Fintype.card Q - 1)) ≤ H)
    (col : collapse δ v S (run δ v x)) : x ∈ S := by
  by_contra away
  obtain ⟨u,c,e⟩ := sc.short (run δ v x) x
  have a : collapse δ (v++u) S x := by
    intro y m
    rw [run_cat,Function.comp_apply,col _ m,e]
  have z : run δ (v++u) x = x := by rw [run_cat,Function.comp_apply,e]
  have l : (v++u).length ≤ v.length + (Fintype.card Q-1) := by
    rw [List.length_append]
    exact Nat.add_le_add_left c _
  exact (not_le.mpr enough) (repeat_bound mix hb hard req away a z
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _).trans price)
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _).trans wait))

/-- Explicit construction of the comparison law and all time constraints. -/
theorem no_extra (sc : TransitiveAction δ) (hard : Hard δ X H)
    (req : Required δ S J) (hd : 0 < d) (hb : 0 ≤ b)
    (balance : (Fintype.card Q:ℝ)*d ≤ b*X.card - Fintype.card Q)
    (steps : (Fintype.card Q:ℝ) ≤ d + m*(d/2)) (enough : b+d < (k:ℝ))
    (price : m*(Fintype.card Q-1) + (k-1)*(v.length + (Fintype.card Q - 1)) ≤ J)
    (wait : m*(Fintype.card Q-1) + k*(v.length + (Fintype.card Q - 1)) ≤ H)
    (col : collapse δ v S (run δ v x)) : x ∈ S := by
  let : Nonempty Q := ⟨x⟩
  apply maximal sc _ hb hard req enough price wait col
  exact compare_all sc hd le_rfl hb (by rwa [card_univ]) (by rwa [card_univ])

#print axioms no_extra

end Cerny149
