/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Prepend192

/-!
# The general rank bound for a family of uniform rows
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Many

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b q K l m t : ℕ} {ρ σ ε : ℝ}

open Cerny192.Game Cerny191.Two
variable {I J : Type*} [Fintype I] [Fintype J]

variable {s : ℕ}

/-- The abstract result prices one actual random-word representation and a
family of uniform measures. The measures may have overlapping supports. -/
theorem Protocol.rank_time [Nonempty Q] [Nonempty I] (P : Protocol δ q L I J)
    (sc : TransitiveAction δ) (h : Scale q (Fintype.card Q) t s) (z : List A) :
    ∃ w, (out δ w).card ≤ (out δ z).card ∧
      s*w.length ≤ 2*(Fintype.card Q)^2*L + (Fintype.card Q)^3 := by
  obtain ⟨π,st⟩ := P.steady h.qp
  obtain ⟨w,ok,len⟩ := st.finish sc h z []
  refine ⟨w,ok,len.trans ?_⟩
  rw [List.length_nil,Nat.mul_zero,Nat.zero_add]
  refine Nat.add_le_add_right ?_ _
  calc
    _ ≤ Fintype.card Q * (2*Fintype.card Q*L) :=
      Nat.mul_le_mul_right _ (card_le_univ _)
    _ = _ := by ring

#print axioms Protocol.rank_time

end Many

end Cerny192
