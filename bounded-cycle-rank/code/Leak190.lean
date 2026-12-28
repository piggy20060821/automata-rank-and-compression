/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Signal190

/-!
# A real route pays for the negative allowance at every origin
-/

@[expose] public section

noncomputable section

namespace Cerny190

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Waves Cerny177.Quiet Cerny177.Short
open scoped Classical

namespace SignalTest

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y : Q} {u v w z : List A} {F : Finset Q}
    {I : Type} [Fintype I] {t : I → List A} {a : I → ℝ}
    {q s f : Q → ℝ} {b e r β C B : ℝ} {L H K l n : ℕ}

theorem average_route (sc : TransitiveAction δ) (nn : 0 ≤ f)
    (floor : β * Fintype.card Q ≤ mass f) (x : Q) :
    ∃ u, u.length ≤ Fintype.card Q ∧
      β/2 + mass f * (1/(2*Fintype.card Q:ℝ)) ≤ act δ u f x := by
  have pos : (0:ℝ) < Fintype.card Q := by
    let : Nonempty Q := ⟨x⟩
    exact_mod_cast Fintype.card_pos
  let m : ℝ := mass f / Fintype.card Q
  have am : m * Fintype.card Q = mass f := div_mul_cancel₀ _ pos.ne'
  have bm : β ≤ m := (le_div_iff₀ pos).mpr floor
  obtain ⟨u,h,r⟩ := route sc nn am.le x
  refine ⟨u,h,le_trans ?_ r⟩
  have id : mass f * (1/(2*Fintype.card Q:ℝ)) = m/2 := by unfold m; ring
  rw [id]
  linarith

theorem drive (sc : TransitiveAction δ) (nn : 0 ≤ f)
    (floor : β * Fintype.card Q ≤ mass f)
    (big : ∀ p : Q, (if p = x then (1:ℝ) else 0) ≤
      read δ (fibre δ v y) t a p + 1/(2*Fintype.card Q:ℝ)) :
    ∃ u, u.length ≤ Fintype.card Q ∧
      β/2 ≤ ∑ i, a i * act δ (u ++ t i ++ v) f y := by
  obtain ⟨u,h,r⟩ := average_route sc nn floor x
  have l := sum_le_sum (s:=univ) (fun p _ ↦ mul_le_mul_of_nonneg_left (big p)
    (act_nonneg δ u nn p))
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,mul_add,
    sum_add_distrib,← sum_mul] at l
  rw [read_at,show ∑ p, act δ u f p = mass f from mass_act ..] at l
  refine ⟨u,h,?_⟩
  simp only [List.append_assoc,act_cat δ u]
  linarith

#print axioms drive

end SignalTest

end Cerny190
