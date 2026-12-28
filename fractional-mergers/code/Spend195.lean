/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Market195

/-!
# One budget for both deviations and the actual lost members
-/

@[expose] public section

noncomputable section

namespace Cerny195

open Finset Cerny104 Cerny105 Cerny137
open scoped Classical

namespace Play

universe uQ uA uI uJ
variable {Q : Type uQ} {A : Type uA} {I : Type uI} {J : Type uJ}
    [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {u v w a : List A} {P R S T : Finset Q} {x y : Q}
    {γ t b c h : ℝ} {p : I → ℝ} {Y : I → Finset Q} {W : I → List A}

theorem zero_of_mean (law : Law p) {f : I → ℝ} (nn : 0 ≤ f) (mean : avg p f ≤ 0)
    (i : I) (hi : 0 < p i) : f i = 0 := by
  have h : p i * f i ≤ avg p f :=
    single_le_sum (f := fun j ↦ p j * f j)
      (fun j _ ↦ mul_nonneg (law.1 j) (nn j)) (mem_univ i)
  exact (nonpos_of_mul_nonpos_right (h.trans mean) hi).antisymm (nn i)

namespace Balance

theorem movement (H : Balance δ t γ b p Y W) (a : List A) :
    avg p (fun i ↦ debit δ t γ b p W (go δ (Y i) a)) +
      avg p (fun i ↦ margin δ t γ b p Y (a ++ W i)) +
      t * avg p (fun i ↦ shrink δ (Y i) a) = γ * a.length := by
  have slide (i j : I) : pay δ t γ (Y i) (a ++ W j) =
      pay δ t γ (go δ (Y i) a) (W j) + (γ*a.length - t*shrink δ (Y i) a) := by
    simp only [pay,shrink,go_append,List.length_append,Nat.cast_add]
    ring
  simp only [debit,margin,avg_sub,H.law.constant]
  have eq := switch_avg p p (fun i j ↦ pay δ t γ (Y i) (a ++ W j))
  rw [← eq]
  simp only [slide,avg_add,H.law.constant,avg_sub,avg_mul]
  ring

theorem paid (H : Balance δ t γ b p Y W) (a : List A) :
    avg p (fun i ↦ debit δ t γ b p W (go δ (Y i) a)) +
      t * avg p (fun i ↦ shrink δ (Y i) a) ≤ γ * a.length := by
  have e := H.law.mono (fun i ↦ H.margin_nn (a ++ W i))
  rw [H.law.constant] at e
  linarith only [e,H.movement a]

theorem used (H : Balance δ t γ b p Y W) (i : I) (hi : 0 < p i) :
    debit δ t γ b p W (Y i) = 0 ∧ margin δ t γ b p Y (W i) = 0 := by
  have e := H.movement []
  simp only [go_nil,List.nil_append,shrink,sub_self,H.law.constant,mul_zero,add_zero,
    List.length_nil,Nat.cast_zero] at e
  have u := H.law.mono (fun j ↦ H.debit_nn (Y j))
  have v := H.law.mono (fun j ↦ H.margin_nn (W j))
  rw [H.law.constant] at u v
  exact ⟨zero_of_mean H.law (fun j ↦ H.debit_nn (Y j)) (by linarith) i hi,
    zero_of_mean H.law (fun j ↦ H.margin_nn (W j)) (by linarith) i hi⟩

theorem after (H : Balance δ t γ b p Y W) (i : I) (hi : 0 < p i) (a : List A) :
    avg p (fun j ↦ shrink δ (go δ (Y j) (W i)) a) ≤ γ * a.length := by
  have e := (H.used i hi).2
  have d := H.col (W i ++ a)
  simp only [margin,pay,avg_add,avg_sub,H.law.constant,go_append,List.length_append,
    Nat.cast_add,shrink] at e d ⊢
  linarith only [d,e]

end Balance

#print axioms Balance.movement
#print axioms Balance.after

end Play

end Cerny195
