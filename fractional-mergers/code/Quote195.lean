/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Sites195

/-!
# Physical rank, the two time budgets and the cost of one missing output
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

def wide (p : I → ℝ) (Y : I → Finset Q) : ℝ := avg p (fun i ↦ ((Y i).card:ℝ))
def delay (p : I → ℝ) (W : I → List A) : ℝ := avg p (fun i ↦ ((W i).length:ℝ))

namespace Balance

theorem left (H : Balance δ t γ b p Y W) :
    b ≤ (1-t) * wide p Y := by
  have h := H.col []
  simp only [pay,go_nil,List.length_nil,Nat.cast_zero,mul_zero,add_zero,
    avg_sub,avg_mul] at h
  unfold wide
  linarith only [h]

theorem right [Fintype Q] (H : Balance δ t γ b p Y W) (u : List A) :
    b ≤ (out δ u).card - t * wide p Y + γ * u.length := by
  have hi (i : I) : pay δ t γ (Y i) u ≤ (out δ u).card - t * (Y i).card + γ * u.length := by
    have r : go δ (Y i) u ⊆ out δ u := go_mono δ (subset_univ _) u
    unfold pay
    gcongr
  have hr := H.law.mono hi
  simp only [avg_add,avg_sub,avg_mul,H.law.constant] at hr
  exact (H.col u).trans hr

theorem lower (H : Balance δ t γ b p Y W) (P : Finset Q)
    (cap : ∀ u : List A, shrink δ P u ≤ c * u.length) :
    (1-t) * P.card + (γ-c) * delay p W ≤ b := by
  have hi (i : I) : (1-t) * (P.card:ℝ) + (γ-c) * (W i).length ≤ pay δ t γ P (W i) := by
    have k := cap (W i)
    unfold shrink at k
    unfold pay
    linarith only [k]
  have h := (H.law.mono hi).trans (H.row P)
  rw [avg_add,H.law.constant,avg_mul] at h
  exact h

theorem compare [Fintype Q] (H : Balance δ t γ b p Y W)
    (cap : ∀ a : List A, shrink δ (out δ u) a ≤ c * a.length)
    (price : c ≤ γ) (small : t < 1) :
    (out δ u).card ≤ wide p Y ∧
    t * (wide p Y - (out δ u).card) + (γ-c) * delay p W ≤ γ*u.length := by
  have h := H.lower _ cap
  have nn := H.law.mono (fun i ↦ Nat.cast_nonneg (α := ℝ) (W i).length)
  rw [H.law.constant] at nn
  change 0 ≤ delay p W at nn
  refine ⟨le_of_mul_le_mul_left ?_ (sub_pos.mpr small),?_⟩
  · linarith only [H.left,h,mul_nonneg (sub_nonneg.mpr price) nn]
  linarith only [H.right u,h]

end Balance

#print axioms Balance.compare

end Play

end Cerny195
