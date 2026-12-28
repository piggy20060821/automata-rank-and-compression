/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Inside114
public import Flux171
public import Rank110

/-!
# Least cost per lost state
-/

@[expose] public section

noncomputable section

namespace Cerny173

open Finset Cerny104 Cerny105 Cerny110 Cerny114 Cerny171
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {U V P C X Y Z : Finset Q} {W : Finset (Finset Q)} {F : Q → Finset Q}
    {f g : Q → ℝ} {a b c h m q ε θ σ ρ η ξ τ G R : ℝ}
    {x y z : Q} {p u v w : List A}
    {r d n k s t j H L B J K D T N M l i e : ℕ}

/-- Loss of rank on the specified set. -/
def lost (δ : A → Q → Q) (X : Finset Q) (u : List A) : ℕ :=
  #X - #(go δ X u)

omit [Fintype Q] in
theorem lost_pos : 0 < lost δ X u ↔ #(go δ X u) < #X := by unfold lost; omega

omit [Fintype Q] in
theorem lost_le (δ : A → Q → Q) (X : Finset Q) (u : List A) :
    lost δ X u ≤ #X := Nat.sub_le _ _

omit [Fintype Q] in
theorem restrict_lost (δ : A → Q → Q) (X U : Finset Q) (w : List A) :
    #(U ∩ X) ≤ #(go δ U w) + lost δ X w := by
  have sub : go δ X w ⊆ go δ U w ∪ go δ (X \ U) w := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_go.mp hx
    by_cases hz' : z ∈ U
    · exact mem_union_left _ (mem_go.mpr ⟨z,hz',rfl⟩)
    · exact mem_union_right _ (mem_go.mpr ⟨z,mem_sdiff.mpr ⟨hz,hz'⟩,rfl⟩)
  have q₁ := (card_le_card sub).trans (card_union_le _ _)
  have q₂ := go_le δ (X \ U) w
  have q₃ := card_sdiff_add_card_inter X U
  rw [inter_comm] at q₃
  unfold lost
  omega

/-- The budget controls every word, including words that merge several pairs. -/
def Rate (δ : A → Q → Q) (X : Finset Q) (h : ℝ) : Prop :=
  ∀ w, h * (lost δ X w : ℝ) ≤ w.length

omit [Fintype Q] in
theorem shortest_loss (δ : A → Q → Q) (X : Finset Q) (i : ℕ) :
    ∃ w : List A, ∀ u, lost δ X u = i → lost δ X w = i ∧ w.length ≤ u.length := by
  by_cases h : ∃ k, ∃ w : List A, lost δ X w = i ∧ w.length = k
  · obtain ⟨w,hi,he⟩ := Nat.find_spec h
    exact ⟨w,fun u hu ↦ ⟨hi,he.le.trans (Nat.find_min' h ⟨u,hu,rfl⟩)⟩⟩
  · exact ⟨[],fun u hu ↦ (h ⟨_,u,hu,rfl⟩).elim⟩

omit [Fintype Q] in
theorem best_rate (can : ∃ w, #(go δ X w) < #X) :
    ∃ h : ℝ, 0 ≤ h ∧ Rate δ X h ∧
      ∃ w, #(go δ X w) < #X ∧ h * (lost δ X w : ℝ) = w.length := by
  choose U good using shortest_loss δ X
  let D := (range (#X+1)).filter fun i ↦ 0 < i ∧ lost δ X (U i) = i
  have mem (w : List A) (hw : 0 < lost δ X w) : lost δ X w ∈ D :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (lost_le ..)),hw,
      (good _ w rfl).1⟩
  obtain ⟨v,hv⟩ := can
  let p (i : ℕ) := ((U i).length : ℝ) / i
  obtain ⟨i,hi,q⟩ := exists_min_image D p ⟨_,mem v (lost_pos.mpr hv)⟩
  obtain ⟨ip,iu⟩ := (mem_filter.mp hi).2
  refine ⟨p i, by unfold p; positivity, ?_, U i, lost_pos.mp (iu.symm ▸ ip), ?_⟩
  · intro w
    rcases Nat.eq_zero_or_pos (lost δ X w) with h|h
    · simp [h]
    exact ((le_div_iff₀ (by exact_mod_cast h : (0:ℝ) < lost δ X w)).mp
      (q _ (mem w h))).trans (by exact_mod_cast (good _ w rfl).2)
  · rw [iu]
    exact div_mul_cancel₀ _ (by exact_mod_cast ip.ne' : (i:ℝ) ≠ 0)

end Cerny173
