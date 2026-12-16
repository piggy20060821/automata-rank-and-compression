/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Shape133

/-!
# Shortening a strict rise of a rational observation on the cycle
-/

@[expose] public section

noncomputable section

namespace Cerny133

open Finset Function Cerny104 Cerny105 Cerny106 Cerny132 Matrix Polynomial

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {σ : Q → Q} {a : A} {x y z : Q} {t u v w : List A} {S T : Finset Q}
    {r i j k K q e B n m : ℕ}

def sample (δ : A → Q → Q) (S : Finset Q) (v : Q → ℚ) (w : List A) :=
  ∑ x ∈ S, v (run δ w x)

omit [Fintype Q] in
theorem rotated (h : go δ S t = S) (v : Q → ℚ) (u : List A) :
    sample δ S v (t ++ u) = sample δ S v u := by
  have inj := go_inj (le_of_eq (congrArg Finset.card h.symm))
  have e := sum_image (f := fun x ↦ v (run δ u x)) inj
  change (∑ x ∈ go δ S t, v (run δ u x)) = _ at e
  rw [h] at e
  simpa only [sample,run_cat,Function.comp_apply] using e.symm

theorem change_row (δ : A → Q → Q) (S : Finset Q) (z : Q) (v : Q → ℚ)
    (b : A) (u : List A) :
    variation z S (δ b) ⬝ᵥ ((u.map (fun c ↦ transition z (δ c))).prod *ᵥ diffCol z v) =
      sample δ S v (b :: u) - sample δ S v u := by
  rw [word_eval,variation_eval]
  rfl

def indicator (S : Finset Q) (x : Q) : ℚ := if x ∈ S then 1 else 0

omit [Fintype Q] in
theorem literal (δ : A → Q → Q) (S T : Finset Q) (t u : List A) :
    sample δ S (indicator T ∘ run δ t) u = (back δ S (u++t) T).card := by
  simp only [sample,run_cat,Function.comp_apply,indicator,sum_boole,back]

omit [Fintype Q] in
theorem initial (h : go δ S t = S) (s : T ⊆ S) :
    sample δ S (indicator T ∘ run δ t) [] = T.card := by
  have e := rotated h (indicator T) []
  simp only [sample,List.append_nil,run_nil] at e
  change ∑ x ∈ S, indicator T (run δ t x) = _
  rw [e]
  have f : S.filter (· ∈ T) = T := by
    ext x
    exact mem_filter.trans ⟨And.right,fun hx ↦ ⟨s hx,hx⟩⟩
  simp only [indicator,sum_boole,f]

variable [Fintype A]

namespace OneCluster

variable (H : OneCluster (δ a))
include H

theorem shorten (l : Entry (δ a) e) (v : Q → ℚ)
    (escape : ∃ w, sample δ (loopSet (δ a)) (v ∘ run δ (List.replicate e a)) [] <
      sample δ (loopSet (δ a)) (v ∘ run δ (List.replicate e a)) w) :
    ∃ w : List A, w.length ≤ Fintype.card Q ∧
      sample δ (loopSet (δ a)) (v ∘ run δ (List.replicate e a)) [] <
      sample δ (loopSet (δ a)) (v ∘ run δ (List.replicate e a)) w := by
  classical
  by_cases h : (loopSet (δ a)).Nonempty
  · obtain ⟨z,hz⟩ := h
    let p := v ∘ run δ (List.replicate e a)
    have width : Fintype.card (Idx z)+1 =
        Fintype.card Q - (loopSet (δ a)).card + (loopSet (δ a)).card :=
      (dimension z).trans (Nat.sub_add_cancel (card_le_univ _)).symm
    rw [← dimension z]
    refine Pencil.short_extension (fun b ↦ transition z (δ b)) a
      (fun b ↦ variation z (loopSet (δ a)) (δ b)) (diffCol z p)
      (sample δ (loopSet (δ a)) p) (change_row δ _ z p)
      _ _ (card_pos.mpr ⟨z,hz⟩) width (H.shape hz) ?_ ?_ escape
    · exact fun u ↦ rotated (loop_go δ a 1) p u
    intro u
    apply sum_congr rfl
    intro x _
    have g := H.periodic l u x
    exact congrArg v (by simpa only [run_cat,Function.comp_apply] using g)
  obtain ⟨w,c⟩ := escape
  simp [sample,not_nonempty_iff_eq_empty.mp h] at c

theorem short_test (l : Entry (δ a) e) (s : S ⊆ loopSet (δ a))
    (escape : ∃ u, S.card < (back δ (loopSet (δ a)) (u++List.replicate e a) S).card) :
    ∃ u : List A, u.length ≤ Fintype.card Q ∧
      S.card < (back δ (loopSet (δ a)) (u++List.replicate e a) S).card := by
  have m := H.shorten l (indicator S)
  simp only [initial (loop_go δ a e) s,literal,Nat.cast_lt] at m
  exact m escape

end OneCluster

end Cerny133
