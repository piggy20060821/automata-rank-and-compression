/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Bill173

/-!
# A word of truncated harmonic cost on every set that cannot fall below the minimum rank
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

/-- Round a single-price upper bound into an actual word. No restriction
on the number of letters or on strong connectivity is used. -/
theorem shrink_set (hu : Upper δ #(out δ v) c G) (hv : Bottom δ v)
    (hc : (pairs (Fintype.card Q) : ℝ) ≤ c) (X : Finset Q)
    (safe : ∀ w, #(out δ v) ≤ #(go δ X w)) :
    ∃ w, #(go δ X w) ≤ #(out δ v) ∧
      (w.length : ℝ) ≤ bill (pairs (Fintype.card Q)) G (#X - #(out δ v)) := by
  have hg := upper_nonneg hu hv ((Nat.cast_nonneg _).trans hc)
  induction hx : #X using Nat.strong_induction_on generalizing X with
  | h i ih =>
    subst i
    by_cases h : #X ≤ #(out δ v)
    · exact ⟨[], (go_le ..).trans h, by simpa using bill_nonneg (pairs (Fintype.card Q)) (#X - #(out δ v)) hg⟩
    obtain ⟨w,hw,hl⟩ := rate_step hu hv hc (lt_of_not_ge h)
    obtain ⟨u,hu',hu''⟩ := ih _ hw (go δ X w)
      (fun u ↦ by rw [← go_append]; exact safe _) rfl
    refine ⟨w ++ u, by rw [go_append]; exact hu',?_⟩
    have hmin := safe w
    have hdiff : lost δ X w =
        (#X - #(out δ v)) - (#(go δ X w) - #(out δ v)) := by
      unfold lost
      omega
    rw [hdiff] at hl
    rw [List.length_append,Nat.cast_add]
    exact (add_le_add hl hu'').trans (bill_jump _ hg (by omega) (by omega))

/-- Upper and lower bounds on the true threshold using a single price. -/
theorem round_price (hu : Upper δ #(out δ v) c G) (hv : Bottom δ v)
    (hc : (pairs (Fintype.card Q) : ℝ) ≤ c) (u : List A) :
    ∃ w, #(out δ (u ++ w)) = #(out δ v) ∧
      (w.length : ℝ) ≤ bill (pairs (Fintype.card Q)) G (#(out δ u) - #(out δ v)) := by
  obtain ⟨w,hw,h⟩ := shrink_set hu hv hc (out δ u) (fun w ↦ by rw [← out_append]; exact hv _)
  exact ⟨w, le_antisymm (by rw [out_append]; exact hw) (hv _), h⟩

theorem round_full (hu : Upper δ #(out δ v) c G) (hv : Bottom δ v)
    (hc : (pairs (Fintype.card Q) : ℝ) ≤ c) :
    ∃ w, #(out δ w) = #(out δ v) ∧
      (w.length : ℝ) ≤ bill (pairs (Fintype.card Q)) G (Fintype.card Q - #(out δ v)) := by
  obtain ⟨w,hw,h⟩ := shrink_set hu hv hc univ (fun _ ↦ hv _)
  rw [card_univ] at h
  exact ⟨w, le_antisymm hw (hv _), h⟩

/-- The two-sided comparison can be used even without any LP package. -/
theorem threshold_range (hu : Upper δ #(out δ v) c G) (hv : Bottom δ v)
    (hc : (pairs (Fintype.card Q) : ℝ) ≤ c) (hf : PriceRow δ c f)
    (hs : ∀ w, #(out δ w) = #(out δ v) → v.length ≤ w.length) :
    (∑ x, f x) - c * #(out δ v) ≤ (v.length : ℝ) ∧
      (v.length : ℝ) ≤ bill (pairs (Fintype.card Q)) G (Fintype.card Q - #(out δ v)) := by
  obtain ⟨w,hw,h⟩ := round_full hu hv hc
  exact ⟨sub_le_iff_le_add.mpr (upper_of_word δ c v f hf), (Nat.cast_le.mpr (hs _ hw)).trans h⟩

end Cerny173
