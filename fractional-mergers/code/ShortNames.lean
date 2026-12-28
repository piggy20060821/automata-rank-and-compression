/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import AllStates

/-!
# Reducing every finite fractional cover to one coordinate per transformation
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

variable {Q A I : Type} [Fintype Q] [DecidableEq Q] [Fintype I]
    {δ : A → Q → Q} {p : I → ℝ} {w : I → List A} {k : ℕ}

omit [Fintype Q] [DecidableEq Q] in
theorem name_exists (δ : A → Q → Q) (f : Q → Q) :
    ∃ v : List A, ∀ w : List A, run δ w = f → run δ v = f ∧ v.length ≤ w.length := by
  let E := {t : ℕ | ∃ u : List A, run δ u = f ∧ u.length = t}
  by_cases h : E.Nonempty
  · obtain ⟨v,eq,l⟩ := Nat.sInf_mem h
    exact ⟨v,fun w hw ↦ ⟨eq,l.le.trans (Nat.sInf_le ⟨w,hw,rfl⟩)⟩⟩
  exact ⟨[],fun u hu ↦ (h ⟨_,u,hu,rfl⟩).elim⟩

def shortName (δ : A → Q → Q) (f : Q → Q) : List A := (name_exists δ f).choose

omit [Fintype Q] [DecidableEq Q] in
theorem short_spec (δ : A → Q → Q) (u : List A) :
    run δ (shortName δ (run δ u)) = run δ u ∧ (shortName δ (run δ u)).length ≤ u.length :=
  (name_exists δ (run δ u)).choose_spec u rfl

def collectMass (δ : A → Q → Q) (p : I → ℝ) (w : I → List A) (f : Q → Q) : ℝ :=
  ∑ i, if run δ (w i) = f then p i else 0

theorem collect_law (δ : A → Q → Q) (p : I → ℝ) (w : I → List A) (d : (Q → Q) → ℝ) :
    ∑ f, collectMass δ p w f * d f = ∑ i, p i * d (run δ (w i)) := by
  simp only [collectMass,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ ↦ by rw [sum_ite_eq,ite_eq_left (mem_univ _)])

theorem collect_cover (h : Joint δ k p w) :
    Joint δ k (collectMass δ p w) (shortName δ) ∧
    bill (collectMass δ p w) (shortName δ) ≤ bill p w := by
  refine ⟨⟨fun f ↦ sum_nonneg fun i _ ↦ ite_nonneg (h.1 i) le_rfl,?_⟩,?_⟩
  · intro S sp sk
    rw [collect_law]
    simp only [go,(short_spec δ _).1]
    exact h.2 S sp sk
  rw [bill,collect_law]
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (short_spec δ (w i)).2) (h.1 i)

omit [Fintype Q] in
theorem cap_cover (h : Joint δ k p w) :
    Joint δ k (fun i ↦ min 1 (p i)) w ∧ bill (fun i ↦ min 1 (p i)) w ≤ bill p w := by
  have nn i := le_min zero_le_one (h.1 i)
  refine ⟨⟨nn,?_⟩,sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (min_le_right _ _) (Nat.cast_nonneg _)⟩
  intro S sp sk
  by_cases high : ∃ i, (go δ S (w i)).card = 1 ∧ 1 ≤ p i
  · obtain ⟨j,hj,up⟩ := high
    have a := single_le_sum (s:=univ)
      (f:=fun i ↦ min 1 (p i) * (if (go δ S (w i)).card = 1 then 1 else 0))
      (fun i _ ↦ mul_nonneg (nn i) (ite_nonneg zero_le_one le_rfl)) (mem_univ j)
    simpa only [hj,↓reduceIte,min_eq_left up,mul_one] using a
  push Not at high
  refine (h.2 S sp sk).trans_eq (sum_congr rfl fun i _ ↦ ?_)
  split
  next he => simp only [min_eq_right (high i he).le]
  simp

end Limit
end Cerny195
