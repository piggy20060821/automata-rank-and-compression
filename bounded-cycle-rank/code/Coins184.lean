/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Envelope184
public import CommonLoss174
public import Marginals174

/-!
# Finite random sets with prescribed membership probabilities
-/

@[expose] public section

noncomputable section

namespace Cerny184

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149
open scoped Classical

open Cerny174 Cerny174.Events

namespace Fill
universe uQ uA uI
variable {Q : Type uQ} {A : Type uA} {I : Type uI}
    [Fintype Q] [DecidableEq Q] [Fintype I] {δ : A → Q → Q}
    {f g h G w : Q → ℝ} {p : I → ℝ} {W : I → List A}
    {u v : List A} {L T k j : ℕ} {d b c B a γ θ ρ ε : ℝ} {x : Q}
    {X R S : Finset Q} {Y : I → Finset Q}
    {J : Type uQ} [Fintype J] {q : J → ℝ} {Z : J → Finset Q}

omit [Fintype Q] in
theorem hit_nonneg (hp : Law p) (Y : I → Finset Q) (x : Q) : 0 ≤ hit p Y x :=
  sum_nonneg fun i _ ↦ mul_nonneg (hp.1 i) (ones_nonneg (Y i) x)

def flip (p : I → ℝ) (b : ℝ) : I ⊕ I → ℝ :=
  Sum.elim (fun i ↦ b*p i) (fun i ↦ (1-b)*p i)

theorem flip_law (hp : Law p) (l : 0 ≤ b) (u : b ≤ 1) : Law (flip p b) := by
  constructor
  · rintro (i | i)
    · exact mul_nonneg l (hp.1 i)
    · exact mul_nonneg (sub_nonneg.mpr u) (hp.1 i)
  · simp only [flip, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_sum, hp.2]
    ring

theorem flip_avg (p : I → ℝ) (b : ℝ) (r : I ⊕ I → ℝ) :
    avg (flip p b) r = b * avg p (fun i ↦ r (.inl i)) + (1-b) * avg p (fun i ↦ r (.inr i)) := by
  simp [flip, avg, Fintype.sum_sum_type, mul_sum, mul_assoc]

theorem coins_on (hf : 0 ≤ f) (hf' : f ≤ 1) (S : Finset Q) :
    ∃ (J : Type uQ) (_ : Fintype J) (q : J → ℝ) (Z : J → Finset Q),
      Law q ∧ ∀ x ∈ S, hit q Z x = f x := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨Option Q, inferInstance, point none, fun _ ↦ ∅, point_law _, by simp⟩
  | @insert y S hy ih =>
    obtain ⟨U, _, π, T, hπ, hz⟩ := ih
    let Z : U ⊕ U → Finset Q := Sum.elim (fun i ↦ insert y (T i)) (fun i ↦ (T i).erase y)
    refine ⟨U ⊕ U, inferInstance, flip π (f y), Z, flip_law hπ (hf y) (hf' y), ?_⟩
    intro x hx
    rw [hit, flip_avg]
    rcases mem_insert.mp hx with rfl | a
    · simp [Z, ones, hπ.constant]
    · have h : x ≠ y := by rintro rfl; exact hy a
      have h' := hz x a
      simp only [Z, Sum.elim_inl, Sum.elim_inr, ones, mem_insert, mem_erase, h,
        false_or, ne_eq, not_false_eq_true, true_and]
      unfold hit ones at h'
      rw [h']
      ring

theorem coins (hf : 0 ≤ f) (hf' : f ≤ 1) :
    ∃ (J : Type uQ) (_ : Fintype J) (q : J → ℝ) (Z : J → Finset Q),
      Law q ∧ hit q Z = f := by
  obtain ⟨U, _, r, T, hr, hr'⟩ := coins_on hf hf' univ
  exact ⟨U, inferInstance, r, T, hr, funext fun x ↦ hr' x (mem_univ x)⟩

theorem nest (p : I → ℝ) (q : J → ℝ) (r : I × J → ℝ) :
    avg (product p q) r = avg p fun i ↦ avg q fun j ↦ r (i,j) := by
  simp [avg, product, Fintype.sum_prod_type, mul_sum, mul_assoc]

end Fill

end Cerny184
