/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Orbits192

/-!
# A finite positive lottery with one designated path for each ordered pair
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny191.Two Cerny192.Game

namespace Many

universe uQ uA uI uJ
variable {Q : Type uQ} {A : Type uA} {I : Type uI} {J : Type uJ}
    {δ : A → Q → Q} {a : List A} {b q : ℕ} {R : I → Finset Q}

/-- Each of the two summands receives probability one half. -/
def halves (I J : Type*) [Fintype I] [Fintype J] : I ⊕ J → ℝ :=
  Sum.elim (fun _ ↦ 1 / (2 * (Fintype.card I : ℝ))) (fun _ ↦ 1 / (2 * (Fintype.card J : ℝ)))

theorem halves_pos [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (j : I ⊕ J) :
    0 < halves I J j := by
  have pi : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have pj : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  cases j with
  | inl _ => exact div_pos (by norm_num) (mul_pos (by norm_num) pi)
  | inr _ => exact div_pos (by norm_num) (mul_pos (by norm_num) pj)

theorem halves_total (I J : Type*) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] :
    ∑ j, halves I J j = 1 := by
  have pi : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have pj : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_sum_type]
  simp only [halves, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem halves_pair {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    (few : Fintype.card I ≤ q) (i k : I) :
    1 / (2 * (q : ℝ) ^ 2) ≤ halves (I × I) J (.inl (i, k)) := by
  have pi : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hi : (Fintype.card I : ℝ) ≤ q := by exact_mod_cast few
  simp only [halves, Sum.elim_inl, Fintype.card_prod, Nat.cast_mul, pow_two]
  exact one_div_le_one_div_of_le (mul_pos (by norm_num) (mul_pos pi pi))
    (mul_le_mul_of_nonneg_left (mul_self_le_mul_self pi.le hi) (by norm_num))

variable [Fintype Q] [DecidableEq Q]

/-- Use a single word per short transformation, regardless of the alphabet universe. -/
theorem short_menu (δ : A → Q → Q) [Nonempty Q] :
    ∃ (H : Type uQ) (_ : Fintype H) (V : H → List A), Nonempty H ∧
      (∀ j, (V j).length < Fintype.card Q) ∧
      ∀ v : List A, v.length < Fintype.card Q → ∃ j, run δ (V j) = run δ v := by
  let H := {f : Q → Q // ∃ v : List A, v.length < Fintype.card Q ∧ run δ v = f}
  choose V short eq using fun j : H ↦ j.property
  refine ⟨H, inferInstance, V, ⟨⟨run δ [], [], Fintype.card_pos, rfl⟩⟩, short, ?_⟩
  exact fun v hv ↦ ⟨⟨run δ v, v, hv, rfl⟩, eq _⟩

theorem make_front {I : Type uQ} [Fintype I] [Nonempty I] [Nonempty Q]
    {R : I → Finset Q} (P : Orbits δ a R) (sc : TransitiveAction δ)
    (few : Fintype.card I ≤ q) :
    ∃ (J : Type uQ) (_ : Fintype J), Nonempty (Front P q J) := by
  obtain ⟨H, hh, V, hne, short, full⟩ := short_menu δ
  choose path len visit using fun ij : I × I ↦ P.route sc ij.1 ij.2
  let u : (I × I) ⊕ H → List A := Sum.elim path V
  refine ⟨(I × I) ⊕ H, inferInstance, ⟨u, halves _ _, halves_pos, halves_total _ _, ?_, ?_, ?_⟩⟩
  · rintro (ij|j)
    · exact len ij
    · exact short j
  · intro v hv
    obtain ⟨j, eq⟩ := full v hv
    exact ⟨.inr j, eq⟩
  · exact fun i k ↦ ⟨.inl (i, k), halves_pair few i k, visit (i, k)⟩

end Many

end Cerny192
