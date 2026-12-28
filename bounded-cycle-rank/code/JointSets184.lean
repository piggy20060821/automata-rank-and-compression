/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Coins184

/-!
# Union and thinning by an independent set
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
theorem union_rule (hp : Law p) (hq : Law q) (Y : I → Finset Q)
    (Z : J → Finset Q) (x : Q) :
    hit (product p q) (fun t ↦ Y t.1 ∪ Z t.2) x =
      hit p Y x + hit q Z x * (1-hit p Y x) := by
  have e (i : I) (j : J) : ones (Y i ∪ Z j) x =
      ones (Y i) x + (1-ones (Y i) x) * ones (Z j) x := by
    simp only [ones, mem_union]
    split_ifs <;> norm_num <;> tauto
  rw [hit, nest]
  simp only [e, avg_add, hq.constant, avg_mul]
  have a (i : I) : (1-ones (Y i) x) * hit q Z x = hit q Z x * (1-ones (Y i) x) :=
    mul_comm _ _
  change hit p Y x + avg p (fun i ↦ (1-ones (Y i) x) * hit q Z x) = _
  simp only [a, avg_mul, avg_sub, hp.constant]
  rfl

omit [Fintype Q] in
theorem inter_rule (p : I → ℝ) (q : J → ℝ) (Y : I → Finset Q)
    (Z : J → Finset Q) (x : Q) :
    hit (product p q) (fun t ↦ Y t.1 ∩ Z t.2) x = hit q Z x * hit p Y x := by
  have e (i : I) (j : J) : ones (Y i ∩ Z j) x = ones (Y i) x * ones (Z j) x := by
    simp only [ones, mem_inter]
    split_ifs <;> norm_num <;> tauto
  rw [hit, nest]
  simp only [e, avg_mul]
  change avg p (fun i ↦ ones (Y i) x * hit q Z x) = _
  simp_rw [fun i ↦ mul_comm (ones (Y i) x) (hit q Z x)]
  exact avg_mul _ _ _

omit [Fintype Q] in
theorem hit_mono (hp : Law p) {T : I → Finset Q} (sub : ∀ i, Y i ⊆ T i) :
    hit p Y ≤ hit p T := by
  intro x
  apply hp.mono
  intro i
  by_cases m : x ∈ Y i
  · simp [ones, m, sub i m]
  · rw [ones, ite_eq_right m]
    exact ones_nonneg (T i) x

theorem raise_to (hp : Law p) (Y : I → Finset Q)
    (hg : hit p Y ≤ g) (u : g ≤ 1) :
    ∃ (J : Type uQ) (_ : Fintype J) (q : J → ℝ) (Z : J → Finset Q),
      Law q ∧ hit (product p q) (fun t ↦ Y t.1 ∪ Z t.2) = g := by
  let f : Q → ℝ := fun x ↦ (g x - hit p Y x)/(1-hit p Y x)
  have l : 0 ≤ f := fun x ↦ div_nonneg (sub_nonneg.mpr (hg x))
    (sub_nonneg.mpr (hit_le_one hp Y x))
  have h : f ≤ 1 := by
    intro x
    change _ / (1-hit p Y x) ≤ (1:ℝ)
    exact div_le_one_of_le₀ (sub_le_sub (show g x ≤ 1 from u x) le_rfl) (sub_nonneg.mpr (hit_le_one hp Y x))
  obtain ⟨U, _, q, Z, hq, z⟩ := coins l h
  refine ⟨U, inferInstance, q, Z, hq, ?_⟩
  ext x
  rw [union_rule hp hq, z]
  unfold f
  by_cases m : 1-hit p Y x = 0
  · have b := hg x
    have c : g x ≤ 1 := u x
    rw [m, div_zero, zero_mul]
    linarith
  rw [div_mul_cancel₀ _ m]
  ring

theorem lower_to (hp : Law p) (Y : I → Finset Q)
    (l : 0 ≤ g) (hg : g ≤ hit p Y) :
    ∃ (J : Type uQ) (_ : Fintype J) (q : J → ℝ) (Z : J → Finset Q),
      Law q ∧ hit (product p q) (fun t ↦ Y t.1 ∩ Z t.2) = g := by
  let f : Q → ℝ := fun x ↦ g x / hit p Y x
  have l' : 0 ≤ f := fun x ↦ div_nonneg (l x) (hit_nonneg hp Y x)
  have h : f ≤ 1 := fun x ↦ div_le_one_of_le₀ (hg x) (hit_nonneg hp Y x)
  obtain ⟨U, _, q, Z, hq, z⟩ := coins l' h
  refine ⟨U, inferInstance, q, Z, hq, ?_⟩
  ext x
  rw [inter_rule, z]
  unfold f
  by_cases m : hit p Y x = 0
  · rw [m, mul_zero]
    exact le_antisymm (l x) ((hg x).trans m.le)
  rw [div_mul_cancel₀ _ m]

omit [Fintype Q] in
theorem thin_stable (hp : Law p) (hq : Law q) (st : Stable δ p Y θ)
    {T : I × J → Finset Q} (sub : ∀ j, T j ⊆ Y j.1) :
    Stable δ (product p q) T θ := by
  intro u
  rw [nest]
  apply le_trans _ (st u)
  apply hp.mono
  intro i
  apply le_trans _ (hq.constant (lost δ u (Y i))).le
  exact hq.mono fun j ↦ lost_mono δ u (sub (i,j))

theorem total (p : I → ℝ) (Y : I → Finset Q) :
    mass (hit p Y) = avg p (fun i ↦ ((Y i).card : ℝ)) := by
  simpa only [mass, univ_inter] using sum_hit p Y univ

end Fill

end Cerny184
