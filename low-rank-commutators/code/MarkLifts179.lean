/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkDeficit179

/-!
# Recovering one affine test and both scalar estimates from the same deficit
-/

@[expose] public section

noncomputable section

namespace Cerny179.Mark

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x d b r g₀ a k κ s B D E L M V γ ε τ ρ : ℝ} {j n l m H : ℕ}

variable {μ ν η G : Law A} {σ : ℝ}

/-- Allowed supporting slopes at a fixed centre. -/
theorem incline_range (δ : A → Q → Q) (P : Finset Q) (h : Generated G)
    (v : List A) (y : Q) (tp : 0 < τ) (φ : ℝ → ℝ) (p : ∀ t, 0 ≤ φ t) (x : Q) :
    0 ≤ incline δ P G v y τ φ x ∧ incline δ P G v y τ φ x ≤ 1 :=
  ratio_slope tp (raw_nn δ P h x) (tagged_nn δ P h v y p x)

theorem single_nn (δ : A → Q → Q) (P : Finset Q) (h : Generated G) (u : Generated ν)
    (v : List A) (y : Q) (tp : 0 < τ) (φ : ℝ → ℝ) (p : ∀ t, 0 ≤ φ t) (x : Q) :
    0 ≤ single δ P G ν v y τ φ x := by
  obtain ⟨l,k⟩ := incline_range δ P h v y tp φ p x
  exact gap_nn tp (raw_nn δ P u x) (tagged_zero δ P u v y φ x) l k

theorem bill_base (δ : A → Q → Q) (P : Finset Q) (h : Generated G) (u : Generated ν)
    (v : List A) (y : Q) (σ : ℝ) (tp : 0 < τ) :
    (Fintype.card Q:ℝ)*baseFee δ P G ν v y σ ≤ bill δ P G ν v y σ τ := by
  rw [bill]
  have p := sum_nonneg (s:=univ) fun x _ ↦ single_nn δ P h u v y tp excess excess_nn x
  have q := sum_nonneg (s:=univ) fun x _ ↦ single_nn δ P h u v y tp lack lack_nn x
  linarith only [p,q]

theorem bill_nn (δ : A → Q → Q) (P : Finset Q) (h : Generated G) (u : Generated ν)
    (v : List A) (y : Q) (sp : 0 < σ) (tp : 0 < τ) : 0 ≤ bill δ P G ν v y σ τ :=
  le_trans (mul_nonneg (Nat.cast_nonneg _) (add_nonneg
    (add_nonneg (sq_nonneg _) (rem_pos sp _ _)) (rem_pos sp _ _))) (bill_base δ P h u v y σ tp)

theorem bill_each (δ : A → Q → Q) (P : Finset Q) (h : Generated G) (u : Generated ν)
    (v : List A) (y : Q) (sp : 0 < σ) (tp : 0 < τ) (x : Q) :
    (reading δ P ν v y x).fee τ (incline δ P G v y τ excess x)
      (incline δ P G v y τ lack x) (Fintype.card Q:ℝ) (misses δ P G v y)
      ≤ bill δ P G ν v y σ τ := by
  have p := single_le_sum (fun z _ ↦ single_nn δ P h u v y tp excess excess_nn z) (mem_univ x)
  have q := single_le_sum (fun z _ ↦ single_nn δ P h u v y tp lack lack_nn z) (mem_univ x)
  have k : (misses δ P ν v y - misses δ P G v y)^2 ≤ baseFee δ P G ν v y σ :=
    (le_add_of_nonneg_right (rem_pos sp _ _)).trans (le_add_of_nonneg_right (rem_pos sp _ _))
  change single δ P G ν v y τ excess x + single δ P G ν v y τ lack x +
    (Fintype.card Q:ℝ)*(misses δ P ν v y - misses δ P G v y)^2 ≤ _
  rw [bill]
  linarith only [p,q,mul_le_mul_of_nonneg_left k
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card Q))]

theorem bill_error (δ : A → Q → Q) (P : Finset Q) (h : Generated G) (u : Generated ν)
    (v : List A) (y : Q) (sp : 0 < σ) (tp : 0 < τ) :
    let q := bill δ P G ν v y σ τ
    let n := (Fintype.card Q:ℝ)
    n*(misses δ P ν v y-misses δ P G v y)^2 ≤ q ∧
    n*rem σ (error δ v (raw δ P G) y) (error δ v (raw δ P ν) y) ≤ q ∧
    n*rem σ (error δ v (held δ P G) y) (error δ v (held δ P ν) y) ≤ q := by
  have a := rem_pos sp (error δ v (raw δ P G) y) (error δ v (raw δ P ν) y)
  have b := rem_pos sp (error δ v (held δ P G) y) (error δ v (held δ P ν) y)
  have c := sq_nonneg (misses δ P ν v y-misses δ P G v y)
  refine ⟨?_,?_,?_⟩ <;> apply le_trans _ (bill_base δ P h u v y σ tp) <;>
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _) <;>
    unfold baseFee <;> linarith only [a,b,c]

#print axioms bill_each
#print axioms bill_error

end Cerny179.Mark
