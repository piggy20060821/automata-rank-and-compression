/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import FieldThin179

/-!
# An active final layer of defect at most two gives a companion for either omission
-/

@[expose] public section

noncomputable section

namespace Cerny179.Priced

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

open Function

variable {D : Q → ℝ} {S U V : Finset Q} {m d : ℕ} {F : (Q → ℝ) → Prop}

variable {Λ Y : Finset ℝ} {ρ η X C : ℝ} {g' : Q → ℝ}

variable {Y₀ : Finset Q}

theorem Reserve.gap_companion (s : Reserve δ v p f Y₀ H T ε X η)
    (sc : TransitiveAction δ) (hy : y ∈ Y₀) (mf : β*Fintype.card Q ≤ mass f)
    (defect : Fintype.card Q ≤ (out δ [b]).card+2)
    (cap : (2*K+5)*Fintype.card Q ≤ H)
    (few : Frequencies δ b K v y) (small : 2^(K+1)*η < β)
    (gap : Gap δ b t v y) (lt : t.length ≤ 2*Fintype.card Q)
    (omitted : i ∉ out δ [b]) :
    ∃ j, i ≠ j ∧ univ \ out δ [b] = {i,j} ∧
      Balanced δ f (p.length+2*H) (2^(K+1)*η) i j := by
  let D := contrast δ b (t++v) y
  have sign : Signed D := by
    intro z
    unfold D contrast
    split <;> split <;> norm_num
  have nonzero : ∃ z, D z ≠ 0 := by
    obtain ⟨z,hz⟩ := gap.some_diff
    refine ⟨z,?_⟩
    unfold D contrast
    split <;> split
    · exact (hz (iff_of_true ‹_› ‹_›)).elim
    · norm_num
    · norm_num
    · exact (hz (iff_of_false ‹_› ‹_›)).elim
  have zero (z : Q) : D (δ b z) = 0 := by
    unfold D contrast
    rw [if_congr (gap.same z) rfl rfl,sub_self]
  have time : Fintype.card Q ≤ p.length+2*H := by have := s.size; omega
  have q : QuietRow δ f (p.length+2*H) (2^(K+1)*η) D := by
    intro w lw
    rw [reading, show D = contrast δ b (t++v) y from rfl,contrast_sum]
    exact s.forecast hy lw lt cap (few _ lt)
  obtain ⟨z,j,ne,eq,_,_,bal⟩ := pair_residual sign nonzero zero defect sc s.nn mf time small q
  have mi : i ∈ ({z,j} : Finset Q) := eq ▸ mem_sdiff.mpr ⟨mem_univ _,omitted⟩
  rw [mem_insert,mem_singleton] at mi
  rcases mi with rfl|rfl
  · exact ⟨_,ne,eq,bal⟩
  exact ⟨_,ne.symm,eq.trans (pair_comm ..),bal.symm⟩

theorem Reserve.omitted_companion (s : Reserve δ v p f Y₀ H T ε X η)
    (sc : TransitiveAction δ) (hy : y ∈ Y₀) (mf : β*Fintype.card Q ≤ mass f)
    (defect : Fintype.card Q ≤ (out δ [b]).card+2)
    (cap : (2*K+5)*Fintype.card Q ≤ H)
    (few : Frequencies δ b K v y) (small : 2^(K+1)*η < β)
    (yes : run δ (t++v) i = y) (no : ∀ z, run δ ([b]++t++v) z ≠ y) :
    ∃ j, i ≠ j ∧ univ \ out δ [b] = {i,j} ∧
      Balanced δ f (p.length+2*H) (2^(K+1)*η) i j := by
  obtain ⟨a,la,gap⟩ := avoid_gap ⟨i,yes⟩ no
  apply s.gap_companion sc hy mf defect cap few small gap la
  intro hit
  obtain ⟨z,_,rfl⟩ := mem_go.mp hit
  exact no z yes

#print axioms Reserve.gap_companion
#print axioms Reserve.omitted_companion

end Cerny179.Priced
