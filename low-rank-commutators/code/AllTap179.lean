/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import LastMatrix179
public import PricePeel179

/-!
# Extending simultaneous projected equalities from short tests to all continuations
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

def evaluate (a : Q → Q) (m : ℕ) (g : Q → ℝ) : (Q → ℝ) →ₗ[ℝ] ℝ where
  toFun D := reading g (tap a D m)
  map_add' := by
    intro D E
    simp only [reading,tap,Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    ring
  map_smul' := by
    intro x D
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,reading,tap,mul_sum]
    apply sum_congr rfl
    intro z _
    ring

theorem all_taps (a : Q → Q) (g : Q → ℝ) (m : ℕ)
    (short : ∀ t : List A, t.length ≤ Fintype.card Q →
      reading g (tap a (atCut δ (t++v) y) m) = 0)
    (w : List A) : reading g (tap a (atCut δ (w++v) y) m) = 0 := by
  by_cases vis : ∃ z, run δ v z = y
  · have ne : atCut δ v y ≠ 0 := by
      obtain ⟨z,hz⟩ := vis
      intro eq
      have bad := congrFun eq z
      simp [atCut,hz] at bad
    by_contra no
    have non : evaluate a m g (Cerny133.Witness.act (see δ) (atCut δ v y) w) ≠ 0 := by
      rw [see_cut]
      exact no
    obtain ⟨t,lt,h⟩ := Cerny133.Witness.short_witness (see δ) (atCut δ v y) ne
      (Fintype.card Q) (by rw [Module.finrank_pi]; omega) (evaluate a m g) w non
    rw [see_cut] at h
    exact h (short t lt)
  have dark (z : Q) : atCut δ (w++v) y z = 0 := by
    rw [atCut,run_cat,comp_apply]
    exact ite_eq_right (fun hit ↦ vis ⟨_,hit⟩)
  simp only [reading,tap,dark,sub_self,mul_zero,sum_const_zero]

theorem tap_atCut (δ : A → Q → Q) (b : A) (m : ℕ) (s : List A) (y : Q) :
    tap (δ b) (atCut δ s y) m = contrast δ b (List.replicate m b ++ s) y := by
  ext i
  simp only [tap,atCut,contrast,run_cat,comp_apply,reps]

theorem tap_ternary (δ : A → Q → Q) (b : A) (m : ℕ) (s : List A) (y z : Q) :
    tap (δ b) (atCut δ s y) m z ∈ ({-1,0,1} : Finset ℝ) := by
  unfold tap atCut
  split <;> split <;> norm_num

theorem Reserve.tap_quiet (s : Reserve δ v p f Y₀ H T ε X η)
    (hy : y ∈ Y₀) (cap : (2*K+5)*Fintype.card Q ≤ H)
    (few : Frequencies δ b K v y) (lm : m ≤ Fintype.card Q)
    (lt : t.length ≤ Fintype.card Q) :
    QuietRow δ f (p.length+2*H) (2^(K+1)*η) (tap (δ b) (atCut δ (t++v) y) m) := by
  intro u lu
  have low : (List.replicate m b++t).length ≤ 2*Fintype.card Q := by
    rw [List.length_append,List.length_replicate]
    omega
  have q := s.forecast hy lu low cap (few _ low)
  rw [List.append_assoc] at q
  rw [tap_atCut,reading,contrast_sum]
  exact q

#print axioms all_taps
#print axioms Reserve.tap_quiet

end Cerny179.Priced
