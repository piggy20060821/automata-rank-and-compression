/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mixing149

/-!
# Counting actual sources rather than distinct outputs
-/

@[expose] public section

noncomputable section

namespace Cerny149

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X S F : Finset Q} {x y z : Q} {u v w : List A}
    {n m k j t H L B J K : ℕ} {d b ε : ℝ} {f g h r : Q → ℝ}
    {I U : Type*} [Fintype I] [Fintype U] {p : I → ℝ} {q : U → ℝ}
    {W : I → List A} {V : U → List A}

def ones (X : Finset Q) (x : Q) : ℝ := if x ∈ X then 1 else 0

omit [Fintype Q] in
theorem ones_nonneg (X : Finset Q) : 0 ≤ ones X := by
  intro y
  simp only [Pi.zero_apply,ones]
  split <;> simp

theorem mass_ones (X : Finset Q) : mass (ones X) = (X.card:ℝ) := by
  simp [mass,ones]

def sources (δ : A → Q → Q) (X : Finset Q) (w : List A) (S : Finset Q) :=
  X.filter (fun x ↦ run δ w x ∈ S)

omit [Fintype Q] in
theorem mem_sources : x ∈ sources δ X w S ↔ x ∈ X ∧ run δ w x ∈ S := mem_filter

theorem count_sources (δ : A → Q → Q) (X S : Finset Q) (w : List A) :
    ∑ y ∈ S, act δ w (ones X) y = ((sources δ X w S).card:ℝ) := by
  simp only [act_apply]
  rw [sum_comm]
  have a (x : Q) : (∑ y ∈ S, if run δ w x = y then ones X x else 0) =
      if x ∈ sources δ X w S then (1:ℝ) else 0 := by
    rw [sum_ite_eq]
    simp only [ones,mem_sources]
    split_ifs <;> simp_all
  simp only [a]
  simp

theorem count_mean (δ : A → Q → Q) (X S : Finset Q) (p : I → ℝ) (W : I → List A) :
    ∑ y ∈ S, mean δ p W (ones X) y =
      avg p (fun i ↦ ((sources δ X (W i) S).card:ℝ)) := by
  simp only [mean,avg]
  rw [sum_comm]
  simp only [← mul_sum,count_sources]

theorem Spread.count (m : Spread δ (ones X - b • ones F) L ε) :
    ∃ (I : Type uQ) (_ : Fintype I) (p : I → ℝ) (W : I → List A),
      Law p ∧ (∀ i, (W i).length ≤ L) ∧ ∀ S : Finset Q,
      avg p (fun i ↦ ((sources δ X (W i) S).card:ℝ)) ≤
        b * avg p (fun i ↦ ((sources δ F (W i) S).card:ℝ)) + ε := by
  obtain ⟨I,i,p,W,l,c,h⟩ := m
  refine ⟨I,i,p,W,l,c,fun S ↦ ?_⟩
  have a := h S
  simp only [mean_sub,mean_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    sum_sub_distrib,← mul_sum,count_mean] at a
  linarith

theorem Spread.compare (m : Spread δ (ones X - b • ones F) L ε)
    (lb : ∀ w : List A, w.length ≤ L → k ≤ (sources δ X w S).card)
    (ub : ∀ w : List A, w.length ≤ L → (sources δ F w S).card ≤ j)
    (hb : 0 ≤ b) : (k:ℝ) ≤ b*j + ε := by
  obtain ⟨I,i,p,W,l,c,h⟩ := m.count
  have a := l.mono (r:=fun _ ↦ (k:ℝ))
    (s:=fun i ↦ ((sources δ X (W i) S).card:ℝ)) fun i ↦ Nat.cast_le.mpr (lb _ (c i))
  have z := l.mono (s:=fun _ ↦ (j:ℝ))
    (r:=fun i ↦ ((sources δ F (W i) S).card:ℝ)) fun i ↦ Nat.cast_le.mpr (ub _ (c i))
  rw [l.constant] at a z
  exact a.trans ((h S).trans (add_le_add_left (mul_le_mul_of_nonneg_left z hb) _))

theorem compare_all [Nonempty Q] (sc : TransitiveAction δ)
    (hd : 0 < d) (small : d ≤ ε) (hb : 0 ≤ b)
    (gap : (Fintype.card Q:ℝ)*d ≤ b*F.card - X.card)
    (steps : (X.card:ℝ) ≤ ε + k*(d/2)) :
    Spread δ (ones X - b • ones F) (k*(Fintype.card Q-1)) ε := by
  refine mixing sc (smul_nonneg hb (ones_nonneg _)) (ones_nonneg _) hd small ?_ ?_
  · rwa [mass_smul,mass_ones,mass_ones]
  rwa [mass_ones]

#print axioms compare_all
#print axioms Spread.compare

end Cerny149
