/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import UniformReading177

/-!
# Signed comparisons at a single target set
-/

@[expose] public section

noncomputable section

namespace Cerny190

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Waves Cerny177.Quiet Cerny177.Short
open scoped Classical

namespace SignalTest

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y : Q} {u v w z : List A} {F : Finset Q}
    {I : Type} [Fintype I] {t : I → List A} {a : I → ℝ}
    {q s f : Q → ℝ} {b e r β C B : ℝ} {L H K l n : ℕ}

def fibre (δ : A → Q → Q) (v : List A) (y : Q) : Finset Q :=
  univ.filter (fun x ↦ run δ v x = y)

@[simp] theorem mem_fibre : x ∈ fibre δ v y ↔ run δ v x = y := by simp [fibre]

def hit (δ : A → Q → Q) (F : Finset Q) (w : List A) (x : Q) : ℝ :=
  if run δ w x ∈ F then 1 else 0

def read (δ : A → Q → Q) (F : Finset Q) (t : I → List A) (a : I → ℝ) (x : Q) : ℝ :=
  ∑ i, a i * hit δ F (t i) x

/-- The number of words is arbitrary. Costs use their actual lengths and
the sum of the absolute coefficients. Small negative leaks are allowed. -/
def Exposes (δ : A → Q → Q) (L : ℕ) (C : ℝ) (F : Finset Q) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → List A) (a : I → ℝ) (x : Q),
    (∀ i, (t i).length ≤ L) ∧ (∑ i, a i) = 0 ∧
    (∑ i, |a i|)^2 ≤ C*(Fintype.card Q:ℝ) ∧
    ∀ p : Q, (if p = x then (1:ℝ) else 0) ≤
      read δ F t a p + 1/(2*Fintype.card Q:ℝ)

theorem read_at (δ : A → Q → Q) (f : Q → ℝ) (v : List A) (y : Q)
    (t : I → List A) (a : I → ℝ) :
    ∑ p, f p * read δ (fibre δ v y) t a p =
      ∑ i, a i * act δ (t i ++ v) f y := by
  simp only [read,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ ↦ ?_)
  rw [act_apply,mul_sum]
  refine sum_congr rfl (fun p _ ↦ ?_)
  simp only [hit,mem_fibre,run_cat,Function.comp_apply]
  split <;> ring

#print axioms read_at

end SignalTest

end Cerny190
