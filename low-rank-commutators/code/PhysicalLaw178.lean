/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import UniformReading177

/-!
# Finite laws of genuine pushes with multiplicities and the original length account
-/

@[expose] public section

noncomputable section

namespace Cerny178.Physical

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x d b r g₀ a k s B D E L M V γ ε τ ρ : ℝ} {j n l m H : ℕ}

/-- A finite nonnegative law of total weight c and total length cost at most
d. All leaves start from one fixed image P, with original multiplicities. -/
inductive Paid (δ : A → Q → Q) (P : Finset Q) : ℝ → ℝ → (Q → ℝ) → Prop where
  | zero : Paid δ P 0 0 0
  | play (u : List A) : Paid δ P 1 u.length (act δ u (ones P))
  | scale {c d : ℝ} {f : Q → ℝ} (a : ℝ) (nn : 0 ≤ a) (law : Paid δ P c d f) :
      Paid δ P (a*c) (a*d) (a • f)
  | add {c d a b : ℝ} {f g : Q → ℝ} (left : Paid δ P c d f) (right : Paid δ P a b g) :
      Paid δ P (c+a) (d+b) (f+g)
  | raise {c d b : ℝ} {f : Q → ℝ} (law : Paid δ P c d f) (le : d ≤ b) :
      Paid δ P c b f

theorem Paid.info (h : Paid δ P c d f) :
    0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ f ∧ mass f = c*P.card := by
  induction h with
  | zero => simp [mass]
  | play u =>
    exact ⟨zero_le_one,Nat.cast_nonneg _,act_nonneg δ _ (ones_nonneg _),
      by rw [mass_act,mass_ones,one_mul]⟩
  | scale a nn _ ih =>
    exact ⟨mul_nonneg nn ih.1,mul_nonneg nn ih.2.1,smul_nonneg nn ih.2.2.1,
      by rw [mass_smul,ih.2.2.2,mul_assoc]⟩
  | add _ _ l r =>
    exact ⟨add_nonneg l.1 r.1,add_nonneg l.2.1 r.2.1,add_nonneg l.2.2.1 r.2.2.1,
      by rw [mass_add,l.2.2.2,r.2.2.2,add_mul]⟩
  | raise _ le ih => exact ⟨ih.1,ih.2.1.trans le,ih.2.2⟩

theorem Paid.follow (h : Paid δ P c d f) (u : List A) :
    Paid δ P c (d+c*u.length) (act δ u f) := by
  induction h with
  | zero => simpa using Paid.zero (δ := δ) (P := P)
  | play w =>
    rw [one_mul,← Nat.cast_add,← List.length_append,← act_cat]
    exact Paid.play _
  | scale a nn _ ih =>
    rw [map_smul,mul_assoc,← mul_add]
    exact Paid.scale a nn ih
  | @add c d a b _ _ _ _ l r =>
    rw [map_add,show d+b+(c+a)*u.length = d+c*u.length+(b+a*u.length) by ring]
    exact l.add r
  | raise _ le ih => exact ih.raise (add_le_add_left le _)

theorem Paid.discount (h : Paid δ P 1 d f) (rl : 0 ≤ ρ) (ru : ρ ≤ 1)
    (hl : 1 ≤ B*(1-ρ)) (u : List A) :
    Paid δ P 1 (d+B) (moved δ ρ f u) := by
  have h₁ := Paid.scale _ (sub_nonneg.mpr (pow_le_one₀ rl ru (n:=u.length))) h
  have h₂ := Paid.scale _ (pow_nonneg rl u.length) (h.follow u)
  have h₃ := h₁.add h₂
  simp only [one_mul,mul_one,sub_add_cancel] at h₃
  exact h₃.raise (by linarith only [time_bound rl ru hl u.length])

theorem Paid.batch {I : Type*} (R : Finset I) (w : I → ℝ) (g : I → Q → ℝ)
    (nn : ∀ i ∈ R, 0 ≤ w i) (good : ∀ i ∈ R, Paid δ P 1 d (g i)) :
    Paid δ P (∑ i ∈ R, w i) ((∑ i ∈ R, w i)*d) (∑ i ∈ R, w i • g i) := by
  induction R using Finset.induction_on with
  | empty => simp only [sum_empty,zero_mul];exact Paid.zero
  | @insert i R hi ih =>
    rw [sum_insert hi,sum_insert hi,add_mul]
    have one := Paid.scale _ (nn i (mem_insert_self ..)) (good i (mem_insert_self ..))
    rw [mul_one] at one
    exact one.add (ih (fun j m ↦ nn _ (mem_insert_of_mem m))
      (fun j m ↦ good _ (mem_insert_of_mem m)))

#print axioms Paid.discount
#print axioms Paid.batch

end Cerny178.Physical
