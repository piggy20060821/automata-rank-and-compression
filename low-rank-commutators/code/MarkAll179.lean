/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkAccount179

/-!
# A single finite representative for each affordable operation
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

variable {μ η G : Law A} {y : Q} {σ e : ℝ}

theorem post_same (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A) (y : Q)
    (eq : run δ u = run δ w) :
    raw δ P (post μ u) = raw δ P (post μ w) ∧ held δ P (post μ u) = held δ P (post μ w) ∧
    misses δ P (post μ u) v y = misses δ P (post μ w) v y := by
  have a : act δ u = act δ w := by rw [Cerny123.act,Cerny123.act,eq]
  constructor
  · rw [raw_post,raw_post,a]
  constructor
  · ext x
    simp only [held,post_eval,go,eq,run_cat]
  simp only [misses,post_eval,error,act_cat,a]

omit [DecidableEq Q] in
theorem reps (δ : A → Q → Q) (lp : 0 ≤ L) :
    ∃ S : Finset (List A), S.Nonempty ∧ (∀ a ∈ S, (a.length:ℝ) ≤ L) ∧
      ∀ a : List A, (a.length:ℝ) ≤ L → ∃ b ∈ S, run δ a = run δ b := by
  obtain ⟨T,r⟩ := menu_set δ
  let S := T.filter (fun a ↦ (a.length:ℝ) ≤ L)
  have t (a : List A) (ha : (a.length:ℝ) ≤ L) :
      ∃ b ∈ S, run δ a = run δ b := by
    obtain ⟨b,m,eq,l⟩ := r a
    exact ⟨b,mem_filter.mpr ⟨m,(Nat.cast_le.mpr l).trans ha⟩,eq.symm⟩
  obtain ⟨b,m,_⟩ := t [] (by simpa using lp)
  exact ⟨S,⟨b,m⟩,fun _ h ↦ (mem_filter.mp h).2,t⟩

def charge (δ : A → Q → Q) (P : Finset Q) (μ η G : Law A) (s : ℝ)
    (v : List A) (y : Q) (σ τ : ℝ) :=
  mixeval μ η s (fun ν ↦ bill δ P G ν v y σ τ)

theorem charge_nn (δ : A → Q → Q) (P : Finset Q) (h : Frame μ η G s) (v : List A)
    (y : Q) (sp : 0 < σ) (tp : 0 < τ) : 0 ≤ charge δ P μ η G s v y σ τ := by
  rw [charge,mixeq]
  exact add_nonneg (add_nonneg (bill_nn δ P h.prob.gen h.base.gen v y sp tp)
    (h.gen.nn fun u ↦ bill_nn δ P h.prob.gen (h.base.gen.post u) v y sp tp))
    (mul_nonneg h.sl (bill_nn δ P h.prob.gen (Generated.pure _) v y sp tp))

theorem Cert.every (c : Cert δ P μ η S L ρ) (h : Frame μ η G s)
    (rep : ∀ a : List A, (a.length:ℝ) ≤ L → ∃ b ∈ S, run δ a = run δ b)
    (scale : Scale (Fintype.card Q) σ τ ρ ε e k)
    (h₀ : Calm δ P μ v y ε) (h₁ : Calm δ P G v y ε)
    (cheap : charge δ P μ η G s v y σ τ < k) :
    ∀ a : List A, (a.length:ℝ) ≤ L → Steady δ P μ v y ρ ε e a := by
  rw [charge,mixeq] at cheap
  have rem := mul_nonneg h.sl (bill_nn δ P h.prob.gen (Generated.pure []) v y scale.sp scale.tp)
  intro a ha
  obtain ⟨b,m,eq⟩ := rep a ha
  have l := c.screen scale h.prob.gen h₀ h₁ ((le_add_of_nonneg_right rem).trans_lt cheap) b m
  obtain ⟨r,t,z⟩ := post_same δ P μ v y eq
  constructor
  · rw [r]; exact l.raw
  · rw [t]; exact l.held
  rw [z]; exact l.miss

#print axioms Cert.every

end Cerny179.Mark
