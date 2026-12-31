/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkLaws179

/-!
# Pushes of counts, supports and occupied conditional markers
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

variable {μ : Law A} {y : Q} {φ : ℝ → ℝ}

/-- Mean row before an external terminal, with multiplicities. -/
def raw (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (x : Q) :=
  μ fun u ↦ act δ u (ones P) x

/-- Mean physical support before an external terminal. -/
def held (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (x : Q) :=
  μ fun u ↦ ones (go δ P u) x

/-- Error at the terminal, recorded only when the marker x was physically occupied. -/
def tagged (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A)
    (y : Q) (φ : ℝ → ℝ) (x : Q) :=
  μ fun u ↦ ones (go δ P u) x * φ (error δ (u++v) (ones P) y)

def costAt (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A)
    (y : Q) (τ : ℝ) (φ : ℝ → ℝ) :=
  ∑ x, view τ (raw δ P μ x) (tagged δ P μ v y φ x)

theorem eval_act (δ : A → Q → Q) (u : List A) (μ : Law A) (f : List A → Q → ℝ) (y : Q) :
    μ (fun a ↦ act δ u (f a) y) = act δ u (fun x ↦ μ (fun a ↦ f a x)) y := by
  simp only [act_apply]
  rw [eval_sum μ univ (fun x a ↦ if run δ u x = y then f a x else 0)]
  apply sum_congr rfl
  intro x _
  by_cases h : run δ u x = y
  · simp [h]
  simp [h]
  exact map_zero μ

theorem raw_post (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (u : List A) :
    raw δ P (post μ u) = act δ u (raw δ P μ) := by
  ext x
  unfold raw
  rw [post_eval,← eval_act δ u μ (fun a ↦ act δ a (ones P)) x]
  simp only [act_cat]

theorem held_post (δ : A → Q → Q) (P : Finset Q) (h : Generated μ) (u : List A) :
    held δ P (post μ u) ≤ act δ u (held δ P μ) := by
  intro x
  unfold held
  rw [post_eval,← eval_act δ u μ (fun a ↦ ones (go δ P a)) x]
  apply h.mono
  intro a
  rw [go_append]
  exact Cerny178.Physical.ones_move δ (go δ P a) u x

theorem raw_nn (δ : A → Q → Q) (P : Finset Q) (h : Generated μ) : 0 ≤ raw δ P μ :=
  fun x ↦ h.nn fun u ↦ act_nonneg δ u (ones_nonneg P) x

theorem tagged_nn (δ : A → Q → Q) (P : Finset Q) (h : Generated μ) (v : List A)
    (y : Q) (hp : ∀ z, 0 ≤ φ z) : 0 ≤ tagged δ P μ v y φ :=
  fun x ↦ h.nn fun u ↦ mul_nonneg (ones_nonneg (go δ P u) x) (hp _)

theorem tagged_zero (δ : A → Q → Q) (P : Finset Q) (h : Generated μ) (v : List A)
    (y : Q) (φ : ℝ → ℝ) (x : Q) :
    raw δ P μ x = 0 → tagged δ P μ v y φ x = 0 := by
  induction h with
  | zero => exact fun _ ↦ rfl
  | pure u =>
    intro e
    have b := Cerny178.Physical.ones_move δ P u x
    change act δ u (ones P) x = 0 at e
    have q := le_antisymm (b.trans e.le) (ones_nonneg _ x)
    simp only [tagged,atom_eval,q,zero_mul]
  | @scale ν c _ _ ih =>
    change c * raw δ P ν x = 0 → c * tagged δ P ν v y φ x = 0
    intro e
    exact mul_eq_zero.mpr ((mul_eq_zero.mp e).imp_right ih)
  | @add ν ξ l r ih jh =>
    change raw δ P ν x + raw δ P ξ x = 0 →
      tagged δ P ν v y φ x + tagged δ P ξ v y φ x = 0
    intro e
    have b : 0 ≤ raw δ P ν x := raw_nn δ P l x
    have c : 0 ≤ raw δ P ξ x := raw_nn δ P r x
    rw [ih (by linarith only [e,c,b]),jh (by linarith only [e,c,b]),zero_add]

theorem tagged_post (δ : A → Q → Q) (P : Finset Q) (h : Generated μ) (u v : List A)
    (y : Q) (hp : ∀ z, 0 ≤ φ z) :
    tagged δ P (post μ u) v y φ ≤ act δ u (tagged δ P μ (u++v) y φ) := by
  intro x
  let f := fun a : List A ↦ φ (error δ (a++(u++v)) (ones P) y) • ones (go δ P a)
  have eq : tagged δ P μ (u++v) y φ = fun z ↦ μ (fun a ↦ f a z) := by
    ext z
    simp only [tagged,f,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [eq,← eval_act δ u μ f x,tagged,post_eval]
  apply h.mono
  intro a
  rw [go_append,List.append_assoc,mul_comm]
  simp only [f,map_smul,Pi.smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Cerny178.Physical.ones_move δ (go δ P a) u x) (hp _)

theorem costAt_post (δ : A → Q → Q) (P : Finset Q) (h : Generated μ) (u v : List A)
    (y : Q) (tp : 0 < τ) (hp : ∀ z, 0 ≤ φ z) :
    costAt δ P (post μ u) v y τ φ ≤ costAt δ P μ (u++v) y τ φ := by
  rw [costAt,raw_post,costAt]
  refine data_processing δ u tp (raw_nn δ P h) (tagged_zero δ P h _ _ _)
    (tagged_nn δ P (h.post u) v y hp) (tagged_post δ P h u v y hp) ?_
  rw [← raw_post]
  exact tagged_zero δ P (h.post u) _ _ _

#print axioms costAt_post

end Cerny179.Mark
