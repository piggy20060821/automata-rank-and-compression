/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkTransport179
public import MarkDesign179

/-!
# Finite weighted histories and insertion of a common true word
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

/-- Expectations on words. Finiteness is recorded separately by Generated. -/
abbrev Law (A : Type*) := (List A → ℝ) →ₗ[ℝ] ℝ

def atom (u : List A) : Law A := LinearMap.proj u

def post (μ : Law A) (u : List A) : Law A where
  toFun k := μ (fun v ↦ k (v++u))
  map_add' f g := map_add μ (fun v ↦ f (v++u)) (fun v ↦ g (v++u))
  map_smul' r f := map_smul μ r (fun v ↦ f (v++u))

def cost (μ : Law A) := μ (fun u ↦ u.length)

/-- A finite mixture, allowing unnormalized input weights. -/
inductive Generated : Law A → Prop where
  | zero : Generated 0
  | pure (u : List A) : Generated (atom u)
  | scale {μ : Law A} (c : ℝ) (nn : 0 ≤ c) (h : Generated μ) : Generated (c • μ)
  | add {μ ν : Law A} (l : Generated μ) (r : Generated ν) : Generated (μ+ν)

structure Prob (μ : Law A) : Prop where
  gen : Generated μ
  unit : μ 1 = 1

variable {μ ν : Law A} {k l : List A → ℝ}

@[simp] theorem atom_eval (u : List A) (k : List A → ℝ) : atom u k = k u := rfl

@[simp] theorem post_eval (μ : Law A) (u : List A) (k : List A → ℝ) :
    post μ u k = μ (fun v ↦ k (v++u)) := rfl

theorem Generated.nn (h : Generated μ) (p : ∀ u, 0 ≤ k u) : 0 ≤ μ k := by
  induction h with
  | zero => exact le_rfl
  | pure u => exact p u
  | scale c nn _ ih => exact mul_nonneg nn ih
  | add _ _ l r => exact add_nonneg l r

theorem Generated.mono (h : Generated μ) (p : ∀ u, k u ≤ l u) : μ k ≤ μ l := by
  have g := h.nn (k:=l-k) fun u ↦ sub_nonneg.mpr (p u)
  rwa [map_sub,sub_nonneg] at g

theorem Generated.post (h : Generated μ) (u : List A) : Generated (Mark.post μ u) := by
  induction h with
  | zero => exact .zero
  | pure w => exact .pure (w++u)
  | scale c nn _ ih => exact .scale c nn ih
  | add _ _ l r => exact .add l r

theorem Generated.sum {I : Type*} (S : Finset I) (f : I → Law A)
    (h : ∀ i ∈ S, Generated (f i)) : Generated (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact .add (h i (mem_insert_self ..)) (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem prob_atom (u : List A) : Prob (atom u) := ⟨.pure _,rfl⟩

theorem Prob.post (h : Prob μ) (u : List A) : Prob (Mark.post μ u) :=
  ⟨h.gen.post _,h.unit⟩

theorem Prob.fixed (h : Prob μ) (r : ℝ) : μ (fun _ ↦ r) = r := by
  have e : (fun _ : List A ↦ r) = r • (1 : List A → ℝ) := by ext; simp
  rw [e,map_smul,h.unit,smul_eq_mul,mul_one]

theorem Prob.cost (h : Prob μ) (u : List A) :
    Mark.cost (Mark.post μ u) = Mark.cost μ + u.length := by
  have e : (fun v : List A ↦ ((v++u).length : ℝ)) =
      (fun v ↦ (v.length : ℝ)) + (fun _ ↦ (u.length : ℝ)) := by ext; simp
  rw [Mark.cost,post_eval,e,map_add,h.fixed,Mark.cost]

theorem eval_sum {I : Type*} (μ : Law A) (s : Finset I) (k : I → List A → ℝ) :
    μ (fun v ↦ ∑ i ∈ s, k i v) = ∑ i ∈ s, μ (k i) := by
  rw [← map_sum]
  congr 1
  ext
  simp only [Finset.sum_apply]

theorem eval_mul (μ : Law A) (r : ℝ) (k : List A → ℝ) :
    μ (fun v ↦ r * k v) = r * μ k := map_smul μ r k

theorem eval_add (μ : Law A) (k l : List A → ℝ) :
    μ (fun v ↦ k v + l v) = μ k + μ l := map_add μ k l

theorem eval_sub (μ : Law A) (k l : List A → ℝ) :
    μ (fun v ↦ k v - l v) = μ k - μ l := map_sub μ k l

#print axioms Generated.post
#print axioms Prob.cost

end Cerny179.Mark
