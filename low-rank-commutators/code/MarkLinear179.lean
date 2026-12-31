/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkFrame179
public import MarkValue179

/-!
# Exact integration of scalar counts and all tangent terms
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

variable {μ η G : Law A} {σ : ℝ} {f g : Law A → ℝ}

/-- A function whose integral is exactly its value at the mixture times total weight. -/
def Aligned (μ η G : Law A) (s : ℝ) (f : Law A → ℝ) :=
  mixeval μ η s f = weightSum η s * f G

theorem Frame.aligned (h : Frame μ η G s) (k : List A → ℝ) :
    Aligned μ η G s (fun ν ↦ ν k) := (h.eq k).symm

theorem const_aligned (μ η G : Law A) (s t : ℝ) :
    Aligned μ η G s (fun _ ↦ t) := by
  have z : (fun _ : List A ↦ t) = t • (1 : List A → ℝ) := by ext; simp
  rw [Aligned,mixeq,z,map_smul,smul_eq_mul,weightSum]
  ring

theorem Aligned.add (u : Aligned μ η G s f) (v : Aligned μ η G s g) :
    Aligned μ η G s (fun ν ↦ f ν + g ν) := by
  unfold Aligned at *
  change mixeval μ η s (f+g) = _
  rw [map_add,u,v,mul_add]

theorem Aligned.sub (u : Aligned μ η G s f) (v : Aligned μ η G s g) :
    Aligned μ η G s (fun ν ↦ f ν - g ν) := by
  unfold Aligned at *
  change mixeval μ η s (f-g) = _
  rw [map_sub,u,v,mul_sub]

theorem Aligned.mul (u : Aligned μ η G s f) (a : ℝ) :
    Aligned μ η G s (fun ν ↦ a*f ν) := by
  unfold Aligned at *
  change mixeval μ η s (a • f) = _
  rw [map_smul,smul_eq_mul,u]
  ring

theorem aligned_sum {I : Type*} (U : Finset I) (F : I → Law A → ℝ)
    (a : ∀ i ∈ U, Aligned μ η G s (F i)) :
    Aligned μ η G s (fun ν ↦ ∑ i ∈ U, F i ν) := by
  have eq : (fun ν ↦ ∑ i ∈ U, F i ν) = ∑ i ∈ U, F i := by ext; simp only [Finset.sum_apply]
  rw [Aligned,eq,map_sum,mul_sum]
  exact sum_congr rfl fun i m ↦ a i m

theorem Aligned.quad (u : Aligned μ η G s f) (b : ℝ) :
    Aligned μ η G s (fun ν ↦ (f ν)^2 - (f ν-b)^2) := by
  have eq : (fun ν ↦ (f ν)^2-(f ν-b)^2) = fun ν ↦ (2*b)*f ν-b^2 := by ext; ring
  rw [eq]
  exact (u.mul _).sub (const_aligned ..)

theorem Aligned.curve (u : Aligned μ η G s f) (σ b : ℝ) :
    Aligned μ η G s (fun ν ↦ huber σ (f ν)-rem σ b (f ν)) := by
  have eq : (fun ν ↦ huber σ (f ν)-rem σ b (f ν)) =
      fun ν ↦ huber σ b + clipSlope σ b * (f ν-b) := by ext; unfold rem; ring
  rw [eq]
  exact (const_aligned ..).add ((u.sub (const_aligned ..)).mul _)

theorem Aligned.marker (u : Aligned μ η G s f) (v : Aligned μ η G s g) (τ b : ℝ) :
    Aligned μ η G s (fun ν ↦ view τ (f ν) (g ν)-gap τ b (f ν) (g ν)) := by
  simp only [gap,sub_sub_cancel]
  exact (v.mul _).sub (u.mul _)

theorem Frame.raw_err (h : Frame μ η G s) (δ : A → Q → Q) (P : Finset Q)
    (v : List A) (y : Q) : Aligned μ η G s (fun ν ↦ error δ v (raw δ P ν) y) := by
  have eq (ν : Law A) : act δ v (raw δ P ν) y =
      ν (fun u ↦ act δ v (act δ u (ones P)) y) := (eval_act _ _ _ _ _).symm
  simp only [error,eq]
  exact (h.aligned _).sub (const_aligned ..)

theorem Frame.held_err (h : Frame μ η G s) (δ : A → Q → Q) (P : Finset Q)
    (v : List A) (y : Q) : Aligned μ η G s (fun ν ↦ error δ v (held δ P ν) y) := by
  have eq (ν : Law A) : act δ v (held δ P ν) y =
      ν (fun u ↦ act δ v (ones (go δ P u)) y) := (eval_act _ _ _ _ _).symm
  simp only [error,eq]
  exact (h.aligned _).sub (const_aligned ..)

#print axioms Frame.held_err

end Cerny179.Mark
