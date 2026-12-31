/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkLinear179
public import MarkSize179

/-!
# Decomposing the total Jensen deficit at a genuine mixture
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

def incline (δ : A → Q → Q) (P : Finset Q) (G : Law A) (v : List A) (y : Q)
    (τ : ℝ) (φ : ℝ → ℝ) (x : Q) :=
  clipSlope τ (tagged δ P G v y φ x / raw δ P G x)

def single (δ : A → Q → Q) (P : Finset Q) (G ν : Law A) (v : List A) (y : Q)
    (τ : ℝ) (φ : ℝ → ℝ) (x : Q) :=
  gap τ (incline δ P G v y τ φ x) (raw δ P ν x) (tagged δ P ν v y φ x)

def baseFee (δ : A → Q → Q) (P : Finset Q) (G ν : Law A) (v : List A) (y : Q)
    (σ : ℝ) :=
  (misses δ P ν v y - misses δ P G v y)^2 +
    rem σ (error δ v (raw δ P G) y) (error δ v (raw δ P ν) y) +
    rem σ (error δ v (held δ P G) y) (error δ v (held δ P ν) y)

def bill (δ : A → Q → Q) (P : Finset Q) (G ν : Law A) (v : List A) (y : Q)
    (σ τ : ℝ) :=
  (Fintype.card Q:ℝ)*baseFee δ P G ν v y σ +
    (∑ x, single δ P G ν v y τ excess x) + ∑ x, single δ P G ν v y τ lack x

theorem self_bill (δ : A → Q → Q) (P : Finset Q) (h : Generated G)
    (v : List A) (y : Q) (σ τ : ℝ) : bill δ P G G v y σ τ = 0 := by
  have z (φ : ℝ → ℝ) (x : Q) : single δ P G G v y τ φ x = 0 := by
    rw [single,gap,view_line (tagged_zero δ P h v y φ x),incline,sub_self]
  simp [bill,z,baseFee,rem]

theorem Frame.aligned_base (h : Frame μ η G s) (δ : A → Q → Q)
    (P : Finset Q) (v : List A) (y : Q) (σ : ℝ) :
    Aligned μ η G s (fun ν ↦ scalar δ P ν v y σ-baseFee δ P G ν v y σ) := by
  have e : Aligned μ η G s (fun ν ↦ misses δ P ν v y) := h.aligned _
  simp only [scalar,baseFee,add_sub_add_comm]
  exact ((e.quad _).add ((h.raw_err δ P v y).curve _ _)).add ((h.held_err δ P v y).curve _ _)

theorem Frame.aligned_view (h : Frame μ η G s) (δ : A → Q → Q)
    (P : Finset Q) (v : List A) (y : Q) (τ : ℝ) (φ : ℝ → ℝ) :
    Aligned μ η G s (fun ν ↦ costAt δ P ν v y τ φ -
      ∑ x, single δ P G ν v y τ φ x) := by
  simp only [costAt,← sum_sub_distrib]
  apply aligned_sum
  intro x _
  unfold single
  exact (h.aligned _).marker (h.aligned _) _ _

theorem Frame.aligned_value (h : Frame μ η G s) (δ : A → Q → Q)
    (P : Finset Q) (v : List A) (y : Q) (σ τ : ℝ) :
    Aligned μ η G s (fun ν ↦ value δ P ν v y σ τ-bill δ P G ν v y σ τ) := by
  simp only [value,bill,add_sub_add_comm,← mul_sub]
  exact (((h.aligned_base δ P v y σ).mul _).add
    (h.aligned_view δ P v y τ excess)).add (h.aligned_view δ P v y τ lack)

theorem Frame.jensen (h : Frame μ η G s) (δ : A → Q → Q)
    (P : Finset Q) (v : List A) (σ τ : ℝ) :
    (∑ y ∈ P, mixeval μ η s (fun ν ↦ bill δ P G ν v y σ τ)) =
      mixeval μ η s (fun ν ↦ total δ P ν v σ τ) - weightSum η s * total δ P G v σ τ := by
  have heldAlign : Aligned μ η G s (fun ν ↦ mass (held δ P ν)) := by
    simp only [held_mass]
    exact h.aligned _
  have h₁ := aligned_sum P (fun y ν ↦ value δ P ν v y σ τ-bill δ P G ν v y σ τ)
    (fun y _ ↦ h.aligned_value δ P v y σ τ)
  have h₂ := (heldAlign.sub (const_aligned μ η G s (P.card:ℝ))).mul (Fintype.card Q:ℝ)
  have h₃ := h₁.add h₂
  have eq : Aligned μ η G s (fun ν ↦ total δ P ν v σ τ -
      ∑ y ∈ P, bill δ P G ν v y σ τ) := by
    simp only [total,sum_sub_distrib,sub_add_eq_add_sub] at h₃ ⊢
    exact h₃
  let F := fun y ν ↦ bill δ P G ν v y σ τ
  have e : (fun ν ↦ total δ P ν v σ τ-∑ y ∈ P, bill δ P G ν v y σ τ) =
      (fun ν ↦ total δ P ν v σ τ) - ∑ y ∈ P, F y := by
    ext; simp only [F,Pi.sub_apply,Finset.sum_apply]
  rw [Aligned,e,map_sub,map_sum] at eq
  simp only [self_bill δ P h.prob.gen v,sum_const_zero,sub_zero] at eq
  unfold F at eq
  linarith only [eq]

#print axioms Frame.jensen

end Cerny179.Mark
