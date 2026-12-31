/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkCalibration179

/-!
# The exceptional count needed for the two unshifted centres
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

variable {μ : Law A} {y : Q}

def noise (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A) (y : Q) :=
  size δ P μ v y + (act δ v (raw δ P μ) y - act δ v (held δ P μ) y)

theorem stored (δ : A → Q → Q) (P : Finset Q) (h : Generated μ) (v : List A) :
    act δ v (held δ P μ) ≤ act δ v (raw δ P μ) := by
  have t := act_nonneg δ v (sub_nonneg.mpr (held_le δ P h))
  rwa [map_sub,sub_nonneg] at t

theorem noise_nn (δ : A → Q → Q) (P : Finset Q) (h : Prob μ) (v : List A) (y : Q) :
    0 ≤ noise δ P μ v y :=
  add_nonneg ((misses_range δ P h v y).1.trans (miss_size δ P h v y))
    (sub_nonneg.mpr (stored δ P h.gen v y))

theorem noise_calm (h : Prob μ) (lo : noise δ P μ v y ≤ ε) : Calm δ P μ v y ε := by
  rw [noise] at lo
  have s := stored δ P h.gen v y
  have t := raw_abs δ P h v y
  have k := miss_size δ P h v y
  have z : size δ P μ v y ≤ ε := by linarith only [lo,s]
  refine ⟨t.trans z,?_,k.trans z⟩
  rw [error,abs_le]
  rw [error,abs_le] at t
  constructor <;> linarith only [lo,s,t.1,t.2]

theorem noise_total (guard : Hard δ P γ) (ph : P = out δ p) (h : Prob μ)
    (gp : 0 ≤ γ) (pd : (p.length:ℝ) ≤ d) (c : cost μ ≤ d)
    (t : (w.length:ℝ) ≤ 2*d+p.length) :
    ∑ y ∈ P, noise δ P μ (w++p) y ≤ 11*γ*d := by
  let v := w++p
  have stored_sum : (∑ y ∈ P, (act δ v (raw δ P μ) y - act δ v (held δ P μ) y)) ≤
      ∑ y, (act δ v (raw δ P μ) y - act δ v (held δ P μ) y) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ ↦
      sub_nonneg.mpr (stored δ P h.gen v y)
  rw [sum_sub_distrib (s:=univ)] at stored_sum
  change _ ≤ mass (act δ v (raw δ P μ))-mass (act δ v (held δ P μ)) at stored_sum
  rw [mass_act,mass_act,raw_mass δ P h] at stored_sum
  unfold v at stored_sum
  simp only [noise,sum_add_distrib]
  linarith only [stored_sum,paid_mass guard h,size_sum guard ph h w,
    mul_le_mul_of_nonneg_left pd gp,mul_le_mul_of_nonneg_left c gp,
    mul_le_mul_of_nonneg_left t gp]

#print axioms noise_total

end Cerny179.Mark
