/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Section188

/-!
# The budget of every coordinate class survives restriction to a single section
-/

@[expose] public section

noncomputable section

namespace Cerny188.Charts

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical

variable {Q A I J : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {P X Y S U R : Finset Q} {u v w z r p : List A}
    {L B e K M : ℕ} {ρ γ η ε θ D : ℝ} {π : I → ℝ} {W : I → List A}


def side (R : Finset Q) (σ : Q → Fin K → Bool) (b : Bool) (h : Fin K) :=
  R.filter (fun x ↦ σ x h = b)

def paid (δ : A → Q → Q) (R : Finset Q) (σ : Q → Fin K → Bool) (θ : ℝ) : Prop :=
  ∀ w : List A, bill δ (side R σ true) (side R σ false) w ≤ θ * w.length

omit [Fintype Q] in
theorem pay_section {f : Q → Q} {U : Fin K → Finset Q}
    (pull : ∀ y ∈ go δ P v, f y ∈ P ∧ run δ v (f y) = y)
    (low : ∀ w : List A,
      bill δ (moved δ U v) (moved δ (fun i ↦ P \ U i) v) w ≤ θ * w.length) :
    paid δ (go δ P v) (fun x i ↦ bit (U i) (f x)) θ := by
  intro w
  apply le_trans _ (low w)
  refine sum_le_sum fun i _ ↦ add_le_add (lost_mono δ w ?_) (lost_mono δ w ?_)
  · intro x hx
    obtain ⟨h,k⟩ := mem_filter.mp hx
    exact mem_go.mpr ⟨f x,by simpa [bit] using k,(pull x h).2⟩
  intro x hx
  obtain ⟨h,k⟩ := mem_filter.mp hx
  obtain ⟨q,a⟩ := pull x h
  exact mem_go.mpr ⟨f x,mem_sdiff.mpr ⟨q,by simpa [bit] using k⟩,a⟩

#print axioms pay_section

end Cerny188.Charts
