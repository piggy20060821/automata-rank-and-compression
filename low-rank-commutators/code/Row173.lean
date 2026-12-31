/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Unit173

/-!
# Two heights on nested sets in any finite action
-/

@[expose] public section

noncomputable section

namespace Cerny173

open Finset Cerny104 Cerny105 Cerny110 Cerny114 Cerny171
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {U V P C X Y Z : Finset Q} {W : Finset (Finset Q)} {F : Q → Finset Q}
    {f g : Q → ℝ} {a b c h m q ε θ σ ρ η ξ τ G R : ℝ}
    {x y z : Q} {p u v w : List A}
    {r d n k s t j H L B J K D T N M l i e : ℕ}

/-- A nonnegative additive state valuation at price c. -/
def PriceRow (δ : A → Q → Q) (c : ℝ) (f : Q → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧
  ∀ (U : Finset Q) (w : List A), ∑ x ∈ U, f x ≤ w.length + c * #(go δ U w)

/-- An upper bound on the excess price. No choice of an optimum is required. -/
def Upper (δ : A → Q → Q) (r : ℕ) (c G : ℝ) : Prop :=
  ∀ f, PriceRow δ c f → ∑ x, f x ≤ G + c * r

/-- A permanently injective subset. -/
def Rigid (δ : A → Q → Q) (P : Finset Q) : Prop :=
  ∀ w, #(go δ P w) = #P

/-- An attained rank minimum. -/
def Bottom (δ : A → Q → Q) (v : List A) : Prop :=
  ∀ w, #(out δ v) ≤ #(out δ w)

theorem bottom_core (hv : Bottom δ v) (u : List A) :
    ∃ P ⊆ out δ u, #P = #(out δ v) ∧ Rigid δ P := by
  have he : #(out δ (v ++ u)) = #(out δ v) := by
    refine (le_antisymm ?_ (hv _))
    rw [out_append]
    exact go_le ..
  refine ⟨out δ (v ++ u),by rw [out_append]; exact go_sub ..,he,fun w ↦ ?_⟩
  refine le_antisymm (go_le ..) ?_
  rw [he, ← out_append]
  exact hv _

theorem upper_of_word (δ : A → Q → Q) (c : ℝ) (v : List A) :
    Upper δ #(out δ v) c v.length :=
  fun _ hf ↦ hf.2 univ v

def heights (X P : Finset Q) (c h : ℝ) (x : Q) : ℝ :=
  (if x ∈ X then h else 0) + (if x ∈ P then c-h else 0)

omit [Fintype Q] in
theorem eval_heights (U X P : Finset Q) (c h : ℝ) :
    ∑ x ∈ U, heights X P c h x = h * #(U ∩ X) + (c-h) * #(U ∩ P) := by
  unfold heights
  rw [sum_add_distrib, sum_ite_mem U X (fun _ ↦ h), sum_ite_mem U P (fun _ ↦ c-h)]
  simp only [sum_const, nsmul_eq_mul]
  ring

omit [Fintype Q] in
theorem heights_row (hp : Rigid δ P) (hr : Rate δ X h)
    (hn : 0 ≤ h) (hc : h ≤ c) : PriceRow δ c (heights X P c h) := by
  refine ⟨fun x ↦ ?_,fun U w ↦ ?_⟩
  · unfold heights
    split_ifs <;> linarith
  have hl : #(U ∩ P) ≤ #(go δ U w) := by
    rw [← keep (inter_subset_right (s₁ := U) (s₂ := P)) (hp w)]
    exact card_le_card (go_mono δ inter_subset_left w)
  have hr' : (#(U ∩ X) : ℝ) ≤ #(go δ U w) + (lost δ X w : ℝ) :=
    by exact_mod_cast restrict_lost δ X U w
  rw [eval_heights]
  have hh : (#(U ∩ P) : ℝ) ≤ #(go δ U w) := by exact_mod_cast hl
  linarith only [mul_le_mul_of_nonneg_left hr' hn, hr w,
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hc)]

theorem rate_bound_general (hu : Upper δ #(out δ v) c G) (hv : Bottom δ v)
    (hx : #(out δ v) ≤ #X) (hr : Rate δ X h) (hn : 0 ≤ h) (hc : h ≤ c) :
    h * ((#X - #(out δ v) : ℕ) : ℝ) ≤ G := by
  obtain ⟨P,_,he,hp⟩ := bottom_core hv []
  have q := hu _ (heights_row hp hr hn hc)
  rw [eval_heights, univ_inter, univ_inter, he] at q
  rw [Nat.cast_sub hx]
  linarith

end Cerny173
