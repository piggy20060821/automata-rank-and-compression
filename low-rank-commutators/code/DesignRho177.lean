/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import GridValue175
public import DesignWords176

/-!
# A single finite design on all geometrically discounted displacements
-/

@[expose] public section

noncomputable section

namespace Cerny177

open Finset Cerny104 Cerny105 Cerny123 Cerny149 Cerny174.Events Cerny175.Grid Cerny176.Design
open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D : ℝ} {f g : Q → ℝ}

namespace Quiet

def moved (δ : A → Q → Q) (ρ : ℝ) (f : Q → ℝ) (u : List A) : Q → ℝ :=
  (1-ρ^u.length) • f + ρ^u.length • act δ u f

theorem moved_pos (δ : A → Q → Q) (rl : 0 ≤ ρ) (ru : ρ ≤ 1) (pos : 0 ≤ f)
    (u : List A) : 0 ≤ moved δ ρ f u :=
  add_nonneg (smul_nonneg (sub_nonneg.mpr (pow_le_one₀ rl ru)) pos)
    (smul_nonneg (pow_nonneg rl _) (act_nonneg δ u pos))

theorem moved_mass (δ : A → Q → Q) (ρ : ℝ) (f : Q → ℝ) (u : List A) :
    mass (moved δ ρ f u) = mass f := by
  rw [moved, mass_add,mass_smul,mass_smul,mass_act]
  ring

theorem moved_error (δ : A → Q → Q) (ρ : ℝ) (f : Q → ℝ) (u w : List A) (y : Q) :
    error δ w (moved δ ρ f u) y - error δ w f y =
      ρ^u.length * (act δ (u++w) f y - act δ w f y) := by
  simp only [moved,error,act_cat,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

structure Menu (δ : A → Q → Q) (ρ : ℝ) (f : Q → ℝ) (S : Finset (List A))
    (π : List A → ℝ) : Prop where
  nn : ∀ u ∈ S, 0 ≤ π u
  total : ∑ u ∈ S, π u ≤ 1
  short : ∀ u, ∃ v ∈ S, run δ v = run δ u ∧ v.length ≤ u.length
  law : ∀ (w : List A) (y : Q) (u : List A), u ∈ S →
    (error δ w (moved δ ρ f u) y - error δ w f y)^2 ≤ 2 * (Fintype.card Q : ℝ) *
      ∑ v ∈ S, π v * (error δ w (moved δ ρ f v) y - error δ w f y)^2

omit [DecidableEq Q] in
theorem menu_set (δ : A → Q → Q) :
    ∃ S : Finset (List A), ∀ u, ∃ v ∈ S, run δ v = run δ u ∧ v.length ≤ u.length := by
  let T := Set.range (run δ)
  have : Finite T := Set.finite_coe_iff.mpr T.toFinite
  choose start hs using (fun z : T ↦ z.property : ∀ z : T, ∃ v, run δ v = z.val)
  choose first hf hm using (fun z : T ↦ earliest δ (start z))
  refine ⟨(Set.finite_range first).toFinset,fun u ↦ ?_⟩
  let z : T := ⟨_,u,rfl⟩
  have e : run δ (start z) = run δ u := hs z
  exact ⟨first z,((Set.finite_range first).mem_toFinset).mpr ⟨z,rfl⟩,
    (hf z).trans e,hm z _ e.symm⟩

theorem menu (δ : A → Q → Q) (ρ : ℝ) (f : Q → ℝ) (ne : 0 < Fintype.card Q) :
    ∃ S π, Menu δ ρ f S π := by
  obtain ⟨S,sh⟩ := menu_set δ
  let b : S → Q → ℝ := fun u ↦ moved δ ρ f u.val - f
  obtain ⟨q,hq,tot,hb⟩ := exact_design b ne
  let π : List A → ℝ := fun u ↦ if h : u ∈ S then q ⟨u,h⟩ else 0
  have eq (u : S) : π u.val = q u := dite_eq_left u.property
  refine ⟨S,π,fun u hu ↦ by simpa [π,hu] using hq ⟨u,hu⟩,?_,sh,?_⟩
  · rw [← sum_coe_sort]
    simpa only [eq] using tot
  intro w y u hu
  let X : Q → ℝ := fun z ↦ if run δ w z = y then 1 else 0
  have value (v : S) :
      X ⬝ᵥ b v = error δ w (moved δ ρ f v.val) y - error δ w f y := by
    rw [error,error,sub_sub_sub_cancel_right,act_apply,act_apply,← sum_sub_distrib]
    unfold dotProduct
    apply sum_congr rfl
    intro z _
    simp only [X,b,Pi.sub_apply]
    split <;> simp
  rw [← sum_coe_sort]
  simpa only [eq,value] using hb X ⟨u,hu⟩

theorem Menu.cover (h : Menu δ ρ f S π) (rl : 0 ≤ ρ) (ru : ρ ≤ 1)
    (large : ε ≤ |act δ (u++w) f y - act δ w f y| * ρ^u.length) :
    ∃ v ∈ S, ε ≤ |error δ w (moved δ ρ f v) y - error δ w f y| := by
  obtain ⟨v,m,e,l⟩ := h.short u
  have same : act δ v = act δ u := by rw [act,act,e]
  refine ⟨v,m,large.trans ?_⟩
  rw [moved_error,abs_mul,abs_of_nonneg (pow_nonneg rl _),act_cat,act_cat,same,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one rl ru l) (abs_nonneg _)

#print axioms menu

end Quiet

end Cerny177
