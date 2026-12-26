/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Average149

/-!
# Matching one supply point against all demands in one random block
-/

@[expose] public section

noncomputable section

namespace Cerny149

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X S F : Finset Q} {x y z : Q} {u v w : List A}
    {n m k j t H L B J K : ℕ} {d b ε : ℝ} {f g h r : Q → ℝ}
    {I U : Type*} [Fintype I] [Fintype U] {p : I → ℝ} {q : U → ℝ}
    {W : I → List A} {V : U → List A}

def weights (d : ℝ) (g : Q → ℝ) : Option Q → ℝ
  | none => d / (d + mass g)
  | some x => g x / (d + mass g)

omit [DecidableEq Q] in
theorem nonneg_mass (hg : 0 ≤ g) : 0 ≤ mass g :=
  sum_nonneg fun x _ ↦ hg x

omit [DecidableEq Q] in
theorem weights_law (hd : 0 < d) (hg : 0 ≤ g) : Law (weights d g) := by
  have t := add_pos_of_pos_of_nonneg hd (nonneg_mass hg)
  constructor
  · intro i
    cases i with
    | none => exact div_nonneg hd.le t.le
    | some x => exact div_nonneg (hg x) t.le
  rw [Fintype.sum_option]
  simp only [weights,div_eq_mul_inv,← sum_mul,← add_mul]
  exact mul_inv_cancel₀ t.ne'

theorem one_source (hf : 0 ≤ f) (a : run δ w x = y) :
    f x ≤ act δ w f y := by
  have h : ∀ z ∈ (univ : Finset Q), (0:ℝ) ≤ if run δ w z = y then f z else 0 := by
    intro z _
    split
    · exact hf z
    exact le_rfl
  have p := single_le_sum h (mem_univ x)
  rw [ite_eq_left a] at p
  exact p

variable {W₀ : Option Q → List A}

/-- Keep d/(d+r) of the old row. Match all its remaining demand by
routing one source in each of the other branches. -/
theorem supply (hd : 0 < d) (hf : 0 ≤ f) (hg : 0 ≤ g) (rich : d ≤ f x)
    (paths : ∀ y, run δ (W₀ (some y)) x = y) :
    weights d g none • g ≤ mean δ (weights d g) W₀ f := by
  intro y
  have a := weights_law hd hg
  refine le_trans ?_ (mean_bound a hf (some y) y)
  have e := rich.trans (one_source hf (paths y))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (a.1 (some y)))
  simp only [Pi.smul_apply,smul_eq_mul,weights]
  exact le_of_eq (by ring)

theorem held (hd : 0 < d) (hg : 0 ≤ g) (stay : W₀ none = []) :
    weights d g none • g ≤ mean δ (weights d g) W₀ g := by
  intro y
  have t := mean_bound (δ:=δ) (W:=W₀) (weights_law hd hg) hg none y
  rwa [stay,act_nil] at t

omit [DecidableEq Q] in
theorem gain (hd : 0 < d) (hg : d ≤ mass g) :
    d/2 ≤ mass (weights d g none • g) := by
  rw [mass_smul,weights,div_mul_eq_mul_div]
  have t : 0 < d + mass g := by linarith
  apply (le_div_iff₀ t).mpr
  nlinarith

omit [DecidableEq Q] in
theorem rich_source [Nonempty Q] (hg : 0 ≤ g)
    (gap : (Fintype.card Q:ℝ) * d ≤ mass f - mass g) :
    ∃ x, d ≤ f x := by
  have h : ∑ _x : Q, d ≤ ∑ x, f x := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    change _ ≤ mass f
    linarith [nonneg_mass hg]
  obtain ⟨x,_,a⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨x,a⟩

#print axioms supply

end Cerny149
