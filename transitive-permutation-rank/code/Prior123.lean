/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Curve123

/-!
# Transport of real initial weights and the terminal score
-/

@[expose] public section

noncomputable section

namespace Cerny123

open Finset Cerny104 Cerny105

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t : ℝ}

def move (h : Q → Q) : (Q → ℝ) →ₗ[ℝ] (Q → ℝ) where
  toFun f := fun z ↦ ∑ y, if h y = z then f y else 0
  map_add' v w := by
    funext z
    simp only [Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    split <;> simp
  map_smul' c v := by
    funext z
    simp [mul_sum]

def act (δ : A → Q → Q) (w : List A) := move (run δ w)
def mass (f : Q → ℝ) := ∑ x, f x

/-- An output still deletable by some earlier word. This includes absent outputs. -/
def mobile (δ : A → Q → Q) (w : List A) : Finset Q := by
  classical
  exact univ.filter fun x ↦ ∃ u, x ∉ go δ univ (u++w)

theorem mem_mobile : x ∈ mobile δ w ↔ ∃ u, x ∉ go δ univ (u++w) := by
  classical
  simp [mobile]

theorem mobile_pre (δ : A → Q → Q) (u w : List A) : mobile δ (u++w) ⊆ mobile δ w := by
  intro x m
  obtain ⟨v,q⟩ := mem_mobile.mp m
  exact mem_mobile.mpr ⟨v++u,by simpa using q⟩

theorem mobile_same (h : run δ u = run δ v) : mobile δ u = mobile δ v := by
  ext x
  simp only [mem_mobile,go,run_cat,h]

def score (δ : A → Q → Q) (k c : ℝ) (f : Q → ℝ) (w : List A) :=
  k*w.length + (∑ x ∈ mobile δ w, reward (act δ w f x)) - 2*c*mass f
def slope (δ : A → Q → Q) (c : ℝ) (f d : Q → ℝ) (w : List A) :=
  (∑ x ∈ mobile δ w, 2 * shade (act δ w f x) * act δ w d x) - 2*c*mass d
def waste (δ : A → Q → Q) (f : Q → ℝ) (w u : List A) :=
  ∑ x ∈ mobile δ w, gap (act δ w f x) (act δ (u ++ w) f x)

theorem act_apply (δ : A → Q → Q) (w : List A) (f : Q → ℝ) (z : Q) :
    act δ w f z = ∑ y, if run δ w y = z then f y else 0 := rfl

theorem act_nonneg (δ : A → Q → Q) (w : List A) (hf : 0 ≤ f) : 0 ≤ act δ w f := by
  intro z
  rw [Pi.zero_apply,act_apply]
  apply sum_nonneg
  intro y _
  split
  · exact hf _
  exact le_rfl

@[simp] theorem act_nil (δ : A → Q → Q) (f : Q → ℝ) : act δ [] f = f := by
  funext z
  simp only [act_apply,run_nil]
  exact sum_ite_eq' univ z f |>.trans (ite_eq_left (mem_univ z))

theorem act_cat (δ : A → Q → Q) (u w : List A) (f : Q → ℝ) :
    act δ (u++w) f = act δ w (act δ u f) := by
  funext z
  simp only [act_apply]
  conv_rhs =>
    arg 2
    ext y
    rw [ite_sum_zero]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (i j : Q) ↦
    if run δ w i = z then (if run δ u j = i then f j else 0) else 0)]
  apply sum_congr rfl
  intro q _
  rw [sum_eq_single (run δ u q)]
  · simp [run_cat]
  · intro y _ h
    simp [Ne.symm h]
  simp

@[simp] theorem mass_act (δ : A → Q → Q) (u : List A) (f : Q → ℝ) :
    mass (act δ u f) = mass f := by
  simp only [mass,act_apply]
  rw [sum_comm]
  simp

omit [DecidableEq Q] in
theorem mass_smul (b : ℝ) (f : Q → ℝ) : mass (b • f) = b * mass f := by
  simp [mass,mul_sum]

omit [DecidableEq Q] in
theorem mass_add (f d : Q → ℝ) : mass (f+d) = mass f + mass d := by
  simp [mass,sum_add_distrib]

omit [DecidableEq Q] in
theorem mass_sub (f d : Q → ℝ) : mass (f-d) = mass f - mass d := by
  simp [mass,sum_sub_distrib]

theorem score_same (h : run δ u = run δ v) (m : u.length ≤ v.length)
    (k0 : 0 ≤ k) (c : ℝ) (f : Q → ℝ) : score δ k c f u ≤ score δ k c f v := by
  simp only [score,act,h,mobile_same h]
  gcongr

theorem score_nil (hf : 0 ≤ f) (δ : A → Q → Q) (k c : ℝ) :
    score δ k c f [] ≤ 2 * mass f - 2*c*mass f := by
  simp only [score,act_nil,List.length_nil,Nat.cast_zero,mul_zero,zero_add]
  gcongr
  rw [mass,mul_sum]
  exact (sum_le_sum fun q _ ↦ reward_le (f q)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _ ↦ mul_nonneg (by norm_num) (hf q)))

theorem slope_lower (δ : A → Q → Q) (k c : ℝ) (f d : Q → ℝ) (w : List A) (t : ℝ) :
    score δ k c f w + t * slope δ c f d w - t^2 * (∑ x ∈ mobile δ w, (act δ w d x)^2) ≤
      score δ k c (f+t • d) w := by
  have h := sum_le_sum (s:=mobile δ w) fun x _ ↦ lower_tangent (act δ w f x) (act δ w d x) t
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum] at h
  simp only [score,slope,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    mass_add,mass_smul]
  linarith

end Cerny123
