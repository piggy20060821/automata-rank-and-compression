/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Prior123
public import Minimum106

/-!
# Fibre readings and one-letter sign reversal
-/

@[expose] public section

noncomputable section

namespace Cerny128

open Finset Cerny104 Cerny105 Cerny106 Cerny123 Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {x y z : Q} {u v w : List A} {p : Q → ℝ} {K : ℝ}
    {H J S : Finset Q} {r i j h d k n : ℕ}

def readings (δ : A → Q → Q) (p : Q → ℝ) : Finset ℝ := by
  classical
  exact ((univ : Finset (Finset Q)).filter
    (fun S ↦ ∃ (w : List A) (y : Q), ∀ x, x ∈ S ↔ run δ w x = y)).image
      (fun S ↦ ∑ x ∈ S, p x)

theorem reading_iff {t : ℝ} :
    t ∈ readings δ p ↔ ∃ (w : List A) (y : Q), act δ w p y = t := by
  classical
  simp only [readings,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨S,⟨v,y,e⟩,rfl⟩
    have he : S = univ.filter (fun x ↦ run δ v x = y) := by
      ext x
      simp [e]
    exact ⟨v,y,by rw [act_apply,he,sum_filter]⟩
  rintro ⟨v,y,rfl⟩
  exact ⟨univ.filter (fun x ↦ run δ v x = y),⟨v,y,by simp⟩,
    by rw [sum_filter,act_apply]⟩

theorem reads (δ : A → Q → Q) (p : Q → ℝ) (w : List A) (y : Q) :
    act δ w p y ∈ readings δ p := reading_iff.mpr ⟨w,y,rfl⟩

theorem vacant (h : y ∉ out δ w) (p : Q → ℝ) : act δ w p y = 0 := by
  rw [act_apply]
  exact sum_eq_zero fun x hx ↦ ite_eq_right fun e ↦ h (mem_go.mpr ⟨x,hx,e⟩)

theorem load_le (hp : ∀ x, 0 < p x) (w : List A) (x : Q) :
    p x ≤ act δ w p (run δ w x) := by
  rw [act_apply]
  refine le_trans ?_ (single_le_sum ?_ (mem_univ x))
  · simp
  intro t _
  exact ite_nonneg (hp t).le le_rfl

theorem occupied (hp : ∀ x, 0 < p x) (hy : y ∈ out δ w) : 0 < act δ w p y := by
  obtain ⟨x,_,rfl⟩ := mem_go.mp hy
  exact lt_of_lt_of_le (hp x) (load_le hp w x)

theorem isolated (inj : Set.InjOn (run δ v) ↑(out δ w)) (hx : x ∈ out δ w)
    (p : Q → ℝ) : act δ (w++v) p (run δ v x) = act δ w p x := by
  rw [act_cat,act_apply,sum_eq_single x]
  · simp
  · intro y _ ne
    by_cases hy : y ∈ out δ w
    · exact ite_eq_right fun eq ↦ ne (inj hy hx eq)
    simp [vacant hy]
  simp

/-- A local condition on actual fibres. The reversing letter may depend on the fibre. -/
def Reversal (δ : A → Q → Q) (p : Q → ℝ) : Prop :=
  ∀ (w : List A) (y : Q) (a : A), act δ (a::w) p y < act δ w p y →
    ∃ b : A, act δ w p y < act δ (b::w) p y

/-- Full support stationarity of a letter distribution is one sufficient test. -/
def Stationary [Fintype A] (δ : A → Q → Q) (p : Q → ℝ) (q : A → ℝ) :=
  (∀ a, 0 < q a) ∧ (∑ a, q a) = 1 ∧ (∑ a, q a • act δ [a] p) = p

theorem Stationary.reversal [Fintype A] {q : A → ℝ} (h : Stationary δ p q) :
    Reversal δ p := by
  intro w y a e
  by_contra! no
  have lt : ∑ b, q b * act δ (b::w) p y < ∑ b, q b * act δ w p y :=
    sum_lt_sum (fun b _ ↦ mul_le_mul_of_nonneg_left (no b) (h.1 b).le)
      ⟨a,mem_univ _,mul_lt_mul_of_pos_left e (h.1 a)⟩
  rw [← sum_mul,h.2.1,one_mul] at lt
  have eq := congrFun (congrArg (act δ w) h.2.2) y
  simp only [map_sum,map_smul,sum_apply,Pi.smul_apply,smul_eq_mul,← act_cat,
    List.singleton_append] at eq
  exact lt.ne eq

end Cerny128
