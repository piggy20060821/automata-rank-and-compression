/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Family125

/-!
# Different amplitudes and prices in each row of a finite test
-/

@[expose] public section

noncomputable section

namespace Cerny125

open Finset Cerny104 Cerny105 Cerny123 Cerny124 Cerny110

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y z : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t s : ℝ}

variable {I J : Type*} {S : Finset I} {T : Finset J} {p d' : I → ℝ}

structure Signal (S : Finset I) (p d : I → ℝ) : Prop where
  nn : ∀ i ∈ S, 0 ≤ p i
  small : ∀ i ∈ S, |d i| ≤ 1
  centered : ∑ i ∈ S, p i * d i = 0
  energy : ∑ i ∈ S, p i * d i ^ 2 ≤ 1

theorem line (h0 : 0 ≤ h) (h1 : h ≤ 1) (a b : ℝ) (u : ℝ) (l : |u| ≤ 1) :
    2*h*shade a*(u*b-u*a) - h^2*shade a^2*u^2 ≤ gap a b := by
  have q : h*|u| ≤ 1 := (mul_le_mul_of_nonneg_left l h0).trans (by simpa)
  rcases le_total 0 u with e|e
  · rw [abs_of_nonneg e] at q
    linarith only [right_pay q a b]
  rw [abs_of_nonpos e] at q
  linarith only [left_pay (mul_nonneg h0 (neg_nonneg.mpr e)) a b]

theorem Signal.collect (P : Signal S p d') (b : I → ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (e : h ≤ ∑ i ∈ S, p i * d' i * b i) (a : ℝ) :
    2*h^2 * (shade a*a) ≤ ∑ i ∈ S, p i * gap a (b i) := by
  have aux (i) (m : i ∈ S) :
      2*h*shade a*(p i*d' i*b i - (p i*d' i)*a) -
        h^2*shade a^2*(p i*(d' i)^2) ≤ p i * gap a (b i) := by
    linarith only [mul_le_mul_of_nonneg_left
      (line h0 h1 a (b i) (d' i) (P.small i m)) (P.nn i m)]
  have q := sum_le_sum aux
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_sub_distrib,← sum_mul,P.centered,
    zero_mul,sub_zero] at q
  have y := mul_le_mul_of_nonneg_left e (show 0 ≤ 2*h*shade a from
    mul_nonneg (by positivity) (le_max_right ..))
  have eq : shade a * (shade a + a - 1) = 0 := by
    rcases le_total a 1 with r|r
    · rw [shade_low r]; ring
    rw [shade_high r,zero_mul]
  apply le_trans _ q
  linarith only [y,congrArg (fun x : ℝ ↦ 2*h^2*x) eq,
    mul_le_mul_of_nonneg_left P.energy (show 0 ≤ h^2*shade a^2 from by positivity),
    sq_nonneg (h*shade a)]

theorem Signal.charge (P : Signal S p d') (b : I → ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (e : h ≤ |∑ i ∈ S, p i * d' i * b i|) (a : ℝ) :
    2*h^2 * (shade a*a) ≤ ∑ i ∈ S, p i * gap a (b i) := by
  rcases le_total 0 (∑ i ∈ S, p i * d' i * b i) with l|l
  · rw [abs_of_nonneg l] at e
    exact P.collect b h0 h1 e a
  rw [abs_of_nonpos l] at e
  have q : Signal S p (fun i ↦ -d' i) := by
    refine ⟨P.nn,fun i m ↦ by simpa using P.small i m,?_,?_⟩
    · simp [P.centered]
    simpa only [neg_sq] using P.energy
  exact q.collect b h0 h1 (by simpa using e) a

/-- A list of rows, with one witness row at each positive deletable reading.
Weights can differ between rows and between observations in one row. -/
def Detect (δ : A → Q → Q) (f : Q → ℝ) (h : ℝ)
    (T : Finset J) (S : Finset I) (p d : J → I → ℝ) (U : J → I → List A) :=
  ∀ w, ∀ x ∈ mobile δ w, 0 < act δ w f x →
    ∃ j ∈ T, h ≤ |∑ i ∈ S, p j i * d j i * act δ (U j i ++ w) f x|

theorem Detect.amount {p d : J → I → ℝ} {U : J → I → List A}
    (D : Detect δ f h T S p d U) (P : ∀ j ∈ T, Signal S (p j) (d j))
    (nn : 0 ≤ f) (h0 : 0 ≤ h) (h1 : h ≤ 1) (w : List A) :
    2*h^2 * gain δ f w ≤ ∑ ji ∈ T ×ˢ S, p ji.1 ji.2 * waste δ f w (U ji.1 ji.2) := by
  classical
  simp only [gain,waste,mul_sum]
  rw [sum_comm (s:=T ×ˢ S)]
  apply sum_le_sum
  intro x m
  let b (j : J) (i : I) := act δ (U j i ++ w) f x
  let Z (j : J) := ∑ i ∈ S, p j i * gap (act δ w f x) (b j i)
  have z (j) (l : j ∈ T) : 0 ≤ Z j :=
    sum_nonneg fun i y ↦ mul_nonneg ((P j l).nn i y) (gap_nn ..)
  rw [sum_product]
  change _ ≤ ∑ j ∈ T, Z j
  rcases (show 0 ≤ act δ w f x from act_nonneg δ w nn x).eq_or_lt with a|a
  · rw [← a,mul_zero,mul_zero]
    exact sum_nonneg z
  obtain ⟨j,l,e⟩ := D w x m a
  exact ((P j l).charge (b j) h0 h1 e _).trans (single_le_sum z l)

end Cerny125
