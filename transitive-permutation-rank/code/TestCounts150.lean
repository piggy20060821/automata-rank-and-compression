/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Marginal150

/-!
# Counting every source even if several of them are already together
-/

@[expose] public section

noncomputable section

namespace Cerny150

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k j t H L B J K D T G N d s i r M U V : ℕ} {ε b : ℝ}
    {I : Type*} [Fintype I] {p : I → ℝ} {W : I → List A}

def sample (δ : A → Q → Q) (S X : Finset Q) (u : List A) (W : I → List A) (i : I) : ℝ :=
  (sources δ X (u ++ W i) S).card

omit [Fintype Q] in
theorem test_count (δ : A → Q → Q) (S X : Finset Q) (u : List A)
    (W : I → List A) (p : I → ℝ) :
    avg p (sample δ S X u W) = ∑ x ∈ X, freq δ S W p (run δ u x) := by
  simp only [freq,avg]
  rw [sum_comm (s:=X)]
  simp only [← mul_sum,ones,sum_boole,sample,sources,run_cat,Function.comp_apply]

theorem EvenTest.lower (h : EvenTest δ S W p T) (X : Finset Q) (u : List A) :
    (X.card:ℝ)*((T:ℝ)-1)*S.card ≤
      Fintype.card Q * (T:ℝ) * avg p (sample δ S X u W) := by
  rw [test_count,mul_sum,mul_assoc (X.card:ℝ),← nsmul_eq_mul X.card _,← sum_const]
  exact sum_le_sum fun x _ ↦ (h (run δ u x)).1

theorem EvenTest.upper (h : EvenTest δ S W p T) (X : Finset Q) (u : List A) :
    Fintype.card Q * (T:ℝ) * avg p (sample δ S X u W) ≤
      (X.card:ℝ)*((T:ℝ)+1)*S.card := by
  rw [test_count,mul_sum,mul_assoc (X.card:ℝ),← nsmul_eq_mul X.card _,← sum_const]
  exact sum_le_sum fun x _ ↦ (h (run δ u x)).2

theorem select (h : HasLaw δ S T D) (X : Finset Q)
    (much : Fintype.card Q * T < X.card * (T-1) * S.card) :
    ∃ w, w.length ≤ D ∧ 1 < (sources δ X w S).card := by
  obtain ⟨I,inst,W,p,_,hp,c,a⟩ := h
  by_contra! no
  have one (i : I) : sample δ S X [] W i ≤ 1 := by
    simpa [sample] using (show ((sources δ X (W i) S).card:ℝ) ≤ 1 by
      exact_mod_cast no _ (c i))
  have z := hp.mono one
  rw [hp.constant] at z
  have le := (a.lower X []).trans (mul_le_mul_of_nonneg_left z (by positivity))
  rw [mul_one] at le
  have pt : 1 ≤ T := by by_contra! t; simp [show T = 0 by omega] at much
  have gt : (Fintype.card Q:ℝ) * T < (X.card:ℝ)*((T:ℝ)-1)*S.card := by
    simpa only [Nat.cast_mul,Nat.cast_sub pt,Nat.cast_one] using
      (Nat.cast_lt (α:=ℝ)).mpr much
  exact gt.not_ge le

#print axioms select

end Cerny150
