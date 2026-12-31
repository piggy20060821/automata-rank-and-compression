/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkBinary179

/-!
# A bad integer visit forces a positive marked conditional deviation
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

variable {μ : Law A} {x y : Q}

def fibre (δ : A → Q → Q) (v : List A) (y : Q) :=
  univ.filter fun x ↦ run δ v x = y

theorem on_fibre (δ : A → Q → Q) (v : List A) (y : Q) (g : Q → ℝ) :
    act δ v g y = ∑ x ∈ fibre δ v y, g x := by rw [act_apply,fibre,sum_filter]

theorem routed (h : 0 ≤ f) (hx : x ∈ fibre δ v y) : f x ≤ act δ v f y := by
  rw [on_fibre]
  exact single_le_sum (fun z _ ↦ h z) hx

theorem no_shortfall (P : Finset Q) (μ : Law A) (hx : x ∈ fibre δ v y) :
    tagged δ P μ v y lack x = 0 := by
  have single (u : List A) :
      ones (go δ P u) x * lack (error δ (u++v) (ones P) y) = 0 := by
    by_cases h : x ∈ go δ P u
    · have a := Cerny178.Physical.ones_move δ P u x
      have b := routed (act_nonneg δ u (ones_nonneg P)) hx
      rw [ones,ite_eq_left h] at a
      have le : 0 ≤ error δ (u++v) (ones P) y := by
        rw [error,act_cat]
        exact sub_nonneg.mpr (a.trans b)
      rw [lack,max_eq_right (neg_nonpos.mpr le),mul_zero]
    rw [ones,ite_eq_right h,zero_mul]
  rw [tagged]
  simp only [single]
  exact map_zero μ

theorem witness (h : Prob μ) (rp : 0 < ρ)
    (hi : error δ v (raw δ P μ) y ≤ 1)
    (enough : 2*ρ*(fibre δ v y).card <
      misses δ P μ v y + error δ v (held δ P μ) y) :
    ∃ x, ρ ≤ raw δ P μ x ∧ ρ ≤ (reading δ P μ v y x).signed := by
  have c := enough.trans_le (total_hit δ P h v y)
  rw [on_fibre] at c
  have take : ∃ x ∈ fibre δ v y, 2*ρ ≤ seen δ P μ v y x := by
    by_contra! no
    have ll := sum_le_sum (s:=fibre δ v y) fun x hx ↦ (no x hx).le
    rw [sum_const,nsmul_eq_mul] at ll
    linarith only [ll,c]
  obtain ⟨x,hx,s⟩ := take
  have p := s.trans (hit_raw δ P h.gen v y x)
  have q := s.trans (hit_plus δ P h.gen v y x)
  have r := routed (raw_nn δ P h.gen) hx
  rw [error] at hi
  have t : raw δ P μ x ≤ 2 := by linarith only [hi,r]
  refine ⟨x,by linarith only [p,rp],?_⟩
  simp only [reading,Reading.signed,Reading.pos,Reading.neg,no_shortfall P μ hx,
    zero_div,sub_zero]
  apply (le_div_iff₀ (by linarith only [p,rp] : 0 < raw δ P μ x)).mpr
  linarith only [mul_le_mul_of_nonneg_left t rp.le,q]

#print axioms witness

end Cerny179.Mark
