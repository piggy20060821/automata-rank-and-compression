/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Price124

/-!
# Increasing a binary reading while preserving every previously positive input
-/

@[expose] public section

noncomputable section

namespace Cerny124

open Finset Cerny104 Cerny105 Cerny123

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y z : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t s : ℝ}

variable {S : Finset (List A)} {K : ℕ}

/-- The positive set can increase for any binary test, with a prescribed new
origin. The pair in the list is allowed to depend on the test. -/
def Cuts (δ : A → Q → Q) (z : Q) (S : Finset (List A)) : Prop :=
  ∀ C : Q → Prop, (∃ x, C x) → (∃ x, ¬ C x) →
    ∃ u ∈ S, ∃ v ∈ S, C (run δ u z) ∧ ¬ C (run δ v z) ∧
      ∀ x, C (run δ v x) → C (run δ u x)

def Price (δ : A → Q → Q) (K : ℕ) : Prop :=
  ∀ z, ∃ S, Cuts δ z S ∧ (∑ w ∈ S, w.length) ≤ K

theorem Cuts.range (C : Cuts δ z S) (nn : 0 ≤ f) (heavy : h ≤ f z) :
    Varies δ f S h := by
  intro w x mx p
  obtain ⟨r,a⟩ := mem_mobile.mp mx
  let U (q : Q) := run δ w q = x
  have l : ∃ q, U q := by
    by_contra b
    exact p.ne' (absent δ f fun m ↦ by
      obtain ⟨y,_,e⟩ := mem_go.mp m
      exact b ⟨y,e⟩)
  have o : ∃ q, ¬ U q := by
    refine ⟨run δ r z,fun e ↦ a (mem_go.mpr ⟨z,mem_univ _,?_⟩)⟩
    rw [run_cat]
    exact e
  obtain ⟨u,mu,v,mv,p1,p0,all⟩ := C U l o
  refine ⟨u,mu,v,mv,?_⟩
  unfold U at p1 p0 all
  rw [act_apply,act_apply,run_cat,run_cat,← sum_sub_distrib]
  simp only [Function.comp_apply]
  let G := fun y ↦ (if run δ w (run δ u y) = x then f y else 0) -
    (if run δ w (run δ v y) = x then f y else 0)
  have g : G z = f z := by simp [G,p1,p0]
  apply heavy.trans
  rw [← g]
  apply single_le_sum (f:=G) _ (mem_univ z)
  intro y _
  by_cases h : run δ w (run δ v y) = x
  · simp [G,h,all y h]
  simp only [G,ite_eq_right h,sub_zero]
  split
  · exact nn y
  exact le_rfl

theorem Price.exposes (H : Price δ K) (p : 0 < Fintype.card Q) : Exposes δ K := by
  intro f nn h _ _ e
  have find : ∃ z, h ≤ f z := by
    by_contra! m
    have a : mass f < ∑ _x : Q, h :=
      sum_lt_sum_of_nonempty (card_pos.mp (by simpa using p)) (fun x _ ↦ m x)
    rw [sum_const,nsmul_eq_mul,card_univ] at a
    linarith
  obtain ⟨z,b⟩ := find
  obtain ⟨S,l,a⟩ := H z
  exact ⟨S,l.range nn b,a⟩

theorem Price.cost (H : Price δ K) (size : 2 ≤ Fintype.card Q) (v : List A) :
    ∃ w, (out δ w).card ≤ (out δ v).card ∧
      2*w.length^3 ≤ 27*K*(Fintype.card Q)^2*((Fintype.card Q).choose 2)^2 :=
  (H.exposes (by omega)).cost size v

#print axioms Price.cost

end Cerny124
