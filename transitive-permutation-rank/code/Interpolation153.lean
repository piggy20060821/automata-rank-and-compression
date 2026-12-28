/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Score153
public import Flat153

/-!
# Passing the nonnegative count to one more depth
-/

@[expose] public section

noncomputable section

namespace Cerny153

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny152

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}
    {p : ℕ → ℕ} {i : ℕ}
    {Z : Q → Finset Q} {ℋ : Finset Q → Prop} {Dct : Finset (Finset Q)}
    {g : Q → Q} {w₀ : List A} {a₀ b₀ e l c : ℕ}


def counter (Dct : Finset (Finset Q)) (g : Q → Q) (P : Finset Q)
    (I : Finset (Finset Q)) : (↥Dct → ℝ) →ₗ[ℝ] ℝ :=
  (∑ x ∈ P, coord Dct {g x}) + (∑ T ∈ I, coord Dct (T.image g)) - coord Dct ∅

omit [Fintype Q] in
theorem counter_correct (a : ∅ ∈ Dct) (s : ∀ x, {x} ∈ Dct)
    (inside : P ⊆ R) (loc : ∀ T ∈ I, T ⊆ R ∧ T.image g ∈ Dct) (C : Finset Q) :
    counter Dct g P I (feature Dct C) = 0 ↔ score P I (traceSet R g C) = 1 := by
  have u : (∑ x ∈ P, coord Dct {g x} (feature Dct C)) =
      ((P ∩ traceSet R g C).card : ℝ) := by
    have e : P ∩ traceSet R g C = P.filter fun x ↦ g x ∈ C := by
      ext x
      simp only [mem_inter,mem_traceSet,mem_filter]
      exact ⟨fun l ↦ ⟨l.1,l.2.2⟩,fun l ↦ ⟨l.1,inside l.1,l.2⟩⟩
    rw [e,← sum_boole]
    apply sum_congr rfl
    intro x _
    rw [coord_eval (s _)]
    simp only [singleton_subset_iff]
  have v : (∑ T ∈ I, coord Dct (T.image g) (feature Dct C)) =
      ((I.filter fun T ↦ T ⊆ traceSet R g C).card : ℝ) := by
    rw [← sum_boole]
    apply sum_congr rfl
    intro T m
    rw [coord_eval (loc T m).2]
    simp only [lift_image (loc T m).1]
  rw [counter,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.sum_apply,
    LinearMap.sum_apply,u,v,coord_eval a,ite_eq_left (empty_subset C),sub_eq_zero,score]
  norm_cast

variable {Exc : (Q → Q) → Finset Q}

theorem interpolate (guide : Guide δ S R Z l H G Dct Exc) (lh : l ≤ h) (hs : h ≤ H)
    (flat : Flat δ S Dct h) (ok : SoundAt δ S R Z g h)
    (sub : Y ⊆ R) (paid : ∀ x ∈ Exc g, Fixed ℋ Y x)
    (valid : ∀ ⦃C⦄, Seen δ S h C → Live ℋ Y (traceSet R g C))
    (c : Seen δ S (h+1) C) :
    Live ℋ Y (traceSet R g C) := by
  let P := pins ℋ Y
  let I := free δ S R g h P
  have p : P ⊆ R := (filter_subset _ _).trans sub
  have details (T : Finset Q) (m : T ∈ I) :
      (∃ x ∈ T, x ∈ Y) ∧ T ⊆ R ∧ T.image g ∈ Dct := by
    obtain ⟨⟨V,d,rfl⟩,empty⟩ := mem_free.mp m
    obtain ⟨x,t,w⟩ := (valid d).1
    refine ⟨⟨x,t,w⟩,traceSet_sub,guide.names lh hs ok d x t ?_⟩
    intro u
    have bad : x ∈ P ∩ traceSet R g V := mem_inter.mpr ⟨mem_pins.mpr ⟨w,paid x u⟩,t⟩
    rw [empty] at bad
    exact notMem_empty _ bad
  have calcC := counter_correct guide.constant guide.single p
    (g:=g) (I:=I) (fun T m ↦ (details T m).2)
  have old : ∀ ⦃V⦄, Seen δ S h V → counter Dct g P I (feature Dct V) = 0 := by
    intro V i
    exact (calcC V).mpr (score_one ok i (valid i).2)
  exact score_excludes ((calcC C).mp (flat.pass old c)) fun T m ↦ (details T m).1

#print axioms interpolate

end Cerny153
