/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkResult179

/-!
# Interpreting every reading on the same finite list of true words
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

variable {μ : Law A} {F : ℝ} {y : Q}

theorem Generated.routes (h : Generated μ) : ∃ (I : Type) (_ : Fintype I)
    (w : I → List A) (π : I → ℝ), 0 ≤ π ∧ ∀ f, μ f = ∑ i, π i * f (w i) := by
  induction h with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ ↦ [],fun _ ↦ 0,fun _ ↦ le_rfl,?_⟩
    intro f
    simp
  | pure u =>
    refine ⟨Unit,inferInstance,fun _ ↦ u,fun _ ↦ 1,fun _ ↦ zero_le_one,?_⟩
    intro f
    simp
  | scale c nn _ ih =>
    obtain ⟨I,hi,w,q,p,eq⟩ := ih
    refine ⟨I,hi,w,fun i ↦ c*q i,fun i ↦ mul_nonneg nn (p i),?_⟩
    intro f
    simp only [LinearMap.smul_apply,smul_eq_mul,eq,mul_assoc,← mul_sum]
  | add _ _ l r =>
    obtain ⟨I,hi,w,q,p,eq⟩ := l
    obtain ⟨J,hj,v,z,b,eq'⟩ := r
    refine ⟨I ⊕ J,inferInstance,Sum.elim w v,Sum.elim q z,?_,?_⟩
    · rintro (i|j)
      · exact p i
      exact b j
    intro f
    simp only [LinearMap.add_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,eq,eq']

theorem bad_count (δ : A → Q → Q) (P : Finset Q) (v : List A) (y : Q) :
    bad (error δ v (ones P) y) = if (sources δ P v {y}).card = 1 then 0 else 1 := by
  have count := count_sources δ P {y} v
  rw [sum_singleton] at count
  simp only [bad,error,count,sub_eq_zero,Nat.cast_eq_one]

theorem Prob.concrete (h : Prob μ) :
    ∃ (I : Type) (_ : Fintype I) (w : I → List A) (π : I → ℝ),
      0 ≤ π ∧ ∑ i, π i = 1 ∧ ∑ i, π i*(w i).length = Mark.cost μ ∧
      (∀ f, μ f = ∑ i, π i * f (w i)) ∧
      ∀ (δ : A → Q → Q) P a v y,
        misses δ P (Mark.post μ a) v y =
          ∑ i, π i * if (sources δ P (w i++a++v) {y}).card = 1 then 0 else 1 := by
  obtain ⟨I,hi,w,q,p,eq⟩ := h.gen.routes
  refine ⟨I,hi,w,q,p,?_,(eq (fun u ↦ (u.length:ℝ))).symm,eq,?_⟩
  · have t := (eq 1).symm.trans h.unit
    simpa using t
  intro δ P a v y
  rw [misses,post_eval,eq]
  simp only [bad_count]

/-- A concrete menu of input strings for the actual conclusion of Sample. -/
theorem Sample.physical (h : Sample δ P F B) :
    ∃ (I : Type) (_ : Fintype I) (w : I → List A) (π : I → ℝ)
      (v : List A) (E : Finset Q),
      0 ≤ π ∧ ∑ i, π i = 1 ∧
      (∑ i, π i*(w i).length) + v.length ≤ B*(Fintype.card Q:ℝ)^3 ∧
      E ⊆ P ∧ (E.card:ℝ) ≤ B*Fintype.card Q ∧
      ∀ y ∈ P, y ∉ E → ∀ a : List A, (a.length:ℝ) ≤ F*Fintype.card Q →
        (∑ i, π i * if (sources δ P (w i++a++v) {y}).card = 1 then 0 else 1) ≤ B := by
  obtain ⟨μ,v,E,h,t,sub,n,good⟩ := h
  obtain ⟨I,hi,w,q,p,l,c,_,eq⟩ := h.concrete (Q:=Q)
  refine ⟨I,hi,w,q,v,E,p,l,by rwa [c],sub,n,?_⟩
  intro y m out a len
  rw [← eq]
  exact (good y m out).integer a len

#print axioms Sample.physical

end Cerny179.Mark
