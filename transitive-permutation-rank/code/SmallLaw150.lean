/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Simplex137

/-!
# Shrinking a finite distribution while preserving all first moments
-/

@[expose] public section

noncomputable section

namespace Cerny150

open Finset Cerny137

universe uQ uI
variable {Q : Type uQ} {I : Type uI} [Fintype Q] [Fintype I] {p : I → ℝ}

private theorem dependence (f : I → Q → ℝ) (large : Fintype.card Q + 1 < Fintype.card I) :
    ∃ c : I → ℝ, ∑ i, c i = 0 ∧ (∀ x, ∑ i, c i * f i x = 0) ∧ ∃ i, 0 < c i := by
  let g (i : I) (x : Option Q) : ℝ := x.elim 1 (f i)
  have dep : ¬ LinearIndependent ℝ g := by
    intro li
    have le := li.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_option] at le
    exact (not_le.mpr large) le
  obtain ⟨c,h,i,ne⟩ := Fintype.not_linearIndependent_iff.mp dep
  have hc (x : Option Q) := congrFun h x
  have hz : ∑ i, c i = 0 := by simpa [g,sum_apply] using hc none
  have hf (x : Q) : ∑ i, c i * f i x = 0 := by simpa [g,sum_apply] using hc (some x)
  rcases lt_or_gt_of_ne ne with neg | pos
  · exact ⟨-c,by simp [hz],fun x ↦ by simp [neg_mul,hf],i,by simpa using neg⟩
  · exact ⟨c,hz,hf,i,pos⟩

private theorem remove_atom (hp : Law p) (f : I → Q → ℝ)
    (large : Fintype.card Q + 1 < Fintype.card I) :
    ∃ q : I → ℝ, Law q ∧ (∀ x, avg q (fun i ↦ f i x) = avg p (fun i ↦ f i x)) ∧
      ∃ i, q i = 0 := by
  classical
  obtain ⟨c,hz,hf,j,pj⟩ := dependence f large
  obtain ⟨i,mi,lo⟩ := exists_min_image (univ.filter fun i ↦ 0 < c i) (fun i ↦ p i / c i)
    ⟨j,mem_filter.mpr ⟨mem_univ _,pj⟩⟩
  have ci := (mem_filter.mp mi).2
  let t := p i / c i
  have pt : 0 ≤ t := div_nonneg (hp.1 _) ci.le
  refine ⟨fun k ↦ p k - t*c k,⟨fun k ↦ sub_nonneg.mpr ?_,?_⟩,fun x ↦ ?_,i,?_⟩
  · by_cases pos : 0 < c k
    · exact (le_div_iff₀ pos).mp (lo k (mem_filter.mpr ⟨mem_univ _,pos⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos pt (le_of_not_gt pos)).trans (hp.1 k)
  · rw [sum_sub_distrib,← mul_sum,hz,hp.2,mul_zero,sub_zero]
  · simp only [avg,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,hf,mul_zero,sub_zero]
  · simp [t,div_mul_cancel₀ _ ci.ne']

/-- A form of Carathéodory for finite laws, retaining actual sample indices. -/
theorem small_law {I : Type uI} [Fintype I] {p : I → ℝ} (hp : Law p) (f : I → Q → ℝ) :
    ∃ (U : Type uI) (_ : Fintype U) (e : U → I) (q : U → ℝ),
      Fintype.card U ≤ Fintype.card Q + 1 ∧ Law q ∧
      ∀ x, avg q (fun j ↦ f (e j) x) = avg p (fun i ↦ f i x) := by
  classical
  by_cases le : Fintype.card I ≤ Fintype.card Q + 1
  · exact ⟨I, inferInstance,id,p,le,hp,fun _ ↦ rfl⟩
  obtain ⟨q,hq,eq,i,zero⟩ := remove_atom hp f (lt_of_not_ge le)
  let s := univ.erase i
  have trim (g : I → ℝ) (z : g i = 0) : ∑ j : ↥s, g j = ∑ j, g j := by
    rw [← sum_subtype s (fun _ ↦ Iff.rfl)]
    exact sum_subset (erase_subset ..) (fun j _ m ↦ by
      have : j = i := by by_contra b; exact m (mem_erase.mpr ⟨b,mem_univ _⟩)
      rwa [this])
  have law : Law (fun j : ↥s ↦ q j) :=
    ⟨fun j ↦ hq.1 j,(trim _ zero).trans hq.2⟩
  obtain ⟨U,inst,e,r,hcard,hr,he⟩ := small_law law (fun j : ↥s ↦ f j)
  refine ⟨U,inst,(fun j ↦ (e j).val),r,hcard,hr,fun x ↦ ?_⟩
  exact (he x).trans ((trim (fun j ↦ q j * f j x) (by simp [zero])).trans (eq x))
termination_by Fintype.card I
decreasing_by
  classical
  have : Nonempty I := ⟨i⟩
  have pc : 0 < Fintype.card I := Fintype.card_pos
  unfold s
  rw [Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ]
  omega

#print axioms small_law

end Cerny150
