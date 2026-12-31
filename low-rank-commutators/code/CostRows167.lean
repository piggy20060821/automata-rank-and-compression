/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import CommonMean167
public import Shield167

/-!
# From input multiplicities to cardinalities after thinning
-/

@[expose] public section

noncomputable section

namespace Cerny167

open Finset Cerny104 Cerny105
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E R : Finset Q} {x y z : Q} {u v w p : List A}
    {n m k h d H L B J K D T N M j s i c e g a t l r q U : ℕ}
open Cerny110 Cerny123 Cerny137 Cerny149
variable {f b f' b' : Q → ℝ} {γ ε ρ : ℝ}
    {I Z : Type*} [Fintype I] [Fintype Z] {π : I → ℝ} {σ : Z → ℝ}
    {W : I → List A} {V : Z → List A}
open Cerny155.Redirect Cerny156.Redirect Cerny156.Variable

omit [Fintype Q] in
theorem on_sources (δ : A → Q → Q) (X S : Finset Q) (w : List A) :
    go δ (sources δ X w S) w = S ∩ go δ X w := by
  ext y
  constructor
  · intro m
    obtain ⟨x,c,rfl⟩ := mem_go.mp m
    obtain ⟨h,d⟩ := mem_sources.mp c
    exact mem_inter.mpr ⟨d,run_mem h ..⟩
  · intro m
    obtain ⟨d,g⟩ := mem_inter.mp m
    obtain ⟨x,c,rfl⟩ := mem_go.mp g
    exact mem_go.mpr ⟨x,mem_sources.mpr ⟨c,d⟩,rfl⟩

omit [Fintype Q] in
theorem upper_sources (s : Y ⊆ go δ X w) (bill : X.card ≤ Y.card + d) (S : Finset Q) :
    (sources δ X w S).card ≤ (S ∩ Y).card + d := by
  have sub : Y \ S ⊆ go δ (X \ sources δ X w S) w := by
    intro y h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    obtain ⟨x,c,rfl⟩ := mem_go.mp (s a)
    exact mem_go.mpr ⟨x,mem_sdiff.mpr ⟨c,fun z ↦ b (mem_sources.mp z).2⟩,rfl⟩
  have a := (card_le_card sub).trans (go_le ..)
  have b := card_sdiff_add_card_eq_card (show sources δ X w S ⊆ X from filter_subset ..)
  have f := card_sdiff_add_card_inter Y S
  rw [inter_comm] at f
  omega

omit [Fintype Q] in
theorem lower_sources (s : go δ R w ⊆ R) (bill : R.card ≤ (go δ R w).card + e)
    (sub : S ⊆ R) : S.card ≤ (sources δ R w S).card + e := by
  have c := go_le δ (sources δ R w S) w
  rw [on_sources] at c
  have a := card_union_add_card_inter S (go δ R w)
  have b := card_le_card (union_subset sub s)
  omega

theorem Stable.cost (h₀ : Stable δ p B (h+1) e v) (c : p.length ≤ B)
    (a : Excursion p v B h w) (sub : S ⊆ out δ v) :
    S.card ≤ (sources δ (out δ v) w S).card + e := by
  obtain ⟨u,g,rfl⟩ := a
  apply lower_sources _ _ sub
  · rw [go_append]
    exact go_sub ..
  · have bound := h₀ (show 1+h ≤ h+1 by omega) ((Guard.bare c).cat g)
    rwa [List.append_assoc v (p ++ u) v,out_append] at bound

theorem Shield.cost (s₀ : Shield δ p B T L j K) (c : p.length ≤ B)
    (a : Excursion p v B h w) (y : Guard p B k v) (le : h+k ≤ K)
    (fr : Free δ (T+K*L+B) X) :
    ∃ Y ⊆ go δ X w, Y ⊆ out δ v ∧ Free δ T Y ∧ X.card ≤ Y.card + K*j ∧
      ∀ S : Finset Q, (sources δ X w S).card ≤ (S ∩ Y).card + K*j := by
  obtain ⟨u,g,rfl⟩ := a
  rw [List.append_assoc]
  obtain ⟨Y,sub,f,b⟩ := s₀.enter c (g.cat y) le fr
  refine ⟨Y,sub,sub.trans ?_,f,b,upper_sources sub b⟩
  rw [← List.append_assoc,go_append]
  exact go_sub ..

#print axioms Shield.cost

end Cerny167
