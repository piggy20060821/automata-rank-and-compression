/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Passage184

/-!
# Following a single signed row across an entire two-colour partition
-/

@[expose] public section

noncomputable section

namespace Cerny184

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149
open scoped Classical

open Cerny174 Cerny174.Events

namespace Fill
universe uQ uA
variable {Q : Type uQ} {A : Type uA} {I : Type uQ}
    [Fintype Q] [DecidableEq Q] [Fintype I] {δ : A → Q → Q}
    {f g h G w : Q → ℝ} {p : I → ℝ} {W : I → List A}
    {u v : List A} {L T k j : ℕ} {d b c B a γ θ ρ ε : ℝ} {x : Q}
    {X R S : Finset Q} {Y : I → Finset Q}
    {J : Type uQ} [Fintype J] {q : J → ℝ} {Z : J → Finset Q}
variable {U V : Finset Q} {η α κ : ℝ}

def size₁ (f : Q → ℝ) : ℝ := ∑ x, |f x|

theorem base (δ : A → Q → Q) (u : List A) (U : Finset Q) (x : Q) :
    ones (go δ U u) x ≤ act δ u (ones U) x := by
  by_cases h : x ∈ go δ U u
  · obtain ⟨y,hy,e⟩ := mem_go.mp h
    apply le_trans _ (one_source (ones_nonneg U) e)
    simp [ones,hy,h]
  · rw [ones,ite_eq_right h]
    exact act_nonneg δ u (ones_nonneg U) x

theorem bit_base (δ : A → Q → Q) (u : List A) (U V : Finset Q) (x : Q) :
    2*ones (go δ (U ∪ V) u) x - (act δ u (ones U) x + act δ u (ones V) x)
      ≤ |act δ u (ones U - ones V) x| ∧
    |act δ u (ones U - ones V) x| ≤
      2*ones (go δ (U ∪ V) u) x + (act δ u (ones U) x + act δ u (ones V) x) -
      2*(ones (go δ U u) x + ones (go δ V u) x) := by
  have eq : go δ (U ∪ V) u = go δ U u ∪ go δ V u := image_union .. 
  have a := base δ u U x
  have b := base δ u V x
  rw [map_sub, Pi.sub_apply, eq]
  simp only [ones, mem_union] at a b ⊢
  rcases le_total (act δ u (ones U) x) (act δ u (ones V) x) with l|l
  · rw [abs_of_nonpos (sub_nonpos.mpr l)]
    by_cases e : x ∈ go δ U u <;> by_cases d : x ∈ go δ V u <;>
      simp only [e,d,ite_true,ite_false,true_or,false_or] at a b ⊢ <;>
      constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]
    by_cases e : x ∈ go δ U u <;> by_cases d : x ∈ go δ V u <;>
      simp only [e,d,ite_true,ite_false,true_or,false_or] at a b ⊢ <;>
      constructor <;> linarith

theorem signed_bounds (δ : A → Q → Q) (u : List A) (d : Disjoint U V) :
    2*((go δ (U ∪ V) u).card:ℝ) ≤ ((U ∪ V).card:ℝ) +
       size₁ (act δ u (ones U - ones V)) ∧
    ((U ∪ V).card:ℝ) + size₁ (act δ u (ones U - ones V)) ≤
       2*((go δ (U ∪ V) u).card:ℝ) + 2*(lost δ u U + lost δ u V) := by
  have e := sum_le_sum (s:=univ) fun x _ ↦ (bit_base δ u U V x).1
  have f := sum_le_sum (s:=univ) fun x _ ↦ (bit_base δ u U V x).2
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at e f
  have h (S : Finset Q) : ∑ x, ones S x = (S.card:ℝ) := mass_ones S
  have t (S : Finset Q) : ∑ x, act δ u (ones S) x = (S.card:ℝ) :=
    (mass_act ..).trans (mass_ones _)
  simp only [h,t] at e f
  unfold size₁ lost
  rw [card_union_of_disjoint d, Nat.cast_add]
  constructor <;> linarith only [e, f]

theorem Split.row (h : Split δ R γ) :
    ∃ f : Q → ℝ, (∀ x, |f x| = ones R x) ∧ ∀ u : List A,
        2*((go δ R u).card:ℝ) ≤ (R.card:ℝ) + size₁ (act δ u f) ∧
        (R.card:ℝ) + size₁ (act δ u f) ≤ 2*((go δ R u).card:ℝ) + 2*γ*u.length := by
  obtain ⟨U,V,rfl,d,c⟩ := h
  refine ⟨ones U - ones V, ?_, ?_⟩
  · intro y
    by_cases a : y ∈ U
    · simp [ones,a,disjoint_left.mp d a]
    · by_cases b : y ∈ V <;> simp [ones,a,b]
  · intro u
    obtain ⟨l,r⟩ := signed_bounds δ u d
    exact ⟨l,by linarith only [r,c u]⟩

end Fill

end Cerny184
