/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import UniformRate

/-!
# Editing letters of an action satisfying exact relations

We permit a separate exceptional set of inputs for each generator.
The comparison operators in the more general statement need not be deterministic.
-/

@[expose] public section

noncomputable section

namespace Cerny188

open Finset Module Cerny104 Cerny105 Cerny187.Low
open scoped Classical

namespace Edits

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] {δ σ : A → Q → Q} {s d n : ℕ}

abbrev Op (Q : Type uQ) := (Q → ℝ) →ₗ[ℝ] (Q → ℝ)

def gap (f g : Op Q) : ℕ := finrank ℝ (LinearMap.range (f - g))

omit [Fintype Q] in
theorem reversed (f g : Op Q) : gap f g = gap g f := by
  unfold gap
  rw [← neg_sub g f, LinearMap.range_neg]

theorem triangle (f g h : Op Q) : gap f h ≤ gap f g + gap g h := by
  have sub : LinearMap.range (f - h) ≤
      LinearMap.range (f - g) ⊔ LinearMap.range (g - h) := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨v,rfl⟩, _, ⟨v,rfl⟩, by simp only
      [LinearMap.sub_apply, sub_add_sub_cancel]⟩
  exact (Submodule.finrank_mono sub).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem pair (f g u v : Op Q) :
    gap (f.comp g) (u.comp v) ≤ gap f u + gap g v := by
  apply (triangle _ (u.comp g) _).trans
  apply Nat.add_le_add
  · unfold gap
    rw [← LinearMap.sub_comp]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  · unfold gap
    rw [← LinearMap.comp_sub, LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _

theorem controlled (B : A → Op Q)
    (near : ∀ a, gap (pull δ [a]) (B a) ≤ s)
    (rel : ∀ c a, ∃ b, (B c).comp (B a) = (B b).comp (B c)) :
    Trades δ (4*s) 2 := by
  intro c a
  obtain ⟨b, eq⟩ := rel c a
  refine ⟨b, .rel _ _ ⟨by simp, by_rank.mpr ?_⟩⟩
  change gap (pull δ ([c] ++ [a])) (pull δ ([b] ++ [c])) ≤ _
  rw [cat, cat]
  apply (triangle _ ((B c).comp (B a)) _).trans
  have left := (pair (pull δ [c]) (pull δ [a]) (B c) (B a)).trans
    (Nat.add_le_add (near c) (near a))
  have right := (pair (pull δ [b]) (pull δ [c]) (B b) (B c)).trans
    (Nat.add_le_add (near b) (near c))
  rw [← eq, reversed] at right
  omega

theorem few_changes [DecidableEq Q] (a : A)
    (few : (univ.filter fun i ↦ δ a i ≠ σ a i).card ≤ s) :
    gap (pull δ [a]) (pull σ [a]) ≤ s := by
  let S := univ.filter fun i ↦ δ a i ≠ σ a i
  let D := pull δ [a] - pull σ [a]
  let res : LinearMap.range D →ₗ[ℝ] (↥S → ℝ) :=
    { toFun := fun v i ↦ v.val i.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have inj : Function.Injective res := by
    intro v w eq
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · exact congrFun eq ⟨i,hi⟩
    have same : δ a i = σ a i := by simpa [S] using hi
    have zero (u : LinearMap.range D) : u.val i = 0 := by
      obtain ⟨g,hg⟩ := u.property
      rw [← hg]
      change g (δ a i) - g (σ a i) = 0
      rw [same, sub_self]
    exact (zero v).trans (zero w).symm
  apply (LinearMap.finrank_le_finrank_of_injective inj).trans
  rw [finrank_pi, Fintype.card_coe]
  exact few

theorem edited_minimum [DecidableEq Q] (nq : n = Fintype.card Q)
    (few : ∀ a, (univ.filter fun i ↦ δ a i ≠ σ a i).card ≤ s)
    (rel : ∀ c a, ∃ b, ∀ i, σ a (σ c i) = σ c (σ b i))
    (hd : 21 ≤ d) (size : 2^(2601*d^2) ≤ n) (dim : 4*s+1 ≤ 2^d) :
    ∃ u : List A, (∀ v : List A, (out δ u).card ≤ (out δ v).card) ∧ 2^d*u.length ≤ n^3 := by
  have hh : 2 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ d by omega)).trans (Rates.small_exp hd size)
  apply Rates.graph_minimum nq _ hh hd size dim
  apply controlled (fun a ↦ pull σ [a]) (fun a ↦ few_changes a (few a))
  intro c a
  obtain ⟨b,h⟩ := rel c a
  refine ⟨b, ?_⟩
  apply LinearMap.ext
  intro f
  funext i
  exact congrArg f (h i)

#print axioms controlled
#print axioms edited_minimum

end Edits

end Cerny188
