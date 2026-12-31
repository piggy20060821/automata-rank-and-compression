/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Swap176

/-!
# Half of the enlarged samples can be taken with a small trace
-/

@[expose] public section

noncomputable section

namespace Cerny176.Traces

open Finset Cerny104 Cerny105 Cerny110 Cerny171 Cerny173 Cerny175.Requests
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S P B Z : Finset Q} {u v w : List A} {q x y : Q}
    {s t c p σ θ ε : ℝ} {a b d h k j m n l r J D L : ℕ}
    {F G : Finset (Finset Q)}

omit [Fintype Q] in
theorem moved_intersection {f : Equiv.Perm Q}
    (fixed : ∀ z ∉ X \ B, f z = z) (off : ∀ z ∈ Y \ B, f z ∉ Y \ B)
    (Z : Finset Q) : #(Z ∩ Y) + #(Z.image f ∩ Y) ≤ #Z + #B := by
  have common : (Z ∩ Y).image f ∩ (Z.image f ∩ Y) ⊆ B := by
    intro z hz
    obtain ⟨left,right⟩ := mem_inter.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp left
    by_contra out
    have no : y ∉ B := by
      intro yes
      rw [fixed _ (by simp [yes])] at out
      exact out yes
    exact off y (mem_sdiff.mpr ⟨(mem_inter.mp hy).2,no⟩)
      (mem_sdiff.mpr ⟨(mem_inter.mp right).2,out⟩)
  have joined : (Z ∩ Y).image f ∪ (Z.image f ∩ Y) ⊆ Z.image f :=
    union_subset (image_subset_image inter_subset_left) inter_subset_left
  have bound := Nat.add_le_add (card_le_card joined) (card_le_card common)
  rw [card_union_add_card_inter,card_image_of_injective _ f.injective,
    card_image_of_injective _ f.injective] at bound
  exact bound

omit [Fintype Q] in
theorem image_unique {f : Equiv.Perm Q} {S T : Finset Q}
    (eq : S.image f = T.image f) : S = T := by
  ext z
  have st (U : Finset Q) : f z ∈ U.image f ↔ z ∈ U := by
    refine ⟨fun h ↦ ?_,mem_image_of_mem _⟩
    obtain ⟨u,hu,same⟩ := mem_image.mp h
    exact f.injective same ▸ hu
  rw [← st,eq,st]

omit [Fintype Q] in
theorem half_extensions (bx : B ⊆ Y) (sub : Y ⊆ X)
    (small : 2*#Y ≤ #X) (sz : #B = b) :
    #((powersetCard (2*b) X).filter fun Z ↦ B ⊆ Z) ≤
      2 * #((powersetCard (2*b) X).filter fun Z ↦ B ⊆ Z ∧ 2*#(Z ∩ Y) ≤ 3*b) := by
  let allZ := (powersetCard (2*b) X).filter fun Z ↦ B ⊆ Z
  let good (Z : Finset Q) := 2*#(Z ∩ Y) ≤ 3*b
  have diff : Y \ B ⊆ X \ B := sdiff_subset_sdiff sub (Subset.refl _)
  have thin : 2*#(Y \ B) ≤ #(X \ B) := by
    rw [card_sdiff_of_subset bx,card_sdiff_of_subset (bx.trans sub)]
    omega
  obtain ⟨f,fixed,off⟩ := move_off diff thin
  have inj : Set.InjOn (fun Z : Finset Q ↦ Z.image f) ↑(allZ.filter (fun Z ↦ ¬ good Z)) :=
    fun _ _ _ _ eq ↦ image_unique eq
  have move : (allZ.filter (fun Z ↦ ¬ good Z)).image (fun Z ↦ Z.image f) ⊆
      allZ.filter good := by
    intro S hS
    obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hS
    obtain ⟨allz,bad⟩ := mem_filter.mp hZ
    obtain ⟨inX,inB⟩ := mem_filter.mp allz
    obtain ⟨zx,size⟩ := mem_powersetCard.mp inX
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩,?_⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have stay : ∀ z ∉ X, f z = z :=
        fun z h ↦ fixed z (fun h' ↦ h (mem_sdiff.mp h').1)
      exact maps_inside stay (zx hx)
    · rw [card_image_of_injective _ f.injective,size]
    · intro x hx
      exact mem_image.mpr ⟨x,inB hx,fixed _ (by simp [hx])⟩
    · have bound := moved_intersection fixed off Z
      unfold good at *
      omega
  have ub := card_le_card move
  rw [card_image_iff.mpr inj] at ub
  have eq := card_filter_add_card_filter_not (s := allZ) good
  have tally : #allZ ≤ 2 * #(allZ.filter good) := by omega
  simpa [allZ,good,filter_filter] using tally

#print axioms half_extensions

end Cerny176.Traces
