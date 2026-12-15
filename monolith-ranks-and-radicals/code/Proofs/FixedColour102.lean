/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WordTests102

/-!
# A fixed point for each local permutation forces an invariant colouring
-/

public section

noncomputable section

namespace Cerny102

namespace Action

open Finset Function

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- A finite monoid of injections acting on at least two points cannot be both
transitive and free of derangements. -/
theorem fixed_colour (G : Finset (B → B)) (hB : 1 < Fintype.card B) (hi : id ∈ G)
    (hc : ∀ f ∈ G, ∀ g ∈ G, g ∘ f ∈ G) (hj : ∀ f ∈ G, Injective f)
    (hf : ∀ f ∈ G, ∃ x, f x = x) :
    ∃ H : B → ℂ, Varies H ∧ ∀ f ∈ G, ∀ x, H (f x) = H x := by
  classical
  have ha : ∃ a b : B, ∀ g ∈ G, g a ≠ b := by
    by_contra! tr
    let count (x y : B) := #{g ∈ G | g x = y}
    have lo (x y : B) : count x x ≤ count x y := by
      obtain ⟨g, hg, ge⟩ := tr x y
      refine card_le_card_of_injOn (fun f ↦ g ∘ f) ?_ ?_
      · intro f h
        obtain ⟨hf, hx⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hc f hf g hg, by simp [hx, ge]⟩
      · intro f _ h _ e
        exact funext fun z ↦ hj g hg (congrFun e z)
    have le (x : B) : Fintype.card B * count x x ≤ G.card := by
      calc
        _ = ∑ _ : B, count x x := by simp
        _ ≤ ∑ y : B, count x y := sum_le_sum fun y _ ↦ lo x y
        _ = G.card := by
          simpa using sum_card_fiberwise_eq_card_filter G univ (fun g ↦ g x)
    have total : ∑ x : B, count x x ≤ G.card := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < Fintype.card B)
      rw [mul_sum]
      simpa using (sum_le_sum (s := univ) fun x _ ↦ le x)
    have count_fixed : ∑ x : B, count x x = ∑ g ∈ G, #{x : B | g x = x} := by
      unfold count
      simp only [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    have lt : G.card < ∑ g ∈ G, #{x : B | g x = x} := by
      calc
        G.card = ∑ _g ∈ G, 1 := by simp
        _ < _ := by
          apply sum_lt_sum
          · intro f h
            obtain ⟨x, hx⟩ := hf f h
            exact one_le_card.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
          · exact ⟨id, hi, by simpa using hB⟩
    rw [count_fixed] at total
    exact lt.not_ge total
  obtain ⟨a, b, hab⟩ := ha
  let S := G.image (fun g ↦ g a)
  have ain : a ∈ S := mem_image.mpr ⟨id, hi, rfl⟩
  have bout : b ∉ S := by
    intro h
    obtain ⟨g, hg, he⟩ := mem_image.mp h
    exact hab g hg he
  refine ⟨fun x ↦ if x ∈ S then 1 else 0, ⟨a, b, by simp [ain, bout]⟩, ?_⟩
  intro f h x
  have sub : S.image f ⊆ S := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨f ∘ g, hc g hg f h, rfl⟩
  have eq : S.image f = S := eq_of_subset_of_card_le sub (card_image_of_injective S (hj f h)).ge
  have iff : f x ∈ S ↔ x ∈ S := by
    conv => lhs; rw [← eq]
    simp [mem_image, (hj f h).eq_iff]
  simp only [iff]

end Action

#print axioms Action.fixed_colour

end Cerny102
