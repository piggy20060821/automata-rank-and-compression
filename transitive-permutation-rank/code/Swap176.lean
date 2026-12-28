/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Tally176

/-!
# A permutation pairing a small marked set with unmarked points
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
theorem maps_inside {f : Equiv.Perm Q} (fixed : ∀ z ∉ X, f z = z)
    (hx : x ∈ X) : f x ∈ X := by
  by_contra out
  have eq := f.injective (fixed (f x) out)
  exact out (eq.symm ▸ hx)

omit [Fintype Q] in
theorem move_off (sub : B ⊆ X) (small : 2*#B ≤ #X) :
    ∃ f : Equiv.Perm Q, (∀ z ∉ X, f z = z) ∧ ∀ z ∈ B, f z ∉ B := by
  induction B using Finset.induction_on generalizing X with
  | empty => exact ⟨Equiv.refl _,by simp,by simp⟩
  | @insert x B hx ih =>
    have ins := insert_subset_iff.mp sub
    have pos : 0 < #(X \ insert x B) := by
      rw [card_sdiff_of_subset sub]
      have h := card_pos.mpr (show (insert x B).Nonempty from ⟨x,mem_insert_self ..⟩)
      omega
    obtain ⟨y,hy⟩ := card_pos.mp pos
    obtain ⟨yn,yout⟩ := mem_sdiff.mp hy
    have ne : y ≠ x := fun eq ↦ yout (eq ▸ mem_insert_self ..)
    have yB : y ∉ B := fun yes ↦ yout (mem_insert_of_mem yes)
    have thin : B ⊆ (X.erase x).erase y := by
      intro z hz
      exact mem_erase.mpr ⟨fun e ↦ yB (e ▸ hz),
        mem_erase.mpr ⟨fun e ↦ hx (e ▸ hz),ins.2 hz⟩⟩
    have room : 2*#B ≤ #((X.erase x).erase y) := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne,yn⟩),card_erase_of_mem ins.1]
      rw [card_insert_of_notMem hx] at small
      omega
    obtain ⟨g,fix,out⟩ := ih thin room
    refine ⟨g.trans (Equiv.swap x y),?_,?_⟩
    · intro z hz
      have nx : z ≠ x := fun e ↦ hz (e ▸ ins.1)
      have ny : z ≠ y := fun e ↦ hz (e ▸ yn)
      rw [Equiv.trans_apply,fix z (fun hm ↦ hz (mem_of_mem_erase (mem_of_mem_erase hm)))]
      exact Equiv.swap_apply_of_ne_of_ne nx ny
    · intro z hz
      rw [Equiv.trans_apply]
      rcases mem_insert.mp hz with eq|yes
      · subst z
        rw [fix x (by simp),Equiv.swap_apply_left]
        exact yout
      · have good := maps_inside fix (thin yes)
        have ny := (mem_erase.mp good).1
        have nx := (mem_erase.mp (mem_erase.mp good).2).1
        rw [Equiv.swap_apply_of_ne_of_ne nx ny]
        exact fun bad ↦ out z yes ((mem_insert.mp bad).resolve_left nx)

omit [Fintype Q] in
theorem moves_image {f : Equiv.Perm Q} (S : Finset Q)
    (moved : ∀ z ∈ B, f z ∉ B) : #(S ∩ B) + #(S.image f ∩ B) ≤ #S := by
  have outside : (S ∩ B).image f ⊆ S.image f \ B := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨inside,yes⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ inside,moved _ yes⟩
  have bound := card_le_card outside
  rw [card_image_of_injective _ f.injective] at bound
  have sum := card_sdiff_add_card_inter (S.image f) B
  rw [card_image_of_injective _ f.injective] at sum
  omega

#print axioms move_off

end Cerny176.Traces
