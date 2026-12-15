/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Rows105
public import Suffix112

/-!
# A one-letter-slack form of the classical avoid-or-compress lemma
-/

@[expose] public section

noncomputable section

namespace Cerny112

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

variable {p : Q} {P S : Finset Q} {n r : ℕ} [Fintype Q]

open Module Rows

/-- Price N = n − |P| + 1. We use the harmless extra unit to allow S=P. -/
def size (P : Finset Q) := Fintype.card Q - P.card + 1

omit [DecidableEq Q] in
theorem size_pos (P : Finset Q) : 0 < size P := by unfold size; omega

theorem bounded_space
    (cover : ∀ w : List A, w.length ≤ j → P ⊆ go δ S w)
    (same : ∀ w : List A, w.length ≤ j → (go δ S w).card = S.card) :
    finrank ℚ (space δ S j) ≤ Fintype.card Q - P.card ∧
    ∀ z ∈ space δ S j, ∀ x ∈ P, z x = 0 := by
  have sub := cover [] (Nat.zero_le _)
  rw [go_nil] at sub
  have zero : ∀ z ∈ space δ S j, ∀ x ∈ P, z x = 0 := by
    intro z mz x mx
    let h : (Q → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj x
    have bound : space δ S j ≤ LinearMap.ker h := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,d,rfl⟩
      change delta δ S w x = 0
      have u : x ∈ S.image (run δ w) := cover w d mx
      rw [delta,row_full (same w d),Pi.sub_apply,mark_apply,mark_apply]
      simp [u,sub mx]
    exact bound mz
  let g : (space δ S j) →ₗ[ℚ] (↥(univ \ P) → ℚ) :=
    { toFun := fun z x ↦ z.val x.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro z hz
    apply Subtype.ext
    funext x
    by_cases mx : x ∈ P
    · exact zero _ z.property x mx
    exact congrFun hz ⟨x,mem_sdiff.mpr ⟨mem_univ _,mx⟩⟩
  have l := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ] at l
  exact ⟨l,zero⟩

theorem shrink (possible : ∃ u : List A, ¬ P ⊆ out δ u) (S : Finset Q) :
    ∃ v : List A, v.length ≤ size P ∧
      (¬ P ⊆ go δ S v ∨ (go δ S v).card < S.card) := by
  by_contra bad
  have good (w : List A) (d : w.length ≤ size P) :
      P ⊆ go δ S w ∧ (go δ S w).card = S.card := by
    exact ⟨fun _ mx ↦ by
      by_contra b
      exact bad ⟨w,d,Or.inl (fun sb ↦ b (sb mx))⟩,
      (go_le ..).antisymm (le_of_not_gt (fun b ↦ bad ⟨w,d,Or.inr b⟩))⟩
  obtain ⟨c,z⟩ := bounded_space (fun w d ↦ (good w d).1) (fun w d ↦ (good w d).2)
  obtain ⟨l,miss⟩ := possible
  obtain ⟨x,mx,nx⟩ := not_subset.mp miss
  have nz : delta δ S l ∉ space δ S (size P) := by
    intro m
    have eq := z _ m x mx
    have sub : P ⊆ S := by simpa using (good [] (by simp)).1
    have n : x ∉ S.image (run δ l) := fun h ↦ nx (go_sub δ S l h)
    simp [delta,row_zero _ n,mark_apply,sub mx] at eq
  have l' := growth nz (Nat.zero_le _)
  unfold size at l' c
  omega

end Cerny112
