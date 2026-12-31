/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Connected104

/-!
# Inserting a set joins exactly the old components it meets
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset

variable {Q : Type*} [DecidableEq Q] [Fintype Q]
variable {S T : Finset (Finset Q)} {E F : Finset Q} {x : Q}

theorem unchanged (h : box S x ∉ E.image (box S)) :
    box (insert E S) x = box S x := by
  have cut : ∀ D ∈ insert E S, ∀ a ∈ D, ∀ b ∈ D,
      (box S a = box S x) = (box S b = box S x) := by
    intro D hD a ha b hb
    rcases mem_insert.mp hD with rfl|p
    · exact propext ⟨fun e ↦ (h (mem_image.mpr ⟨a,ha,e⟩)).elim,
        fun e ↦ (h (mem_image.mpr ⟨b,hb,e⟩)).elim⟩
    rw [box_eq (.part p) ha hb]
  ext y
  rw [← box_eq_iff,← box_eq_iff]
  refine ⟨fun e ↦ ?_,box_mono (subset_insert _ _)⟩
  have q := box_value (fun a ↦ box S a = box S x) cut e.symm
  exact (q.mpr rfl).symm

theorem add_piece (S : Finset (Finset Q)) (ne : E.Nonempty) :
    parts (insert E S) + width S E = parts S + 1 := by
  obtain ⟨z,hz⟩ := ne
  let A := univ.image (box S)
  let B := E.image (box S)
  let D := box (insert E S) z
  have incl : B ⊆ A := image_mono _ (subset_univ E)
  have seteq : univ.image (box (insert E S)) = insert D (A \ B) := by
    ext C
    constructor
    · intro h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      by_cases t : box S x ∈ B
      · obtain ⟨y,hy,e⟩ := mem_image.mp t
        exact mem_insert.mpr (.inl ((box_mono (subset_insert _ _) e.symm).trans
          (box_eq (.part (mem_insert_self E S)) hy hz)))
      rw [unchanged t]
      exact mem_insert.mpr (.inr (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ x),t⟩))
    intro h
    rcases mem_insert.mp h with rfl|h'
    · exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨hc,hn⟩ := mem_sdiff.mp h'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    exact mem_image.mpr ⟨x,hx,unchanged hn⟩
  have nd : D ∉ A \ B := by
    intro h
    obtain ⟨hc,hn⟩ := mem_sdiff.mp h
    obtain ⟨x,_,e⟩ := mem_image.mp hc
    have hzx : z ∈ box S x := e.symm ▸ mem_own_box (insert E S) z
    exact hn (mem_image.mpr ⟨z,hz,(box_eq_iff.mpr hzx).symm.trans e⟩)
  change (univ.image (box (insert E S))).card + B.card = A.card + 1
  rw [seteq,card_insert_of_notMem nd]
  have b := card_sdiff_add_card_eq_card incl
  omega

theorem loss_le (S : Finset (Finset Q)) (Y : Finset Q) :
    Y.card + parts S ≤ width S Y + Fintype.card Q := by
  have i : Y.image (box S) ⊆ univ.image (box S) := image_mono _ (subset_univ Y)
  have j : univ.image (box S) \ Y.image (box S) ⊆ (univ \ Y).image (box S) := by
    intro X hX
    obtain ⟨h,hn⟩ := mem_sdiff.mp hX
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,fun e ↦ hn (mem_image_of_mem _ e)⟩,rfl⟩
  have b := (card_le_card j).trans card_image_le
  have c := card_sdiff_add_card_eq_card i
  have d := card_sdiff_add_card_eq_card (subset_univ Y)
  rw [card_univ] at d
  unfold parts width
  omega

theorem parts_upper (S : Finset (Finset Q)) : parts S ≤ Fintype.card Q :=
  card_image_le.trans (le_of_eq card_univ)

theorem parts_pos [Nonempty Q] (S : Finset (Finset Q)) : 0 < parts S :=
  (univ_nonempty.image (box S)).card_pos

theorem full_parts (h : univ ∈ S) : parts S ≤ 1 := width_le_one (.part h)

@[simp] theorem parts_empty : parts (∅ : Finset (Finset Q)) = Fintype.card Q := by
  have q : Function.Injective (box (∅ : Finset (Finset Q))) := by
    intro x y e
    exact box_value id (by simp) e
  exact (card_image_of_injective univ q).trans card_univ

theorem pieces_cost {X : Type*} (B : Finset X) (g : X → Finset Q) (c : X → ℕ)
    (bound : ∀ b ∈ B, (g b).card ≤ c b) :
    Fintype.card Q ≤ parts (B.image g) + ∑ b ∈ B, (c b - 1) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
    have old := ih (fun b hb ↦ bound b (mem_insert_of_mem hb))
    have h := bound a (mem_insert_self _ _)
    rw [image_insert,sum_insert ha]
    by_cases ne : (g a).Nonempty
    · have lim := width_le_card (B.image g) (g a)
      have exactCost := add_piece (B.image g) ne
      omega
    have eq : parts (insert (g a) (B.image g)) = parts (B.image g) := by
      have r : box (insert (g a) (B.image g)) = box (B.image g) := by
        funext x
        apply unchanged
        simp [not_nonempty_iff_eq_empty.mp ne]
      rw [parts,width,r]
      rfl
    omega

end Cerny104

