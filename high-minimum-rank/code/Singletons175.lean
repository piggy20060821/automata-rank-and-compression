/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Rows105
public import Common110

/-!
# Outside two points per unit of defect, a map has singleton fibres
-/

@[expose] public section

noncomputable section

namespace Cerny175

open Finset Module Cerny104 Cerny105 Cerny105.Rows Cerny110
open scoped Classical
universe u
variable {Q : Type u} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P S T U V I J C D : Finset Q} {p q w v z : List A} {x y : Q}
    {i j k b d m n r t : ℕ} {F : Set (Finset Q)} {f g : Q → ℚ}

/-- Keep one representative from every nonempty fibre. -/
theorem representatives (h : Q → Q) :
    ∃ S : Finset Q, S.card = (univ.image h).card ∧ Set.InjOn h ↑S := by
  have lift (y : Q) : ∃ x, y ∈ univ.image h → h x = y := by
    by_cases hy : y ∈ univ.image h
    · obtain ⟨x,_,e⟩ := mem_image.mp hy
      exact ⟨x,fun _ => e⟩
    · exact ⟨y,fun e => False.elim (hy e)⟩
  choose g hg using lift
  have bij : Set.InjOn g ↑(univ.image h) := by
    intro x hx y hy e
    exact (hg x hx).symm.trans ((congrArg h e).trans (hg y hy))
  refine ⟨(univ.image h).image g, card_image_iff.mpr bij, ?_⟩
  intro x hx y hy e
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  exact congrArg g ((hg r hr).symm.trans (e.trans (hg s hs)))

/-- All nonsingleton fibres together have at most twice the total defect. -/
theorem exceptions (h : Q → Q) :
    ∃ S : Finset Q, S.card ≤ 2 * (Fintype.card Q - (univ.image h).card) ∧
      ∀ x ∉ S, ∀ y, h y = h x → y = x := by
  obtain ⟨D,hd,inj⟩ := representatives h
  let E := univ \ D
  let P := D.filter (fun x => h x ∈ E.image h)
  have ep : P.card ≤ E.card := by
    have sub : P.image h ⊆ E.image h := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    have i : Set.InjOn h ↑P := inj.mono (show (P : Set Q) ⊆ D from filter_subset _ _)
    rw [← card_image_iff.mpr i]
    exact (card_le_card sub).trans card_image_le
  have ec : E.card + D.card = Fintype.card Q :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
  refine ⟨E ∪ P,le_trans (card_union_le _ _) (by omega),?_⟩
  intro x hx y e
  have xd : x ∈ D := by
    by_contra x'
    exact hx (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ x,x'⟩))
  by_cases yd : y ∈ D
  · exact inj yd xd e
  have ye : y ∈ E := mem_sdiff.mpr ⟨mem_univ y,yd⟩
  exact False.elim (hx (mem_union_right _ (mem_filter.mpr
    ⟨xd,mem_image.mpr ⟨y,ye,e⟩⟩)))

end Cerny175
