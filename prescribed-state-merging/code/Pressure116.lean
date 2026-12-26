/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Thresholds114

/-!
# Avoidance or compression with an arbitrary fixed suffix
-/

@[expose] public section

noncomputable section

namespace Cerny116

open Finset Cerny104 Cerny105 Cerny110 Cerny114

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {P D : Finset Q} {z₀ : List A} {p : ℕ → ℕ} {a c : ℕ}

open Module Cerny105.Rows

theorem mass (S : Finset Q) (h : Q → Q) :
    ∑ x, row S h x = (S.card : ℚ) := by
  unfold row
  simp only [sum_apply]
  rw [sum_comm]
  simp [point]

theorem conserved (δ : A → Q → Q) (S : Finset Q) (j : ℕ) :
    ∀ z ∈ space δ S j, ∑ x, z x = 0 := by
  let s : (Q → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun y ↦ ∑ x, y x
      map_add' := fun _ _ ↦ by simp [sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_sum] }
  suffices h : space δ S j ≤ LinearMap.ker s from fun _ m ↦ h m
  apply Submodule.span_le.mpr
  rintro _ ⟨u,_,rfl⟩
  change ∑ x, delta δ S u x = 0
  simp only [delta,Pi.sub_apply,sum_sub_distrib,mass]
  change (S.card : ℚ) - ∑ x, row S id x = 0
  rw [mass,sub_self]

theorem observe (δ : A → Q → Q) (X : Finset Q) (u v : List A) :
    push (run δ v) (delta δ X u) =
    row X (run δ (u++v)) - row X (run δ v) := by
  rw [delta,map_sub,push_row,run_cat]
  have e := push_row X id (run δ v)
  simp only [Function.comp_id] at e
  rw [show mark X = row X id from rfl,e]

theorem vanish
    (stay : ∀ u : List A, u.length ≤ j → P ⊆ go δ X (u++v) ∧
      (go δ X (u++v)).card = X.card) :
    ∀ z ∈ space δ X j, ∀ x ∈ P, push (run δ v) z x = 0 := by
  have z := stay [] (by simp)
  rw [List.nil_append] at z
  intro h mh x mx
  let f : (Q → ℚ) →ₗ[ℚ] ℚ := (LinearMap.proj x).comp (push (run δ v))
  suffices e : space δ X j ≤ LinearMap.ker f from e mh
  apply Submodule.span_le.mpr
  rintro _ ⟨u,c,rfl⟩
  change push (run δ v) (delta δ X u) x = 0
  obtain ⟨sub,same⟩ := stay u c
  have a : x ∈ X.image (run δ (u++v)) := sub mx
  have b : x ∈ X.image (run δ v) := z.1 mx
  rw [observe,row_full same,row_full z.2,Pi.sub_apply,mark_apply,mark_apply]
  simp [a,b]

theorem limited (stay : ∀ u : List A, u.length ≤ j → P ⊆ go δ X (u++v) ∧
      (go δ X (u++v)).card = X.card)
    (outside : ∃ q, run δ v q ∉ P) :
    finrank ℚ (space δ X j) + P.card + 1 ≤ Fintype.card Q := by
  obtain ⟨q,away⟩ := outside
  obtain ⟨sub,same⟩ := stay [] (by simp)
  rw [List.nil_append] at sub same
  let M := X.filter fun x ↦ run δ v x ∈ P
  have sz : P.card ≤ M.card := by
    apply card_le_card_of_surjOn (run δ v)
    intro y my
    obtain ⟨x,mx,rfl⟩ := mem_go.mp (sub my)
    exact ⟨x,mem_filter.mpr ⟨mx,my⟩,rfl⟩
  have fresh : q ∉ M := fun h ↦ away (mem_filter.mp h).2
  let Z := insert q M
  let E := univ \ Z
  let r : space δ X j →ₗ[ℚ] (↥E → ℚ) :=
    { toFun := fun z x ↦ z.val x.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have inj : Function.Injective r := by
    apply (injective_iff_map_eq_zero r).mpr
    intro z hz
    have off (x : Q) (h : x ∉ Z) : z.val x = 0 :=
      congrFun hz ⟨x,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩
    have rest (y : Q) (ne : y ≠ q) : z.val y = 0 := by
      by_cases my : y ∈ M
      · obtain ⟨inX,inP⟩ := mem_filter.mp my
        have h := vanish stay _ z.property _ inP
        rw [push_apply,sum_eq_single y] at h
        · simpa using h
        · intro x _ ny
          split
          · rename_i e
            apply off
            intro a
            rcases mem_insert.mp a with rfl|t
            · exact away (e.symm ▸ inP)
            exact ny (go_inj same.ge (mem_filter.mp t).1 inX e)
          rfl
        simp
      exact off _ (by simp [Z,ne,my])
    have g := conserved δ X j _ z.property
    rw [sum_eq_single_of_mem q (mem_univ _) (fun y _ ↦ rest y)] at g
    apply Subtype.ext
    funext y
    by_cases e : y = q
    · subst y; exact g
    exact rest y e
  have cap := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi,Fintype.card_coe] at cap
  have count := card_sdiff_add_card_eq_card (subset_univ Z)
  change E.card + (insert q M).card = _ at count
  rw [card_univ,card_insert_of_notMem fresh] at count
  omega

/-- A real suffix is kept intact. The dimension charge counts the outputs
that must still be present *after* this suffix. -/
theorem pressure
    (avoidable : ∃ w, ¬P ⊆ go δ X (w++v))
    (outside : ∃ q, run δ v q ∉ P) :
    ∃ u : List A, u.length ≤ Fintype.card Q - P.card ∧
      (¬P ⊆ go δ X (u++v) ∨ (go δ X (u++v)).card < X.card) := by
  by_contra bad
  let d := Fintype.card Q - P.card
  have stay (u : List A) (h : u.length ≤ d) :
      P ⊆ go δ X (u++v) ∧ (go δ X (u++v)).card = X.card := by
    exact ⟨by_contra fun no ↦ bad ⟨u,h,.inl no⟩,
      (go_le ..).antisymm (le_of_not_gt (fun b ↦ bad ⟨u,h,.inr b⟩))⟩
  obtain ⟨w,h⟩ := avoidable
  obtain ⟨x,hx,missing⟩ := not_subset.mp h
  have z := stay [] (by simp)
  rw [List.nil_append] at z
  have mx : x ∈ X.image (run δ v) := z.1 hx
  have miss : delta δ X w ∉ space δ X d := by
    intro m
    have e := vanish stay _ m x hx
    rw [observe,Pi.sub_apply,row_zero _ missing,row_full z.2,mark_apply] at e
    simp [mx] at e
  have h := growth miss (Nat.zero_le _)
  have k := limited stay outside
  unfold d at h k
  omega

/-- If some word followed by v misses all requested outputs, one
fixed suffix is enough for the whole alternative. -/
theorem projected (long : ∃ w, Disjoint P (out δ (w++v))) (nonempty : P.Nonempty)
    (X : Finset Q) :
    ∃ u : List A, u.length ≤ Fintype.card Q - P.card ∧
      (¬P ⊆ go δ X (u++v) ∨ (go δ X (u++v)).card < X.card) := by
  obtain ⟨w,no⟩ := long
  obtain ⟨x,hx⟩ := nonempty
  refine pressure ⟨w,fun inc ↦ disjoint_left.mp no hx (go_sub _ _ _ (inc hx))⟩ ?_
  exact ⟨run δ w x,fun h ↦ disjoint_left.mp no h (by
    rw [out_append]; exact run_mem (run_mem (mem_univ _) ..) ..)⟩

#print axioms pressure
end Cerny116
