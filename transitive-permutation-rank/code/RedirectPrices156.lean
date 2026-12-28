/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectSparse156

/-!
# Simultaneous descent through many costs forces cross edges
-/

@[expose] public section

noncomputable section

namespace Cerny156.Crossing

open Finset

variable {Q E I : Type*} [DecidableEq Q] {C : Q → Q → Prop}
    {q g d : ℕ} {X : Finset E} {Y : Finset I} {H : Finset ℕ}
    {price : Q × Q → ℕ} {f : E → I → Q × Q}

omit [DecidableEq Q] in
private theorem average (R : E → I → Prop) [DecidableRel R]
    (hi : Y.Nonempty) (each : ∀ e ∈ X, g ≤ (Y.filter (R e)).card)
    (bill : Y.card*q ≤ X.card*g) :
    ∃ i ∈ Y, q ≤ (X.filter (fun e ↦ R e i)).card := by
  apply exists_le_of_sum_le (f:=fun _ ↦ q) (g:=fun i ↦ (X.filter (fun e ↦ R e i)).card) hi
  calc
    _ = Y.card*q := by simp
    _ ≤ X.card*g := bill
    _ = ∑ _ ∈ X, g := by simp
    _ ≤ ∑ e ∈ X, (Y.filter (R e)).card := sum_le_sum each
    _ = _ := by simp only [card_filter]; rw [sum_comm]

private theorem fresh (B : Finset (Q × Q)) (hit : ∀ e ∈ X, ∀ k ∈ H,
    ∃ i ∈ Y, C (f e i).1 (f e i).2 ∧ price (f e i) = k)
    (cross : ∀ e ∈ X, ∀ r ∈ X, ∀ i ∈ Y, C (f e i).1 (f r i).2 → e = r)
    (hi : Y.Nonempty) (cost : B.card + g ≤ H.card)
    (bill : Y.card*q ≤ X.card*g) :
    ∃ P : Finset (Q × Q), Row C P ∧ P.card = q ∧ ∀ p ∈ P, p ∉ B := by
  classical
  let R := fun e i ↦ C (f e i).1 (f e i).2 ∧ f e i ∉ B
  have enough : ∀ e ∈ X, g ≤ (Y.filter (R e)).card := by
    intro e he
    have sub : H \ B.image price ⊆ (Y.filter (R e)).image (fun i ↦ price (f e i)) := by
      intro k m
      obtain ⟨a,b⟩ := mem_sdiff.mp m
      obtain ⟨i,y,c,j⟩ := hit e he k a
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨y,c,fun z ↦ b (mem_image.mpr ⟨_,z,j⟩)⟩,j⟩
    have a := (card_le_card sub).trans card_image_le
    have b := card_le_card_sdiff_add_card (s:=H) (t:=B.image price)
    have c : (B.image price).card ≤ B.card := card_image_le
    omega
  obtain ⟨i,mi,ge⟩ := average R hi enough bill
  obtain ⟨Z,sub,sz⟩ := exists_subset_card_eq ge
  have info : ∀ e ∈ Z, e ∈ X ∧ C (f e i).1 (f e i).2 ∧ f e i ∉ B :=
    fun _ m ↦ mem_filter.mp (sub m)
  have inj : Set.InjOn (fun e ↦ f e i) ↑Z := by
    intro e me r mr eq
    apply cross _ (info _ me).1 _ (info _ mr).1 _ mi
    change f e i = f r i at eq
    rw [← eq]
    exact (info _ me).2.1
  refine ⟨Z.image fun e ↦ f e i, ⟨?_,?_⟩, (card_image_of_injOn inj).trans sz, ?_⟩
  · intro p mp
    obtain ⟨e,m,rfl⟩ := mem_image.mp mp
    exact (info _ m).2.1
  · intro p mp a ma c
    obtain ⟨e,m,rfl⟩ := mem_image.mp mp
    obtain ⟨r,n,rfl⟩ := mem_image.mp ma
    rw [cross _ (info _ m).1 _ (info _ n).1 _ mi c]
  · intro p mp
    obtain ⟨e,m,rfl⟩ := mem_image.mp mp
    exact (info _ m).2.2

/-- There cannot be |X| disjoint labels descending across all costs in H
on the same collection Y of cuts, when each cross pair is excluded. -/
theorem no_array [Fintype Q] (hd : 0 < d) (big : cutoff d ≤ Fintype.card Q)
    (many : Fintype.card Q ≤ q*d)
    (hit : ∀ e ∈ X, ∀ k ∈ H, ∃ i ∈ Y, C (f e i).1 (f e i).2 ∧ price (f e i) = k)
    (cross : ∀ e ∈ X, ∀ r ∈ X, ∀ i ∈ Y, C (f e i).1 (f r i).2 → e = r)
    (hi : Y.Nonempty) (cost : Fintype.card Q*q + g ≤ H.card)
    (bill : Y.card*q ≤ X.card*g) : False := by
  apply no_more (C:=C) hd big many
  intro B b
  exact fresh B hit cross hi (Nat.le_trans (Nat.add_le_add_right b _) cost) bill

#print axioms no_array

end Cerny156.Crossing
