/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Obstruction156

/-!
# A short translation strictly increases the size
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Growth

open Finset Cerny104 Cerny155.Redirect Cerny156.Redirect
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V C R P D E X Y Z : Finset Q} {L T h t l j i k b : ℕ} {u v w : List A} {x y : Q}

theorem read_image (p : Set.InjOn (run δ u) ↑X) (C : Finset Q) :
    ∑ y ∈ C, send δ u (twice X) y = 2*((X.image (run δ u)) ∩ C).card := by
  have val (y : Q) : send δ u (twice X) y = if y ∈ X.image (run δ u) then 2 else 0 := by
    split
    · rename_i m
      obtain ⟨x,e,l⟩ := mem_image.mp m
      unfold send
      rw [sum_eq_single_of_mem x (mem_filter.mpr ⟨mem_univ _,l⟩)]
      · simp [twice,e]
      intro z h n
      have t : z ∉ X := fun j ↦ n (p j e ((mem_filter.mp h).2.trans l.symm))
      simp [twice,t]
    rename_i m
    apply sum_eq_zero
    intro z h
    have t : z ∉ X := fun j ↦ m (mem_image.mpr ⟨_,j,(mem_filter.mp h).2⟩)
    simp [twice,t]
  simp_rw [val]
  rw [← sum_filter]
  have eq : C.filter (· ∈ X.image (run δ u)) = X.image (run δ u) ∩ C := by
    ext
    simp [and_comm]
  rw [eq]
  simp [mul_comm]

omit [Fintype Q] in
theorem Transfer.size (p : Transfer δ L T v R P) (x : Free δ (L+v.length) X) :
    (liftSet δ v R P X).card = R.card + (X ∩ P).card := by
  have sub : X ∩ P ⊆ X := inter_subset_left
  have sep : Disjoint R ((X ∩ P).image (run δ v)) := by
    apply disjoint_left.mpr
    intro y m d
    obtain ⟨z,e,rfl⟩ := mem_image.mp d
    exact (p.apart _ m _ (mem_inter.mp e).2).ne rfl
  rw [liftSet,card_union_of_disjoint sep,card_image_of_injOn
    ((x.subset sub).injects (by omega))]

theorem Transfer.improve (p : Transfer δ L T v R P) (r : R.Nonempty) (d : P.Nonempty)
    (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ u : List A, ∀ x y, run δ u x = run δ u y)
    (x : Free δ (L+(v.length+(Fintype.card Q-1))) X) :
    ∃ u : List A, u.length ≤ Fintype.card Q-1 ∧
      X.card < (liftSet δ v R P (X.image (run δ u))).card := by
  by_contra! fail
  have a : 0 < R.card := card_pos.mpr r
  have b : 0 < X.card := a.trans_le
    ((card_le_card (show R ⊆ liftSet δ v R P (X.image (run δ [])) from
      subset_union_left)).trans (fail [] (Nat.zero_le _)))
  have proper : (univ \ P).card < Fintype.card Q := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have := card_pos.mpr d
    have := card_le_univ X
    omega
  apply Cerny155.Redirect.impossible (r:=twice X) (k:=2*R.card) sc reset proper
    (by omega) (by rw [total_twice];omega)
  intro u h
  have inj := x.injects (v:=u) (by omega)
  have count := card_image_of_injOn inj
  have l := free_image x (v:=u) (t:=L+v.length) (by omega)
  have ge := p.grow _ l
  have le := fail u h
  rw [p.size l] at ge le
  have i := card_sdiff_add_card_inter (X.image (run δ u)) P
  have z : (X.image (run δ u) ∩ (univ \ P)) = X.image (run δ u) \ P := by
    ext
    simp
  rw [read_image inj,z]
  omega

#print axioms Transfer.improve

end Growth

end Cerny156
