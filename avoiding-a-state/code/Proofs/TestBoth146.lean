/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Deadline105
public import General112

/-!
# A short bridge when direct and terminal omissions are both allowed
-/

@[expose] public section

noncomputable section

namespace Cerny146

open Finset Cerny104 Cerny105 Cerny112

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S P X Y D G Z : Finset Q} {x y z : Q} {a : A} {u v w : List A}
    {s t c d j k m n r h b g : ℕ}

open Rows

omit [Fintype Q] in
theorem end_equal (h : D ⊆ go δ S (u++w)) (e : S.card ≤ D.card) :
    go δ S (u++w) = D ∧ (go δ S u).card = S.card := by
  have b := go_le δ S (u++w)
  have f := card_le_card h
  have g := go_le δ (go δ S u) w
  rw [← go_append] at g
  exact ⟨(eq_of_subset_of_card_le h (b.trans e)).symm, (go_le ..).antisymm (by omega)⟩

omit [Fintype Q] in
theorem tests (hd : S.card ≤ D.card)
    (endOK : ∀ u : List A, u.length ≤ j → D ⊆ go δ S (u++w)) :
    ∃ f : Q → Q, Tests δ S f j := by
  have e (u : List A) (hu : u.length ≤ j) : (go δ S u).image (run δ w) = D := by
    change go δ (go δ S u) w = D
    rw [← go_append]
    exact (end_equal (endOK u hu) hd).1
  have e₀ : S.image (run δ w) = D := by simpa using e [] (Nat.zero_le _)
  have inj : Set.InjOn (run δ w) ↑S :=
    injOn_of_card_image_eq ((show (S.image (run δ w)).card ≤ S.card from card_image_le).antisymm
      (by rw [e₀]; exact hd))
  by_cases ne : S.Nonempty
  · let _ : Nonempty Q := ⟨ne.choose⟩
    let g := Function.invFunOn (run δ w) ↑S
    have back : D.image g = S := by
      rw [← e₀,image_image]
      refine (eq_of_subset_of_card_le ?_ (card_image_le (s:=S) (f:=g ∘ run δ w))).symm
      intro x hx
      exact mem_image.mpr ⟨x,hx,inj.leftInvOn_invFunOn hx⟩
    refine ⟨g ∘ run δ w,fun u h ↦ ?_⟩
    rw [← image_image,e u h,back]
  rw [not_nonempty_iff_eq_empty] at ne
  subst S
  exact ⟨id,fun _ _ ↦ by simp [go]⟩

theorem short_bridge (possible : CanMiss δ P) (hd : S.card ≤ D.card)
    (w : List A) :
    ∃ u : List A, u.length ≤ Fintype.card Q-S.card+1 ∧
      (¬ P ⊆ go δ S u ∨ ¬ D ⊆ go δ S (u++w)) := by
  let j := Fintype.card Q-S.card+1
  by_contra bad
  have good (u : List A) (h : u.length ≤ j) :
      P ⊆ go δ S u ∧ D ⊆ go δ S (u++w) :=
    ⟨fun _ hx ↦ by
      by_contra no
      exact bad ⟨u,h,Or.inl fun e ↦ no (e hx)⟩,
     fun _ hx ↦ by
      by_contra no
      exact bad ⟨u,h,Or.inr fun e ↦ no (e hx)⟩⟩
  obtain ⟨f,hf⟩ := tests hd (fun v h ↦ (good v h).2)
  have dim := hf.cap (all_closed δ) (subset_univ _)
  rw [card_univ] at dim
  have hz := (bounded_space (fun v h ↦ (good v h).1)
    (fun v h ↦ (end_equal (good v h).2 hd).2)).2
  obtain ⟨l,miss⟩ := possible
  obtain ⟨x,hx,nx⟩ := not_subset.mp miss
  have nz : delta δ S l ∉ space δ S j := by
    intro m
    have e := hz _ m x hx
    have sub : P ⊆ S := by simpa using (good [] (Nat.zero_le _)).1
    have n : x ∉ S.image (run δ l) := fun h ↦ nx (go_sub δ S l h)
    simp [delta,row_zero _ n,mark_apply,sub hx] at e
  have l' := growth nz (Nat.zero_le _)
  unfold j at l' dim
  omega

#print axioms short_bridge

end Cerny146
