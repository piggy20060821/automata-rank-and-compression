/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Stop146

/-!
# A triangular bound for avoiding a member of any specified set
-/

@[expose] public section

noncomputable section

namespace Cerny146

open Finset Cerny104 Cerny105 Cerny112

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S P X Y D G Z : Finset Q} {x y z : Q} {a : A} {u v w : List A}
    {s t c d j k m n r h b g : ℕ}

/- The forward restriction and final transfer adapt the set maps of General112. -/
theorem localize (possible : CanMiss δ P) (reach : S = forward δ P) :
    ∃ w : List A, w.length ≤ allowance (S.card-P.card+1) ∧ ¬ P ⊆ go δ S w := by
  classical
  subst S
  let S := forward δ P
  have cl : Closed δ S := closed_forward δ P
  have sb : P ⊆ S := sub_forward δ P
  let H : Finset (↥S) := univ.filter fun x ↦ x.val ∈ P
  have mem (x : ↥S) : x ∈ H ↔ x.val ∈ P := by simp [H]
  have im : H.image Subtype.val = P := by
    ext x
    constructor
    · intro h
      obtain ⟨x,mx,rfl⟩ := mem_image.mp h
      exact (mem x).mp mx
    · intro h
      exact mem_image.mpr ⟨⟨x,sb h⟩,(mem _).mpr h,rfl⟩
  have card : H.card = P.card := by
    rw [← im,card_image_of_injective _ Subtype.val_injective]
  have sc : Root (subaction cl) H := by
    intro y
    obtain ⟨w,mw⟩ := mem_forward.mp y.property
    obtain ⟨x,mx,e⟩ := mem_go.mp mw
    exact ⟨w,mem_go.mpr ⟨⟨x,sb mx⟩,(mem _).mpr mx,
      Subtype.ext ((subaction_run cl w _).trans e)⟩⟩
  have transfer (w : List A) : H ⊆ out (subaction cl) w ↔ P ⊆ go δ S w := by
    constructor
    · intro sub x hx
      obtain ⟨y,_,e⟩ := mem_go.mp (sub ((mem ⟨x,sb hx⟩).mpr hx))
      exact mem_go.mpr ⟨_,y.property,(subaction_run cl w y).symm.trans
        (congrArg Subtype.val e)⟩
    · intro sub x hx
      obtain ⟨y,my,e⟩ := mem_go.mp (sub ((mem x).mp hx))
      exact mem_go.mpr ⟨⟨y,my⟩,mem_univ _,Subtype.ext ((subaction_run cl w _).trans e)⟩
  obtain ⟨v,no⟩ := possible
  have can : CanMiss (subaction cl) H :=
    ⟨v,fun sub ↦ no (((transfer v).mp sub).trans (go_sub ..))⟩
  obtain ⟨w,d,b⟩ := rooted sc can
  rw [size,Fintype.card_coe,card] at d
  exact ⟨w,d,fun sub ↦ b ((transfer w).mpr sub)⟩

/-- The bound is uniform in the alphabet and needs neither strong
connectivity nor synchronizability. Missing at least one member suffices. -/
theorem avoid (possible : CanMiss δ P) : Miss δ P (allowance (size P)) := by
  let S := forward δ P
  obtain ⟨u,d,h⟩ := isolate (closed_forward δ P) rfl
  obtain ⟨w,dw,no⟩ := localize possible (S:=S) rfl
  have p := card_le_card (show P ⊆ S from sub_forward δ P)
  have l := card_le_univ S
  have e : size P = Fintype.card Q - S.card + (S.card-P.card+1) := by
    unfold size
    omega
  have j := tri_twice (Fintype.card Q - S.card)
  have b := carry (Fintype.card Q - S.card) (S.card-P.card+1) (Nat.succ_pos _)
  change 2*u.length ≤ (Fintype.card Q - S.card)*(Fintype.card Q - S.card + 1) at d
  refine ⟨u++w,?_,?_⟩
  · rw [List.length_append,e]
    omega
  · rw [out_append]
    intro sub
    apply no
    intro x hx
    obtain ⟨y,my,e⟩ := mem_go.mp (sub hx)
    rcases h y my with ys|ny
    · exact mem_go.mpr ⟨_,ys,e⟩
    exact False.elim (ny w (e.symm ▸ sub_forward δ P hx))


theorem triangle (possible : ∃ w, ¬P ⊆ out δ w) :
    ∃ u : List A, u.length ≤ (Fintype.card Q-P.card+1)*(Fintype.card Q-P.card+2)/2 ∧
      ¬P ⊆ out δ u := by
  rw [← tri_formula]
  exact (avoid possible).mono (Nat.sub_le _ _)

theorem one (possible : ∃ w, x ∉ out δ w) :
    ∃ u : List A, u.length ≤ Fintype.card Q*(Fintype.card Q+1)/2 -
      min 2 (Fintype.card Q-1) ∧ x ∉ out δ u := by
  have c : CanMiss δ {x} := by simpa only [CanMiss,singleton_subset_iff] using possible
  have e : size ({x} : Finset Q) = Fintype.card Q := by
    have := Fintype.card_pos_iff.mpr (show Nonempty Q from ⟨x⟩)
    rw [size,card_singleton]
    omega
  simpa only [Miss,e,allowance,tri_formula,singleton_subset_iff] using avoid c

#print axioms avoid
#print axioms triangle
#print axioms one

end Cerny146
