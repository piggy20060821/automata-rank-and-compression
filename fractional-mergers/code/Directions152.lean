/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Kernel151

/-!
# Few independent short tests suffice modulo a letter image
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r : ℕ} {b ε : ℝ}

open Module

def holes (δ : A → Q → Q) (a : A) : Finset Q := univ \ out δ [a]

@[simp] theorem mem_holes : x ∈ holes δ a ↔ x ∉ out δ [a] := by simp [holes]

def key (δ : A → Q → Q) (S : Finset Q) (a : A) : zone δ S →ₗ[ℝ] (Q → ℝ) :=
  (LinearMap.funLeft ℝ ℝ (δ a)).domRestrict (zone δ S)

theorem key_rank (δ : A → Q → Q) (S : Finset Q) (a : A) :
    finrank ℝ (zone δ S) ≤ finrank ℝ (key δ S a).range + (holes δ a).card := by
  let K := (key δ S a).ker
  let restrict : K →ₗ[ℝ] (↥(holes δ a) → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (fun x : ↥(holes δ a) ↦ (x : Q))).comp
      ((zone δ S).subtype.comp K.subtype)
  have h : Function.Injective restrict := by
    intro f g m
    apply Subtype.ext
    apply Subtype.ext
    funext x
    by_cases p : x ∈ out δ [a]
    · obtain ⟨y,rfl⟩ := in_range.mp p
      have h : key δ S a f.val = key δ S a g.val :=
        (show key δ S a f.val = 0 from f.property).trans
          (show key δ S a g.val = 0 from g.property).symm
      exact congrFun h y
    · exact congrFun m ⟨x,mem_holes.mpr p⟩
  have j := LinearMap.finrank_le_finrank_of_injective h
  rw [finrank_pi,Fintype.card_coe] at j
  rw [← LinearMap.finrank_range_add_finrank_ker (key δ S a)]
  exact Nat.add_le_add_left j _

def chosen (Y : Submodule ℝ (Q → ℝ)) (I : Finset (Finset Q)) :=
  Y ⊔ Submodule.span ℝ { f | ∃ C ∈ I, f = ones C }

omit [Fintype Q] in
theorem chosen_le {Y W : Submodule ℝ (Q → ℝ)} {I : Finset (Finset Q)}
    (a : Y ≤ W) (b : ∀ C ∈ I, ones C ∈ W) : chosen Y I ≤ W := by
  refine sup_le a (Submodule.span_le.mpr ?_)
  rintro _ ⟨C,m,rfl⟩
  exact b C m

omit [Fintype Q] in
theorem in_chosen (Y : Submodule ℝ (Q → ℝ)) {I : Finset (Finset Q)} (h : C ∈ I) :
    ones C ∈ chosen Y I :=
  (show _ ≤ chosen Y I from le_sup_right) (Submodule.subset_span ⟨C,h,rfl⟩)

theorem choose_tests {Y : Submodule ℝ (Q → ℝ)} (ys : Y ≤ zone δ S)
    (bound : finrank ℝ (zone δ S) ≤ finrank ℝ Y + d) :
    ∃ I : Finset (Finset Q), I.card ≤ d ∧ (∀ C ∈ I, Seen δ S (Fintype.card Q) C) ∧
      zone δ S ≤ chosen Y I := by
  suffices ∀ (j : ℕ) (I : Finset (Finset Q)), (∀ C ∈ I, Seen δ S (Fintype.card Q) C) →
      finrank ℝ (zone δ S) ≤ finrank ℝ (chosen Y I) + j →
      ∃ J : Finset (Finset Q), J.card ≤ I.card + j ∧
        (∀ C ∈ J, Seen δ S (Fintype.card Q) C) ∧ zone δ S ≤ chosen Y J by
    have h : Y ≤ chosen Y ∅ := le_sup_left
    simpa using this d ∅ (by simp)
      (bound.trans (Nat.add_le_add_right (Submodule.finrank_mono h) d))
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro I good cap
    by_cases e : ∀ C, Seen δ S (Fintype.card Q) C → ones C ∈ chosen Y I
    · refine ⟨I,by omega,good,Submodule.span_le.mpr ?_⟩
      rintro _ ⟨C,m,rfl⟩
      exact e C m
    push Not at e
    obtain ⟨C,m,f⟩ := e
    let J := insert C I
    have ok : ∀ D ∈ J, Seen δ S (Fintype.card Q) D := by
      intro D h
      exact (mem_insert.mp h).elim (fun e ↦ e.symm ▸ m) (good D)
    have inc : chosen Y I < chosen Y J := by
      refine ⟨chosen_le le_sup_left (fun D h ↦ in_chosen Y (mem_insert_of_mem h)),?_⟩
      intro l
      exact f (l (in_chosen Y (mem_insert_self C I)))
    have hi := Submodule.finrank_lt_finrank_of_lt inc
    have hj := Submodule.finrank_mono (chosen_le ys (fun D h ↦ (ok D h).zone))
    obtain ⟨Z,w,u,v⟩ := ih (j-1) (by omega) J ok (by omega)
    have t : J.card ≤ I.card + 1 := card_insert_le C I
    exact ⟨Z,by omega,u,v⟩

theorem directions (δ : A → Q → Q) (S : Finset Q) (a : A) :
    ∃ I : Finset (Finset Q), I.card ≤ (holes δ a).card ∧
      (∀ C ∈ I, Seen δ S (Fintype.card Q) C) ∧ zone δ S ≤ chosen (key δ S a).range I := by
  apply choose_tests _ (key_rank δ S a)
  rintro _ ⟨f,rfl⟩
  exact zone_shift f.property a

#print axioms directions

end Cerny152
