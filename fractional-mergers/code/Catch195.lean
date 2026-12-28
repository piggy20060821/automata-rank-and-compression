/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Combine195
public import Minimum106

/-!
# Tracking any fixed number of sites outside a moving minimum image
-/

@[expose] public section

noncomputable section

namespace Cerny195

open Finset Cerny104 Cerny105 Cerny137
open scoped Classical

namespace Play

universe uQ uA uI uJ
variable {Q : Type uQ} {A : Type uA} {I : Type uI} {J : Type uJ}
    [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {u v w a : List A} {P R S T : Finset Q} {x y : Q}
    {γ t b c h : ℝ} {p : I → ℝ} {Y : I → Finset Q} {W : I → List A}

open Cerny106

variable [Fintype Q] {r k : ℕ}

def Into (δ : A → Q → Q) (P X : Finset Q) (a : List A) : Prop :=
  go δ X a ⊆ go δ P a

def caught (δ : A → Q → Q) (P S : Finset Q) (a : List A) : Finset Q :=
  (S \ P).filter (fun x ↦ run δ a x ∈ go δ P a)

omit [Fintype Q] in
theorem caught_cost (δ : A → Q → Q) (ps : P ⊆ S) (a : List A) :
    (caught δ P S a).card ≤ S.card - (go δ S a).card := by
  let D := caught δ P S a
  have ds : D ⊆ S := fun _ h ↦ (mem_sdiff.mp (mem_filter.mp h).1).1
  have pd : P ⊆ S \ D := by
    intro x xp
    exact mem_sdiff.mpr ⟨ps xp,fun h ↦ (mem_sdiff.mp (mem_filter.mp h).1).2 xp⟩
  have le : go δ S a ⊆ go δ (S \ D) a := by
    intro x hx
    obtain ⟨y,ys,rfl⟩ := mem_go.mp hx
    by_cases h : y ∈ D
    · exact go_mono δ pd a (mem_filter.mp h).2
    exact run_mem (mem_sdiff.mpr ⟨ys,h⟩) ..
  have m := (card_le_card le).trans (go_le ..)
  have n := card_sdiff_add_card_eq_card ds
  change D.card ≤ _
  omega

omit [Fintype Q] in
theorem caught_count (δ : A → Q → Q) (ps : P ⊆ S) (a : List A) (k : ℕ) :
    (((S \ P).powersetCard k).filter (fun X ↦ Into δ P X a)).card ≤
      (S.card - (go δ S a).card).choose k := by
  refine le_trans (b:=((caught δ P S a).powersetCard k).card) ?_ ?_
  · refine card_le_card ?_
    intro X h
    obtain ⟨hm,sub⟩ := mem_filter.mp h
    obtain ⟨he,hk⟩ := mem_powersetCard.mp hm
    exact mem_powersetCard.mpr ⟨fun _ hx ↦ mem_filter.mpr
      ⟨he hx,sub (run_mem hx ..)⟩,hk⟩
  rw [card_powersetCard]
  exact Nat.choose_le_choose k (caught_cost δ ps a)

def Extra (δ : A → Q → Q) (r k : ℕ) (p : I → ℝ) (W : I → List A) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∀ P, IsMin δ r P → ∀ X : Finset Q, X ⊆ univ \ P →
    0 < X.card → X.card ≤ k →
    1 ≤ ∑ i, p i * (if Into δ P X (W i) then 1 else 0)

#print axioms caught_count

end Play

end Cerny195
