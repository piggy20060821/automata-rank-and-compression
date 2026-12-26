/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Reach105

/-!
# Simultaneous images of a set under every suffix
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

/-- The whole state set is reachable from P. -/
def Root (δ : A → Q → Q) (P : Finset Q) := ∀ x, ∃ w : List A, x ∈ go δ P w

/-- Every suffix is used, including the empty one. -/
def forced (δ : A → Q → Q) (P : Finset Q) (w : List A) : Finset Q := by
  classical
  exact univ.filter fun y ↦ ∃ v, v <:+ w ∧ y ∈ go δ P v

theorem mem_forced : x ∈ forced δ P w ↔ ∃ v, v <:+ w ∧ x ∈ go δ P v := by
  classical
  simp only [forced,mem_filter,mem_univ,true_and]

theorem forced_root (δ : A → Q → Q) (P : Finset Q) (w : List A) : P ⊆ forced δ P w :=
  fun _ hx ↦ mem_forced.mpr ⟨[],List.nil_suffix,by rwa [go_nil]⟩

theorem forced_self (δ : A → Q → Q) (P : Finset Q) (w : List A) :
    go δ P w ⊆ forced δ P w := fun _ h ↦ mem_forced.mpr ⟨w,List.suffix_refl _,h⟩

theorem forced_more (δ : A → Q → Q) (P : Finset Q) (u w : List A) :
    forced δ P w ⊆ forced δ P (u ++ w) := by
  intro x hx
  obtain ⟨v,d,h⟩ := mem_forced.mp hx
  exact mem_forced.mpr ⟨v,d.trans (List.suffix_append ..),h⟩

/-- If no shorter word misses a member of P, all the forced points occur
together in the image, for any left word u. -/
theorem cover (h : ∀ z : List A, z.length ≤ u.length + w.length → P ⊆ out δ z) :
    forced δ P w ⊆ out δ (u ++ w) := by
  intro x hx
  obtain ⟨v,⟨l,rfl⟩,h₁⟩ := mem_forced.mp hx
  rw [← List.append_assoc,out_append]
  exact go_mono δ (h (u++l) (by simp only [List.length_append];omega)) v h₁

theorem cross (d : (out δ u).card < (forced δ P w).card) :
    ∃ z : List A, z.length ≤ u.length + w.length ∧ ¬ P ⊆ out δ z := by
  by_contra! miss
  have b := card_le_card (cover (δ:=δ) (P:=P) (u:=u) (w:=w) miss)
  rw [out_append] at b
  exact (Nat.not_lt_of_le (b.trans (go_le ..))) d

/-- Distinct unforced outputs have distinct available preimages. -/
theorem grow (sc : Root δ P) (high : (forced δ P w).card < (out δ w).card)
    (price : Fintype.card Q + (forced δ P w).card <
      (out δ w).card + P.card + j) :
    ∃ u : List A, u.length ≤ j ∧
      (forced δ P w).card < (forced δ P (u ++ w)).card := by
  let B := ball δ P j
  by_cases e : ∃ x ∈ B, run δ w x ∉ forced δ P w
  · obtain ⟨x,mx,h⟩ := e
    obtain ⟨u,d,m⟩ := mem_ball.mp mx
    refine ⟨u,d,card_lt_card ⟨forced_more ..,fun sb ↦ h (sb (forced_self δ P (u ++ w) ?_))⟩⟩
    rw [go_append]
    exact run_mem m _ _
  push Not at e
  have sb : B.image (run δ w) ⊆ forced δ P w := by
    intro y hy
    obtain ⟨x,mx,rfl⟩ := mem_image.mp hy
    exact e x mx
  have all : out δ w ⊆ forced δ P w ∪ (univ \ B).image (run δ w) := by
    intro y hy
    obtain ⟨x,mx,rfl⟩ := mem_go.mp hy
    by_cases v : x ∈ B
    · exact mem_union_left _ (e x v)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨mx,v⟩))
  have b := (card_le_card all).trans (card_union_le ..)
  have a : ((univ \ B).image (run δ w)).card ≤ (univ \ B).card := card_image_le
  have g := card_sdiff_add_card_eq_card (subset_univ B)
  rw [card_univ] at g
  have small : ¬ univ ⊆ B := by
    intro m
    have l : (out δ w).card ≤ (forced δ P w).card :=
      card_le_card ((image_subset_image m).trans sb)
    omega
  obtain ⟨x,_,hx⟩ := not_subset.mp small
  obtain ⟨v,dv⟩ := sc x
  have c : P.card + j ≤ B.card := ball_growth ⟨v,fun h ↦ hx (h dv)⟩
  omega

end Cerny112
