/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Radii110

/-!
# Transport along a single returning word gives common neighbors
-/

@[expose] public section

noncomputable section

namespace Cerny110

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

/-- For each merge and each target there is a single cheap map back into the region.
Only its action on the region is charged. -/
def Return (δ : A → Q → Q) (Y : Finset Q) (h R e : ℕ) :=
  ∀ ⦃x⦄, x ∈ Y → ∀ ⦃y⦄, y ∈ Y → MeetBy δ h x y → ∀ ⦃z⦄, z ∈ Y →
    ∃ w : List A, w.length ≤ R ∧ run δ w x = z ∧ run δ w y = z ∧
      go δ Y w ⊆ Y ∧ Y.card ≤ (go δ Y w).card + e

theorem Return.together (back : Return δ Y h R e) (cost : R + s ≤ t)
    (mx : x ∈ Y) (my : y ∈ Y) (cheap : MeetBy δ h x y) :
    peak δ Y s ≤ (near δ Y t x ∩ near δ Y t y).card + e := by
  apply Finset.sup_le
  intro z mz
  obtain ⟨w,d,xw,yw,sub,sz⟩ := back mx my cheap mz
  let L := near δ Y s z
  let H := go δ Y w
  have hit : (L ∩ H).card ≤ (near δ Y t x ∩ near δ Y t y).card := by
    apply card_le_card_of_surjOn (run δ w)
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hp
    obtain ⟨q,mq,rfl⟩ := mem_go.mp h₂
    have mp := (mem_near.mp h₁).2
    have c : w.length+s ≤ t := by omega
    exact ⟨q, mem_inter.mpr ⟨mem_near.mpr ⟨mq,
      MeetBy.before (by rw [xw]; exact mp) c⟩,
      mem_near.mpr ⟨mq,MeetBy.before (by rw [yw]; exact mp) c⟩⟩,rfl⟩
  have sub' : L ∪ H ⊆ Y := union_subset (near_sub ..) sub
  have l := card_le_card sub'
  have c := card_inter_add_card_union L H
  change Y.card ≤ H.card + e at sz
  change L.card ≤ _
  omega

theorem Return.lower (back : Return δ Y h R e) (cost : R+s ≤ t) (mx : x ∈ Y) :
    peak δ Y s ≤ (near δ Y t x).card + e := by
  simpa only [inter_self] using back.together cost mx mx (identical ..)

def TransitiveAction (δ : A → Q → Q) := ∀ x y, ∃ w : List A, run δ w x = y

variable [Fintype Q]

theorem TransitiveAction.short (s : TransitiveAction δ) (x y : Q) :
    ∃ w : List A, w.length ≤ Fintype.card Q - 1 ∧ run δ w x = y := by
  apply ball_point.mp
  by_contra miss
  obtain ⟨w,hw⟩ := s x y
  have b : y ∈ go δ {x} w := mem_go.mpr ⟨x,mem_singleton_self _,hw⟩
  have big := ball_growth (δ:=δ) (U:={x}) (i:=Fintype.card Q - 1)
    ⟨w,fun bad ↦ miss (bad b)⟩
  have small := card_lt_card (show ball δ {x} (Fintype.card Q - 1) ⊂ univ from
    ⟨subset_univ _,fun bad ↦ miss (bad (mem_univ y))⟩)
  rw [card_singleton] at big
  rw [card_univ] at small
  omega

/-- The bound on rank is global. In applications v attains the record at a left endpoint. -/
theorem return_image (sc : TransitiveAction δ) (v : List A)
    (floor : ∀ w : List A, w.length ≤ v.length + h + (Fintype.card Q-1) + v.length →
      (out δ v).card ≤ (out δ w).card + e) :
    Return δ (out δ v) h (h + (Fintype.card Q-1) + v.length) e := by
  intro x _ y _ meet z mz
  obtain ⟨p,_,rfl⟩ := mem_go.mp mz
  obtain ⟨u,du,hxy⟩ := meet
  obtain ⟨a,da,ha⟩ := sc.short (run δ u x) p
  refine ⟨u++a++v,by simp only [List.length_append]; omega,?_,?_,?_,?_⟩
  · simp only [run_cat,Function.comp_apply,ha]
  · simp only [run_cat,Function.comp_apply,← hxy,ha]
  · rw [go_append]
    exact go_sub ..
  rw [← out_append]
  exact floor _ (by simp only [List.length_append]; omega)

theorem return_whole (sc : TransitiveAction δ)
    (floor : ∀ w : List A, w.length ≤ h + (Fintype.card Q - 1) →
      Fintype.card Q ≤ (out δ w).card + e) :
    Return δ univ h (h + (Fintype.card Q - 1)) e := by
  have l := return_image (h:=h) (e:=e) sc [] (by
    simpa only [List.length_nil,Nat.zero_add,Nat.add_zero,show out δ [] = univ from go_nil ..,
      card_univ] using floor)
  simpa only [List.length_nil, Nat.add_zero,show out δ [] = univ from go_nil ..] using l

end Cerny110

