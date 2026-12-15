/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Reach105
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Closed neighborhoods for the real pair merging distance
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

/-- A genuine word, on the original alphabet and clock. -/
def MeetBy (δ : A → Q → Q) (t : ℕ) (x y : Q) :=
  ∃ w : List A, w.length ≤ t ∧ run δ w x = run δ w y

omit [DecidableEq Q] in
theorem identical (δ : A → Q → Q) (x : Q) (t : ℕ) : MeetBy δ t x x := ⟨[],Nat.zero_le _,rfl⟩

omit [DecidableEq Q] in
theorem MeetBy.swap (a : MeetBy δ t x y) : MeetBy δ t y x := by
  obtain ⟨w,d,h⟩ := a
  exact ⟨w,d,h.symm⟩

omit [DecidableEq Q] in
theorem MeetBy.extend (a : MeetBy δ t x y) (t' : t ≤ j) : MeetBy δ j x y := by
  obtain ⟨w,d,h⟩ := a
  exact ⟨w,d.trans t',h⟩

omit [DecidableEq Q] in
theorem MeetBy.before (a : MeetBy δ t (run δ w x) (run δ w y)) (cost : w.length+t ≤ j) :
    MeetBy δ j x y := by
  obtain ⟨v,d,h⟩ := a
  exact ⟨w++v,by rw [List.length_append]; omega,by simpa only [run_cat,Function.comp_apply]⟩

def near (δ : A → Q → Q) (Y : Finset Q) (t : ℕ) (x : Q) : Finset Q := by
  classical
  exact Y.filter (MeetBy δ t x)

omit [DecidableEq Q] in
theorem mem_near : y ∈ near δ Y t x ↔ y ∈ Y ∧ MeetBy δ t x y := by
  classical
  simp only [near,mem_filter]

omit [DecidableEq Q] in
theorem near_sub (δ : A → Q → Q) (Y : Finset Q) (t : ℕ) (x : Q) :
    near δ Y t x ⊆ Y := fun _ a ↦ (mem_near.mp a).1

omit [DecidableEq Q] in
theorem self_near (mx : x ∈ Y) (δ : A → Q → Q) (t : ℕ) :
    x ∈ near δ Y t x := mem_near.mpr ⟨mx,identical ..⟩

omit [DecidableEq Q] in
theorem near_mono (δ : A → Q → Q) (Y : Finset Q) (x : Q) (c : t ≤ j) :
    near δ Y t x ⊆ near δ Y j x :=
  fun _ a ↦ mem_near.mpr ⟨(mem_near.mp a).1,(mem_near.mp a).2.extend c⟩

def zone (δ : A → Q → Q) (Y X : Finset Q) (t : ℕ) := X.biUnion (near δ Y t)

theorem mem_zone : y ∈ zone δ Y X t ↔ ∃ x ∈ X, y ∈ near δ Y t x := mem_biUnion

theorem zone_sub (δ : A → Q → Q) (Y X : Finset Q) (t : ℕ) : zone δ Y X t ⊆ Y := by
  intro _ a
  obtain ⟨x,_,h⟩ := mem_zone.mp a
  exact (mem_near.mp h).1

theorem zone_mono (δ : A → Q → Q) (Y X : Finset Q) (c : h ≤ t) :
    zone δ Y X h ⊆ zone δ Y X t := by
  intro _ a
  obtain ⟨x,mx,a⟩ := mem_zone.mp a
  exact mem_zone.mpr ⟨x,mx,near_mono _ _ _ c a⟩

theorem zone_self (δ : A → Q → Q) (sub : X ⊆ Y) (t : ℕ) :
    X ⊆ zone δ Y X t := fun x m ↦ mem_zone.mpr ⟨x,m,self_near (sub m) ..⟩

def peak (δ : A → Q → Q) (Y : Finset Q) (t : ℕ) := Y.sup fun x ↦ (near δ Y t x).card

omit [DecidableEq Q] in
theorem card_near (mx : x ∈ Y) (δ : A → Q → Q) (t : ℕ) :
    (near δ Y t x).card ≤ peak δ Y t :=
  le_sup (f:=fun p ↦ (near δ Y t p).card) mx

omit [DecidableEq Q] in
theorem peak_mono (δ : A → Q → Q) (Y : Finset Q) (c : h ≤ t) :
    peak δ Y h ≤ peak δ Y t :=
  Finset.sup_le fun x m ↦ (card_le_card (near_mono δ Y x c)).trans (card_near m δ t)

omit [DecidableEq Q] in
theorem peak_cap (δ : A → Q → Q) (Y : Finset Q) (t : ℕ) :
    peak δ Y t ≤ Y.card :=
  Finset.sup_le fun x _ ↦ card_le_card (near_sub δ Y t x)

def Hard (δ : A → Q → Q) (X : Finset Q) (t : ℕ) :=
  ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X → MeetBy δ t x y → x = y

theorem hard_iff : Hard δ X t ↔
    ∀ w : List A, w.length ≤ t → (go δ X w).card = X.card := by
  constructor
  · intro a w d
    exact card_image_iff.mpr fun _ mx _ my h ↦ a mx my ⟨w,d,h⟩
  intro a _ mx _ my h
  obtain ⟨w,d,q⟩ := h
  exact go_inj (a w d).ge mx my q

omit [DecidableEq Q] in
theorem Hard.down (u : Hard δ X t) (c : h ≤ t) : Hard δ X h :=
  fun _ mx _ my a ↦ u mx my (a.extend c)

theorem Hard.after (h : Hard δ X t) (c : v.length + s ≤ t) : Hard δ (go δ X v) s := by
  intro x mx y my a
  obtain ⟨p,mp,rfl⟩ := mem_go.mp mx
  obtain ⟨q,mq,rfl⟩ := mem_go.mp my
  exact congrArg _ (h mp mq (a.before c))

end Cerny110
