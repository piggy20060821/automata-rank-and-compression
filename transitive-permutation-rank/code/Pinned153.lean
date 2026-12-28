/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Roots153

/-!
# A partial binary assignment that survives further physical choices
-/

@[expose] public section

noncomputable section

namespace Cerny153

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny152

open scoped Classical
universe uQ
variable {Q : Type uQ} [DecidableEq Q] {X Y S F C E P R : Finset Q} {x y z : Q}
    {n m k h d H L B J K D T G N U V M j s t r q W i : ℕ}
    {Z : Q → Finset Q} {ℋ : Finset Q → Prop} {𝒢 : ℕ → Finset Q → Prop}
    {Dct I : Finset (Finset Q)} {g : Q → Q}


def pins (ℋ : Finset Q → Prop) (Y : Finset Q) := Y.filter (Fixed ℋ Y)

omit [DecidableEq Q] in
@[simp] theorem mem_pins : x ∈ pins ℋ Y ↔ x ∈ Y ∧ Fixed ℋ Y x := mem_filter

/-- A live trace is met and contains no two committed points. -/
def Live (ℋ : Finset Q → Prop) (Y C : Finset Q) :=
  (∃ x ∈ C, x ∈ Y) ∧ (pins ℋ Y ∩ C).card ≤ 1

theorem live_iff : Live ℋ Y C ↔ ¬Fails ℋ Y C := by
  constructor
  · rintro ⟨⟨x,m,j⟩,h⟩ (u|⟨x,a,p,t,y,b,q,s,e⟩)
    · exact u _ m j
    exact e (card_le_one.mp h y (mem_inter.mpr ⟨mem_pins.mpr ⟨q,s⟩,b⟩)
      x (mem_inter.mpr ⟨mem_pins.mpr ⟨p,t⟩,a⟩))
  intro h
  constructor
  · by_contra! no
    exact h (.inl no)
  apply card_le_one.mpr
  intro x p y q
  obtain ⟨m,a⟩ := mem_inter.mp p
  obtain ⟨j,b⟩ := mem_inter.mp q
  obtain ⟨r,t⟩ := mem_pins.mp m
  obtain ⟨v,u⟩ := mem_pins.mp j
  by_contra e
  exact h (.inr ⟨y,b,v,u,x,a,r,t,e⟩)

theorem original_live (a : Game ℋ 𝒢) (v : 𝒢 (k+1) Y) (s : Y ⊆ R)
    (c : ℋ C) : Live ℋ Y (R ∩ C) := by
  obtain ⟨x,m,p⟩ := a.hits v c
  refine ⟨⟨x,mem_inter.mpr ⟨s m,p⟩,m⟩,card_le_one.mpr ?_⟩
  intro y u z j
  obtain ⟨t,d⟩ := mem_inter.mp u
  obtain ⟨r,l⟩ := mem_inter.mp j
  obtain ⟨m,f⟩ := mem_pins.mp t
  obtain ⟨n,_⟩ := mem_pins.mp r
  obtain ⟨Y',j',b,_,solo⟩ := a.select v n
  exact solo c (mem_inter.mp l).2 y ((f b (a.hits j')).mpr m) (mem_inter.mp d).2

theorem Live.down (u : Live ℋ R C) (all : ∀ x ∈ C, Fixed ℋ R x)
    (s : Y ⊆ R) (j : Hits ℋ Y) : Live ℋ Y C := by
  obtain ⟨⟨x,m,p⟩,l⟩ := u
  refine ⟨⟨x,m,(all _ m s j).mpr p⟩,le_trans (card_le_card ?_) l⟩
  intro y e
  obtain ⟨h,t⟩ := mem_inter.mp e
  exact mem_inter.mpr ⟨mem_pins.mpr ⟨s (mem_pins.mp h).1,all y t⟩,t⟩

#print axioms original_live

end Cerny153
