/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Game152

/-!
# Admissible traces and the costs of conflicting with a first response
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


def block (R : Finset Q) (Z : Q → Finset Q) (x : Q) :=
  insert x (R \ Z x)

structure Ok (R : Finset Q) (Z : Q → Finset Q) (C : Finset Q) : Prop where
  sub : C ⊆ R
  hit : ∀ x ∈ R, ∃ y ∈ C, y ∈ Z x
  sole : ∀ x ∈ C, ∀ y ∈ C, y ∈ Z x → y = x

theorem Ok.localize (o : Ok R Z C) (u : x ∈ C) : C ⊆ block R Z x := by
  intro y l
  by_cases a : y ∈ Z x
  · exact mem_insert.mpr (.inl (o.sole x u y l a))
  exact mem_insert_of_mem (mem_sdiff.mpr ⟨o.sub l,a⟩)

omit [DecidableEq Q] in
theorem Ok.anti (o : Ok R Z C) (a : Ok R Z S) (h : C ⊆ S) : C = S := by
  refine Subset.antisymm h ?_
  intro x m
  obtain ⟨y,v,e⟩ := o.hit x (a.sub m)
  exact (a.sole _ m _ (h v) e) ▸ v

structure Starts (ℋ : Finset Q → Prop) (𝒢 : ℕ → Finset Q → Prop)
    (R : Finset Q) (Z : Q → Finset Q) (k K : ℕ) : Prop where
  game : Game ℋ 𝒢
  small : ∀ x ∈ R, (block R Z x).card ≤ K
  ready : ∀ x ∈ R, 𝒢 (k+1) (Z x)
  sub : ∀ x ∈ R, Z x ⊆ R
  keep : ∀ x ∈ R, x ∈ Z x
  single : ∀ x ∈ R, ∀ ⦃C⦄, ℋ C → x ∈ C → ∀ y ∈ Z x, y ∈ C → y = x

theorem Starts.initial (a : Starts ℋ 𝒢 R Z k K) (c : ℋ C) : Ok R Z (R ∩ C) where
  sub := inter_subset_left
  hit := by
    intro x m
    obtain ⟨y,j,v⟩ := a.game.hits (a.ready x m) c
    exact ⟨y,mem_inter.mpr ⟨a.sub _ m j,v⟩,j⟩
  sole := by
    intro x h y l u
    obtain ⟨m,p⟩ := mem_inter.mp h
    exact a.single x m c p y u (mem_inter.mp l).2

omit [DecidableEq Q] in
theorem fixed_of_single (g : Game ℋ 𝒢)
    (keep : x ∈ R)
    (s : ∀ ⦃C⦄, ℋ C → x ∈ C → ∀ y ∈ R, y ∈ C → y = x) :
    Fixed ℋ R x := by
  obtain ⟨C,c,h⟩ := g.cover x
  intro Y b m
  obtain ⟨y,p,q⟩ := m c
  exact iff_of_true ((s c h y (b p) q) ▸ p) keep

def Fails (ℋ : Finset Q → Prop) (Y C : Finset Q) :=
  (∀ x ∈ C, x ∉ Y) ∨ ∃ x ∈ C, x ∈ Y ∧ Fixed ℋ Y x ∧
    ∃ y ∈ C, y ∈ Y ∧ Fixed ℋ Y y ∧ y ≠ x

omit [DecidableEq Q] in
theorem Fails.down (a : Fails ℋ R C) (s : Y ⊆ R) (h : Hits ℋ Y) :
    Fails ℋ Y C := by
  rcases a with a|⟨x,m,p,f,y,l,u,d,e⟩
  · exact .inl fun x m v ↦ a x m (s v)
  exact .inr ⟨x,m,(f s h).mpr p,f.down s h,y,l,(d s h).mpr u,d.down s h,e⟩

theorem Starts.fail (a : Starts ℋ 𝒢 R Z k K) (b : C ⊆ R) (bad : ¬Ok R Z C) :
    ∃ Y, 𝒢 k Y ∧ Y ⊆ R ∧ Fails ℋ Y C := by
  by_cases h : ∀ x ∈ R, ∃ y ∈ C, y ∈ Z x
  · have no : ¬∀ x ∈ C, ∀ y ∈ C, y ∈ Z x → y = x := fun s ↦ bad ⟨b,h,s⟩
    push Not at no
    obtain ⟨x,m,y,l,u,e⟩ := no
    have p := b m
    have f := fixed_of_single a.game (a.keep x p) (a.single x p)
    obtain ⟨Y,v,s,d,q⟩ := a.game.select (a.ready x p) u
    refine ⟨Y,v,s.trans (a.sub x p),.inr ?_⟩
    exact ⟨x,m,(f s (a.game.hits v)).mpr (a.keep x p),f.down s (a.game.hits v),
      y,l,d,fixed_of_single a.game d q,e⟩
  push Not at h
  obtain ⟨x,m,e⟩ := h
  exact ⟨Z x,a.game.down (Nat.le_succ k) (a.ready x m),a.sub x m,.inl e⟩

#print axioms Starts.fail

end Cerny153
