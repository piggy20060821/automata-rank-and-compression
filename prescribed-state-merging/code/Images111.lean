/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Redirect111

/-!
# Exact tests on one image and the rank at the first miss
-/

@[expose] public section

noncomputable section

namespace Cerny111

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}


open Cerny110

variable {P S T : Finset Q} {p : Q} {β : A → Q → Q}

namespace Wiring

variable (W : Wiring δ P)

theorem exterior (h : z ∈ S.image (δ a) \ P) :
    z ∈ marks δ P a ∨ z ∈ (S \ P).image (W.machine a) := by
  obtain ⟨h,hp⟩ := mem_sdiff.mp h
  obtain ⟨x,mx,rfl⟩ := mem_image.mp h
  by_cases i : x ∈ P
  · exact Or.inl (mem_sdiff.mpr ⟨mem_image_of_mem _ i,hp⟩)
  · exact Or.inr (mem_image.mpr ⟨x,mem_sdiff.mpr ⟨mx,i⟩,W.outside_fixed hp⟩)

theorem visible (all : P ⊆ S) :
    (S \ P).image (W.machine a) ⊆ S.image (δ a) \ P := by
  intro z h
  obtain ⟨x,mx,rfl⟩ := mem_image.mp h
  obtain ⟨ms,mp⟩ := mem_sdiff.mp mx
  refine mem_sdiff.mpr ⟨?_, W.stays a mp⟩
  by_cases g : W.machine a x ∈ marks δ P a
  · exact image_subset_image all (mem_sdiff.mp g).1
  · rw [W.unchanged g]
    exact mem_image_of_mem _ ms

theorem fill (all : P ⊆ S) (a : A) :
    P ⊆ S.image (δ a) ↔ marks δ P a ⊆ (S \ P).image (W.machine a) := by
  constructor
  · intro hs z hz
    obtain ⟨⟨y,hy⟩,ey⟩ := (W.links a).surjective ⟨z,hz⟩
    obtain ⟨hyP,hyI⟩ := mem_sdiff.mp hy
    obtain ⟨x,mx,rfl⟩ := mem_image.mp (hs hyP)
    refine mem_image.mpr ⟨x,mem_sdiff.mpr ⟨mx,fun b ↦ hyI (mem_image_of_mem _ b)⟩,?_⟩
    rw [machine, W.on_gap hy]
    exact congrArg Subtype.val ey
  intro ms y hy
  by_cases present : y ∈ P.image (δ a)
  · exact image_subset_image all present
  have g : y ∈ gaps δ P a := mem_sdiff.mpr ⟨hy,present⟩
  have p := W.gap_mark g
  obtain ⟨x,mx,ex⟩ := mem_image.mp (ms p)
  obtain ⟨hS,hP⟩ := mem_sdiff.mp mx
  have q : W.machine a x ∈ marks δ P a := ex.symm ▸ p
  have k : δ a x ∈ gaps δ P a :=
    mem_sdiff.mpr ⟨(W.changed hP).mp q,W.clean_gap hP a⟩
  rw [machine, W.on_gap k,W.on_gap g] at ex
  exact mem_image.mpr ⟨x,hS,congrArg Subtype.val ((W.links a).injective (Subtype.ext ex))⟩

theorem peel (all : P ⊆ S) (full : P ⊆ S.image (δ a)) :
    (S \ P).image (W.machine a) = S.image (δ a) \ P := by
  refine Subset.antisymm (W.visible all) ?_
  intro z hz
  exact (W.exterior hz).elim (fun w ↦ (W.fill all a).mp full w) id

theorem rank (all : P ⊆ S) (a : A) :
    (S.image (δ a)).card = P.card + ((S \ P).image (W.machine a)).card := by
  have inj : Set.InjOn (δ a) ↑P := fun _ m _ _ e ↦ W.clean a m e
  let L := S.image (δ a) \ P.image (δ a)
  have same : (S \ P).image (W.machine a) = L.image (W.plug a) := by
    ext z
    constructor
    · intro h
      obtain ⟨x,mx,rfl⟩ := mem_image.mp h
      obtain ⟨hS,hP⟩ := mem_sdiff.mp mx
      exact mem_image.mpr ⟨δ a x,mem_sdiff.mpr
        ⟨mem_image_of_mem _ hS,W.clean_gap hP a⟩,rfl⟩
    intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hN⟩ := mem_sdiff.mp hy
    obtain ⟨x,mx,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨mx,fun b ↦ hN (mem_image_of_mem _ b)⟩,rfl⟩
  have good : Set.InjOn (W.plug a) ↑L := by
    intro x mx y my e
    obtain ⟨mx,hx⟩ := mem_sdiff.mp mx
    obtain ⟨my,hy⟩ := mem_sdiff.mp my
    obtain ⟨i,_,rfl⟩ := mem_image.mp mx
    obtain ⟨j,_,rfl⟩ := mem_image.mp my
    exact (W.agree (a:=a) (x:=i) (y:=j) (fun b ↦ hx (mem_image_of_mem _ b))
      (fun b ↦ hy (mem_image_of_mem _ b))).mp e
  rw [same,card_image_of_injOn good,add_comm,← card_image_of_injOn inj]
  exact (card_sdiff_add_card_eq_card (image_subset_image all)).symm

end Wiring

end Cerny111
