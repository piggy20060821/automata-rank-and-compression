/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectGrow156

/-!
# Separate restored trajectories from paths that stay in the remnant interior
-/

@[expose] public section

noncomputable section

namespace Cerny156.Redirect

open Finset Cerny104 Cerny155.Redirect

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V X Y Z : Finset Q} {L h t l j : ℕ} {u v : List A}

def restrictStep (δ : A → Q → Q) (W X : Finset Q) (a : A) : Finset Q :=
  X.image (δ a) ∩ W

/-- A surviving path stays within W throughout the given word after the initial state. -/
def stay (δ : A → Q → Q) (W X : Finset Q) (v : List A) :=
  v.foldl (restrictStep δ W) X

/-- The actual terminal labels obtained by paths that never visit a forced or a
discarded state, even at their first or last position. -/
def interior (δ : A → Q → Q) (S V : Finset Q) (v : List A) :=
  stay δ (V \ S) (V \ S) v

omit [Fintype Q] in
theorem stay_cat (δ : A → Q → Q) (W X : Finset Q) (u v : List A) :
    stay δ W X (u ++ v) = stay δ W (stay δ W X u) v := List.foldl_append

omit [Fintype Q] in
theorem stay_image (δ : A → Q → Q) (W X : Finset Q) (v : List A) :
    stay δ W X v ⊆ X.image (run δ v) := by
  induction v generalizing X with
  | nil =>
    intro x hx
    exact mem_image.mpr ⟨x,hx,rfl⟩
  | cons a v ih =>
    intro y hy
    obtain ⟨z,m,e⟩ := mem_image.mp (ih (restrictStep δ W X a) hy)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_inter.mp m).1
    exact mem_image.mpr ⟨x,hx,e⟩

omit [Fintype Q] in
theorem carry_mono (b : X ⊆ Y) (δ : A → Q → Q) (S V : Finset Q) (v : List A) :
    carry δ S V X v ⊆ carry δ S V Y v := by
  induction v generalizing X Y with
  | nil => exact b
  | cons a v ih =>
    exact ih (X:=advance δ S V X a) (Y:=advance δ S V Y a)
      (union_subset_union (Subset.refl S) (inter_subset_inter (image_mono (δ a) b) (Subset.refl V)))

omit [Fintype Q] in
private theorem union_step (δ : A → Q → Q) (S V X Y : Finset Q) (a : A) :
    advance δ S V (X ∪ Y) a = advance δ S V X a ∪ restrictStep δ (V \ S) Y a := by
  ext x
  simp only [advance,restrictStep,image_union,mem_union,mem_inter,mem_sdiff]
  tauto

omit [Fintype Q] in
theorem carry_union (δ : A → Q → Q) (S V X Y : Finset Q) (v : List A) :
    carry δ S V (X ∪ Y) v = carry δ S V X v ∪ stay δ (V \ S) Y v := by
  induction v generalizing X Y with
  | nil => rfl
  | cons a v ih =>
    change carry δ S V (advance δ S V (X ∪ Y) a) v =
      carry δ S V (advance δ S V X a) v ∪ stay δ (V \ S) (restrictStep δ (V \ S) Y a) v
    rw [union_step,ih]

omit [Fintype Q] in
theorem carry_full (δ : A → Q → Q) (v : List A) (s : S ⊆ V) :
    carry δ S V V v = carry δ S V S v ∪ interior δ S V v := by
  have e := carry_union δ S V S (V \ S) v
  rw [union_sdiff_of_subset s] at e
  exact e

/-- The two parts of the decomposition stay disjoint and cannot yet be joined. -/
structure Split (δ : A → Q → Q) (S V : Finset Q) (t : ℕ) (X Y : Finset Q) : Prop where
  regular : Live δ S V t X
  inner : Y ⊆ V \ S
  apart : ∀ x ∈ X, ∀ y ∈ Y, Apart δ t x y

omit [Fintype Q] in
theorem Split.disjoint (b : Split δ S V t X Y) : Disjoint X Y :=
  disjoint_left.mpr (fun _ hx hy ↦ (b.apart _ hx _ hy).ne rfl)

omit [Fintype Q] in
theorem Split.add (b : Split δ S V t X Y) (a : Z ⊆ Y) (f : Free δ l Z) (e : l ≤ t) :
    Live δ S V l (X ∪ Z) := by
  refine ⟨b.regular.left.trans subset_union_left,union_subset b.regular.right
    (a.trans (b.inner.trans sdiff_subset)),?_⟩
  intro x hx y hy n
  rcases mem_union.mp hx with x₁|x₂ <;> rcases mem_union.mp hy with y₁|y₂
  · exact (b.regular.free _ x₁ _ y₁ n).down e
  · exact (b.apart _ x₁ _ (a y₂)).down e
  · exact (b.apart _ y₁ _ (a x₂)).symm.down e
  · exact f _ x₂ _ y₂ n

theorem Split.travel (b : Split δ S V t X Y)
    (w : Window δ S L h) (r : Remnant δ S V L)
    (lo : L+v.length ≤ t) (hi : t ≤ L+h) :
    Split δ S V (t-v.length) (carry δ S V X v) (stay δ (V \ S) Y v) := by
  induction v generalizing t X Y with
  | nil => exact b
  | cons a v ih =>
    rw [List.length_cons] at lo ⊢
    rw [show t-(v.length+1) = t-1-v.length by omega]
    apply ih (X:=advance δ S V X a) (Y:=restrictStep δ (V \ S) Y a) _ (by omega) (by omega)
    have le : t-1+1 ≤ t := by omega
    refine ⟨((b.regular.down le).advance w r (by omega) (by omega) a).1,
      inter_subset_right,?_⟩
    intro x hx y hy
    obtain ⟨m,f⟩ := mem_inter.mp hy
    rcases mem_union.mp hx with s|z
    · exact (w.guard.separated _ s _ (r.ok _ (mem_sdiff.mp f).1)
        (fun e ↦ (mem_sdiff.mp f).2 (e ▸ s))).down (by omega)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_inter.mp z).1
    obtain ⟨q,hq,rfl⟩ := mem_image.mp m
    exact ((b.apart _ hp _ hq).down le).next a

theorem decompose (w : Window δ S L h) (r : Remnant δ S V L) (k : v.length ≤ h) :
    Split δ S V (L+h-v.length) (carry δ S V S v) (interior δ S V v) := by
  have a : Split δ S V (L+h) S (V \ S) := by
    refine ⟨⟨Subset.rfl,r.sub,fun x hx y hy ↦ w.guard.separated x hx y
      (r.ok y (r.sub hy))⟩,Subset.rfl,?_⟩
    intro x hx y hy
    obtain ⟨yv,ys⟩ := mem_sdiff.mp hy
    exact w.guard.separated _ hx _ (r.ok _ yv) (fun e ↦ ys (e ▸ hx))
  exact a.travel w r (by omega : L+v.length ≤ L+h) le_rfl

#print axioms decompose

end Cerny156.Redirect
