/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Root156
public import Catalogue156
public import RigidActual156

/-!
# Bounds on all images along any continuation from one suffix
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Reserve

open Finset Cerny104 Cerny105 Cerny110 Cerny151 Cerny154 Cerny156.Book Cerny156.Rigid
open scoped Classical
variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z W U : Finset Q} {B : Finset (Q × Q)} {x y z : Q}
    {u v w p : List A} {h L b H T M K c k j m d q i t r s a : ℕ}
    {𝒞 : Finset Q → Prop}

omit [Fintype Q] in
theorem after_loss (δ : A → Q → Q) (X Y : Finset Q) (w : List A) :
    (go δ X w \ go δ Y w).card ≤ (X \ Y).card := by
  apply le_trans _ (card_image_le (f := run δ w))
  apply card_le_card
  intro x ix
  obtain ⟨a,b⟩ := mem_sdiff.mp ix
  obtain ⟨y,iy,rfl⟩ := mem_go.mp a
  exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨iy,fun f ↦ b (mem_go.mpr ⟨y,f,rfl⟩)⟩,rfl⟩

theorem bound_edges {C : Q → Q → Prop}
    (low : ∀ x ∈ Y, ∃ V : Finset Q, V.card ≤ K ∧ ∀ y ∈ Y, C x y → y ∈ V) :
    (edges C Y).card ≤ Fintype.card Q * K := by
  choose! V sm inside using low
  let J := fun x ↦ (V x).image (Prod.mk x)
  have sub : edges C Y ⊆ Y.biUnion J := by
    rintro ⟨x,y⟩ e
    obtain ⟨a,b⟩ := mem_filter.mp e
    obtain ⟨i,j⟩ := mem_product.mp a
    exact mem_biUnion.mpr ⟨x,i,mem_image.mpr ⟨y,inside x i y j b,rfl⟩⟩
  have g (x : Q) (a : x ∈ Y) : (J x).card ≤ K :=
    card_image_le.trans (sm x a)
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum g).trans (by simpa using Nat.mul_le_mul_right K (card_le_univ Y))))

theorem low_frame (sc : TransitiveAction δ) (pin : Held δ h p x)
    (pos : 0 < K) (bill : (p.length + Fintype.card Q) * Fintype.card Q ≤ b*K)
    (time : p.length + Fintype.card Q + b + M + T ≤ L) :
    ∃ v : List A, v.length ≤ b ∧ ∀ w : List A, w.length ≤ M →
      (edges (Mutual δ h L T) (out δ (v ++ w))).card ≤ Fintype.card Q * K := by
  have npos := Fintype.card_pos_iff.mpr (show Nonempty Q from ⟨x⟩)
  obtain ⟨v,hv,loss⟩ := Redirect.select_suffix (out δ) (left_sub δ) (by omega) pos bill
  refine ⟨v,hv,?_⟩
  intro w hw
  apply bound_edges
  intro y iy
  obtain ⟨z,rfl⟩ := in_range.mp iy
  obtain ⟨u,hu,keep⟩ := pin.route sc z
  refine ⟨out δ (v ++ w) \ out δ (u ++ (v ++ w)),?_,?_⟩
  · rw [← List.append_assoc,out_append δ v w,out_append δ (u ++ v) w]
    exact (after_loss ..).trans (loss u (by omega))
  intro a ia e
  exact mem_sdiff.mpr ⟨ia,e.1 _ (by simp only [List.length_append]; omega)
    (keep.append _)⟩

theorem all_frames (sc : TransitiveAction δ) (pin : Held δ h p x)
    (pos : 0 < K) (bill : (p.length + Fintype.card Q) * Fintype.card Q ≤ b*K)
    (time : p.length + Fintype.card Q + b + M + T ≤ L)
    (hd : 0 < d) (many : Fintype.card Q ≤ q*d)
    (small : (Fintype.card Q * K : ℝ) < Crossing.gain d * (Fintype.card Q : ℝ)^2) :
    ∃ v : List A, v.length ≤ b ∧ ∃ B : Finset (Q × Q), B.card ≤ Fintype.card Q*q ∧
      ∀ w : List A, w.length ≤ M → Covered (Mutual δ h L T) B (out δ (v ++ w)) q := by
  obtain ⟨v,hv,low⟩ := low_frame sc pin pos bill time
  let Good := fun Y ↦ ∃ w : List A, w.length ≤ M ∧ Y = out δ (v ++ w)
  have k : ∀ Y, Good Y → (edges (Mutual δ h L T) Y).card ≤ Fintype.card Q * K := by
    rintro _ ⟨w,hw,rfl⟩
    exact low w hw
  obtain ⟨B,l,cov⟩ := catalogue hd many k (by simpa using small)
  exact ⟨v,hv,B,l,fun w hw ↦ cov _ ⟨_,hw,rfl⟩⟩

#print axioms all_frames

end Reserve

end Cerny156
