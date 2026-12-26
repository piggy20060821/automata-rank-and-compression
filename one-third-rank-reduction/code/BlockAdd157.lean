/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import BlockMove157

/-!
# Adding the origins of one available point
-/

@[expose] public section

noncomputable section

namespace Cerny157.Block

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny149 Cerny151 Cerny154 Cerny156.Rigid
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {𝒞 : Finset Q → Prop} {W F X Y I J P R : Finset Q} {a b x y z : Q}
    {u p v q w : List A} {h H L T M t k j : ℕ}

theorem choose_side {D : Q → Finset Q}
    (hit : ∀ p : List A, p.length + T ≤ L → Kept δ H p (P ∪ R))
    (sep : ∀ x ∈ X, ∀ y ∈ X, ¬ Joined δ H L T (D x) (D y)) (l : T ≤ L) :
    (P.Nonempty ∧ ∀ x ∈ X, ¬ Joined δ H L T (D x) P) ∨
    (R.Nonempty ∧ ∀ x ∈ X, ¬ Joined δ H L T (D x) R) := by
  by_cases ne : X.Nonempty
  · obtain ⟨z,iz⟩ := ne
    have witness (I : Finset Q) (bad : ¬ (I.Nonempty ∧
        ∀ x ∈ X, ¬ Joined δ H L T (D x) I)) : ∃ x ∈ X, Joined δ H L T (D x) I := by
      by_cases non : I.Nonempty
      · exact by_contra fun no ↦ bad ⟨non,fun x ix m ↦ no ⟨x,ix,m⟩⟩
      exact ⟨z,iz,fun _ _ _ x ix ↦ (non ⟨x,ix⟩).elim,fun _ _ keep ↦ (non keep.ne).elim⟩
    apply or_iff_not_imp_left.mpr
    intro no
    by_contra other
    obtain ⟨x,ix,e⟩ := witness _ no
    obtain ⟨y,iy,f⟩ := witness _ other
    exact sep _ ix _ iy (resolve hit e f)
  obtain ⟨a,ia⟩ := (hit [] (by simpa using l)).ne
  rcases mem_union.mp ia with m|m
  · exact .inl ⟨⟨_,m⟩,fun x i ↦ (ne ⟨x,i⟩).elim⟩
  exact .inr ⟨⟨_,m⟩,fun x i ↦ (ne ⟨x,i⟩).elim⟩

theorem add_point {D : Q → Finset Q}
    (src : ∀ x ∈ X, (D x).Nonempty ∧ ∀ z ∈ D x, run δ w z = x)
    (sep : ∀ x ∈ X, ∀ y ∈ X, ¬ Joined δ H L T (D x) (D y))
    (clear : ∀ z, ¬ Mutual δ H L T z z) (miss : a ∉ X)
    (free : (pull δ w a).Nonempty ∧ ∀ x ∈ X, ¬ Joined δ H L T (D x) (pull δ w a)) :
    Pack δ H L T w (insert a X) := by
  let E := Function.update D a (pull δ w a)
  have old (x : Q) (ix : x ∈ X) : E x = D x :=
    Function.update_of_ne (show x ≠ a from fun e ↦ miss (e ▸ ix)) _ _
  have new : E a = pull δ w a := Function.update_self ..
  refine ⟨E,?_,?_⟩
  · intro x ix
    rcases mem_insert.mp ix with rfl|i
    · rw [new]
      exact ⟨free.1, fun _ i ↦ in_pull.mp i⟩
    rw [old x i]
    exact src x i
  intro x ix y iy
  rcases mem_insert.mp ix with rfl|i <;> rcases mem_insert.mp iy with rfl|j
  · rw [new]; exact clear_self clear free.1
  · rw [new,old y j]; exact fun m ↦ free.2 _ j m.flip
  · rw [old x i,new]; exact free.2 _ i
  rw [old x i,old y j]; exact sep _ i _ j

theorem Pack.expand (pack : Pack δ H L T w X) (clear : ∀ z, ¬ Mutual δ H L T z z)
    (hit : ∀ p : List A, p.length + T ≤ L →
      Kept δ H p (pull δ w a ∪ pull δ w b)) (mx : a ∉ X) (my : b ∉ X) :
    ∃ Y, Y.card = X.card+1 ∧ Pack δ H L T w Y := by
  have l : T ≤ L := by
    by_contra bad
    apply clear a
    constructor <;> intro p pl <;> omega
  obtain ⟨D,src,sep⟩ := pack
  rcases choose_side hit sep l with e|e
  · exact ⟨_,card_insert_of_notMem mx,add_point src sep clear mx e⟩
  exact ⟨_,card_insert_of_notMem my,add_point src sep clear my e⟩

#print axioms choose_side
#print axioms Pack.expand

end Cerny157.Block
