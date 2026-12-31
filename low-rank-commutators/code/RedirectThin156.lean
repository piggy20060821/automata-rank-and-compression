/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectLift156

/-!
# A sparse starting image cannot yield many new independent labels
-/

@[expose] public section

noncomputable section

namespace Cerny156.Variable

open Finset

open Cerny104 Cerny155.Redirect Cerny156.Redirect
open scoped Classical

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z : Finset Q} {D : Finset (Q × Q)} {U t l q j r g d : ℕ} {u : List A}

theorem matching
    (loss : ∀ Y ⊆ X, Free δ l (Y.image (run δ u)) → Y.card+j ≤ X.card)
    (size : 2*r ≤ j) :
    ∃ P : Finset (Q × Q), P.card = r ∧
      (∀ p ∈ P, p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 ≠ p.2 ∧ ¬ Apart δ l (run δ u p.1) (run δ u p.2)) ∧
      Set.InjOn (Prod.fst : Q × Q → Q) ↑P ∧ Set.InjOn (Prod.snd : Q × Q → Q) ↑P := by
  induction r generalizing X j with
  | zero => exact ⟨∅,by simp⟩
  | succ r ih =>
    have fail : ¬ Free δ l (X.image (run δ u)) := by
      intro a
      have := loss X Subset.rfl a
      omega
    unfold Free at fail
    push Not at fail
    obtain ⟨a,ma,b,mb,ne,c⟩ := fail
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ma
    obtain ⟨y,hy,rfl⟩ := mem_image.mp mb
    have neq : x ≠ y := fun e ↦ ne (congrArg _ e)
    let R := (X.erase x).erase y
    have sub : R ⊆ X := (erase_subset _ _).trans (erase_subset _ _)
    have small : X.card = R.card+2 := by
      have s := card_erase_add_one hx
      have t := card_erase_add_one (mem_erase.mpr ⟨neq.symm,hy⟩)
      unfold R
      omega
    have loss' : ∀ W ⊆ R, Free δ l (W.image (run δ u)) → W.card+(j-2) ≤ R.card := by
      intro W m f
      have := loss _ (m.trans sub) f
      omega
    obtain ⟨P,e,h,fst,snd⟩ := ih loss' (by omega)
    have first : ∀ p ∈ P, p.1 ≠ x :=
      fun _ m ↦ (mem_erase.mp (mem_erase.mp (h _ m).1).2).1
    have last : ∀ p ∈ P, p.2 ≠ y :=
      fun _ m ↦ (mem_erase.mp (h _ m).2.1).1
    have fresh : (x,y) ∉ P := fun m ↦ first _ m rfl
    refine ⟨insert (x,y) P,by rw [card_insert_of_notMem fresh,e],?_,?_,?_⟩
    · intro p m
      rcases mem_insert.mp m with rfl|n
      · exact ⟨hx,hy,neq,c⟩
      · exact ⟨sub (h _ n).1,sub (h _ n).2.1,(h _ n).2.2⟩
    · intro p m v n eq
      rcases mem_insert.mp m with rfl|m <;> rcases mem_insert.mp n with rfl|n
      · rfl
      · exact (first _ n eq.symm).elim
      · exact (first _ m eq).elim
      · exact fst m n eq
    · intro p m v n eq
      rcases mem_insert.mp m with rfl|m <;> rcases mem_insert.mp n with rfl|n
      · rfl
      · exact (last _ n eq.symm).elim
      · exact (last _ m eq).elim
      · exact snd m n eq

/-- A set of physical price constraints is enough. Only induced edge count,
including the diagonal, is relevant. -/
theorem sparse_loss [Fintype Q] (hd : 0 < d) (many : Fintype.card Q ≤ q*d)
    (old : Free δ t X) (short : u.length ≤ t)
    (low : ∀ x ∈ X, ∀ y ∈ X, ¬ Apart δ U x y → (x,y) ∈ D)
    (sparse : (D.card : ℝ) < Crossing.gain d * (Fintype.card Q : ℝ)^2)
    (limit : t+u.length ≤ U)
    (loss : ∀ Y ⊆ X, Free δ l (Y.image (run δ u)) → Y.card+j ≤ X.card)
    (pack : 2*r ≤ j) (cost : Fintype.card Q*q + g + l ≤ t)
    (bill : (u.length+1)*q ≤ r*g) : False := by
  obtain ⟨P,e,h,fst,snd⟩ := matching loss pack
  let val := fun z : (Q × Q) × (Q × Q) ↦ (z.1.1,z.2.2)
  let B := (P ×ˢ P).filter (fun z ↦ val z ∈ D)
  have sub : B.image val ⊆ D := by
    intro z m
    obtain ⟨p,k,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp k).2
  have inj : Set.InjOn val ↑B := by
    intro z m w n eq
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp m).1
    obtain ⟨c,k⟩ := mem_product.mp (mem_filter.mp n).1
    have eq' : (z.1.1,z.2.2) = (w.1.1,w.2.2) := eq
    exact Prod.ext (fst a c (Prod.mk.inj eq').1) (snd b k (Prod.mk.inj eq').2)
  have small : B.card ≤ D.card := by
    rw [← card_image_of_injOn inj]
    exact card_le_card sub
  have deflate : Set.InjOn (run δ u) ↑X := old.injects short
  apply sparse.not_ge
  refine le_trans ?_ (by exact_mod_cast small : (B.card : ℝ) ≤ D.card)
  refine Crossing.dense_descent (X:=P) (x:=Prod.fst) (y:=Prod.snd)
    (δ:=δ) (w:=u) (t:=t) (l:=l) (g:=g) hd many ?_ ?_ ?_ ?_ ?_ limit cost ?_
  · exact fun _ m ↦ old _ (h _ m).1 _ (h _ m).2.1 (h _ m).2.2.1
  · exact fun _ m ↦ (h _ m).2.2.2
  · exact fun _ m _ n eq ↦ fst m n (deflate (h _ m).1 (h _ n).1 eq)
  · exact fun _ m _ n eq ↦ snd m n (deflate (h _ m).2.1 (h _ n).2.1 eq)
  · exact fun _ m _ n a ↦ mem_filter.mpr ⟨mem_product.mpr ⟨m,n⟩,
      low _ (h _ m).1 _ (h _ n).2.1 a⟩
  · rwa [e]

#print axioms matching
#print axioms sparse_loss

end Cerny156.Variable
