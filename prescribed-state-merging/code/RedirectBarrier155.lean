/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectDense155

/-!
# A necessary obstruction to a long first collision

The conclusion records real reachability and a lower charge on every
short path to each vertex in a large induced subgraph. It therefore
cannot be satisfied simply by taking an inaccessible target.
-/

@[expose] public section

noncomputable section

namespace Cerny155.Redirect

open Finset Cerny104

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V X : Finset Q} {L h d s : ℕ} {r : Q → ℕ}

/-- All sets and all paths in the certificate refer to the original letters. -/
structure Barrier (δ : A → Q → Q) (S V Y : Finset Q) (L h d : ℕ) : Prop where
  fixed : Window δ S L h
  live : Remnant δ S V L
  rooted : ∀ x ∈ V, ∃ i ≤ V.card-S.card, ∃ c, Paid δ S V x i c
  outside : Y ⊆ V \ S
  large : d < Y.card
  dense : ∀ y ∈ Y, d ≤ deg δ Y (L+(h-Fintype.card Q)) y
  charged : ∀ y ∈ Y, ∀ i ≤ Fintype.card Q, ∀ c, Paid δ S V y i c → d ≤ c

theorem Window.barrier (w : Window δ S L h)
    (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ v : List A, ∀ x y, run δ v x = run δ v y)
    (size : 2 ≤ Fintype.card Q) (pos : S.Nonempty)
    (positive : 0 < d) (price : Fintype.card Q + d*Fintype.card Q < h) :
    ∃ V Y, Barrier δ S V Y L h d := by
  obtain ⟨V,a,p⟩ := w.smallest
  have cap (u : A) : (holes δ S V u).card ≤ Fintype.card Q := card_le_univ _
  obtain ⟨f,t,_⟩ := (p _ cap).routes a.sub
  obtain ⟨Y,out,large,b⟩ := w.expensive sc reset size pos a positive
    (lt_of_le_of_lt (Nat.add_le_add_left
      (Nat.mul_le_mul_left d (card_le_univ V)) (Fintype.card Q)) price)
  refine ⟨V,Y,w,a,?_,out,large,fun y hy ↦ (b y hy).1,fun y hy ↦ (b y hy).2⟩
  intro x hx
  obtain ⟨i,hi,c,_,j⟩ := t _ hx
  exact ⟨i,hi,c,j⟩

/-- If mass at least n stays feasible, there is a fixed large protected
set together with a dense set whose vertices cost at least d each. -/
theorem long_barrier (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ v : List A, ∀ x y, run δ v x = run δ v y)
    (pos : 0 < s) (big : 7*s ≤ Fintype.card Q)
    (positive : 0 < d)
    (gap : Fintype.card Q + d*Fintype.card Q < depth (Fintype.card Q) s)
    (safe : Safe δ (Fintype.card Q ^ 2 / s) r) (large : Fintype.card Q ≤ total r) :
    ∃ L S V Y, Fintype.card Q / 2 ≤ (7*s-1)*S.card ∧
      Barrier δ S V Y L (depth (Fintype.card Q) s) d := by
  obtain ⟨L,S,z,w⟩ := long_window sc reset pos big safe large
  have e : S.Nonempty := by
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad,card_empty,Nat.mul_zero] at z
    omega
  obtain ⟨V,Y,t⟩ := w.barrier sc reset (by omega) e positive gap
  exact ⟨L,S,V,Y,z,t⟩

/-- If no such certificate exists, every fixed half-size subset admits a
collision within the stated price. -/
theorem half_barrier (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ v : List A, ∀ x y, run δ v x = run δ v y)
    (pos : 0 < s) (big : 7*s ≤ Fintype.card Q)
    (positive : 0 < d)
    (gap : Fintype.card Q + d*Fintype.card Q < depth (Fintype.card Q) s)
    (no : ¬∃ L S V Y, Fintype.card Q / 2 ≤ (7*s-1)*S.card ∧
      Barrier δ S V Y L (depth (Fintype.card Q) s) d)
    (large : Fintype.card Q ≤ 2*X.card) :
    ∃ v : List A, v.length ≤ Fintype.card Q ^ 2 / s ∧
      ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ run δ v x = run δ v y := by
  apply half_price sc reset pos big _ large
  rintro ⟨L,S,z,w⟩
  have e : S.Nonempty := by
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad,card_empty,Nat.mul_zero] at z
    omega
  obtain ⟨V,Y,t⟩ := w.barrier sc reset (by omega) e positive gap
  exact no ⟨L,S,V,Y,z,t⟩

#print axioms long_barrier
#print axioms half_barrier

end Cerny155.Redirect
