/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Interior156

/-!
# A single short suffix with bounded local degree in its interior
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Redirect

open Finset Cerny104 Cerny155.Redirect
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V W X Y Z : Finset Q} {L h t l j i c : ℕ} {u v : List A} {x : Q}

/-- An arbitrary decreasing family of sets admits a suffix on which
short prepends can delete only a controlled number of points. -/
theorem select_suffix (J : List A → Finset Q)
    (sub : ∀ u v, J (u++v) ⊆ J v)
    {n K b : ℕ} (npos : 0 < n) (pos : 0 < K)
    (bill : n * Fintype.card Q ≤ b*K) :
    ∃ v, v.length ≤ b ∧ ∀ u : List A, u.length ≤ n → (J v \ J (u++v)).card ≤ K := by
  let f (v : List A) := v.length*K + n*(J v).card
  have m : ∃ i : ℕ, ∃ v : List A, f v = i := ⟨_,[],rfl⟩
  obtain ⟨v,e⟩ := Nat.find_spec m
  have best (u : List A) : f v ≤ f u := e.le.trans (Nat.find_min' m ⟨u,rfl⟩)
  have base := best []
  simp only [f,List.length_nil,Nat.zero_mul,zero_add] at base
  have bound := (Nat.mul_le_mul_left n (card_le_univ (J []))).trans bill
  refine ⟨v,le_of_mul_le_mul_right (by omega : v.length*K ≤ b*K) pos,?_⟩
  intro u hu
  have a := best (u++v)
  have h := Nat.mul_le_mul_right K hu
  have d := card_sdiff_add_card_eq_card (sub u v)
  have c := congrArg (n * ·) d
  rw [Nat.mul_add] at c
  simp only [f,List.length_append,Nat.add_mul] at a
  apply le_of_mul_le_mul_left _ npos
  omega

/-- The graph uses closed neighbourhoods, including the point itself. -/
theorem root (w : Window δ S L h) {K b U : ℕ}
    (pos : 0 < K) (bill : Fintype.card Q ^ 2 ≤ b*K)
    (time : b + Fintype.card Q ≤ h) (limit : U + b + Fintype.card Q ≤ L+h) :
    ∃ V, Remnant δ S V L ∧ ∃ v : List A, v.length ≤ b ∧
      ∀ x ∈ interior δ S V v, ∃ Bad : Finset Q, Bad.card ≤ K ∧
        ∀ y ∈ interior δ S V v, y ∉ Bad → Apart δ U x y := by
  obtain ⟨V,r,p⟩ := w.smallest
  refine ⟨V,r,?_⟩
  by_cases n : 0 < Fintype.card Q
  · obtain ⟨v,hv,g⟩ := select_suffix (interior δ S V) (interior_sub δ S V)
      n pos (by rwa [← pow_two])
    refine ⟨v,hv,?_⟩
    intro x m
    obtain ⟨u,hu,t⟩ := target r (p (Fintype.card Q) (fun _ ↦ card_le_univ _)) m
    refine ⟨_,g u hu,?_⟩
    intro y d e
    have z : y ∈ interior δ S V (u++v) := of_not_not fun bad ↦ e (mem_sdiff.mpr ⟨d,bad⟩)
    have s := decompose w r (v:=u++v) (by rw [List.length_append];omega)
    exact (s.apart _ t _ z).down (by rw [List.length_append];omega)
  refine ⟨[],Nat.zero_le _,?_⟩
  intro x _
  exact (n (Fintype.card_pos_iff.mpr ⟨x⟩)).elim

#print axioms root

end Redirect

end Cerny156
