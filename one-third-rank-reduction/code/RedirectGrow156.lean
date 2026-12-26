/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectStep156

/-!
# An affordable strict gain from every live set
-/

@[expose] public section

noncomputable section

namespace Cerny156.Redirect

open Finset Cerny104 Cerny155.Redirect

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V X Y Z : Finset Q} {L h t l j : ℕ} {u v : List A}

theorem Live.travel (f : Live δ S V t X)
    (w : Window δ S L h) (r : Remnant δ S V L)
    (lo : L + v.length ≤ t) (hi : t ≤ L+h) :
    Live δ S V (t-v.length) (carry δ S V X v) ∧ X.card ≤ (carry δ S V X v).card ∧
      ((carry δ S V X v).card ≤ X.card → carry δ S V X v = X.image (run δ v)) := by
  induction v generalizing t X with
  | nil =>
    refine ⟨f,le_rfl,fun _ ↦ ?_⟩
    change X = X.image id
    exact image_id.symm
  | cons a v ih =>
    rw [List.length_cons] at lo ⊢
    obtain ⟨s,b,e⟩ := (f.down (by omega : (t-1)+1 ≤ t)).advance w r (by omega)
      (by omega) a
    obtain ⟨u,j,z⟩ := ih s (by omega) (by omega)
    rw [show t-(v.length+1) = t-1-v.length by omega]
    refine ⟨u,b.trans j,?_⟩
    intro q
    change (carry δ S V (Cerny156.Redirect.advance δ S V X a) v).card ≤ X.card at q
    change carry δ S V (Cerny156.Redirect.advance δ S V X a) v = _
    rw [z (q.trans b),e (j.trans q),image_image]
    rfl

/-- During n-1 more available steps one can force an increase with a
single actual word. The growth is in the auxiliary sets. -/
theorem Live.grow (f : Live δ S V t X)
    (w : Window δ S L h) (r : Remnant δ S V L)
    (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ v : List A, ∀ x y, run δ v x = run δ v y)
    (size : 2 ≤ Fintype.card Q) (pos : S.Nonempty)
    (lo : L+(Fintype.card Q-1) ≤ t) (hi : t ≤ L+h) :
    ∃ v : List A, v.length ≤ Fintype.card Q-1 ∧ X.card < (carry δ S V X v).card := by
  by_contra! no
  obtain ⟨s,hs⟩ := pos
  have good : 0 < total (twice X) := by
    rw [total_twice]
    have a := card_pos.mpr (show X.Nonempty from ⟨s,f.left hs⟩)
    omega
  apply impossible (C:={s}) (k:=2) sc reset (by simp;omega) (by decide) good
  intro v b
  obtain ⟨l,_,z⟩ := f.travel (v:=v) w r (by omega) hi
  have m := l.left hs
  rw [z (no v b)] at m
  obtain ⟨x,hx,ex⟩ := mem_image.mp m
  rw [sum_singleton]
  unfold send
  rw [sum_eq_single_of_mem x (mem_filter.mpr ⟨mem_univ _,ex⟩)]
  · simp [twice,hx]
  intro y hy n
  have a : y ∉ X := fun m ↦ n (f.free.injects (v:=v) (by omega) m hx
    ((mem_filter.mp hy).2.trans ex.symm))
  simp [twice,a]

/-- A controlled number of strict gains, keeping the original word budget. -/
theorem Live.many (f : Live δ S V t X)
    (w : Window δ S L h) (r : Remnant δ S V L)
    (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ v : List A, ∀ x y, run δ v x = run δ v y)
    (size : 2 ≤ Fintype.card Q) (pos : S.Nonempty)
    (lo : L+j*(Fintype.card Q-1) ≤ t) (hi : t ≤ L+h) :
    ∃ v : List A, v.length ≤ j*(Fintype.card Q-1) ∧
      X.card+j ≤ (carry δ S V X v).card := by
  induction j generalizing X t with
  | zero => exact ⟨[],Nat.zero_le _,le_rfl⟩
  | succ j ih =>
    rw [Nat.succ_mul] at lo ⊢
    obtain ⟨u,b,g⟩ := f.grow w r sc reset size pos (by omega) hi
    obtain ⟨s,_,_⟩ := f.travel (v:=u) w r (by omega) hi
    obtain ⟨v,c,z⟩ := ih s (by omega) (by omega)
    refine ⟨u ++ v,by rw [List.length_append];omega,?_⟩
    rw [carry_cat]
    omega

#print axioms Live.many

end Cerny156.Redirect
