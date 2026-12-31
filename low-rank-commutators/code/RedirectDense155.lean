/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectRoutes155

/-!
# An induced graph whose every vertex has expensive access

The vertices of a dense subgraph each require many missing-preimage
charges, even if each vertex uses a different route. Every distance
in the statement is measured in the original complete action.
-/

@[expose] public section

noncomputable section

namespace Cerny155.Redirect

open Finset Cerny104

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V : Finset Q} {L h d k t : ℕ}

private theorem remove (x : Q) (hx : x ∈ V) :
    (∑ y ∈ V, deg δ V t y) ≤
      (∑ y ∈ V.erase x, deg δ (V.erase x) t y) + 2*deg δ V t x := by
  have per (y : Q) (_ : y ∈ V.erase x) :
      deg δ V t y ≤ deg δ (V.erase x) t y + (if y ∈ near δ t x then 1 else 0) := by
    by_cases b : y ∈ near δ t x
    · rw [ite_eq_left b]
      apply le_trans _ (card_insert_le x (near δ t y ∩ V.erase x))
      apply card_le_card
      intro z hz
      obtain ⟨m,h⟩ := mem_inter.mp hz
      by_cases e : z = x
      · exact mem_insert.mpr (.inl e)
      exact mem_insert.mpr (.inr (mem_inter.mpr ⟨m,mem_erase.mpr ⟨e,h⟩⟩))
    rw [ite_eq_right b,Nat.add_zero]
    apply card_le_card
    intro z hz
    obtain ⟨m,h⟩ := mem_inter.mp hz
    refine mem_inter.mpr ⟨m,mem_erase.mpr ⟨?_,h⟩⟩
    intro e
    subst z
    obtain ⟨n,v,hv,f⟩ := mem_near.mp m
    exact b (mem_near.mpr ⟨n.symm,v,hv,f.symm⟩)
  have a := sum_le_sum per
  rw [sum_add_distrib,← card_filter,filter_mem_eq_inter,inter_comm (V.erase x)] at a
  have z : (near δ t x ∩ V.erase x).card ≤ deg δ V t x :=
    card_le_card (inter_subset_inter (Subset.refl _) (erase_subset _ _))
  have b := add_sum_erase V (deg δ V t) hx
  omega

private theorem dense (many : 2*d*V.card < ∑ x ∈ V, deg δ V t x) :
    ∃ Y ⊆ V, Y.Nonempty ∧ ∀ y ∈ Y, d ≤ deg δ Y t y := by
  let f (U : Finset Q) := (∑ x ∈ U, deg δ U t x) + 2*d*(V.card-U.card)
  obtain ⟨Y,m,best⟩ := exists_max_image V.powerset f (powerset_nonempty _)
  have b := best V (mem_powerset.mpr (Subset.refl V))
  have v := mem_powerset.mp m
  refine ⟨Y,v,?_,?_⟩
  · by_contra bad
    have y := not_nonempty_iff_eq_empty.mp bad
    simp [f,y] at b
    omega
  intro x hx
  have a := best _ (mem_powerset.mpr ((erase_subset x Y).trans v))
  have e : V.card-(Y.erase x).card = V.card-Y.card+1 := by
    have := card_erase_add_one hx
    have := card_le_card v
    omega
  unfold f at a
  rw [e,Nat.mul_succ] at a
  have r := remove (δ:=δ) (t:=t) x hx
  omega

/-- The threshold may be selected after the window. With allowance k,
the remaining h-k steps force an induced graph of minimum degree d
as soon as d times the number of surviving points is less than h-k. -/
theorem Window.expensive (w : Window δ S L h)
    (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ v : List A, ∀ x y, run δ v x = run δ v y)
    (size : 2 ≤ Fintype.card Q) (pos : S.Nonempty)
    (r : Remnant δ S V L) (positive : 0 < d) (price : k + d*V.card < h) :
    ∃ Y ⊆ V \ S, d < Y.card ∧
      ∀ y ∈ Y, d ≤ deg δ Y (L+(h-k)) y ∧
        ∀ i ≤ k, ∀ c, Paid δ S V y i c → d ≤ c := by
  have a := w.incidence sc reset size pos r (Nat.sub_le h k)
  have b : 2*d*V.card < ∑ x ∈ V, deg δ V (L+(h-k)) x := by
    rw [Nat.mul_assoc]
    omega
  obtain ⟨Y,v,n,m⟩ := dense b
  have far (y : Q) (hy : y ∈ Y) (i : ℕ) (hi : i ≤ k) (c : ℕ) (p : Paid δ S V y i c) :
      d ≤ c := by
    have e : deg δ Y (L+(h-k)) y ≤ deg δ V (L+(h-k)) y :=
      card_le_card (inter_subset_inter (Subset.refl _) v)
    exact (m y hy).trans (e.trans (w.paid r p (by omega)))
  refine ⟨Y,?_,?_,fun y hy ↦ ⟨m y hy,far y hy⟩⟩
  · intro y hy
    exact mem_sdiff.mpr ⟨v hy,fun s ↦ positive.not_ge (far y hy 0 (Nat.zero_le _) 0
      (Paid.start s))⟩
  obtain ⟨y,hy⟩ := n
  have low : deg δ Y (L+(h-k)) y ≤ (Y.erase y).card := by
    apply card_le_card
    intro z hz
    obtain ⟨u,zY⟩ := mem_inter.mp hz
    exact mem_erase.mpr ⟨(mem_near.mp u).1.symm,zY⟩
  have e := m y hy
  have := card_erase_add_one hy
  omega

#print axioms Window.expensive

end Cerny155.Redirect
