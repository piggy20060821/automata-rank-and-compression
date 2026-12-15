/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cuts106
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Every missing original label has a source inside a nonsingleton fibre
-/

@[expose] public section

noncomputable section

namespace Cerny106

open Finset Cerny104 Cerny105

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {r : ℕ} {I J D X : Finset Q}
    {x y z : Q} {u v w : List A}

def heavy (D : Finset Q) (h : Q → Q) : Finset Q := by
  classical
  exact D.filter (fun x ↦ ∃ y ∈ D, y ≠ x ∧ h y = h x)

omit [Fintype Q] in
theorem mem_heavy {h : Q → Q} : x ∈ heavy D h ↔
    x ∈ D ∧ ∃ y ∈ D, y ≠ x ∧ h y = h x := by
  classical
  simp [heavy]

omit [Fintype Q] in
theorem heavy_count (D : Finset Q) (h : Q → Q) :
    (heavy D h).card ≤ 2 * (D.card - (D.image h).card) := by
  have c : (heavy D h).card + (D.image h).card ≤ D.card + ((heavy D h).image h).card := by
    have split := card_sdiff_add_card_inter D (heavy D h)
    have sub : heavy D h ⊆ D := fun _ hx ↦ (mem_heavy.mp hx).1
    rw [inter_eq_right.mpr sub] at split
    have inc : D.image h ⊆ (D \ heavy D h).image h ∪ (heavy D h).image h := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      by_cases k : x ∈ heavy D h
      · exact mem_union.mpr (.inr (mem_image_of_mem _ k))
      exact mem_union.mpr (.inl (mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,k⟩)))
    have i := (card_le_card inc).trans (card_union_le _ _)
    have j := card_image_le (s:=D \ heavy D h) (f:=h)
    omega
  have b : 2 * ((heavy D h).image h).card ≤ (heavy D h).card := by
    have t : (∑ _x ∈ (heavy D h).image h, (2:ℕ)) ≤
        ∑ x ∈ (heavy D h).image h, ((heavy D h).filter (fun y ↦ h y=x)).card := by
      apply sum_le_sum
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨k,y,hy,n,e⟩ := mem_heavy.mp hx
      have q := mem_heavy.mpr ⟨hy,x,k,n.symm,e.symm⟩
      exact one_lt_card.mpr ⟨_,mem_filter.mpr ⟨q,e⟩,_,mem_filter.mpr ⟨hx,rfl⟩,n⟩
    rw [← card_eq_sum_card_image, sum_const] at t
    change ((heavy D h).image h).card * 2 ≤ _ at t
    omega
  omega

theorem singleton_label (h : x ∈ body δ r) (j : x ∉ heavy (body δ r) (run δ w)) :
    obs δ r [] x = obs δ r w (run δ w x) := by
  apply obs_agree
  intro I i
  rw [go_nil]
  constructor
  · exact fun k ↦ run_mem k δ _
  intro k
  obtain ⟨y,hy,e⟩ := mem_go.mp k
  have eq : y=x := by
    by_contra n
    exact j (mem_heavy.mpr ⟨h,y,i.sub hy,n,e⟩)
  rwa [← eq]

theorem outside_quiet (h : obs δ r [] x ≠ ∅) : x ∈ body δ r := by
  by_contra n
  apply h
  apply obs_zero.mpr
  intro I i J j
  simp only [go_nil]
  exact iff_of_false (fun k ↦ n (i.sub k)) (fun k ↦ n (j.sub k))

theorem holes (δ : A → Q → Q) (r : ℕ) (w : List A) :
    (labels δ r [] \ labels δ r w).card ≤
      2 * ((body δ r).card - (go δ (body δ r) w).card) := by
  have sub : labels δ r [] \ labels δ r w ⊆
      (heavy (body δ r) (run δ w)).image (obs δ r []) := by
    intro C hc
    obtain ⟨m,n⟩ := mem_sdiff.mp hc
    obtain ⟨live,x,rfl⟩ := mem_labels.mp m
    apply mem_image_of_mem
    by_contra tiny
    exact n (mem_labels.mpr ⟨live,_,(singleton_label (outside_quiet live) tiny).symm⟩)
  exact (card_le_card sub).trans (card_image_le.trans (heavy_count ..))

#print axioms holes

end Cerny106
