/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Shared115

/-!
# Double counting marked pairs with a different cover at each center
-/

@[expose] public section

noncomputable section

namespace Cerny115

open Finset Cerny104 Cerny105 Cerny110 Cerny114

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

/-- Neighbors by a mark, not by an arbitrary short merging word. -/
def partners (E : ℕ → Finset Q) (J : Finset ℕ) (S : Finset Q) (x : Q) : Finset Q := by
  classical
  exact S.filter fun y ↦ ∃ i ∈ J, E i = {x,y}

omit [Fintype Q] in
theorem mem_partners :
    y ∈ partners E J S x ↔ y ∈ S ∧ ∃ i ∈ J, E i = {x,y} := by
  classical
  simp only [partners,mem_filter]

omit [Fintype Q] in
theorem partners_card (G : Trail δ b L T' E) (valid : J ⊆ range L) (mx : x ∈ S) :
    (partners E J S x).card = (incident E J S x).card := by
  let I := incident E J S x
  obtain ⟨f,inj,h⟩ := partner G (I:=I) (x:=x) ((filter_subset ..).trans valid)
    (fun _ m ↦ (mem_filter.mp m).2.1)
  have same : partners E J S x = I.image f := by
    ext y
    rw [mem_partners,mem_image]
    constructor
    · rintro ⟨my,i,mi,a⟩
      have inside : i ∈ I := mem_filter.mpr ⟨mi,by rw [a]; simp,
        by rw [a]; exact insert_subset mx (singleton_subset_iff.mpr my)⟩
      obtain ⟨h1,h2,_⟩ := h i inside
      rw [a] at h1
      exact ⟨i,inside,mem_singleton.mp ((mem_insert.mp h1).resolve_left h2)⟩
    rintro ⟨i,hi,rfl⟩
    obtain ⟨m,_,s⟩ := mem_filter.mp hi
    exact ⟨s (h _ hi).1,i,m,(h _ hi).2.2⟩
  rw [same,card_image_iff.mpr inj]

omit [Fintype Q] in
theorem remove_missing (G : Trail δ b L T' E) (valid : J ⊆ range L) (mx : x ∈ U)
    (S : Finset Q) :
    (partners E J S x).card ≤ (incident E J U x).card + (S \ U).card := by
  rw [← partners_card G valid mx]
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro y m
  obtain ⟨a,b⟩ := mem_partners.mp m
  by_cases h : y ∈ U
  · exact mem_union_left _ (mem_partners.mpr ⟨h,b⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨a,h⟩)

def arcs (E : ℕ → Finset Q) (J : Finset ℕ) (S T : Finset Q) :=
  ∑ x ∈ S, (partners E J T x).card

omit [Fintype Q] in
theorem arcs_symm (E : ℕ → Finset Q) (J : Finset ℕ) (S T : Finset Q) :
    arcs E J S T = arcs E J T S := by
  classical
  simp only [arcs,partners,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [pair_comm x y]

theorem arcs_total (G : Trail δ b L T' E) (valid : J ⊆ range L) :
    arcs E J univ univ = 2*J.card := by
  unfold arcs
  rw [sum_congr rfl (fun _ m ↦ partners_card G valid m)]
  simp only [incident,card_filter,subset_univ,and_true]
  rw [sum_comm]
  simp [Nat.mul_comm]
  rw [sum_congr rfl (show ∀ i ∈ J, (E i).card=2 from fun _ m ↦ G.pair _ (mem_range.mp (valid m)))]
  simp

omit [Fintype Q] in
theorem arcs_bound (E : ℕ → Finset Q) (J : Finset ℕ) (S T : Finset Q)
    (step : ∀ x, (partners E J T x).card ≤ m) :
    arcs E J S T ≤ S.card*m := by
  simpa only [arcs,nsmul_eq_mul,Nat.cast_id] using
    sum_le_card_nsmul S (fun x ↦ (partners E J T x).card) m (fun x _ ↦ step x)

theorem cut_count (G : Trail δ b L T' E) (valid : J ⊆ range L)
    (sz : (univ \ S).card ≤ 2*d)
    (step : ∀ x, (partners E J S x).card ≤ m ∧ (partners E J univ x).card ≤ d+m) :
    2*J.card ≤ 2*d^2 + (Fintype.card Q+2*d)*m := by
  have first := arcs_bound E J univ S (fun x ↦ (step x).1)
  rw [arcs_symm,card_univ] at first
  have second := (arcs_bound E J (univ \ S) univ (fun x ↦ (step x).2)).trans
    (Nat.mul_le_mul_right _ sz)
  have all := Nat.add_le_add second first
  unfold arcs at all
  rw [sum_sdiff (subset_univ _)] at all
  rw [← arcs_total G valid]
  exact all.trans (le_of_eq (by ring))

end Cerny115
