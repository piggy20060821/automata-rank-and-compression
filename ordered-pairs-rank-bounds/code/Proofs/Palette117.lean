/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import First117

/-!
# Many different representative colours survive at both ends
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny114

variable {Q : Type*} [DecidableEq Q] [Fintype Q] {Y F S U V T X : Finset Q}
    {I J : Finset ℕ} {x y : Q} {i j t s h z p a k d m n D : ℕ}
    {E : ℕ → Finset Q} {N : ℕ → Q → Finset Q}
    {K : ℕ → ℕ} {C : ℕ → Finset Q}
    {L R : ℕ → Q}

def clashes (U : Finset Q) (f : Q → Fin d) :=
  ∑ x ∈ U, (cell (U.erase x) f x).card

omit [Fintype Q] in
theorem full_palette (U : Finset Q) (f : Q → Fin d) :
    U.card ≤ (U.image f).card + clashes U f := by
  let V := U.filter fun x ↦ (cell (U.erase x) f x).card = 0
  have sub : V ⊆ U := filter_subset ..
  have inc : V.card ≤ (U.image f).card := by
    apply card_le_card_of_injOn f
    · exact fun x mx ↦ mem_image_of_mem _ (sub mx)
    intro x mx y my eq
    by_contra n
    have m : y ∈ cell (U.erase x) f x :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm n,sub my⟩,eq⟩
    exact (Nat.ne_of_gt (card_pos.mpr ⟨y,m⟩)) (mem_filter.mp mx).2
  have c : (U \ V).card ≤ clashes U f := by
    rw [card_eq_sum_ones]
    apply le_trans (b:=∑ x ∈ U \ V, (cell (U.erase x) f x).card)
    · apply sum_le_sum
      intro x mx
      obtain ⟨m,n⟩ := mem_sdiff.mp mx
      exact Nat.pos_of_ne_zero fun e ↦ n (mem_filter.mpr ⟨m,e⟩)
    exact sum_le_sum_of_subset sdiff_subset
  have := card_sdiff_add_card_eq_card sub
  omega

theorem clashes_sum (U : Finset Q) (d : ℕ) :
    d*(∑ f : Q → Fin d, clashes U f) ≤ Fintype.card (Q → Fin d) * (U.card*U.card) := by
  have eq (f : Q → Fin d) (x : Q) :
      (cell (U.erase x) f x).card = ∑ y ∈ U.erase x, hit f x y := by
    simp [cell,hit]
  unfold clashes
  simp_rw [eq]
  rw [sum_comm,mul_sum]
  apply le_trans (b:=∑ _ ∈ U, U.card * Fintype.card (Q → Fin d))
  · apply sum_le_sum
    intro x _
    rw [sum_comm,mul_sum]
    apply le_trans (b:=∑ _ ∈ U.erase x, Fintype.card (Q → Fin d))
    · exact sum_le_sum fun y my ↦ (hit_count d (mem_erase.mp my).1).le
    rw [sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card (erase_subset ..))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  exact le_of_eq (by ring)

theorem second_choice (I : Finset ℕ) (A B : ℕ → Finset Q)
    (kp : 0<k) (aa : ∀ i ∈ I, k ≤ (A i).card) (bb : ∀ i ∈ I, k ≤ (B i).card) :
    ∃ f : Q → Fin (16*k), ∃ J ⊆ I, I.card ≤ 2*J.card ∧
      ∀ i ∈ J, k ≤ 2*((A i).image f).card ∧ k ≤ 2*((B i).image f).card := by
  choose! U su eu using fun i (mi : i ∈ I) ↦ exists_subset_card_eq (aa i mi)
  choose! V sv ev using fun i (mi : i ∈ I) ↦ exists_subset_card_eq (bb i mi)
  have : Nonempty (Fin (16*k)) := ⟨⟨0,by omega⟩⟩
  have avg (i : ℕ) (mi : i ∈ I) :
      (16*k)*(∑ f : Q → Fin (16*k), (clashes (U i) f + clashes (V i) f)) ≤
        Fintype.card (Q → Fin (16*k))*(2*(k*k)) := by
    have u := clashes_sum (U i) (16*k)
    have v := clashes_sum (V i) (16*k)
    rw [eu i mi] at u
    rw [ev i mi] at v
    rw [sum_add_distrib]
    linarith only [u,v]
  obtain ⟨f,J,ss,q,l⟩ := choose_half (Ω:=Q → Fin (16*k)) I
    (fun f i ↦ clashes (U i) f + clashes (V i) f) (16*k) (2*(k*k)) avg
  refine ⟨f,J,ss,q,?_⟩
  intro i mi
  have a := (full_palette (U i) f).trans
    (Nat.add_le_add_right (card_le_card (image_mono f (su i (ss mi)))) _)
  have b := (full_palette (V i) f).trans
    (Nat.add_le_add_right (card_le_card (image_mono f (sv i (ss mi)))) _)
  rw [eu i (ss mi)] at a
  rw [ev i (ss mi)] at b
  have r : 4*(clashes (U i) f + clashes (V i) f) ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*k by omega)
    linarith only [l i mi]
  omega

end Cerny117
