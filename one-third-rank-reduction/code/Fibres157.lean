/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PairSupport157

/-!
# Counting actual fibres in a gap of rank prices
-/

@[expose] public section

noncomputable section

namespace Cerny157

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny149 Cerny151 Cerny154
open scoped Classical
variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {𝒞 : Finset Q → Prop} {W B Y X S : Finset Q} {a b x y z : Q} {u p v q w : List A}
    {h j k L H M U t s c d n r m i T l g J K : ℕ}
open Cerny156.Rigid Cerny156.Reserve Cerny156.Book Cerny156.Crossing
open Cerny157.Block
variable {F : Finset Q} {e b₀ m₀ a₀ t₀ r₀ ρ κ N P D V : ℕ}
open Cerny114
variable {π : ℕ → ℕ}

omit [Fintype Q] in
private theorem two (ne : F.Nonempty) (few : F.card ≤ 2) :
    ∃ a b : Q, F = {a,b} := by
  rcases eq_or_lt_of_le few with e|e
  · obtain ⟨a,b,_,g⟩ := card_eq_two.mp e
    exact ⟨a,b,g⟩
  obtain ⟨a,g⟩ := card_eq_one.mp (by have := card_pos.mpr ne; omega : F.card = 1)
  exact ⟨a,a,by simp [g]⟩

/-- Outside the image of the pair support every required fibre costs at
least three original labels. This holds for any word, including the empty one. -/
theorem fibre_count (req : ∀ x ∈ out δ w, Required δ (pull δ w x) J) :
    (out δ w).card ≤ Fintype.card Q/3 + (support δ J).card := by
  let C := go δ (support δ J) w
  let Y := out δ w \ C
  have bound (x : Q) (i : x ∈ Y) :
      3 ≤ (univ.filter fun z ↦ run δ w z = x).card := by
    obtain ⟨ix,bad⟩ := mem_sdiff.mp i
    have hit := req _ ix
    obtain ⟨z,m⟩ := hit [] (Nat.zero_le _)
    by_contra! sm
    have eq_pull : pull δ w x = univ.filter (fun z ↦ run δ w z = x) := by
      ext z
      simp only [in_pull,mem_filter,mem_univ,true_and]
    rw [← eq_pull] at sm
    obtain ⟨a,b,eq⟩ := two (show (pull δ w x).Nonempty from ⟨_,m⟩)
      (show (pull δ w x).card ≤ 2 from Nat.le_of_lt_succ sm)
    have ax : a ∈ pull δ w x := by rw [eq];simp
    exact bad (mem_go.mpr ⟨a,support_iff.mpr ⟨b,eq ▸ hit⟩,in_pull.mp ax⟩)
  have p := sum_le_sum bound
  rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter] at p
  have k := p.trans (card_filter_le ..)
  rw [card_univ] at k
  have eq := card_sdiff_add_card_inter (out δ w) C
  have l : (out δ w ∩ C).card ≤ (support δ J).card :=
    (card_le_card inter_subset_right).trans (go_le ..)
  unfold Y at k
  omega

theorem Scale.gap (b : Scale (Fintype.card Q) s t J ρ U P) (ps : 3 ≤ s)
    (sc : TransitiveAction δ) (pr : Prices δ u π)
    (stage : i + (Fintype.card Q/3 + Fintype.card Q/ρ) < Fintype.card Q) :
    π (i+1) ≤ π i + J := by
  by_contra! rise
  obtain ⟨w,paid,more,eq⟩ := pr.stop (i:=i) (by omega)
  have req (x) (ix : x ∈ out δ w) : Required δ (pull δ w x) J := by
    intro v c
    obtain ⟨y,iy,ex⟩ := Cerny152.gap_meets pr rise paid eq c ix
    obtain ⟨z,rfl⟩ := in_range.mp iy
    exact ⟨z,in_pull.mpr ex⟩
  have count := fibre_count req
  have stage' : Fintype.card Q/3 + Fintype.card Q/ρ < (out δ w).card := by
    have z : i+(Fintype.card Q/3 + Fintype.card Q/ρ) < i+(out δ w).card := by
      rwa [Nat.add_comm i (out δ w).card,eq]
    exact Nat.lt_of_add_lt_add_left z
  have shelf : Fintype.card Q/3 < (out δ w).card :=
    lt_of_le_of_lt (Nat.le_add_right ..) stage'
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 3),Nat.mul_comm] at shelf
  have size : Fintype.card Q ≤ s * (out δ w).card :=
    shelf.le.trans (Nat.mul_le_mul_right _ ps)
  have few := b.sparse sc size ((Cerny152.gap_hard pr rise paid eq).down
    (by have := b.hit; omega)) more
  rw [Nat.mul_comm] at few
  have small := (Nat.le_div_iff_mul_le b.table.rpos).mpr few.le
  exact stage'.not_ge (count.trans (Nat.add_le_add_left small _))

theorem Scale.price (b : Scale (Fintype.card Q) s t J ρ U P) (ps : 3 ≤ s)
    (sc : TransitiveAction δ) (pr : Prices δ u π)
    (stage : i + (Fintype.card Q/3 + Fintype.card Q/ρ) ≤ Fintype.card Q) :
    π i ≤ i*J := by
  induction i with
  | zero =>
    have h := pr.minimal 0 [] (.inr (by simpa using card_le_univ (out δ [])))
    simpa using h
  | succ i ih =>
    rw [Nat.succ_mul]
    exact (b.gap ps sc pr (by omega)).trans (Nat.add_le_add_right (ih (by omega)) _)

#print axioms Scale.price

end Cerny157
