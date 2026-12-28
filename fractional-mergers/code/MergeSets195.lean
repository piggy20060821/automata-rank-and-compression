/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Pascal195

/-!
# Bounding the number of merged test sets for every individual word
-/

@[expose] public section

noncomputable section

namespace Cerny195

open Finset Cerny104 Cerny105 Cerny137
open scoped Classical

namespace Play

universe uQ uA uI uJ
variable {Q : Type uQ} {A : Type uA} {I : Type uI} {J : Type uJ}
    [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {u v w a : List A} {P R S T : Finset Q} {x y : Q}
    {γ t b c h : ℝ} {p : I → ℝ} {Y : I → Finset Q} {W : I → List A}

variable {k : ℕ}

theorem reset_count (δ : A → Q → Q) (hk : 2 ≤ k) (S : Finset Q) (u : List A) :
    ((S.powersetCard k).filter (fun T ↦ (go δ T u).card = 1)).card ≤
        (S.card-(go δ S u).card+1).choose k := by
  let R := go δ S u
  let D (x : Q) := S.filter (fun y ↦ run δ u y = x)
  have inc : (S.powersetCard k).filter (fun T ↦ (go δ T u).card = 1) ⊆
      R.biUnion (fun x ↦ (D x).powersetCard k) := by
    intro T h
    obtain ⟨hT,hU⟩ := mem_filter.mp h
    obtain ⟨ts,tk⟩ := mem_powersetCard.mp hT
    obtain ⟨x,he⟩ := card_eq_one.mp hU
    have xU : x ∈ go δ T u := by simp [he]
    have sub : T ⊆ D x := by
      intro y hy
      have e : run δ u y ∈ go δ T u := run_mem hy ..
      rw [he,mem_singleton] at e
      exact mem_filter.mpr ⟨ts hy,e⟩
    exact mem_biUnion.mpr ⟨x,go_mono δ ts u xU,mem_powersetCard.mpr ⟨sub,tk⟩⟩
  have pos (x) (hx : x ∈ R) : 0 < (D x).card := by
    obtain ⟨y,hy,e⟩ := mem_go.mp hx
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,e⟩⟩
  have tot : S.card = ∑ x ∈ R, (D x).card :=
    card_eq_sum_card_fiberwise (f:=run δ u) (fun _ hx ↦ run_mem hx ..)
  have c := (card_le_card inc).trans card_biUnion_le
  simp only [card_powersetCard] at c
  rw [tot]
  exact c.trans (jump_saving hk R (fun x ↦ (D x).card) pos)

def Joint (δ : A → Q → Q) (k : ℕ) (p : I → ℝ) (W : I → List A) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∀ S : Finset Q, 2 ≤ S.card → S.card ≤ k →
    1 ≤ ∑ i, p i * (if (go δ S (W i)).card = 1 then 1 else 0)

def bill (p : I → ℝ) (W : I → List A) : ℝ :=
  ∑ i, p i * (W i).length

theorem Joint.total (H : Joint δ k p W) (S : Finset Q) {j : ℕ}
    (lo : 2 ≤ j) (hi : j ≤ k) :
    (S.card.choose j : ℝ) ≤
      ∑ i, p i * ((S.card-(go δ S (W i)).card+1).choose j : ℝ) := by
  have l := sum_le_sum (s:=S.powersetCard j) (fun T ht ↦ H.2 T
    (by rw [(mem_powersetCard.mp ht).2]; exact lo)
    (by rw [(mem_powersetCard.mp ht).2]; exact hi))
  rw [sum_const,nsmul_eq_mul,mul_one,card_powersetCard,sum_comm] at l
  refine l.trans (sum_le_sum fun i _ ↦ ?_)
  rw [← mul_sum,sum_boole]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (reset_count δ lo S (W i))) (H.1 i)

#print axioms Joint.total

end Play

end Cerny195
