/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import FloorCover195

/-!
# The k-minus-one logarithmic bound also holds without strong connectivity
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

open Cerny106

variable [Fintype Q] {r k : ℕ}

omit [Fintype Q] in
theorem single_into (hp : P.card = 1) (a : List A)
    (h : (go δ (P ∪ S) a).card = 1) : Into δ P S a := by
  have hi := go_mono δ (subset_union_left : P ⊆ P ∪ S) a
  have many : 1 ≤ (go δ P a).card := card_pos.mpr
    ((card_pos.mp (by omega : 0 < P.card)).image _)
  have eq := eq_of_subset_of_card_le hi (h.trans_le many)
  exact (go_mono δ subset_union_right a).trans eq.ge

theorem Joint.asExtra (H : Joint δ (k+1) p W) : Extra δ 1 k p W := by
  refine ⟨H.1,?_⟩
  intro P hp X hx xp xk
  have dx : Disjoint P X :=
    disjoint_left.mpr (fun _ pm xm ↦ (mem_sdiff.mp (hx xm)).2 pm)
  have eq := card_union_of_disjoint dx
  rw [hp.1] at eq
  refine (H.2 (P ∪ X) (by omega) (by omega)).trans (sum_le_sum fun i _ ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_ (H.1 i)
  split
  next h => rw [ite_eq_left (single_into hp.1 _ h)]
  split <;> norm_num

theorem Joint.reach [Nonempty Q] (H : Joint δ (k+1) p W) (hk : 1 ≤ k)
    (kn : k+1 ≤ Fintype.card Q) :
    ∃ v, (out δ v).card = 1 ∧
      (v.length:ℝ) ≤ tailPrice k (Fintype.card Q-1) * bill p W := by
  obtain ⟨u,e,_⟩ := H.reset (by omega) kn
  have M : Minimum δ 1 :=
    ⟨fun w ↦ card_pos.mpr ((univ_nonempty : (univ : Finset Q).Nonempty).image _),u,e⟩
  exact H.asExtra.reach M hk

#print axioms Joint.reach

end Play

end Cerny195
