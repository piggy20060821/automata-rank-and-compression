/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Subsample176

/-!
# Physical tests on a fixed rigid frame that can be reused after each reduction
-/

@[expose] public section

noncomputable section

namespace Cerny176.Traces

open Finset Cerny104 Cerny105 Cerny110 Cerny171 Cerny173 Cerny175.Requests
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S P B Z : Finset Q} {u v w : List A} {q x y : Q}
    {s t c p σ θ ε : ℝ} {a b d h k j m n l r J D L : ℕ}
    {F G : Finset (Finset Q)}

/-- The full set of origins absorbed into the moving frame. -/
def entered (δ : A → Q → Q) (P : Finset Q) (w : List A) : Finset Q :=
  univ.filter fun x ↦ run δ w x ∈ go δ P w

/-- All actual entry sets up to the indicated cost. -/
def entrySets (δ : A → Q → Q) (P : Finset Q) (L : ℕ) : Finset (Finset Q) :=
  univ.filter fun B ↦ ∃ w, w.length ≤ L ∧ entered δ P w = B

/-- Each named small group can be absorbed at this shared deadline. -/
def Ready (δ : A → Q → Q) (P : Finset Q) (b L : ℕ) : Prop :=
  ∀ B : Finset Q, #B ≤ b → ∃ w, w.length ≤ L ∧ B ⊆ entered δ P w

theorem inside_iff : x ∈ entered δ P w ↔ run δ w x ∈ go δ P w := by
  simp [entered]

theorem mem_entries :
    B ∈ entrySets δ P L ↔ ∃ w, w.length ≤ L ∧ entered δ P w = B := by
  simp [entrySets]

theorem ready_pairs (possible : ∃ v, #(out δ v) ≤ #P) (rigid : Rigid δ P) (b : ℕ) :
    Ready δ P b (pairs (Fintype.card Q)*b) := by
  intro B small
  let F := B.image fun x ↦ insert x P
  obtain ⟨w,hw,ok⟩ := (watch_local possible).finish F []
  refine ⟨w,hw.trans (Nat.mul_le_mul_left _ (card_image_le.trans small)),?_⟩
  intro x hx
  exact inside_iff.mpr (hit_frame rigid rfl (ok _ (mem_image.mpr ⟨x,hx,rfl⟩)))

theorem entered_rank (δ : A → Q → Q) (P Y : Finset Q) (w : List A) :
    #(go δ Y w) ≤ #P + #(Y \ entered δ P w) := by
  have sub : go δ Y w ⊆ go δ P w ∪ go δ (Y \ entered δ P w) w := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_go.mp hz
    by_cases hit : x ∈ entered δ P w
    · exact mem_union_left _ (inside_iff.mp hit)
    · exact mem_union_right _ (run_mem (mem_sdiff.mpr ⟨hx,hit⟩) _ _)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (go_le ..) (go_le ..)))

/-- The marker need not belong to the current image. -/
theorem fixed_half (offer : Ready δ P b L) (lim : Limited (entrySets δ P L) d)
    (gap : HalfGap b d) (room : 2*b ≤ #Y) :
    ∃ w, w.length ≤ L ∧ 2*#(go δ Y w) < 2*#P + #Y := by
  obtain ⟨B,hB,forced⟩ := hit_half room lim gap
  obtain ⟨w,hw,ok⟩ := offer B (mem_powersetCard.mp hB).2.le
  have grow := forced _ (mem_entries.mpr ⟨w,hw,rfl⟩) ok
  have pay := entered_rank δ P Y w
  have split := card_sdiff_add_card_inter Y (entered δ P w)
  exact ⟨w,hw,by omega⟩

theorem finish_rank (possible : ∃ v, #(out δ v) ≤ r) (Y : Finset Q) :
    ∃ w, #(go δ Y w) ≤ r ∧ w.length ≤ pairs (Fintype.card Q) * (#Y - r) := by
  by_cases low : #Y ≤ r
  · exact ⟨[],by simpa using low,Nat.zero_le _⟩
  obtain ⟨u,hu,drop⟩ := cheap (possible_drop possible (lt_of_not_ge low))
  obtain ⟨v,hv,paid⟩ := finish_rank possible (go δ Y u)
  refine ⟨u ++ v,by rw [go_append]; exact hv,?_⟩
  have enough : 1 + (#(go δ Y u) - r) ≤ #Y-r := by omega
  rw [List.length_append]
  refine (Nat.add_le_add hu paid).trans ?_
  have bill := Nat.mul_le_mul_left (pairs (Fintype.card Q)) enough
  rw [Nat.mul_add,Nat.mul_one] at bill
  exact bill
termination_by #Y
decreasing_by exact drop

#print axioms ready_pairs
#print axioms fixed_half
#print axioms finish_rank

end Cerny176.Traces
