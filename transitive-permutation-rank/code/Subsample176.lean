/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Half176

/-!
# A small sample carrying many different actual traces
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

/- Count b-subsets covered by a family whose members each have size at most h. -/
omit [Fintype Q] in
theorem capacity (inside : ∀ B ∈ G, ∃ S ∈ F, B ⊆ S ∧ #B = b ∧ #S ≤ h) :
    #G ≤ #F * h.choose b := by
  let small := F.filter (fun S ↦ #S ≤ h)
  have cover : G ⊆ small.biUnion (fun S ↦ powersetCard b S) := by
    intro B hb
    obtain ⟨S,hs,sub,eq,cap⟩ := inside B hb
    exact mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨hs,cap⟩,mem_powersetCard.mpr ⟨sub,eq⟩⟩
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _S ∈ small, h.choose b := by
      refine sum_le_sum (fun S hs ↦ ?_)
      rw [card_powersetCard]
      exact Nat.choose_le_choose _ (mem_filter.mp hs).2
    _ = #small * h.choose b := by simp
    _ ≤ #F * h.choose b := Nat.mul_le_mul_right _ (card_filter_le ..)

omit [Fintype Q] [DecidableEq Q] in
theorem incidence (T U : Finset (Finset Q)) (f : Finset Q → Finset Q → Prop)
    [∀ B, DecidablePred (f B)] [∀ Z, DecidablePred (fun B ↦ f B Z)] :
    ∑ B ∈ T, #(U.filter (f B)) = ∑ Z ∈ U, #(T.filter (fun B ↦ f B Z)) := by
  simp only [card_filter]
  rw [sum_comm]

omit [Fintype Q] in
theorem few_points (room : 2*b ≤ #X)
    (cover : ∀ B ∈ powersetCard b X, ∃ S ∈ F, B ⊆ S ∧ S ⊆ X ∧ 2*#S ≤ #X) :
    ∃ Z ∈ powersetCard (2*b) X,
      (2*b).choose b ≤ 2 * #(traces F Z) * (3*b/2).choose b := by
  classical
  choose! f hf hs using cover
  let T := powersetCard b X
  let U := powersetCard (2*b) X
  let R (B Z : Finset Q) := B ⊆ Z
  let W (B Z : Finset Q) := B ⊆ Z ∧ 2*#(Z ∩ f B) ≤ 3*b
  have row : ∑ B ∈ T, #(U.filter (R B)) ≤ 2 * ∑ B ∈ T, #(U.filter (W B)) := by
    rw [mul_sum]
    exact sum_le_sum fun B hb ↦
      half_extensions (hs B hb).1 (hs B hb).2.1 (hs B hb).2.2 (mem_powersetCard.mp hb).2
  rw [incidence T U R,incidence T U W,mul_sum] at row
  have nonempty : U.Nonempty := by
    apply card_pos.mp
    unfold U
    rw [card_powersetCard]
    exact Nat.choose_pos room
  obtain ⟨Z,hz,bound⟩ := exists_le_of_sum_le nonempty row
  have xz := mem_powersetCard.mp hz
  have lt : T.filter (fun B ↦ R B Z) = powersetCard b Z := by
    ext B
    simp only [T,R,mem_filter,mem_powersetCard]
    exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨h.1.trans xz.1,h.2⟩,h.1⟩⟩
  rw [lt,card_powersetCard,xz.2] at bound
  refine ⟨Z,hz,bound.trans ?_⟩
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  apply capacity
  intro B hB
  obtain ⟨hb,sub,sz⟩ := mem_filter.mp hB
  exact ⟨Z ∩ f B,mem_image.mpr ⟨f B,hf B hb,rfl⟩,subset_inter sub (hs B hb).1,
    (mem_powersetCard.mp hb).2,by omega⟩

/-- A finite inequality where b is a proposed sample budget and d an upper bound
for VC dimension. -/
def HalfGap (b d : ℕ) : Prop :=
  2 * tally (2*b) d * (3*b/2).choose b < (2*b).choose b

omit [Fintype Q] in
theorem hit_half (room : 2*b ≤ #X) (lim : Limited F d) (gap : HalfGap b d) :
    ∃ B ∈ powersetCard b X, ∀ Y ∈ F, B ⊆ Y → #X < 2*#(X ∩ Y) := by
  classical
  by_contra! miss
  have cover : ∀ B ∈ powersetCard b X,
      ∃ S ∈ traces F X, B ⊆ S ∧ S ⊆ X ∧ 2*#S ≤ #X := by
    intro B hb
    obtain ⟨Y,hy,by',sm⟩ := miss B hb
    exact ⟨X ∩ Y,mem_image.mpr ⟨Y,hy,rfl⟩,
      subset_inter (mem_powersetCard.mp hb).1 by',inter_subset_left,sm⟩
  obtain ⟨Z,hz,bd⟩ := few_points room cover
  have top := trace_bound (lim.traces X) Z
  rw [(mem_powersetCard.mp hz).2] at top
  exact (not_lt_of_ge (bd.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ top)))) gap

#print axioms few_points
#print axioms hit_half

end Cerny176.Traces
