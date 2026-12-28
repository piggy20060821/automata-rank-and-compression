/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Transport189

/-!
# A small closed block can escape only near a paid visit or a real rank loss
-/

@[expose] public section

noncomputable section

namespace Cerny189.Follow

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Cerny188.Charts Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}
    {G S P E X : Finset Q} {x y b : Q} {m s j : ℕ} {p : List A}


/-- Charge every affected cell to a single exceptional label in that cell. -/
def touched (δ : A → Q → Q) (z : List A) (L : Finset (List A)) (G E : Finset Q)
    (m : ℕ) :=
  (E ∩ core δ z L G m).biUnion (cell δ z L G)

omit [DecidableEq A] in
theorem touched_size (ok : chart δ z L G σ) (i : Fin K) (E : Finset Q) (m : ℕ) :
    (touched δ z L G E m).card ≤ E.card * m := by
  refine le_trans (card_biUnion_le_card_mul _ _ m ?_)
    (Nat.mul_le_mul_right _ (card_le_card inter_subset_left))
  exact fun _ hx ↦ (cell_face ok i (mem_inter.mp hx).2).2.2

omit [DecidableEq A] in
theorem clean_cell (ok : chart δ z L G σ) (i : Fin K)
    (hx : x ∈ core δ z L G m) (nt : x ∉ touched δ z L G E m) :
    Disjoint (cell δ z L G x) E := by
  refine disjoint_left.mpr ?_
  intro y hy ey
  obtain ⟨xy,ym⟩ := cell_swap ok i hx hy
  exact nt (mem_biUnion.mpr ⟨y,mem_inter.mpr ⟨ey,ym⟩,xy⟩)

omit [DecidableEq A] in
theorem Flight.escape (a : Flight δ z L U R G E σ) (ok : chart δ z L G σ)
    (i : Fin K) (sub : G ⊆ R) (hu : u ∈ U) (back : go δ R u ⊆ R)
    (loss : R.card ≤ (go δ R u).card + s) (m : ℕ) :
    (sources δ (core δ z L G m) u (R \ core δ z L G m)).card ≤ E.card*m + 2*s := by
  let X := R.filter fun x ↦ ¬single δ R u x
  refine le_trans (card_le_card (show _ ⊆ touched δ z L G E m ∪ X from ?_))
    ((card_union_le ..).trans (Nat.add_le_add (touched_size ok i E m) (crowded loss)))
  intro x hx
  obtain ⟨xm,h⟩ := mem_sources.mp hx
  by_cases ta : x ∈ touched δ z L G E m
  · exact mem_union_left _ ta
  obtain ⟨F,xs,small⟩ := cell_face ok i xm
  have M := a.moves ok i sub F (clean_cell ok i xm ta) hu back
  refine mem_union_right _ (mem_filter.mpr ⟨sub (F.sub xs),?_⟩)
  intro one
  have only : single δ (cell δ z L G x) u x :=
    fun y hy ↦ one y (sub (F.sub hy))
  have y := only.survives σ i xs
  have card := ((card_le_card (carrier_sub δ (cell δ z L G x) u σ i)).trans
    (go_le ..)).trans small
  exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨M.sub y,_,M,y,card⟩)

theorem Library.escape (lib : Library δ z B h k e L)
    (paid₀ : paid δ R σ θ) (i : Fin K) (nn : 0 ≤ θ) (ok : chart δ z L G σ)
    (sub : G ⊆ R) (ph : 1 ≤ h) (cost : u.length ≤ B) (back : go δ R u ⊆ R)
    (loss : R.card ≤ (go δ R u).card + s) (m : ℕ) :
    ((sources δ (core δ z L G m) u (R \ core δ z L G m)).card : ℝ) ≤
      bill189 B h k e z.length θ (R \ G).card * m + 2*s := by
  have mv : menu B h {u} := ⟨by simpa,by simpa⟩
  obtain ⟨E,few,a⟩ := lib.flight paid₀ (Nat.zero_lt_of_lt i.isLt) nn mv G
  have low := Nat.cast_le (α:=ℝ) |>.mpr (a.escape ok i sub (mem_singleton_self u) back loss m)
  push_cast at low
  exact low.trans (add_le_add (mul_le_mul_of_nonneg_right few (Nat.cast_nonneg _)) le_rfl)

end Cerny189.Follow
