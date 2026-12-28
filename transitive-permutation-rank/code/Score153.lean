/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Pinned153
public import Catalog153

/-!
# A nonnegative interpolation formula on all admissible old traces
-/

@[expose] public section

noncomputable section

namespace Cerny153

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny152

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}
    {p : ℕ → ℕ} {i : ℕ}
    {Z : Q → Finset Q} {ℋ : Finset Q → Prop} {Dct : Finset (Finset Q)}
    {g : Q → Q} {w₀ : List A} {a₀ b₀ e l c : ℕ}


/-- A root trace arising from an observation available at the current cut. -/
def Old (δ : A → Q → Q) (S R : Finset Q) (g : Q → Q) (h : ℕ) (T : Finset Q) :=
  ∃ C, Seen δ S h C ∧ T = traceSet R g C

def free (δ : A → Q → Q) (S R : Finset Q) (g : Q → Q) (h : ℕ)
    (P : Finset Q) :=
  univ.filter fun T ↦ Old δ S R g h T ∧ P ∩ T = ∅

theorem mem_free :
    X ∈ free δ S R g h P ↔ Old δ S R g h X ∧ P ∩ X = ∅ := by
  simp only [free,mem_filter,mem_univ,true_and]

def score (P : Finset Q) (I : Finset (Finset Q)) (X : Finset Q) :=
  (P ∩ X).card + (I.filter fun T ↦ T ⊆ X).card

theorem score_one (ok : SoundAt δ S R Z g h) (c : Seen δ S h C)
    (small : (P ∩ traceSet R g C).card ≤ 1) :
    score P (free δ S R g h P) (traceSet R g C) = 1 := by
  let T := traceSet R g C
  let U := (free δ S R g h P).filter fun X ↦ X ⊆ T
  have key {X} (m : X ∈ U) : X = T := by
    obtain ⟨a,j⟩ := mem_filter.mp m
    obtain ⟨⟨B,d,rfl⟩,_⟩ := mem_free.mp a
    exact (ok d).anti (ok c) j
  change (P ∩ T).card + U.card = 1
  by_cases z : P ∩ T = ∅
  · have l : U = {T} := by
      ext X
      rw [mem_singleton]
      refine ⟨key,?_⟩
      rintro rfl
      exact mem_filter.mpr ⟨mem_free.mpr ⟨⟨C,c,rfl⟩,z⟩,Subset.rfl⟩
    simp [l,z]
  have l : U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro X m
    have b := (mem_free.mp (mem_filter.mp m).1).2
    rw [key m] at b
    exact z b
  have j : 0 < (P ∩ T).card := card_pos.mpr (nonempty_iff_ne_empty.mpr z)
  change (P ∩ T).card ≤ 1 at small
  rw [l,card_empty]
  omega

omit [Fintype Q] in
theorem score_excludes (a : score (pins ℋ Y) I C = 1)
    (hit : ∀ T ∈ I, ∃ x ∈ T, x ∈ Y) :
    Live ℋ Y C := by
  rw [score] at a
  refine ⟨?_,by omega⟩
  by_cases p : (pins ℋ Y ∩ C).Nonempty
  · obtain ⟨x,m⟩ := p
    obtain ⟨i,j⟩ := mem_inter.mp m
    exact ⟨x,j,(mem_pins.mp i).1⟩
  rw [not_nonempty_iff_eq_empty.mp p,card_empty,zero_add] at a
  obtain ⟨T,m⟩ := card_pos.mp (a.symm ▸ Nat.zero_lt_one :
    0 < (I.filter fun T ↦ T ⊆ C).card)
  obtain ⟨d,k⟩ := mem_filter.mp m
  obtain ⟨x,j,b⟩ := hit T d
  exact ⟨x,k j,b⟩

#print axioms score_excludes

end Cerny153
