/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Intervals104
public import Mathlib.Data.Fintype.Prod

/-!
# A monotone deletion algorithm on n cubed triples from the transition table
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset

namespace Test

variable {Q A : Type*} [DecidableEq Q] [Fintype Q] [Fintype A]
variable {δ : A → Q → Q} {h : ℕ}

set_option synthInstance.maxSize 512
def prune (δ : A → Q → Q) (C : Finset (Q × Q × Q)) :=
  C.filter fun t ↦
    (t.1 = t.2.1 → t.2.2 = t.1) ∧
    (∀ b : Q, (t.1,b,t.2.2) ∈ C ∨ (b,t.2.1,t.2.2) ∈ C) ∧
    (∀ (a : A) (x y : Q), δ a x = t.1 → δ a y = t.2.1 →
      ∃ z : Q, (x,y,z) ∈ C ∧ δ a z = t.2.2)

def reduce (δ : A → Q → Q) : ℕ → Finset (Q × Q × Q) → Finset (Q × Q × Q)
  | 0, C => C
  | i+1, C => reduce δ i (prune δ C)

def finalTable (δ : A → Q → Q) := reduce δ (Fintype.card Q ^ 3) univ

def result (δ : A → Q → Q) (x y : Q) : Finset Q :=
  univ.filter fun z ↦ (x,y,z) ∈ finalTable δ

def passes (δ : A → Q → Q) (h : ℕ) : Prop :=
  ∀ x y : Q, x ≠ y → h ≤ (result δ x y).card

instance (δ : A → Q → Q) (h : ℕ) : Decidable (passes δ h) := by
  unfold passes
  infer_instance

theorem stop {C : Finset (Q × Q × Q)} (e : prune δ C = C) (i : ℕ) :
    reduce δ i C = C := by
  induction i with
  | zero => rfl
  | succ i ih => rw [reduce,e,ih]

theorem stable (δ : A → Q → Q) (i : ℕ) (C : Finset (Q × Q × Q)) (lim : C.card ≤ i) :
    prune δ (reduce δ i C) = reduce δ i C := by
  induction i generalizing C with
  | zero =>
    rw [reduce]
    exact eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  | succ i ih =>
    by_cases q : prune δ C = C
    · rw [stop q, q]
    have less : (prune δ C).card < C.card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,q⟩)
    exact ih _ (by omega)

theorem final_fixed (δ : A → Q → Q) : prune δ (finalTable δ) = finalTable δ :=
  stable _ _ _ (by rw [card_univ,Fintype.card_prod,Fintype.card_prod,pow_three])

@[simp] theorem mem_result {x y z : Q} :
    z ∈ result δ x y ↔ (x,y,z) ∈ finalTable δ := by simp [result]

theorem iff_pass (δ : A → Q → Q) (h : ℕ) :
    passes δ h ↔ Intervals δ (result δ) h := by
  refine ⟨fun p ↦ ⟨?_,?_,?_,p⟩,fun i ↦ i.large⟩
  · intro x z hz
    have m : (x,x,z) ∈ prune δ (finalTable δ) := by rw [final_fixed]; exact mem_result.mp hz
    exact mem_singleton.mpr ((mem_filter.mp m).2.1 rfl)
  · intro x b y z hz
    have m : (x,y,z) ∈ prune δ (finalTable δ) := by rw [final_fixed]; exact mem_result.mp hz
    exact mem_union.mpr ((((mem_filter.mp m).2.2.1 b)).imp mem_result.mpr mem_result.mpr)
  intro a x y z hz
  have m : (δ a x,δ a y,z) ∈ prune δ (finalTable δ) := by
    rw [final_fixed]
    exact mem_result.mp hz
  obtain ⟨u,hu,v⟩ := (mem_filter.mp m).2.2.2 a x y rfl rfl
  exact mem_image.mpr ⟨u,mem_result.mpr hu,v⟩

theorem greatest {R : Q → Q → Finset Q} (I : Intervals δ R h)
    (x y : Q) : R x y ⊆ result δ x y := by
  let keep := fun C : Finset (Q × Q × Q) ↦ ∀ a b c, c ∈ R a b → (a,b,c) ∈ C
  have maintain (C : Finset (Q × Q × Q)) (good : keep C) : keep (prune δ C) := by
    intro a b c hc
    refine mem_filter.mpr ⟨good _ _ _ hc,?_,?_,?_⟩
    · change a = b → c = a
      rintro rfl
      exact mem_singleton.mp (I.diag _ hc)
    · intro q
      exact (mem_union.mp (I.link a q b hc)).imp (good _ _ _) (good _ _ _)
    intro u l r e1 e2
    change δ u l = a at e1
    change δ u r = b at e2
    rw [← e1,← e2] at hc
    obtain ⟨z,hz,p⟩ := mem_image.mp (I.move _ _ _ hc)
    exact ⟨z,good _ _ _ hz,p⟩
  have iter (i : ℕ) (C : Finset (Q × Q × Q)) (good : keep C) : keep (reduce δ i C) := by
    induction i generalizing C with
    | zero => exact good
    | succ i ih => exact ih _ (maintain C good)
  intro z hz
  exact mem_result.mpr (iter _ univ (fun _ _ _ _ ↦ mem_univ _) _ _ _ hz)

theorem characterization (δ : A → Q → Q) (h : ℕ) :
    passes δ h ↔ ∃ F : Family Q, F.Stable δ ∧ F.Gap h := by
  rw [interval_criterion]
  constructor
  · exact fun t ↦ ⟨_,(iff_pass _ _).mp t⟩
  rintro ⟨R,i⟩ x y n
  exact (i.large x y n).trans (card_le_card (greatest i x y))

theorem rank_triangle [Nonempty Q] (sync : Sync δ)
    (p : passes δ h) (hh : 3 ≤ h) (k : ℕ) (hk : k < Fintype.card Q) :
    ∃ w : List A, w.length ≤ tri (allowance (Fintype.card Q) h k) ∧
      rk δ w + k ≤ Fintype.card Q :=
  ((iff_pass _ _).mp p).rank_triangle sync hh k hk

end Test

#print axioms Test.characterization
#print axioms Test.rank_triangle

end Cerny104
