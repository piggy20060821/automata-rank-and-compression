/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import LastCut179

/-!
# A separation condition for a family of sparse signed tests
-/

@[expose] public section

noncomputable section

namespace Cerny179.Priced

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

open Function

variable {D : Q → ℝ} {S U V : Finset Q} {m d : ℕ} {F : (Q → ℝ) → Prop}

def Faces (D : Q → ℝ) (U V : Finset Q) :=
  (∀ i ∈ U, 0 ≤ D i) ∧ (∀ i ∈ V, D i ≤ 0) ∧
    ((∃ i ∈ U, 1 ≤ D i) ∨ (∃ i ∈ V, D i ≤ -1))

def Separates (F : (Q → ℝ) → Prop) (S : Finset Q) (d : ℕ) :=
  ∀ U V, U ⊆ S → V ⊆ S → Disjoint U V → (U ∪ V).Nonempty →
    U.card ≤ d → V.card ≤ d → ∃ D, F D ∧ Faces D U V

theorem Faces.lift {a : Q → Q} (h : Faces D (front a S m) (back a S m))
    (support : ∀ z ∉ S, D z = 0) :
    (∀ i, 0 ≤ tap a D m i) ∧ ∃ i, 1 ≤ tap a D m i := by
  have left (i : Q) (hi : i ∈ cuts a S m) : 0 ≤ D (ret a (a^[m] i)) := by
    by_cases yes : ret a (a^[m] i) ∈ S
    · exact h.1 _ (mem_inter.mpr ⟨mem_image_of_mem _ hi,yes⟩)
    exact (support _ yes).ge
  have right (i : Q) (hi : i ∈ cuts a S m) : D (a^[m] i) ≤ 0 := by
    by_cases yes : a^[m] i ∈ S
    · exact h.2.1 _ (mem_inter.mpr ⟨mem_image_of_mem _ hi,yes⟩)
    exact (support _ yes).le
  constructor
  · intro i
    rw [tap,ret_comm,sub_nonneg]
    by_cases live : i ∈ cuts a S m
    · exact (right _ live).trans (left _ live)
    by_cases same : ret a (a^[m] i) = a^[m] i
    · rw [same]
    have dark : ¬ (ret a (a^[m] i) ∈ S ∨ a^[m] i ∈ S) :=
      fun ok ↦ live (mem_filter.mpr ⟨mem_univ _,same,ok⟩)
    rw [support _ (not_or.mp dark).1,support _ (not_or.mp dark).2]
  rcases h.2.2 with ⟨z,mz,hz⟩|⟨z,mz,hz⟩
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp mz).1
    refine ⟨i,?_⟩
    rw [tap,ret_comm]
    change 1 ≤ D (ret a (a^[m] i)) at hz
    linarith only [hz,right i hi]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp mz).1
  refine ⟨i,?_⟩
  rw [tap,ret_comm]
  linarith only [hz,left i hi]

theorem QuietRow.no_positive (h : QuietRow δ f L e D)
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (mf : β*Fintype.card Q ≤ mass f)
    (time : Fintype.card Q ≤ L) (tiny : e < β)
    (pos : ∀ i, 0 ≤ D i) (live : ∃ i, 1 ≤ D i) : False := by
  obtain ⟨i,hi⟩ := live
  obtain ⟨u,lu,large⟩ := route sc nn mf i
  have e0 := act_nonneg δ u nn
  have bound := single_le_sum (s := univ) (f := fun z ↦ act δ u f z * D z)
    (fun z _ ↦ mul_nonneg (e0 z) (pos z)) (mem_univ i)
  exact tiny.not_ge (large.trans ((le_mul_of_one_le_right (e0 i) hi).trans
    (bound.trans (abs_le.mp (h u (lu.trans time))).2)))


theorem Separates.isolate (test : Separates F S d)
    (support : ∀ D, F D → ∀ z ∉ S, D z = 0)
    (few : ∀ D, F D → (visiblePeriods (δ b) D).card ≤ K)
    (read : ∀ D, F D → QuietRow δ f (L+(2*K+2)*Fintype.card Q) e D)
    (defect : Fintype.card Q ≤ (out δ [b]).card+d)
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (mf : β*Fintype.card Q ≤ mass f)
    (time : Fintype.card Q ≤ L) (tiny : 2^(K+1)*e < β) :
    ∀ z ∈ S, z ∈ periodicPts (δ b) ∧ Alone δ b z := by
  apply cuts_zero
  intro bad
  obtain ⟨m,lm,live,sub⟩ := last_cut δ b S bad
  have size : (cuts (δ b) S m).card ≤ d := by
    apply (card_le_card sub).trans
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  obtain ⟨dis,ne,a,c⟩ := cut_ends live size
  obtain ⟨D,hd,faces⟩ := test _ _ inter_subset_right inter_subset_right dis ne a c
  obtain ⟨pos,one⟩ := faces.lift (support _ hd)
  exact ((read D hd).tap (few D hd) m lm).no_positive sc nn mf time tiny pos one

#print axioms Separates.isolate

end Cerny179.Priced
