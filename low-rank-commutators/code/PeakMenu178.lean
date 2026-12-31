/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PeakStep178

/-!
# Collecting a fixed share of a nonnegative row with true words
-/

@[expose] public section

noncomputable section

namespace Cerny178.Peak

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ}

/-- A small list of genuine words joining each point of B to the designated i.
Different members of B can use different words. -/
def Joins (δ : A → Q → Q) (K L : ℕ) (B : Finset Q) (i : Q) :=
  ∃ S : Finset (List A), S.card ≤ K ∧ (∀ u ∈ S, u.length ≤ L) ∧
    ∀ z ∈ B, ∃ u ∈ S, run δ u z = run δ u i

omit [Fintype Q] [DecidableEq Q] in
theorem Joins.pull {D : Finset Q} (a : Joins δ K L B (run δ t i))
    (sub : ∀ z ∈ D, run δ t z ∈ B) : Joins δ K (t.length+L) D i := by
  obtain ⟨S,k,short,all⟩ := a
  refine ⟨S.image (t++·),card_image_le.trans k,?_,?_⟩
  · intro w hw
    obtain ⟨u,m,rfl⟩ := mem_image.mp hw
    rw [List.length_append]
    exact Nat.add_le_add_left (short u m) _
  intro z hz
  obtain ⟨u,m,e⟩ := all _ (sub z hz)
  exact ⟨_,mem_image_of_mem (f := (t++·)) m,by rw [run_cat,Function.comp_apply,Function.comp_apply,e]⟩

omit [Fintype Q] [DecidableEq Q] in
theorem Joins.extend (a : Joins δ K L B i) (le : L ≤ M) : Joins δ K M B i := by
  obtain ⟨S,k,short,all⟩ := a
  exact ⟨S,k,fun u m ↦ (short u m).trans le,all⟩

def shared (δ : A → Q → Q) (B : Finset Q) (i : Q) (g : Q → ℝ) (w : List A) :=
  ∑ z ∈ B.erase i, if run δ w z = run δ w i then g z else 0

theorem shared_add (nn : 0 ≤ g) (hi : i ∈ B) (δ : A → Q → Q) (w : List A) :
    g i + shared δ B i g w ≤ act δ w g (run δ w i) := by
  let F (z : Q) := if run δ w z = run δ w i then g z else 0
  have eq : F i = g i := by simp [F]
  change g i + (∑ z ∈ B.erase i, F z) ≤ ∑ z, F z
  rw [← eq,add_sum_erase B F hi]
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro z _ _
  unfold F
  split
  · exact nn z
  exact le_rfl

omit [Fintype Q] in
theorem Joins.share (a : Joins δ K L B i) (hi : i ∈ B) (nn : 0 ≤ g) :
    ∃ w : List A, w.length ≤ L ∧
      ∑ z ∈ B.erase i, g z ≤ K * shared δ B i g w := by
  obtain ⟨S,k,short,all⟩ := a
  obtain ⟨u,m,_⟩ := all i hi
  obtain ⟨w,hw,mx⟩ := exists_max_image S (shared δ B i g) ⟨u,m⟩
  have ps : 0 ≤ shared δ B i g w := sum_nonneg fun z _ ↦ by
    split
    · exact nn z
    exact le_rfl
  refine ⟨w,short w hw,?_⟩
  calc
    _ ≤ ∑ u ∈ S, shared δ B i g u := by
      unfold shared
      rw [sum_comm (s := S)]
      refine sum_le_sum fun z hz ↦ ?_
      obtain ⟨v,mv,e⟩ := all z (mem_of_mem_erase hz)
      have q := single_le_sum (s := S)
        (f := fun a ↦ if run δ a z = run δ a i then g z else 0)
        (fun a _ ↦ by split; exact nn z; exact le_rfl) mv
      rw [ite_eq_left e] at q
      exact q
    _ ≤ ∑ _u ∈ S, shared δ B i g w := sum_le_sum mx
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k) ps

#print axioms Joins.share

end Cerny178.Peak
