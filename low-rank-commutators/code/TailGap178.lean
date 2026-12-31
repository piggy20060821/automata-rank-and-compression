/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import OneWave177

/-!
# One final difference on an arbitrary image under a power
-/

@[expose] public section

noncomputable section

namespace Cerny177.Waves

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w t : List A} {b : A} {y z p q : Q} {f : Q → ℝ} {h : Q → Q} {P : Finset ℕ}
    {r e x β : ℝ} {L : ℕ}

open Function

/-- All points on which the comparison changes have the same direction of change. -/
def Aligned (δ : A → Q → Q) (b : A) (t v : List A) (y : Q) :=
  ∀ i j, ¬ (run δ (t++v) i = y ↔ run δ (t++v) (ret (δ b) i) = y) →
    ¬ (run δ (t++v) j = y ↔ run δ (t++v) (ret (δ b) j) = y) →
    (run δ (t++v) i = y ↔ run δ (t++v) j = y)

theorem layer_mem (δ : A → Q → Q) (b : A) (h : ℕ) (z : Q) :
    z ∈ out δ (List.replicate h b) ↔ ∃ i, (δ b)^[h] i = z := by
  simp only [out,mem_go,mem_univ,true_and,reps]

theorem layer_inj (δ : A → Q → Q) (b : A) (h : ℕ)
    (step : (out δ (List.replicate h b)).card ≤ (out δ (List.replicate (h+1) b)).card+1) :
    ∀ i j, (∀ z, (δ b)^[h] (δ b z) ≠ (δ b)^[h] i) →
      (∀ z, (δ b)^[h] (δ b z) ≠ (δ b)^[h] j) → (δ b)^[h] i = (δ b)^[h] j := by
  let S := out δ (List.replicate h b)
  let T := out δ (List.replicate (h+1) b)
  have sub : T ⊆ S := by
    intro z hz
    obtain ⟨a,ha⟩ := (layer_mem δ b (h+1) z).mp hz
    exact (layer_mem δ b h z).mpr ⟨δ b a,by rwa [iterate_succ_apply] at ha⟩
  have bound : (S \ T).card ≤ 1 := by
    rw [card_sdiff_of_subset sub]
    unfold S T
    omega
  have mem (i : Q) (hi : ∀ z, (δ b)^[h] (δ b z) ≠ (δ b)^[h] i) :
      (δ b)^[h] i ∈ S \ T := by
    refine mem_sdiff.mpr ⟨(layer_mem δ b h _).mpr ⟨i,rfl⟩,fun ht ↦ ?_⟩
    obtain ⟨p,hp⟩ := (layer_mem δ b (h+1) _).mp ht
    exact hi p (by rwa [iterate_succ_apply] at hp)
  exact fun i j a b ↦ card_le_one.mp bound _ (mem i a) _ (mem j b)

omit [DecidableEq Q] in
theorem tail_last (g : Q → Q) (C : Q → Prop) (h : ℕ)
    (some_diff : ∃ z, ¬ (C (g^[h] z) ↔ C (ret g (g^[h] z)))) :
    ∃ j : ℕ, h ≤ j ∧ j ≤ Fintype.card Q ∧
      (∃ z, ¬ (C (g^[j] z) ↔ C (g^[j] (ret g z)))) ∧
      ∀ z, C (g^[j] (g z)) ↔ C (g^[j] (ret g (g z))) := by
  have first : ∃ z, ¬ (C (g^[h] z) ↔ C (g^[h] (ret g z))) := by
    simpa only [ret_comm] using some_diff
  obtain ⟨a,_,yes,same⟩ := last_diff g (fun x ↦ C (g^[h] x)) first
  refine ⟨h+a,by omega,?_,by simpa only [iterate_add_apply] using yes,
    by simpa only [iterate_add_apply] using same⟩
  by_contra! over
  obtain ⟨i,hi⟩ := yes
  have now : g^[h+a] (ret g i) = g^[h+a] i := by
    rw [← Nat.sub_add_cancel over.le, iterate_add_apply, ret_early, iterate_add_apply]
  rw [iterate_add_apply,iterate_add_apply] at now
  exact hi (by rw [now])

theorem layer_aligned (h j : ℕ)
    (step : (out δ (List.replicate h b)).card ≤ (out δ (List.replicate (h+1) b)).card+1)
    (le : h ≤ j) (c : Gap δ b (List.replicate j b ++ t) v y) :
    Aligned δ b (List.replicate j b ++ t) v y := by
  let C (z : Q) := run δ (t++v) z = y
  let g := δ b
  have simp_at (z : Q) :
      (run δ ((List.replicate j b ++ t) ++ v) z = y) ↔ C (g^[j] z) := by
    rw [List.append_assoc,run_cat,comp_apply,reps]
  have miss (i : Q) (hi : ¬(C (g^[j] i) ↔ C (g^[j] (ret g i)))) (z : Q) :
      g^[h] (g z) ≠ g^[h] i := by
    intro eq
    have e : g^[j] (g z) = g^[j] i := by
      rw [← Nat.sub_add_cancel le,iterate_add_apply,iterate_add_apply,eq]
    have a := c.same z
    rw [simp_at,simp_at] at a
    change C (g^[j] (g z)) ↔ C (g^[j] (ret g (g z))) at a
    rw [ret_comm,e] at a
    exact hi (by rwa [ret_comm])
  unfold Aligned
  simp only [simp_at]
  intro i k ai ak
  have eq : g^[h] i = g^[h] k := layer_inj δ b h step i k (miss i ai) (miss k ak)
  rw [← Nat.sub_add_cancel le,iterate_add_apply,iterate_add_apply,eq]

#print axioms layer_aligned

end Cerny177.Waves
