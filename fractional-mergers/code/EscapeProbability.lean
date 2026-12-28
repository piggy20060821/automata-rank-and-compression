/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import SparsePaths

/-!
# For every short input two trajectories can be kept out of the test set
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Binary

open Finset Cerny104 Cerny105
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {p : ℝ} {j : ℕ}

def hit (S A : Finset V) : Prop := ¬ ∀ y ∈ S, y ∉ A

omit [Fintype V] in
theorem hit_local (S : Finset V) : Uses S (hit S) := by
  intro x hx A
  have h : (∀ y ∈ S, y ∉ insert x A) ↔ (∀ y ∈ S, y ∉ A) := by
    exact forall_congr' fun y ↦ forall_congr' fun hy ↦ by
      have ne : y ≠ x := by rintro rfl; contradiction
      simp [ne]
  simp only [hit,h]

theorem all_hit (hp : Coin p) (D : V → Finset V) (P : Finset V)
    (size : ∀ x, (D x).card ≤ j)
    (sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint (D x) (D y)) :
    average p (fun A ↦ mark (∀ x ∈ P, hit (D x) A)) ≤
      Real.exp (-(1-p)^j * P.card) := by
  rw [conjunction p P D (fun x ↦ hit (D x)) (fun x ↦ hit_local _) sep]
  have qp := sub_nonneg.mpr hp.up
  have qu : 1-p ≤ 1 := sub_le_self _ hp.nn
  have eq (x : V) : average p (fun A ↦ mark (hit (D x) A)) = 1-(1-p)^(D x).card := by
    unfold hit
    rw [complement,all_missing]
  calc
    _ ≤ ∏ _ ∈ P, Real.exp (-(1-p)^j) := by
      apply prod_le_prod₀
      · intro i _
        rw [eq]
        exact sub_nonneg.mpr (pow_le_one₀ qp qu)
      intro i _
      rw [eq]
      linarith only [pow_le_pow_of_le_one qp qu (size i),Real.add_one_le_exp (-(1-p)^j)]
    _ = _ := by rw [prod_const,← Real.exp_nat_mul,mul_comm]

/-- Upper bound for the probability of meeting every trajectory except
possibly one specified origin. Empty trajectories are allowed. -/
def tailMiss (M j : ℕ) (q : ℝ) : ℝ :=
  Real.exp (-(q^j) * ((M:ℝ)-1) / ((j:ℝ)^2+1))

theorem hit_many (hp : Coin p) (fs : List (V → V)) (x₀ : V)
    (inj : ∀ f ∈ fs, Function.Bijective f) (count : fs.length ≤ j) :
    average p (fun A ↦ mark (∀ x : V, x ≠ x₀ → ∃ f ∈ fs, f x ∈ A)) ≤
    tailMiss (Fintype.card V) j (1-p) := by
  have size (x) := (path_card fs x).trans count
  obtain ⟨P,hP,many,sep⟩ := pack_disjoint (path fs) size
    (fun y ↦ (path_degree inj y).trans count) (univ.erase x₀)
  have subset (A : Finset V) :
      mark (∀ x : V, x ≠ x₀ → ∃ f ∈ fs, f x ∈ A) ≤ mark (∀ x ∈ P, hit (path fs x) A) := by
    refine indicator_le (mark_nn _) fun good ↦ ?_
    have h : ∀ x ∈ P, hit (path fs x) A := by
      intro x hx no
      obtain ⟨f,hf,yes⟩ := good x (mem_erase.mp (hP hx)).1
      exact no _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨f,hf,rfl⟩)) yes
    unfold mark
    rw [ite_eq_left h]
  refine (avg_le hp subset).trans ((all_hit hp _ P size sep).trans ?_)
  rw [tailMiss,Real.exp_le_exp,le_div_iff₀ (by positivity),mul_assoc]
  have big : (Fintype.card V:ℝ)-1 ≤ (P.card:ℝ) * (j^2+1:ℝ) := by
    rw [card_erase_of_mem (mem_univ _),card_univ] at many
    have n : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x₀⟩
    have h : ((Fintype.card V-1:ℕ):ℝ) ≤ (P.card:ℝ) * (j^2+1:ℝ) := by exact_mod_cast many
    rwa [Nat.cast_sub n,Nat.cast_one] at h
  exact mul_le_mul_of_nonpos_left big (neg_nonpos.mpr (pow_nonneg (sub_nonneg.mpr hp.up) _))

#print axioms hit_many

end Binary
end Cerny195
