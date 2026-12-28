/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import SharpRatios

/-!
# An exact finite example with one exceptional state per letter
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

variable {Q : Type} [DecidableEq Q] [Fintype Q] {σ : Q → Q} {n k : ℕ}

/-- The letter i maps all but i to i, and moves i to a different state. -/
def exceptionMap (σ : Q → Q) (i x : Q) := if x = i then σ i else i

omit [Fintype Q] in
theorem exception_strong (σ : Q → Q) (x y : Q) :
    ∃ w, run (exceptionMap σ) w x = y := by
  by_cases h : x = y
  · exact ⟨[],h⟩
  exact ⟨[y],ite_eq_right h⟩

omit [Fintype Q] in
theorem exception_hit (σ : Q → Q) {S : Finset Q} (sp : S.Nonempty) {i : Q} (hi : i ∉ S) :
    (go (exceptionMap σ) S [i]).card = 1 := by
  have e : S.image (exceptionMap σ i) = S.image (fun _ ↦ i) :=
    image_congr fun x hx ↦ ite_eq_right (show x ≠ i from fun h ↦ hi (h ▸ hx))
  rw [go_one,e,image_const sp,card_singleton]

theorem exception_range (move : ∀ x, σ x ≠ x) (i : Q) :
    out (exceptionMap σ) [i] = {σ i,i} := by
  rw [out,go_one]
  ext y
  rw [mem_image,mem_insert,mem_singleton]
  constructor
  · rintro ⟨x,_,rfl⟩
    unfold exceptionMap
    split <;> simp
  rintro (h|h)
  · subst y
    exact ⟨i,mem_univ _,ite_eq_left rfl⟩
  subst y
  exact ⟨σ i,mem_univ _,ite_eq_right (move i)⟩

theorem exception_short (move : ∀ x, σ x ≠ x) (num : Fintype.card Q = n) (hn : 3 ≤ n) :
    Sync (exceptionMap σ) ∧ shortest (exceptionMap σ) = 2 := by
  obtain ⟨i,_⟩ := (univ : Finset Q).card_pos.mp (by rw [card_univ,num]; omega)
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show ({σ i,i}:Finset Q).card < (univ:Finset Q).card by
      rw [card_pair (move i),card_univ,num]; omega)
  have full : (out (exceptionMap σ) ([i]++[j])).card = 1 := by
    rw [out_append,exception_range move]
    exact exception_hit σ (by simp) hj
  have s : Sync (exceptionMap σ) := ⟨_,full⟩
  obtain ⟨v,hv,eq⟩ := s.short
  refine ⟨s,(shortest_le full).antisymm ?_⟩
  rw [← eq]
  match v with
  | [] =>
    simp [out,num] at hv
    omega
  | [x] => rw [exception_range move,card_pair (move x)] at hv; contradiction
  | _::_::_ => simp

theorem exception_cover (σ : Q → Q) (num : Fintype.card Q = n) (hk : 2 ≤ k) (kn : k < n) :
    cost (exceptionMap σ) k ≤ (n:ℝ)/((n-k:ℕ):ℝ) := by
  have dp : (0:ℝ) < ((n-k:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have cov : Joint (exceptionMap σ) k (fun _ : Q ↦ 1/((n-k:ℕ):ℝ)) (fun i ↦ [i]) := by
    refine (exact_size hk (by omega)).mpr ⟨fun _ ↦ by positivity,?_⟩
    intro S sk
    have h := card_sdiff_of_subset (subset_univ S)
    rw [card_univ,num,sk] at h
    have pos := card_pos.mp (by omega : 0 < S.card)
    have eq : ∑ _i ∈ univ \ S, 1/((n-k:ℕ):ℝ) = 1 := by
      rw [sum_const,nsmul_eq_mul,h]
      field_simp
    refine eq.ge.trans ?_
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ S))
      (fun _ _ _ ↦ mul_nonneg (by positivity) (ite_nonneg zero_le_one le_rfl)))
    exact sum_le_sum fun i hi ↦ by
      simp only [exception_hit σ pos (mem_sdiff.mp hi).2,↓reduceIte,mul_one,le_refl]
  apply (cost_le (feasible cov)).trans
  simp [bill,num,div_eq_mul_inv]

end Limit
end Cerny195
