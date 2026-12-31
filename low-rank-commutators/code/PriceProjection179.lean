/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PriceFocus179
public import CyclePrice179
public import PeakLayer178

/-!
# A discrepancy on an actual image defeats every small family of merges
-/

@[expose] public section

noncomputable section

namespace Cerny179

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D T : ℝ} {f g : Q → ℝ}
open Cerny177.Waves
variable {i j z₀ : Q} {b₀ : A} {Y D₀ : Finset Q} {η X R : ℝ} {l m h k₀ d r H J K : ℕ}

namespace Priced

open Cerny178.Peak

theorem Reserve.forecast (s : Reserve δ v p f Y H T ε X η)
    (hy : y ∈ Y) (lu : u.length ≤ p.length+2*H)
    (lt : w.length ≤ 2*Fintype.card Q)
    (cap : (2*K+5)*Fintype.card Q ≤ H)
    (few : (active δ b₀ (w++v) y).card ≤ K) :
    |virtualAt δ (ret (δ b₀)) (act δ u f) (w++v) y - act δ (w++v) (act δ u f) y| ≤
      2^(K+1)*η := by
  have pay : lengthCost u+w.length+(2*(K:ℝ)+1)*Fintype.card Q ≤ T := by
    apply le_trans _ s.room
    unfold lengthCost
    have np : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨y⟩
    have a : u.length+1+w.length+(2*K+1)*Fintype.card Q ≤ p.length+10*H := by
      simp only [Nat.add_mul,one_mul] at cap ⊢
      omega
    exact_mod_cast a
  have e := (s.read y hy).virtual_price few pay
  rw [List.append_assoc,act_cat,mul_assoc] at e
  have ep := s.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,← pow_mul, Nat.mul_comm (K+1),pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  exact e.trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left pay (sq_nonneg _)).trans s.tol) (by positivity))

theorem Focus.pool (a : Focus δ w g i H X η)
    (hi : i ∈ P) (hit : i ∈ out δ w) (join : Joins δ K H (P ∩ out δ w) i) :
    ∑ j ∈ P.erase i,g j ≤ K*η := by
  refine le_trans (le_of_eq ?_) (a.menu (mem_inter.mpr ⟨hi,hit⟩) join)
  symm
  apply sum_subset (erase_subset_erase _ inter_subset_left)
  intro j hj bad
  exact a.supp j (fun live ↦ bad (mem_erase.mpr ⟨(mem_erase.mp hj).1,
    mem_inter.mpr ⟨mem_of_mem_erase hj,live⟩⟩))

theorem Reserve.project (s : Reserve δ v p f Y H T ε X η) (sc : TransitiveAction δ)
    (hy : y ∈ Y) (lt : z.length ≤ 2*Fintype.card Q)
    (cap : (2*K+5)*Fintype.card Q ≤ H)
    (few : (active δ b₀ (z++v) y).card ≤ K)
    (lw : w.length ≤ H) (hit : i ∈ out δ w)
    (hi : i ∈ changed δ b₀ z v y)
    (join : Joins δ d H (changed δ b₀ z v y ∩ out δ w) i) :
    X ≤ (2^(K+1)+(d:ℝ))*η := by
  obtain ⟨u,lu,a⟩ := s.focus sc lw hit
  have e := s.forecast hy lu lt cap few
  rw [add_mul]
  exact a.high.trans ((gap_balance a.nn hi).trans (add_le_add e (a.pool hi hit join)))

#print axioms Reserve.project

end Priced

end Cerny179
