/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Field179

/-!
# One bounded active mask yields exact balance for every future continuation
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

variable {Λ Y : Finset ℝ} {ρ η X C : ℝ} {g' : Q → ℝ}

variable {Y₀ : Finset Q}

def Across (δ : A → Q → Q) (b : A) (v : List A) (Y₀ : Finset Q) (m : ℕ)
    (g : Q → ℝ) :=
  ∀ y ∈ Y₀, ∀ t : List A, reading g (tap (δ b) (atCut δ (t++v) y) m) = 0

/-- The word t occurring in Across is not charged to the reserve. All
short readings have been corrected together on one physical support. -/
theorem Reserve.field_pack (s : Reserve δ v p f Y₀ H T ε X η)
    (sc : TransitiveAction δ) (lw : w.length ≤ H)
    (lm : m ≤ Fintype.card Q) (cap : (2*K+5)*Fintype.card Q ≤ H)
    (freq : ∀ y ∈ Y₀, Frequencies δ b K v y)
    (r : Precision d {-1,0,1} ρ) (px : 0 < X) (pay : 2^(K+1)*η ≤ ρ*X)
    (small : (field δ b v Y₀ m ∩ out δ w).card ≤ d)
    (hit : i ∈ field δ b v Y₀ m ∩ out δ w) :
    ∃ g, Packed δ (field δ b v Y₀ m ∩ out δ w) i H g ∧ Across δ b v Y₀ m g := by
  have a : η ≤ ρ*X := (le_mul_of_one_le_left s.pos.le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : (1:ℝ) ≤ 2^(K+1))).trans pay
  obtain ⟨g,pack,eq⟩ := s.packing sc lw hit inter_subset_right small r px a
  refine ⟨g,pack,fun y hy ↦ all_taps _ _ _ ?_⟩
  intro t lt
  apply eq _ (fun z _ ↦ tap_ternary _ _ _ _ _ _)
  · intro z mz no
    exact field_outside (fun hz ↦ no (mem_inter.mpr ⟨hz,mz⟩)) hy t
  exact fun u lu ↦ (s.tap_quiet hy cap (freq _ hy) lm lt u lu).trans pay

theorem Across.hit (h : Across δ b v Y₀ m g) (pack : Packed δ S i H g)
    (hy : y ∈ Y₀) (yes : run δ (t++v) ((δ b)^[m] i) = y) :
    ∃ j ∈ S, 0 < g j ∧ run δ (t++v) ((δ b)^[m] (ret (δ b) j)) = y := by
  let D := atCut δ (t++v) y
  let P (j : Q) := g j * D ((δ b)^[m] (ret (δ b) j))
  let N (j : Q) := g j * D ((δ b)^[m] j)
  have q := h y hy t
  simp only [reading,tap,mul_sub,sum_sub_distrib] at q
  have eq : (∑ j, P j) = ∑ j, N j := sub_eq_zero.mp q
  have low : 1 ≤ ∑ j, N j := by
    have one : N i = 1 := by simp [N,D,atCut,yes,pack.mark]
    rw [← one]
    apply single_le_sum (s := univ) _ (mem_univ _)
    intro z _
    exact mul_nonneg (pack.nn z) (by unfold D atCut; split <;> norm_num)
  by_contra! fail
  have zero : (∑ j, P j) = 0 := by
    apply sum_eq_zero
    intro z _
    by_cases active : z ∈ S
    · by_cases good : 0 < g z
      · simp [P,D,atCut,fail z active good]
      simp [P,le_antisymm (le_of_not_gt good) (pack.nn z)]
    simp [P,pack.supp z active]
  linarith only [eq,low,zero]

/-- If a nonzero marked input enters a reading missed by the entire cyclic
part, its layer has more than d active physical inputs on every tested image. -/
theorem Reserve.many_inputs (s : Reserve δ v p f Y₀ H T ε X η)
    (sc : TransitiveAction δ) (lw : w.length ≤ H)
    (lm : m ≤ Fintype.card Q) (cap : (2*K+5)*Fintype.card Q ≤ H)
    (freq : ∀ y ∈ Y₀, Frequencies δ b K v y)
    (r : Precision d {-1,0,1} ρ) (px : 0 < X) (pay : 2^(K+1)*η ≤ ρ*X)
    (hit : i ∈ out δ w) (hy : y ∈ Y₀) (yes : run δ (t++v) ((δ b)^[m] i) = y)
    (dark : ∀ z ∈ periodicPts (δ b), run δ (t++v) z ≠ y) :
    d < (field δ b v Y₀ m ∩ out δ w).card := by
  have no (z : Q) : run δ (t++v) ((δ b)^[m] (ret (δ b) z)) ≠ y := by
    rw [ret_comm]
    exact dark _ (ret_periodic _ _)
  have hi : i ∈ field δ b v Y₀ m := by
    refine mem_filter.mpr ⟨mem_univ _,y,hy,t,?_⟩
    simp [tap,atCut,no i,yes]
  by_contra! small
  obtain ⟨g,pack,h⟩ := s.field_pack sc lw lm cap freq r px pay small (mem_inter.mpr ⟨hi,hit⟩)
  obtain ⟨j,_,_,hj⟩ := h.hit pack hy yes
  exact no _ hj

#print axioms Reserve.field_pack
#print axioms Across.hit
#print axioms Reserve.many_inputs

end Cerny179.Priced
