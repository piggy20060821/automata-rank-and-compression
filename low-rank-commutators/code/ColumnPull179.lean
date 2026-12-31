/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PairLift179

/-!
# Finite-period extrapolation for arbitrary real column tests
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

def reading (g D : Q → ℝ) := ∑ x, g x * D x

/-- Evaluation after pushing a row is evaluation against the pulled column. -/
theorem reading_act (δ : A → Q → Q) (w : List A) (g D : Q → ℝ) :
    reading (act δ w g) D = ∑ z, g z * D (run δ w z) := by
  unfold reading
  simp only [act_apply, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single_of_mem (run δ w z) (mem_univ _)]
  · simp
  intro i _ ne
  rw [ite_eq_right (Ne.symm ne),zero_mul]

def QuietRow (δ : A → Q → Q) (f : Q → ℝ) (L : ℕ) (e : ℝ) (D : Q → ℝ) :=
  ∀ u : List A, u.length ≤ L → |reading (act δ u f) D| ≤ e

def visiblePeriods (a : Q → Q) (D : Q → ℝ) :=
  (univ.filter (fun z ↦ z ∈ periodicPts a ∧ D z ≠ 0)).image (minimalPeriod a)

omit [DecidableEq Q] in
theorem visiblePeriods_card (a : Q → Q) (D : Q → ℝ) :
    (visiblePeriods a D).card ≤ (univ.filter (fun z ↦ D z ≠ 0)).card := by
  apply card_image_le.trans
  apply card_le_card
  intro z m
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.2⟩

omit [DecidableEq Q] in
theorem visiblePeriods_width (a : Q → Q) (D : Q → ℝ) :
    ∀ d ∈ visiblePeriods a D, 0 < d ∧ d ≤ Fintype.card Q := by
  intro d m
  obtain ⟨x,mx,rfl⟩ := mem_image.mp m
  exact ⟨minimalPeriod_pos_of_mem_periodicPts (mem_filter.mp mx).2.1,minimalPeriod_le_card⟩

def probe (a : Q → Q) (g D : Q → ℝ) (m : ℕ) (z : Q) (j : ℕ) :=
  g z * D (a^[m+j] (ret a z))

omit [DecidableEq Q] in
theorem probe_tracks (a : Q → Q) (g D : Q → ℝ) (m : ℕ) :
    Tracks (visiblePeriods a D) (probe a g D m) := by
  intro z
  have hp := ret_periodic a z
  by_cases yes : ∃ j, D (a^[m+j] (ret a z)) ≠ 0
  · obtain ⟨j,hj⟩ := yes
    right
    refine ⟨minimalPeriod a (ret a z),?_,?_⟩
    · have h := minimalPeriod_apply_iterate hp (m+j)
      have l := minimalPeriod_pos_of_mem_periodicPts hp
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,minimalPeriod_pos_iff_mem_periodicPts.mp
        (h.symm ▸ l),hj⟩,h⟩
    intro t
    unfold probe
    rw [Nat.add_left_comm, Nat.add_comm (minimalPeriod a (ret a z)),
      iterate_add_apply, iterate_minimalPeriod]
  left
  intro t
  have h : D (a^[m+t] (ret a z)) = 0 := by_contra fun bad ↦ yes ⟨t,bad⟩
  unfold probe
  rw [h,mul_zero]

def tap (a : Q → Q) (D : Q → ℝ) (m : ℕ) (z : Q) :=
  D (a^[m] (ret a z)) - D (a^[m] z)

theorem QuietRow.tap (h : QuietRow δ f (L+(2*K+2)*Fintype.card Q) e D)
    (few : (visiblePeriods (δ b) D).card ≤ K) (m : ℕ) (lm : m ≤ Fintype.card Q) :
    QuietRow δ f L (2^(K+1)*e) (Cerny179.Priced.tap (δ b) D m) := by
  intro u lu
  let g := act δ u f
  have bounded (j : ℕ) (lj : j ≤ (2*K+1)*Fintype.card Q) :
      |∑ z, g z * D ((δ b)^[m+j] z)| ≤ e := by
    have cost : (u++List.replicate (m+j) b).length ≤ L+(2*K+2)*Fintype.card Q := by
      rw [List.length_append,List.length_replicate]
      have eq : (2*K+2)*Fintype.card Q = (2*K+1)*Fintype.card Q + Fintype.card Q := by ring
      omega
    have q := h _ cost
    rw [act_cat,reading_act] at q
    simpa only [reps] using q
  have base := bounded 0 (Nat.zero_le _)
  have pe := (abs_nonneg _).trans base
  have q := (probe_tracks (δ b) g D m).back (x:=0) (e:=e) (visiblePeriods_width _ _) (by
    intro j low high
    rw [sub_zero]
    have term (z : Q) :
        probe (δ b) g D m z j = g z * D ((δ b)^[m+j] z) := by
      have l : Fintype.card Q ≤ m+j := by omega
      unfold probe
      rw [← Nat.sub_add_cancel l,iterate_add_apply,iterate_add_apply,ret_early]
    simp only [term]
    exact bounded j (high.trans (Nat.mul_le_mul_right _ (by omega))))
  rw [sub_zero] at q
  have upper := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.add_le_add_right few 1)) pe
  change |reading g (Cerny179.Priced.tap (δ b) D m)| ≤ _
  simp only [reading,Cerny179.Priced.tap,mul_sub,sum_sub_distrib]
  apply le_trans (abs_sub _ _)
  simp only [probe,Nat.add_zero] at q base
  linarith only [q,base,upper]

#print axioms QuietRow.tap

end Cerny179.Priced
