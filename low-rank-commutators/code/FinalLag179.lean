/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RentOrbit179

/-!
# The last distinction of the designated marker and the absence of an exact partner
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

omit [DecidableEq Q] in
theorem tap_shift {a : Q → Q} (k : ℕ) :
    tap a D m ∘ a^[k] = tap a D (m+k) := by
  ext z
  simp only [comp_apply,tap,← ret_comm]
  rw [← iterate_add_apply,← iterate_add_apply]

theorem signed_cut (δ : A → Q → Q) (b : A) (m : ℕ) (s : List A) (y : Q) :
    Signed (tap (δ b) (atCut δ s y) m) := by
  intro z
  unfold tap atCut
  split <;> split <;> norm_num

theorem marker_last (yes : run δ (t++v) i = y)
    (dark : ∀ z ∈ periodicPts (δ b), run δ (t++v) z ≠ y) :
    ∃ (w : List A), w.length ≤ Fintype.card Q ∧ ∃ m ≤ Fintype.card Q,
      tap (δ b) (atCut δ (w++v) y) m i ≠ 0 ∧
      ∀ j : ℕ, tap (δ b) (atCut δ (w++v) y) (m+(j+1)) i = 0 := by
  have diff : ∃ u, ¬ (run δ (u++v) i = y ↔ run δ (u++v) (ret (δ b) i) = y) :=
    ⟨t,fun h ↦ dark _ (ret_periodic _ _) (h.mp yes)⟩
  obtain ⟨w,lw,marker⟩ := short_test δ v y
    ⟨run δ t i,by rwa [run_cat,comp_apply] at yes⟩ diff
  let D := atCut δ (w++v) y
  let S := (range (Fintype.card Q+1)).filter fun j ↦ tap (δ b) D j i ≠ 0
  have start : 0 ∈ S := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    simp only [tap,iterate_zero_apply,D,atCut]
    split <;> split
    · exact (marker (iff_of_true ‹_› ‹_›)).elim
    · norm_num
    · norm_num
    exact (marker (iff_of_false ‹_› ‹_›)).elim
  let m := S.max' ⟨0,start⟩
  have h := mem_filter.mp (S.max'_mem ⟨0,start⟩)
  refine ⟨w,lw,m,Nat.le_of_lt_succ (mem_range.mp h.1),h.2,fun j ↦ ?_⟩
  by_cases lt : m+(j+1) ≤ Fintype.card Q
  · by_contra ne
    have haveMem : m+(j+1) ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),ne⟩
    have x : m+(j+1) ≤ m := S.le_max' _ haveMem
    omega
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (le_of_not_ge lt)
  rw [eq,Nat.add_comm, tap,iterate_add_apply,iterate_add_apply,ret_early,sub_self]

theorem no_partner (yes : run δ (t++v) i = y)
    (dark : ∀ z ∈ periodicPts (δ b), run δ (t++v) z ≠ y) (j : Q) :
    ∃ w : List A, w.length ≤ Fintype.card Q ∧
      tap (δ b) (atCut δ (w++v) y) 0 i + tap (δ b) (atCut δ (w++v) y) 0 j ≠ 0 := by
  by_contra! all
  let f (x : Q) : ℝ := (if x = i then 1 else 0) + (if x = j then 1 else 0)
  have eq (D : Q → ℝ) : reading f D = D i + D j := by
    simp [reading,f,add_mul,sum_add_distrib,ite_mul]
  have h : reading f (tap (δ b) (atCut δ (t++v) y) 0) = 0 := by
    refine all_taps _ _ _ ?_ _
    exact fun w lw ↦ (eq _).trans (all w lw)
  rw [eq] at h
  have hi := dark _ (ret_periodic (δ b) i)
  have hj := dark _ (ret_periodic (δ b) j)
  by_cases z : run δ (t++v) j = y <;> norm_num [tap,atCut,yes,hi,hj,z] at h

#print axioms marker_last
#print axioms no_partner

end Cerny179.Priced
