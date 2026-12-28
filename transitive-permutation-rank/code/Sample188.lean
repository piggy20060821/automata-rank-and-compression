/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Rows188

/-!
# A finite list hits every event above one probability threshold
-/

@[expose] public section

noncomputable section

namespace Cerny188.Charts

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical

variable {Q A I J : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {P X Y S U R : Finset Q} {u v w z r p : List A}
    {L B e K M : ℕ} {ρ γ η ε θ D : ℝ} {π : I → ℝ} {W : I → List A}

variable {V : Type*} [DecidableEq V] {T : Finset V} {cuts : I → Finset V}

theorem some_le (hp : Law π) (g : I → ℝ) : ∃ i, g i ≤ avg π g := by
  have nz : (univ : Finset I).Nonempty := by
    by_contra! h
    have m := hp.2
    rw [h,sum_empty] at m
    exact zero_ne_one m
  obtain ⟨i,_,le⟩ := exists_min_image univ g nz
  exact ⟨i,(hp.constant (g i)).symm.le.trans (hp.mono fun j ↦ le j (mem_univ j))⟩

theorem one_cut (hp : Law π) (each : ∀ x ∈ T, η ≤ hit π cuts x) :
    ∃ i, ((T \ cuts i).card : ℝ) ≤ T.card * (1-η) := by
  have a : (T.card : ℝ)*η ≤ avg π (fun i ↦ ((T ∩ cuts i).card : ℝ)) := by
    rw [← sum_hit]
    simpa [nsmul_eq_mul] using sum_le_sum each
  have b (i : I) : ((T \ cuts i).card : ℝ) =
      (T.card : ℝ) - (T ∩ cuts i).card := by
    have e := card_sdiff_add_card_inter T (cuts i)
    exact eq_sub_of_add_eq (by exact_mod_cast e)
  obtain ⟨i,hi⟩ := some_le hp fun i ↦ ((T \ cuts i).card : ℝ)
  refine ⟨i,hi.trans ?_⟩
  simp only [b,avg_sub,hp.constant]
  linarith only [a]

theorem select (hp : Law π) (small : η ≤ 1) (each : ∀ x ∈ T, η ≤ hit π cuts x)
    (K : ℕ) : ∃ j : Fin K → I,
    ((T.filter fun x ↦ ∀ h, x ∉ cuts (j h)).card : ℝ) ≤ T.card * (1-η)^K := by
  induction K generalizing T with
  | zero =>
    exact ⟨Fin.elim0,by simp⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := one_cut hp each
    obtain ⟨j,hj⟩ := ih (T := T \ cuts i) (fun x hx ↦ each x (mem_sdiff.mp hx).1)
    let f : Fin (k+1) → I := Fin.cons i j
    have sub : (T.filter fun x ↦ ∀ h, x ∉ cuts (f h)) ⊆
        (T \ cuts i).filter fun x ↦ ∀ h, x ∉ cuts (j h) := by
      intro x hx
      obtain ⟨xt,hs⟩ := mem_filter.mp hx
      have b : x ∉ cuts i := by simpa only [f,Fin.cons_zero] using hs 0
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨xt,b⟩,fun h ↦ by
        simpa only [f,Fin.cons_succ] using hs h.succ⟩
    refine ⟨f,(Nat.cast_le.mpr (card_le_card sub)).trans (hj.trans ?_)⟩
    rw [pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_right hi (pow_nonneg (sub_nonneg.mpr small) k)

theorem cover (hp : Law π) (small : η ≤ 1) (each : ∀ x ∈ T, η ≤ hit π cuts x)
    (room : (T.card : ℝ) * (1-η)^K < 1) :
    ∃ j : Fin K → I, ∀ x ∈ T, ∃ h, x ∈ cuts (j h) := by
  obtain ⟨j,hj⟩ := select hp small each K
  refine ⟨j,fun x hx ↦ ?_⟩
  by_contra! h
  have a : 1 ≤ (T.filter fun y ↦ ∀ i, y ∉ cuts (j i)).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
  exact (hj.trans_lt room).not_ge (by exact_mod_cast a)

#print axioms cover

end Cerny188.Charts
