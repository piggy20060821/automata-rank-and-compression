/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Opposite174

/-!
# Bounding clique sizes when different edges use different words
-/

@[expose] public section

noncomputable section

namespace Cerny174.Events

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny167 Cerny169
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P X R S C D : Finset Q} {x y z : Q} {p u v w : List A} {n k h j L B T e : ℕ}
    {ρ γ θ ε a b : ℝ} {I : Type*} [Fintype I] {π : I → ℝ} {W : I → List A}
    {Y : I → Finset Q}

/-- Total weight of samples intersecting the tested set. -/
def present (π : I → ℝ) (Y : I → Finset Q) (S : Finset Q) :=
  avg π fun i ↦ if (S ∩ Y i).Nonempty then 1 else 0

omit [Fintype Q] in
theorem present_le (hp : Law π) (Y : I → Finset Q) (S : Finset Q) :
    present π Y S ≤ 1 := by
  refine (hp.mono (r := fun i ↦ if (S ∩ Y i).Nonempty then 1 else 0)
    (s := fun _ ↦ 1) ?_).trans_eq (hp.constant _)
  intro i
  split <;> simp

omit [Fintype Q] in
private theorem insert_upper (X S : Finset Q) (x : Q) :
    ones X x + (if (S ∩ X).Nonempty then 1 else 0) ≤
      (if (insert x S ∩ X).Nonempty then 1 else 0) +
        ∑ y ∈ S, ones X x * ones X y := by
  have z : (insert x S ∩ X).Nonempty ↔ x ∈ X ∨ (S ∩ X).Nonempty := by
    simp [Finset.Nonempty,or_and_right,exists_or]
  simp only [z]
  by_cases h : x ∈ X
  · simp only [h,true_or,ite_true]
    by_cases ex : (S ∩ X).Nonempty
    · obtain ⟨y,hy⟩ := ex
      obtain ⟨hy₁,hy₂⟩ := mem_inter.mp hy
      have t := single_le_sum (f := fun y ↦ ones X x * ones X y)
        (fun y _ ↦ mul_nonneg (ones_nonneg X x) (ones_nonneg X y)) hy₁
      rw [ite_eq_left (show (S ∩ X).Nonempty from ⟨y,hy⟩)]
      simp only [ones,h,hy₂,ite_true,one_mul] at t ⊢
      linarith only [t]
    have t := sum_nonneg (s := S) (f := fun y ↦ ones X x * ones X y)
      (fun y _ ↦ mul_nonneg (ones_nonneg X x) (ones_nonneg X y))
    simp [ones,h,ex] at t ⊢
  simp [ones,h]

omit [Fintype Q] in
theorem insert_prob (hp : Law π) (Y : I → Finset Q) (S : Finset Q) (x : Q) :
    hit π Y x + present π Y S ≤ present π Y (insert x S) + ∑ y ∈ S, both π Y x y := by
  have t := hp.mono (fun i ↦ insert_upper (Y i) S x)
  rw [avg_add,avg_add] at t
  have eq : avg π (fun i ↦ ∑ y ∈ S, ones (Y i) x * ones (Y i) y) =
      ∑ y ∈ S, both π Y x y := by
    simp only [avg,both,mul_sum]
    rw [sum_comm]
  rw [eq] at t
  exact t

omit [Fintype Q] in
theorem Stable.joint (st : Stable δ π Y θ) (hp : Law π) (pt : 0 ≤ θ)
    (cl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → MeetBy δ T x y) :
    (∑ x ∈ C, hit π Y x) - present π Y C ≤
      ((C.card : ℝ)*(C.card-1)/2) * (θ*T) := by
  induction C using Finset.induction_on with
  | empty =>
    simp [present,hp.constant]
  | @insert x C nx ih =>
    have q := ih (fun y hy z hz ↦ cl y (mem_insert_of_mem hy) z (mem_insert_of_mem hz))
    have t := sum_le_sum (s := C) (f := fun y ↦ Events.both π Y x y)
        (g := fun _ ↦ θ * (T:ℝ)) fun y hy ↦ by
      have ne : x ≠ y := by rintro rfl; exact nx hy
      exact st.both hp pt ne (cl x (mem_insert_self ..) y (mem_insert_of_mem hy) ne)
    rw [sum_const,nsmul_eq_mul] at t
    rw [sum_insert nx,card_insert_of_notMem nx,Nat.cast_add,Nat.cast_one]
    linarith only [q,t,insert_prob hp Y C x]

omit [Fintype Q] in
/-- Equation (8). Each pair can use its own merger word. -/
theorem Stable.clique (st : Stable δ π Y θ) (hp : Law π) (pt : 0 ≤ θ)
    (lo : ∀ x ∈ C, a ≤ hit π Y x)
    (cl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → MeetBy δ T x y) :
    (C.card : ℝ) * a - 1 ≤ ((C.card : ℝ)*(C.card-1)/2) * (θ*T) := by
  have q := sum_le_sum (s := C) (f := fun _ ↦ a) (g := hit π Y) lo
  rw [sum_const,nsmul_eq_mul] at q
  exact (sub_le_sub q (present_le hp Y C)).trans (st.joint hp pt cl)

#print axioms Stable.joint
#print axioms Stable.clique

end Cerny174.Events
