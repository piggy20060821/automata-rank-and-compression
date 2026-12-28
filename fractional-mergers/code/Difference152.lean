/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Powers152

/-!
# Positive exponents preserve the cokernel generators
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151

universe uQ
variable {Q : Type uQ} {p : Q → Q} {f g : Q → ℝ} {i j t n m s h k d : ℕ}
    {I : Finset (Finset Q)} {C : Finset Q} {G : Finset Q → Q → ℝ}

variable {L : List ℕ} {x : Q}

def cut (p : Q → Q) : List ℕ → (Q → ℝ) → (Q → ℝ)
  | [], f => f
  | i::l, f => cut p l f - phase p i (cut p l f)

theorem phase_cut : phase p t (cut p L f) = cut p L (phase p t f) := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    rw [cut,cut,phase_sub,phase_comm (i:=t) (j:=i),ih]

theorem cut_eq_zero (h : ∀ j ≤ L.sum, f (p^[j] x) = 0) : cut p L f x = 0 := by
  induction L generalizing x with
  | nil => exact h 0 (Nat.zero_le _)
  | cons i l ih =>
    rw [List.sum_cons] at h
    have h₁ : cut p l f x = 0 := ih (fun j b ↦ h j (by omega))
    have h₂ : cut p l f (p^[i] x) = 0 := by
      apply ih
      intro j b
      rw [← Function.iterate_add_apply]
      exact h _ (by omega)
    simp only [cut,Pi.sub_apply,h₁,phase,Function.comp_apply,h₂,sub_self]

theorem cut_period (c : i ∈ L) (e : p^[i] x = x) : cut p L f x = 0 := by
  induction L generalizing x with
  | nil => simp at c
  | cons j l ih =>
    rw [cut,Pi.sub_apply,phase,Function.comp_apply]
    rcases List.mem_cons.mp c with rfl | t
    · rw [e,sub_self]
    · rw [ih t e,ih t (show p^[i] (p^[j] x) = p^[j] x by
        rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,e]),sub_self]

variable [Fintype Q] [DecidableEq Q] {A : Type*} {δ : A → Q → Q}
    {a : A} {S : Finset Q}

theorem zone_phase (h : f ∈ zone δ S) (a : A) (t : ℕ) :
    phase (δ a) t f ∈ zone δ S := by
  induction t with
  | zero => exact h
  | succ t ih => rw [phase_succ]; exact zone_shift ih a

theorem zone_cut (h : f ∈ zone δ S) (a : A) (L : List ℕ) :
    cut (δ a) L f ∈ zone δ S := by
  induction L with
  | nil => exact h
  | cons j l ih => exact Submodule.sub_mem _ ih (zone_phase ih a j)

theorem cut_class (h : f ∈ zone δ S) (a : A) (pos : ∀ j ∈ L, 0 < j) :
    f - cut (δ a) L f ∈ (key δ S a).range := by
  induction L with
  | nil => rw [cut,sub_self]; exact Submodule.zero_mem _
  | cons i l ih =>
    have p := pos i List.mem_cons_self
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
    rw [cut,sub_sub_eq_add_sub,add_sub_right_comm,phase_succ]
    apply Submodule.add_mem _ (ih (fun k t ↦ pos k (List.mem_cons_of_mem _ t)))
    exact ⟨⟨_,zone_phase (zone_cut h a l) a j⟩,rfl⟩

def waves (p : Q → Q) (L : List ℕ) (C : Finset Q) := cut p L (ones C)

theorem grid_lift (gen : zone δ S ≤ chosen (key δ S a).range I)
    (ok : ∀ C ∈ I, Seen δ S (Fintype.card Q) C) (pos : ∀ j ∈ L, 0 < j)
    (b : Fintype.card Q ≤ n) (m : f ∈ zone δ S) (o : Away δ a f) :
    f ∈ grid (δ a) I (waves (δ a) L) n := by
  apply kernel_lift gen (grid_stable b) _ m o
  intro C c
  exact ⟨_,in_grid _ _ c (Nat.zero_le _),cut_class (ok C c).zone a pos⟩

#print axioms grid_lift

end Cerny152
