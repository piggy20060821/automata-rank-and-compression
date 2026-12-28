/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Difference152
public import Terminal151

/-!
# Each signed equation is a short list of ordinary tests
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151

universe uQ
variable {Q : Type uQ} {p : Q → Q} {f g : Q → ℝ} {i j t n m s h k d : ℕ}
    {I : Finset (Finset Q)} {C : Finset Q} {G : Finset Q → Q → ℝ}

variable [Fintype Q] [DecidableEq Q] {D Z : Finset Q} {L : List ℕ} {x : Q}

def pre (p : Q → Q) (C : Finset Q) (t : ℕ) := univ.filter (fun x ↦ p^[t] x ∈ C)

@[simp] theorem mem_pre : x ∈ pre p C t ↔ p^[t] x ∈ C := by simp [pre]

def sheets (p : Q → Q) (C : Finset Q) : List ℕ → ℕ → Finset (Finset Q)
  | [], t => {pre p C t}
  | i::l, t => sheets p C l t ∪ sheets p C l (i+t)

theorem sheets_card (p : Q → Q) (C : Finset Q) (L : List ℕ) (t : ℕ) :
    (sheets p C L t).card ≤ 2^L.length := by
  induction L generalizing t with
  | nil => simp [sheets]
  | cons i l ih =>
    rw [sheets,List.length_cons,pow_succ,mul_two]
    exact (card_union_le ..).trans (Nat.add_le_add (ih _) (ih _))

theorem phase_ones (p : Q → Q) (C : Finset Q) (t : ℕ) :
    phase p t (ones C) = ones (pre p C t) := by
  funext x
  simp only [phase,Function.comp_apply,ones,mem_pre]

omit [Fintype Q] in
theorem wave_succ (p : Q → Q) (C : Finset Q) (l : List ℕ) (i t : ℕ) :
    phase p t (waves p (i::l) C) =
      phase p t (waves p l C) - phase p (i+t) (waves p l C) := by
  rw [waves,cut,phase_sub,← phase_add]
  rfl

theorem sheets_cover (m : phase p t (waves p L C) x ≠ 0) :
    ∃ D ∈ sheets p C L t, x ∈ D := by
  induction L generalizing t with
  | nil =>
    refine ⟨pre p C t,by simp [sheets],?_⟩
    by_contra no
    exact m (by rw [waves,cut,phase_ones];simp [ones,no])
  | cons i l ih =>
    rw [wave_succ,Pi.sub_apply] at m
    rw [sheets]
    by_cases h : phase p t (waves p l C) x = 0
    · obtain ⟨D,c,d⟩ := ih (t:=i+t) (fun r ↦ m (by rw [h,r,sub_zero]))
      exact ⟨D,mem_union_right _ c,d⟩
    obtain ⟨D,c,d⟩ := ih h
    exact ⟨D,mem_union_left _ c,d⟩

theorem sheets_sum (h : ∀ D ∈ sheets p C L t, ∑ x ∈ Z, ones D x = 1) :
    ∑ x ∈ Z, phase p t (waves p L C) x = if L = [] then 1 else 0 := by
  induction L generalizing t with
  | nil =>
    rw [waves,cut,phase_ones,ite_eq_left rfl]
    exact h _ (by simp [sheets])
  | cons i l ih =>
    rw [sheets] at h
    rw [wave_succ,ite_eq_right (List.cons_ne_nil _ _)]
    simp only [Pi.sub_apply,sum_sub_distrib]
    rw [ih (fun D c ↦ h D (mem_union_left _ c)),ih (fun D c ↦ h D (mem_union_right _ c)),
        sub_self]

variable {A : Type*} {δ : A → Q → Q} {a : A} {S : Finset Q}

theorem seen_pre (h : Seen δ S n C) (a : A) (t : ℕ) :
    Seen δ S (n+t) (pre (δ a) C t) := by
  obtain ⟨u,c,rfl⟩ := h
  refine ⟨List.replicate t a ++ u,by simp only [List.length_append,List.length_replicate];omega,?_⟩
  ext x
  simp only [mem_pre,Cerny149.mem_inv,run_cat,Function.comp_apply,jump]

theorem seen_sheets (h : Seen δ S n C) (m : D ∈ sheets (δ a) C L t) (b : n+t+L.sum ≤ k) :
    Seen δ S k D := by
  induction L generalizing t with
  | nil =>
    rw [sheets,mem_singleton] at m
    obtain ⟨w,c,r⟩ := seen_pre h a t
    exact ⟨w,by omega,m.trans r⟩
  | cons i l ih =>
    rw [List.sum_cons] at b
    rw [sheets] at m
    exact (mem_union.mp m).elim (fun u ↦ ih u (by omega)) (fun u ↦ ih u (by omega))

#print axioms sheets_sum
#print axioms seen_sheets

end Cerny152
