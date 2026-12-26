/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Root156

/-!
# Choosing a price interval by the variation of independence
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Redirect

open Finset Cerny104 Cerny155.Redirect
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V W X Y Z : Finset Q} {L h t l j i c : ℕ} {u v : List A} {x : Q}

/-- Select a whole interval, in advance of constructing the common word. -/
theorem calm (a : ℕ → ℕ) {m t gap k n : ℕ}
    (small : a t ≤ n) (long : n < m*(k+1)) :
    ∃ l, t ≤ l ∧ l+gap ≤ t+m*gap ∧ a l ≤ a (l+gap)+k := by
  by_contra! no
  have many (i : ℕ) (hi : i ≤ m) : a (t+i*gap)+i*(k+1) ≤ a t := by
    induction i with
    | zero => simp
    | succ i ih =>
      have prev := ih (by omega)
      have x := Nat.mul_le_mul_right gap hi
      rw [Nat.succ_mul] at x
      have r := no (t+i*gap) (by omega) (by omega)
      rw [Nat.succ_mul,Nat.succ_mul,← add_assoc t]
      omega
  have := many m le_rfl
  omega

omit [Fintype Q] [DecidableEq Q] in
theorem opt_ex (δ : A → Q → Q) (Z : Finset Q) (t : ℕ) :
    ∃ X ⊆ Z, Free δ t X ∧ ∀ Y ⊆ Z, Free δ t Y → Y.card ≤ X.card := by
  let F := Z.powerset.filter (Free δ t)
  have e : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Free]⟩
  obtain ⟨X,m,best⟩ := exists_max_image F card ⟨∅,e⟩
  obtain ⟨a,b⟩ := mem_filter.mp m
  exact ⟨X,mem_powerset.mp a,b,fun Y d f ↦ best Y (mem_filter.mpr ⟨mem_powerset.mpr d,f⟩)⟩

omit [DecidableEq Q] in
theorem choose_band (δ : A → Q → Q) (Z : Finset Q) (l₀ : ℕ) (gap : ℕ) {m k : ℕ}
    (count : Fintype.card Q < m*(k+1)) :
    ∃ l t X, l₀ ≤ l ∧ l+gap = t ∧ t ≤ l₀+m*gap ∧ X ⊆ Z ∧ Free δ t X ∧
      ∀ Y ⊆ Z, Free δ l Y → Y.card ≤ X.card+k := by
  choose X sub f bound using opt_ex δ Z
  obtain ⟨l,b,h,e⟩ := calm (fun i ↦ (X i).card) (t:=l₀) (gap:=gap)
    (card_le_univ _) count
  exact ⟨l,l+gap,X (l+gap),b,rfl,h,sub _,f _,fun Y d y ↦ (bound l Y d y).trans e⟩

#print axioms choose_band

end Redirect

end Cerny156
