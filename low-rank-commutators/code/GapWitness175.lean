/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import JointBill175

/-!
# A prescribed request must remain difficult on both sides of its real witness
-/

@[expose] public section

noncomputable section

namespace Cerny175.Requests

open Finset Cerny104 Cerny105 Cerny110 Cerny171 Cerny173
open scoped Classical

universe uQ uI
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S P B Z : Finset Q} {u v w : List A} {q x y : Q}
    {s t a b c d p h σ θ ε : ℝ} {k j n J D r : ℕ}
    {I : Type uI} [Fintype I] {L : I → List A → Prop} {F G C : Finset I}

omit [Fintype I] in
theorem Quote.equal_basis (hf : Quote L s c F) (hL : Local L D)
    (same : #G = #F) (suff : Suffices L F [] G) : Quote L s c G := by
  refine ⟨hf.bound,le_antisymm (hf.bound G) ?_⟩
  have pay := suff.charge hL
  rw [List.length_nil,Nat.cast_zero,zero_add,hf.tight] at pay
  rw [same]
  exact pay

omit [Fintype I] in
theorem Quote.fewer (hf : Quote L s c F) (hL : Local L D)
    (pc : 0 < c) (miss : #G < #F) :
    ∃ w, Solves L G w ∧ (w.length : ℝ) = fee L G ∧
      (w.length : ℝ) + c ≤ fee L F ∧
      ∀ u v : List A, (u.length : ℝ) + v.length < c → ¬ Solves L F (u ++ w ++ v) := by
  obtain ⟨w,hw,he⟩ := hL.find G
  have size : (#G : ℝ) + 1 ≤ #F := by exact_mod_cast miss
  have saved : (w.length : ℝ) + c ≤ fee L F := by
    linarith only [he,hf.bound G,hf.tight,mul_le_mul_of_nonneg_left size pc.le]
  refine ⟨w,hw,he,saved,fun u v lt done ↦ ?_⟩
  have paid := done.pays
  simp only [List.length_append,Nat.cast_add] at paid
  linarith only [lt,saved,paid]

omit [Fintype I] in
theorem Quote.witness (hf : Quote L s c F) (hL : Local L D)
    (pc : 0 < c) (miss : #G < #F) (i : I)
    (enough : ∀ z, Solves L G z → L i z → Solves L F z) :
    ∃ w, Solves L G w ∧ (w.length : ℝ) = fee L G ∧
      (w.length : ℝ) + c ≤ fee L F ∧
      (∀ u v : List A, (u.length : ℝ) + v.length < c → ¬ Solves L F (u ++ w ++ v)) ∧
      ∀ v : List A, (v.length : ℝ) < c → ¬ L i (w ++ v) := by
  obtain ⟨w,hw,he,hc,h⟩ := hf.fewer hL pc miss
  refine ⟨w,hw,he,hc,h,fun v lt hit ↦ ?_⟩
  have stay : Solves L G (w ++ v) :=
    fun j hj ↦ hL.persists j _ _ (hw j hj)
  exact h [] v (by simpa using lt) (enough _ stay hit)

omit [Fintype I] in
theorem Quote.erase (hf : Quote L s c F) (hL : Local L D)
    (pc : 0 < c) {i : I} (hi : i ∈ F) :
    ∃ w, Solves L (F.erase i) w ∧ (w.length : ℝ) = fee L (F.erase i) ∧
      (w.length : ℝ) + c ≤ fee L F ∧
      (∀ u v : List A, (u.length : ℝ) + v.length < c → ¬ Solves L F (u ++ w ++ v)) ∧
      ∀ v : List A, (v.length : ℝ) < c → ¬ L i (w ++ v) := by
  apply hf.witness hL pc (card_erase_lt_of_mem hi) i
  intro z done hit j hj
  by_cases eq : j = i
  · exact eq.symm ▸ hit
  · exact done j (mem_erase.mpr ⟨eq,hj⟩)

#print axioms Quote.equal_basis
#print axioms Quote.witness
#print axioms Quote.erase

end Cerny175.Requests
