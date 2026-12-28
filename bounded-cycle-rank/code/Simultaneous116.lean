/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Transport116

/-!
# Forcing several distinct representatives in every paid image simultaneously
-/

@[expose] public section

noncomputable section

namespace Cerny116

open Finset Cerny104 Cerny105 Cerny110 Cerny114

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

/-- One suffix achieves inclusion for all prefixes, even though the member
occupying a prescribed output may depend on the prefix. An already executed
initial segment f is included in the clock. -/
theorem Covers.together (C : Covers δ x b t) (s : ℕ) (f : List A) (X : Finset Q)
    (c : s + f.length + (X.card-1)*b ≤ t) :
    ∃ u : List A, u.length ≤ X.card*b ∧
      ∀ v : List A, v.length ≤ s → go δ X (f++u) ⊆ out δ (v++f++u) := by
  induction X using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨[],by simp,fun _ _ z h ↦ by obtain ⟨_,m,_⟩ := mem_go.mp h; simp at m⟩
  | @insert y X hy ih =>
    rw [card_insert_of_notMem hy,Nat.add_sub_cancel] at c
    obtain ⟨w,cw,e,h⟩ := C (run δ f y)
    have first (v : List A) (d : v.length ≤ s) : run δ (f++w) y ∈ out δ (v++f++w) := by
      rw [run_cat,Function.comp_apply,e]
      exact h (v++f) (by rw [List.length_append]; omega)
    by_cases zero : X.card = 0
    · rw [card_eq_zero.mp zero]
      refine ⟨w,by simpa using cw,fun v d z mz ↦ ?_⟩
      obtain ⟨q,mq,rfl⟩ := mem_go.mp mz
      rw [show q = y by simpa using mq]
      exact first v d
    have less : (X.card - 1)*b + b = X.card*b := by
      rw [← Nat.succ_mul,show (X.card-1).succ = X.card by omega]
    obtain ⟨u,d,r⟩ := ih (f++w) (by rw [List.length_append]; omega)
    refine ⟨w++u,by rw [List.length_append,card_insert_of_notMem hy,Nat.succ_mul]; omega,
      fun v dv z mz ↦ ?_⟩
    rw [← List.append_assoc]
    obtain ⟨q,mq,rfl⟩ := mem_go.mp mz
    rw [← List.append_assoc]
    rcases mem_insert.mp mq with e|m
    · rw [out_append,e,run_cat,Function.comp_apply]
      exact run_mem (first v dv) _ _
    rw [List.append_assoc v f w]
    exact r v dv (run_mem m _ _)

/-- If X is hard, the same short word yields |X| disjoint actual fibres,
each meeting *all* prefix images of length at most s. -/
theorem Covers.packing (C : Covers δ x b t) (H : Hard δ X (X.card*b))
    (paid : s + (X.card-1)*b ≤ t) :
    ∃ u : List A, u.length ≤ X.card*b ∧
      (go δ X u).card = X.card ∧ ∀ v : List A, v.length ≤ s →
      ∀ y ∈ go δ X u, ∃ q ∈ out δ v, run δ u q = y := by
  obtain ⟨u,c,h⟩ := C.together s [] X (by simpa)
  refine ⟨u,c,hard_iff.mp H u c,fun v d y m ↦ ?_⟩
  have a := h v d
  rw [List.append_nil,List.nil_append,out_append] at a
  exact mem_go.mp (a m)

/-- A fixed paid image cannot have an unrepresented distant extra point.
For a whole path the same continuation is used for *all* earlier images. -/
theorem Covers.every_prefix (C : Covers δ x b t) (f : List A) (y : Q) :
    ∃ w : List A, w.length ≤ b ∧ run δ (f++w) y = x ∧
    ∀ v : List A, v.length + f.length ≤ t →
      ∃ z ∈ out δ v, run δ (f++w) z = run δ (f++w) y := by
  obtain ⟨w,c,h,a⟩ := C.after f y
  refine ⟨w,c,h,fun v d ↦ ?_⟩
  have m := a v d
  rw [List.append_assoc,out_append,← h] at m
  exact mem_go.mp m

/-- Explicit finite dichotomy for any attainable upper rank. -/
theorem alternatives (sc : TransitiveAction δ) (E : Exclude δ k l)
    (sz : 0 < Fintype.card Q) (v : List A) (t : ℕ) :
    (∃ w : List A, (out δ w).card ≤ (out δ v).card ∧
      w.length ≤ (Fintype.card Q - max (out δ v).card (Fintype.card Q/(k+2))) *
        (t+(Fintype.card Q - 1+l)) +
        (Fintype.card Q/(k+2) - (out δ v).card) * (Fintype.card Q).choose 2) ∨
      ∃ q, Covers δ q (Fintype.card Q - 1 + l) t := by
  by_cases ok : Exclude δ (k+1) (t+(Fintype.card Q - 1+l))
  · left
    have h := ok.breaks.pay sz v
    rwa [min_eq_left (Nat.div_le_self ..)] at h
  exact .inr (obstruction sc E ok)

#print axioms Covers.packing
#print axioms alternatives

end Cerny116
