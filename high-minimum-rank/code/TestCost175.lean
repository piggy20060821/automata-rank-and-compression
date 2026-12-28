/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ReadCut175

/-!
# An arbitrary-prefix exit bound in the original alphabet
-/

@[expose] public section

noncomputable section

namespace Cerny175

open Finset Module Cerny104 Cerny105 Cerny105.Rows Cerny110
open scoped Classical
universe u
variable {Q : Type u} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P S T U V I J C D : Finset Q} {p q w v z : List A} {x y : Q}
    {i j k b d m n r t : ℕ} {F : Set (Finset Q)} {f g : Q → ℚ}

theorem Holds.far (h : Holds δ p t) (l : w.length + b ≤ t)
    (I J : Finset Q) (x : Q) (hx : x ∈ go δ I (p ++ w))
    (y : Q) (hy : y ∈ go δ J (p ++ w)) (ne : x ≠ y) : ¬ MeetBy δ b x y := by
  rintro ⟨v,c,e⟩
  have a := go_sub δ I (p++w) hx
  have a' := go_sub δ J (p++w) hy
  rw [out_append] at a a'
  have same := h (show (w++v).length ≤ t by rw [List.length_append]; omega)
  rw [go_append] at same
  exact ne (go_inj ((go_le δ (out δ p) w).trans same.ge) a a' e)

theorem Holds.zero (h : Holds δ p t) (hf : Invariant δ F) (he : ExactOne F C)
    (hs : Reads δ C b f) (l : i + b ≤ t) : reach δ F p i ≤ LinearMap.ker (readout f) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨I,hi,J,hj,w,len,rfl⟩
  change readout f (trace δ p I J w) = 0
  rw [trace_cost (h (show w.length ≤ t by omega))]
  exact hs.cancel he (hf hi _) (hf hj _) (h.far (by omega) _ _)

def Escape (δ : A → Q → Q) (F : Set (Finset Q)) (p : List A) (f : Q → ℚ) : Prop :=
  ∃ I ∈ F, ∃ J ∈ F, ∃ w, readout f (trace δ p I J w) ≠ 0

theorem not_holds (hf : Invariant δ F) (he : ExactOne F C) (hs : Reads δ C b f)
    (esc : Escape δ F p f)
    (cost : finrank ℚ (cuts δ F []) ≤ finrank ℚ (cuts δ F p) + i) :
    ¬ Holds δ p (i + max b 1) := by
  intro h
  obtain ⟨I,hi,J,hj,w,ne⟩ := esc
  have hit := exhaustion hf (h.shorter (show i+1 ≤ i+max b 1 by omega)) cost hi hj w
  exact ne (h.zero hf he hs (show i+b ≤ i+max b 1 by omega) hit)

theorem fee_word (h : ¬ Holds δ p t) :
    ∃ w : List A, w.length ≤ t ∧ (out δ (p++w)).card < (out δ p).card := by
  by_contra! bad
  apply h
  intro w l
  have ge := bad w l
  rw [out_append] at ge
  exact (go_le ..).antisymm ge

theorem first_exit (hf : Invariant δ F) (he : ExactOne F C) (hs : Reads δ C b f)
    (esc : Escape δ F p f) :
    ∃ w : List A, w.length ≤ 2*(Fintype.card Q - (out δ p).card) + max b 1 ∧
      (out δ (p++w)).card < (out δ p).card :=
  fee_word (not_holds hf he hs esc (budget δ F p))

#print axioms first_exit

end Cerny175
