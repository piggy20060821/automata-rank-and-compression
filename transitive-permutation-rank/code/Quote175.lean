/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Requests175

/-!
# Two nearby prices across an arbitrary gap of cardinalities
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

/-- A family attaining the highest ratio of true time to shifted count. -/
structure Quote (L : I → List A → Prop) (s c : ℝ) (F : Finset I) : Prop where
  bound : ∀ G, fee L G ≤ c * (s + #G)
  tight : fee L F = c * (s + #F)

theorem quote_exists (L : I → List A → Prop) (ps : 0 < s) :
    ∃ (F : Finset I) (c : ℝ), Quote L s c F := by
  let val (G : Finset I) := fee L G / (s + #G)
  have pos (G : Finset I) : 0 < s + #G := by positivity
  obtain ⟨F,_,best⟩ := exists_max_image univ val univ_nonempty
  exact ⟨F,val F,fun G ↦ (div_le_iff₀ (pos G)).mp (best G (mem_univ _)),
    (div_mul_cancel₀ _ (pos F).ne').symm⟩

omit [Fintype I] in
theorem Quote.cap (hf : Quote L s c F) (hL : Local L D) (ps : 0 < s) :
    c ≤ D := by
  apply le_of_mul_le_mul_right _ (show 0 < s + (#F : ℝ) by positivity)
  rw [← hf.tight]
  exact (hL.cap F).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left ps.le) (Nat.cast_nonneg _))

omit [Fintype I] in
theorem Quote.hard (hf : Quote L s c F) (hL : Local L D) : Hard L F c := by
  intro u G h
  linarith only [hf.tight,hf.bound G,h.charge hL]

omit [Fintype I] in
theorem Quote.wide (hf : Quote L s c F) (hg : Quote L t d G)
    (pt : 0 < t) (pc : 0 < c) (sep : 2*t ≤ s) (se : ε ≤ 1/2)
    (flat : d ≤ (1+ε)*c) : s ≤ 4*ε*#F := by
  have hit := hg.bound F
  rw [hf.tight] at hit
  have up : s + #F ≤ (1+ε) * (t + #F) := by
    apply le_of_mul_le_mul_left _ pc
    linarith only [hit.trans (mul_le_mul_of_nonneg_right flat (by positivity))]
  linarith only [up,mul_le_mul_of_nonneg_right se pt.le,sep]

variable {g : ℕ → ℝ}

theorem step (hL : Local L D) (pos : ∀ i, 0 < g i) (sep : ∀ i, 2*g (i+1) ≤ g i)
    (pa : 0 < a) (pe : 0 < ε) (se : ε ≤ 1/2)
    (first : Quote L (g j) c F) (low : a ≤ c) (cap : (D : ℝ) < (1+ε)^J * c) :
    ∃ i < j + J, j ≤ i ∧ ∃ (G : Finset I) (d : ℝ),
       Quote L (g i) d G ∧ Hard L G d ∧ a ≤ d ∧ g i ≤ 4*ε*#G ∧
       ∀ B : Finset I, fee L B ≤ (1+ε)*d*(g (i+1) + #B) := by
  induction J generalizing F c j with
  | zero =>
    rw [pow_zero, one_mul] at cap
    exact (not_lt_of_ge (first.cap hL (pos j)) cap).elim
  | succ J ih =>
    obtain ⟨C,e,next⟩ := quote_exists L (pos (j+1))
    have pc := pa.trans_le low
    by_cases flat : e ≤ (1+ε)*c
    · refine ⟨j,by omega,le_rfl,F,c,first,first.hard hL,
        low,first.wide next (pos (j+1)) pc (sep j) se flat,?_⟩
      exact fun B ↦ (next.bound B).trans (mul_le_mul_of_nonneg_right flat
        (add_nonneg (pos _).le (Nat.cast_nonneg _)))
    · have high := le_of_not_ge flat
      have la : a ≤ e :=
        low.trans ((le_mul_of_one_le_left pc.le (by linarith only [pe])).trans high)
      rw [pow_succ,mul_assoc] at cap
      obtain ⟨i,hi,ji,rest⟩ := ih next la (cap.trans_le
        (mul_le_mul_of_nonneg_left high (by positivity)))
      exact ⟨i,by omega,by omega,rest⟩

theorem select (hL : Local L D) (pos : ∀ i, 0 < g i) (sep : ∀ i, 2*g (i+1) ≤ g i)
    (pa : 0 < a) (pe : 0 < ε) (se : ε ≤ 1/2)
    (start : a * (g 0 + #F) ≤ fee L F) (cap : (D : ℝ) < (1+ε)^J * a) :
    ∃ i < J, ∃ (G : Finset I) (d : ℝ),
       Quote L (g i) d G ∧ Hard L G d ∧ a ≤ d ∧ g i ≤ 4*ε*#G ∧
       ∀ B : Finset I, fee L B ≤ (1+ε)*d*(g (i+1) + #B) := by
  obtain ⟨C,c,hc⟩ := quote_exists L (pos 0)
  have low : a ≤ c := le_of_mul_le_mul_right
    (start.trans (hc.bound F)) (add_pos_of_pos_of_nonneg (pos _) (Nat.cast_nonneg _))
  obtain ⟨i,hi,_,rest⟩ := step hL pos sep pa pe se hc low
    (cap.trans_le (mul_le_mul_of_nonneg_left low (by positivity)))
  exact ⟨i,by omega,rest⟩

#print axioms select

end Cerny175.Requests
