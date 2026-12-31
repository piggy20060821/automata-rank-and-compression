/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ShortBand177

/-!
# Uniform statements over arbitrary classes of finite actions and supplied target words
-/

@[expose] public section

noncomputable section

namespace Cerny177.Short

open Finset Cerny104 Cerny105 Cerny110 Cerny171 Cerny173 Cerny173.Scale Cerny176.Traces
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w : List A} {c x b E : ℝ} {a i j k d h m n r K L U V W T B : ℕ}

open Cerny174.Events

-- The two levels are intentional. State and alphabet types vary independently.
set_option linter.checkUnivs false in
abbrev ClassTest :=
  (Q : Type uQ) → (A : Type uA) → [Fintype Q] → [DecidableEq Q] →
    (A → Q → Q) → List A → Prop

/-- A uniform little-o cubic conclusion on the chosen class. Targets are
specified by words and need not have minimum rank. -/
def Uniform (H : ClassTest.{uQ,uA}) : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ N : ℕ, ∀ {Q : Type uQ} {A : Type uA}
    [Fintype Q] [DecidableEq Q] [Nonempty Q] (δ : A → Q → Q) (z : List A),
    H Q A δ z → TransitiveAction δ → N ≤ Fintype.card Q →
      ∃ w, #(out δ w) ≤ #(out δ z) ∧ a*w.length < (Fintype.card Q)^3

/-- A sufficient finite exclusion. Additional class hypotheses can be
put in H, without any stronger lower-bound requirement on the target. -/
def Excludes (H : ClassTest.{uQ,uA}) (a L j : ℕ) : Prop :=
  ∀ {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (δ : A → Q → Q) (z p : List A),
    H Q A δ z → TransitiveAction δ → Slow δ a #(out δ z) → j ≤ Fintype.card Q →
    Hard δ (out δ p) ((L:ℝ)/(Fintype.card Q:ℝ)^2) →
    j*p.length ≤ (Fintype.card Q)^3 →
    Fintype.card Q ≤ 2*a*(#(out δ p)-#(out δ z)) → False

/-- Rank-price optimality protects the resulting physical image. -/
theorem priced_hard (pn : 0 < n) (pl : 0 < L)
    (pw : Priced δ ((n:ℝ)^2/L) w) :
    Hard δ (out δ w) ((L:ℝ)/(n:ℝ)^2) := by
  intro u
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr pn
  have lp : 0 < (L:ℝ) := Nat.cast_pos.mpr pl
  have rate := pw.rate u
  rw [lost,Nat.cast_sub (go_le ..)] at rate
  field_simp at rate ⊢
  linarith only [rate]

variable [Nonempty Q]

/-- Failure of the local rank jump condition supplies an actual p at the
prescribed denominator. -/
theorem hard_band (sc : TransitiveAction δ) (slow : Slow δ a r)
    (nq : n = Fintype.card Q) (pa : 0 < a) (ak : 2*a ≤ K) (kn : K ≤ n)
    (needed : (11*j+1)*4^(11*j+1) ≤ h) (hn : h ≤ n)
    (thin : 600*a*(best δ (n^3/h)-best δ (n^3/K)) ≤ n) :
    ∃ p : List A, Hard δ (out δ p) (((16*K:ℕ):ℝ)/(n:ℝ)^2) ∧
      j*p.length ≤ n^3 ∧ n ≤ 2*a*(#(out δ p)-r) := by
  have pn : 0 < n := by omega
  have pl : 0 < 16*K := by omega
  obtain ⟨p,pw⟩ := price_exists δ ((n:ℝ)^2/((16*K:ℕ):ℝ))
  exact ⟨p,priced_hard pn pl pw,
    finite_band sc slow nq pa ak kn needed hn thin (by positivity) le_rfl pw⟩

#print axioms hard_band

end Cerny177.Short
