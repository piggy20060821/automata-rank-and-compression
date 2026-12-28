/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Packed176

/-!
# Paying the excess rank only at optimal prefix images on a geometric price scale
-/

@[expose] public section

noncomputable section

namespace Cerny176.Traces

open Finset Cerny104 Cerny105 Cerny110 Cerny171 Cerny173 Cerny175.Requests
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S P B Z : Finset Q} {u v w : List A} {q x y : Q}
    {s t c p σ θ ε : ℝ} {a b d h k j m n l r J D L : ℕ}
    {F G : Finset (Finset Q)}

variable {K E : ℝ}

/-- The same optimality criterion works for every target rank. -/
def Priced (δ : A → Q → Q) (c : ℝ) (w : List A) : Prop :=
  ∀ v : List A, (w.length : ℝ) + c * #(out δ w) ≤ v.length + c * #(out δ v)

/-- Residual rank relative to the target r is priced at c. -/
def due (δ : A → Q → Q) (r : ℕ) (c : ℝ) (w : List A) : ℝ :=
  w.length + c * ((#(out δ w) : ℝ) - r)

theorem price_exists (δ : A → Q → Q) (c : ℝ) : ∃ w, Priced δ c w := by
  obtain ⟨w,opt⟩ := Cerny174.Events.cheapest (out δ) (fun S ↦ c * #S)
    (show (0 : ℝ) ≤ 1 from zero_le_one)
  exact ⟨w,fun u ↦ by linarith only [opt u]⟩

theorem Priced.rate (h : Priced δ c w) : Rate δ (out δ w) c := by
  intro u
  have best := h (w ++ u)
  rw [out_append,List.length_append,Nat.cast_add] at best
  rw [lost,Nat.cast_sub (go_le ..)]
  linarith only [best]

theorem Priced.base (h : Priced δ c w) (r : ℕ) :
    due δ r c w ≤ c * ((Fintype.card Q : ℝ)-r) := by
  have best := h []
  rw [show out δ [] = univ by simp [out],card_univ,List.length_nil,Nat.cast_zero] at best
  unfold due
  linarith only [best]

/-- One price rise uses only one optimal prefix at the old price. -/
theorem Priced.up (h : Priced δ c w) (low : 0 ≤ ( #(out δ v) : ℝ) - r)
    (twice : c ≤ 2*E) (pay : E * ((#(out δ v) : ℝ)-r) ≤ K) :
    due δ r c w ≤ due δ r E v + K := by
  unfold due
  linarith only [h v,pay,mul_le_mul_of_nonneg_right twice low]

/-- Mean rank cost on prices from a base p up to E. A single chosen
minimizer suffices at every price. -/
theorem geometric (lower : ∀ u, r ≤ #(out δ u)) (pp : 0 ≤ p)
    (localPay : ∀ s, 0 < s → p ≤ s → s ≤ E →
      ∃ v, Priced δ s v ∧ s * ((#(out δ v) : ℝ)-r) ≤ K)
    (J : ℕ) (pc : 0 < c) (start : p ≤ c) (stop : c ≤ E) (h : Priced δ c w) :
    due δ r c w ≤ (p + (c-p)/2^J) * ((Fintype.card Q : ℝ)-r) + J*K := by
  induction J generalizing c w with
  | zero => simpa using h.base r
  | succ J ih =>
    let t := (c+p)/2
    have pos : 0 < t := by unfold t;linarith
    have bot : p ≤ t := by unfold t;linarith
    have top : t ≤ E := by unfold t;linarith
    obtain ⟨v,good,paid⟩ := localPay t pos bot top
    have minrank : (r : ℝ) ≤ #(out δ v) := Nat.cast_le.mpr (lower _)
    have step := h.up (sub_nonneg.mpr minrank) (by unfold t;linarith : c ≤ 2*t) paid
    have ih' := ih pos bot top good
    refine step.trans ((add_le_add_left ih' _).trans (le_of_eq ?_))
    unfold t
    rw [Nat.cast_succ,pow_succ]
    ring

theorem finish_menu (possible : ∃ v, #(out δ v) ≤ r)
    (lower : ∀ u, r ≤ #(out δ u)) (pp : 0 ≤ p)
    (pd : 0 < pairs (Fintype.card Q)) (cap : p ≤ pairs (Fintype.card Q))
    (localPay : ∀ s : ℝ, 0 < s → p ≤ s → s ≤ pairs (Fintype.card Q) →
      ∃ v, Priced δ s v ∧ s * ((#(out δ v) : ℝ)-r) ≤ K)
    (room : Fintype.card Q ≤ r+2^J*b) :
    ∃ w, #(out δ w) ≤ r ∧ (w.length : ℝ) ≤
      p * ((Fintype.card Q : ℝ)-r) + (pairs (Fintype.card Q)-p)*b + J*K := by
  let D' : ℝ := pairs (Fintype.card Q)
  obtain ⟨u,hu⟩ := price_exists δ D'
  have pos : 0 < D' := Nat.cast_pos.mpr pd
  have bill := geometric lower pp localPay J pos cap le_rfl hu
  obtain ⟨w,ok,length⟩ := finish_rank possible (out δ u)
  refine ⟨u ++ w,by rw [out_append]; exact ok,?_⟩
  have start : (((u ++ w).length : ℕ) : ℝ) ≤ due δ r D' u := by
    have lift := Nat.cast_le (α := ℝ) |>.mpr length
    rw [Nat.cast_mul,Nat.cast_sub (lower _)] at lift
    rw [List.length_append,Nat.cast_add,due]
    exact add_le_add_right lift _
  have plenty : (Fintype.card Q : ℝ)-r ≤ 2^J*b := by
    have bnd : (Fintype.card Q : ℝ) ≤ r+2^J*b := by exact_mod_cast room
    linarith only [bnd]
  have charge : (D'-p)/2^J * ((Fintype.card Q : ℝ)-r) ≤ (D'-p)*b := by
    have posJ : 0 < (2:ℝ)^J := by positivity
    have paid := mul_le_mul_of_nonneg_left plenty (show 0 ≤ D'-p from sub_nonneg.mpr cap)
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ posJ).mpr (paid.trans (le_of_eq (by ring)))
  refine start.trans (bill.trans ?_)
  change _ ≤ p * ((Fintype.card Q : ℝ)-r) + (D'-p)*b + J*K
  linarith only [charge]

#print axioms finish_menu

end Cerny176.Traces
