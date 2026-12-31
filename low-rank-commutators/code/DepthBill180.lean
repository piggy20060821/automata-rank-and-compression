/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import DepthLoss180

/-!
# A worst suffix with small total error at a positive rank allowance
-/

@[expose] public section

noncomputable section

namespace Cerny180

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet Cerny179.Priced
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D T : ℝ} {f g : Q → ℝ}

namespace Deep

theorem bend_bill (h : Deal δ β f S π)
    (pay : Pays δ P p τ γ f L) 
    (guard : ∀ w : List A, (P.card:ℝ) ≤ (go δ P w).card + e + γ*w.length)
    (physical : P = out δ p)
    (tp : 0 < τ) (sl : 0 ≤ s) (np : 0 < (Fintype.card Q:ℝ))
    (gp : 0 ≤ γ)
    (ep : 0 < ε) (bl : 0 ≤ β) (small : ε^2 ≤ τ^2 * β) (floor : 16*k ≤ s*τ)
    (bill : 8*(Fintype.card Q:ℝ)*τ*k ≤ ε^2) (w : List A) :
    let g := blend δ f S π P s
    weight S π (s/2)*loss δ P τ g (w++p) +
        ((P.filter (Fails δ β ε τ f g (w++p))).card:ℝ)*k ≤
      (1+∑ u ∈ S,π u)*(L+4*γ*w.length)+4*γ+
        s*(2*(e+γ*p.length + γ*w.length)) := by
  intro g
  have low : go δ P (w++p) ⊆ P := by
    rw [go_append,physical]
    exact go_sub ..
  have g0 := guard (w++p)
  rw [List.length_append,Nat.cast_add] at g0
  have base : loss δ P τ (ones P) (w++p) ≤ 2*(e+γ*p.length + γ*w.length) :=
    (indicator tp low).trans (by linarith only [g0])
  exact (h.charge P (w++p) tp sl np ep bl small floor bill).trans
    (add_le_add (h.budget pay gp w) (mul_le_mul_of_nonneg_left base sl))

/-- The deterministic suffix, the design input and the centre are shared
by all good columns. There is no rank, connectivity or alphabet bound. -/
theorem all_bills
    (guard : ∀ w : List A, ((out δ p).card:ℝ) ≤ (go δ (out δ p) w).card + e + γ*w.length)
    (np : 0 < (Fintype.card Q:ℝ)) (tp : 0 < τ) (sl : 0 ≤ s) (gp : 0 ≤ γ)
    (ep : 0 < ε) (bl : 0 ≤ β) (small : ε^2 ≤ τ^2 * β) (floor : 16*k ≤ s*τ)
    (bill : 8*(Fintype.card Q:ℝ)*τ*k ≤ ε^2) (dp : 0 < D) :
    ∃ f g w, 0 ≤ f ∧ mass f = (out δ p).card ∧ 0 ≤ g ∧ mass g = (out δ p).card ∧
      (((out δ p).filter (Fails δ β ε τ f g (w++p))).card:ℝ)*k ≤
        2*D+4*γ+2*s*(e+γ*p.length) := by
  let P := out δ p
  let V := value δ P p τ γ
  obtain ⟨f,nn,mf,hf⟩ := near δ P p gp dp τ
  obtain ⟨S,π,h⟩ := deal δ bl f (Nat.cast_pos.mp np)
  let g := blend δ f S π P s
  have ng : 0 ≤ g := h.mix_nn P sl nn
  have mg : mass g = P.card := h.mix_mass sl mf
  obtain ⟨W,hg,w,ew⟩ := best δ P p τ gp g
  have le : V ≤ W := value_le tp ng mg hg
  have low : 0 ≤ W := hg.pos tp
  have t := bend_bill h hf guard rfl tp sl np gp ep bl small floor bill w
  dsimp only at t
  change weight S π (s/2)*loss δ P τ g (w++p) + _ ≤
    (1+∑ u ∈ S,π u)*(V + D+4*γ*w.length)+_+_ at t
  rw [ew,weight] at t
  have a := mul_le_mul_of_nonneg_left le
    (show 0 ≤ 1+∑ u ∈ S,π u from add_nonneg zero_le_one (sum_nonneg h.nn))
  change ∃ f g w, 0 ≤ f ∧ mass f = P.card ∧ 0 ≤ g ∧ mass g = P.card ∧ _
  refine ⟨f,g,w,nn,mf,ng,mg,?_⟩
  change ((P.filter (Fails δ β ε τ f g (w++p))).card:ℝ)*k ≤ _
  linarith only [t,a,mul_nonneg sl low,mul_le_of_le_one_left dp.le h.total]

#print axioms all_bills

end Deep

end Cerny180
