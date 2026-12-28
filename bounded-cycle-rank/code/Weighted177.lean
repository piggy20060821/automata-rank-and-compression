/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Payment177
public import Account177

/-!
# Simultaneously quiet columns, with displacement measured from each column itself
-/

@[expose] public section

noncomputable section

namespace Cerny177

open Finset Cerny104 Cerny105 Cerny123 Cerny149 Cerny174.Events Cerny175.Grid Cerny176.Design
open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D : ℝ} {f g : Q → ℝ}

namespace Quiet

theorem mixture_bill (h : Menu δ ρ f S π)
    (pay : Pays δ P p τ γ f L) (guard : Hard δ P γ) (physical : P = out δ p)
    (tp : 0 < τ) (sl : 0 ≤ s) (np : 0 < (Fintype.card Q:ℝ))
    (gp : 0 ≤ γ) (rl : 0 ≤ ρ) (ru : ρ ≤ 1)
    (hl : 1 ≤ B*(1-ρ)) (bp : 0 ≤ B)
    (ep : 0 < ε) (small : ε ≤ τ) (floor : 16*k ≤ s*τ)
    (bill : 8*(Fintype.card Q:ℝ)*τ*k ≤ ε^2) (w : List A) :
    let g := mix δ ρ f S π P s
    weight S π (s/2)*loss δ P τ g (w++p) +
        ((P.filter (Bad δ ρ ε τ f g (w++p))).card:ℝ)*k ≤
      (1+∑ u ∈ S,π u)*(L+4*γ*w.length)+4*γ*B+
        s*(2*(γ*p.length + γ*w.length)) := by
  intro g
  have low : go δ P (w++p) ⊆ P := by
    rw [go_append,physical]
    exact go_sub ..
  have base := (indicator tp low).trans (mul_le_mul_of_nonneg_left (hard_anchor guard p w)
    (by norm_num : (0:ℝ) ≤ 2))
  exact (h.charge P (w++p) tp sl np rl ru ep small floor bill).trans
    (add_le_add (h.budget pay tp gp rl ru hl bp w) (mul_le_mul_of_nonneg_left base sl))

/-- The deterministic suffix, the design input and the centre are shared
by all good columns. There is no rank, connectivity or alphabet bound. -/
theorem weighted (guard : Hard δ (out δ p) γ)
    (np : 0 < (Fintype.card Q:ℝ)) (tp : 0 < τ) (sl : 0 ≤ s) (gp : 0 ≤ γ)
    (rl : 0 ≤ ρ) (ru : ρ ≤ 1) (hl : 1 ≤ B*(1-ρ)) (bp : 0 ≤ B)
    (ep : 0 < ε) (small : ε ≤ τ) (floor : 16*k ≤ s*τ)
    (bill : 8*(Fintype.card Q:ℝ)*τ*k ≤ ε^2) (dp : 0 < D) :
    ∃ f g w, 0 ≤ f ∧ mass f = (out δ p).card ∧ 0 ≤ g ∧ mass g = (out δ p).card ∧
      (((out δ p).filter (Bad δ ρ ε τ f g (w++p))).card:ℝ)*k ≤
        2*D+4*γ*B+2*s*γ*p.length := by
  let P := out δ p
  let V := value δ P p τ γ
  obtain ⟨f,nn,mf,hf⟩ := near δ P p gp dp τ
  obtain ⟨S,π,h⟩ := menu δ ρ f (Nat.cast_pos.mp np)
  let g := mix δ ρ f S π P s
  have ng : 0 ≤ g := h.mix_nn P sl rl ru nn
  have mg : mass g = P.card := h.mix_mass sl mf
  obtain ⟨W,hg,w,ew⟩ := best δ P p τ gp g
  have le : V ≤ W := value_le tp ng mg hg
  have low : 0 ≤ W := hg.pos tp
  have t := mixture_bill h hf guard rfl tp sl np gp rl ru hl bp ep small floor bill w
  dsimp only at t
  change weight S π (s/2)*loss δ P τ g (w++p) + _ ≤
    (1+∑ u ∈ S,π u)*(V + D+4*γ*w.length)+_+_ at t
  rw [ew,weight] at t
  have a := mul_le_mul_of_nonneg_left le
    (show 0 ≤ 1+∑ u ∈ S,π u from add_nonneg zero_le_one (sum_nonneg h.nn))
  change ∃ f g w, 0 ≤ f ∧ mass f = P.card ∧ 0 ≤ g ∧ mass g = P.card ∧ _
  refine ⟨f,g,w,nn,mf,ng,mg,?_⟩
  change ((P.filter (Bad δ ρ ε τ f g (w++p))).card:ℝ)*k ≤ _
  linarith only [t,a,mul_nonneg sl low,mul_le_of_le_one_left dp.le h.total]

#print axioms weighted

end Quiet

end Cerny177
