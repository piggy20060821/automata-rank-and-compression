/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import BadWords

/-!
# A finite two-sided certificate, with strong binary lower witnesses
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Binary

open Finset Cerny104 Cerny105
open scoped Classical

open Play

/-- Explicit witnesses avoid any optimization or computability assumption.
Both weights and words are quantified, and all actions use their actual alphabet. -/
def Witness (n k : ℕ) (r : ℝ) : Prop :=
  ∃ (Q I : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype I)
    (δ : Bool → Q → Q) (w : I → List Bool) (p : I → ℝ),
    Fintype.card Q = n ∧ Strong δ ∧ Joint δ k p w ∧
    0 < bill p w ∧ (∃ v, (out δ v).card = 1) ∧
    ∀ v, (out δ v).card = 1 → r * bill p w ≤ (v.length:ℝ)

def Upper (n k : ℕ) (r : ℝ) : Prop :=
  ∀ (Q A I : Type) [Fintype Q] [DecidableEq Q] [Fintype I]
    (δ : A → Q → Q) (w : I → List A) (p : I → ℝ),
    Fintype.card Q = n → Joint δ k p w →
    ∃ v, (out δ v).card = 1 ∧ (v.length:ℝ) ≤ r * bill p w

variable {s t : ℝ} {n M d L B j k : ℕ}

theorem Witness.weaken (h : Witness n k s) (le : t ≤ s) : Witness n k t := by
  obtain ⟨Q,I,f,g,u,δ,w,p,num,con,cov,pos,rs,slow⟩ := h
  exact ⟨Q,I,f,g,u,δ,w,p,num,con,cov,pos,rs,fun v hv ↦
    (mul_le_mul_of_nonneg_right le pos.le).trans (slow v hv)⟩

theorem Upper.weaken (h : Upper n k s) (le : s ≤ t) : Upper n k t := by
  intro Q A I _ _ _ δ w p num cov
  obtain ⟨v,e,c⟩ := h Q A I δ w p num cov
  exact ⟨v,e,c.trans (mul_le_mul_of_nonneg_right le (bill_nn cov.1 w))⟩

theorem outside {V : Type*} [DecidableEq V] [Fintype V] {p : ℝ} (hp : Coin p)
    (P Q : Finset V → Prop) (h : average p (fun A ↦ mark (¬P A)) ≤ 1/2)
    (g : average p (fun A ↦ mark (Q A)) < 1/2) : ∃ A, P A ∧ ¬Q A := by
  by_contra! all
  have low (A : Finset V) : 1 ≤ mark (¬ P A) + mark (Q A) := by
    by_cases y : P A
    · simp [mark,y,all A y]
    have hb := mark_nn (Q A)
    rw [show mark (¬ P A) = 1 by unfold mark; rw [ite_eq_left y]]
    linarith
  have u := avg_le hp low
  rw [avg_const,average,event_add] at u
  unfold average at g h
  linarith

def ratio (L d j : ℕ) (ρ : ℝ) : ℝ := (j+1:ℝ)*ρ * ((L:ℝ)/(L+d+3))

structure Shape (n M d L B k : ℕ) : Prop where
  order : M*L+B = n
  coprime : Nat.Coprime 2 M
  enough : M ≤ 2^d
  delay : d < L
  helpers : d+2 < B
  large : k ≤ M
  atLeast : 2 ≤ k

theorem Shape.gap {p ρ : ℝ} (sz : Shape n M d L B k) (hp : Coin p) (pr : 0 < ρ)
    (sparse : risk M L j (1-p) < 1/2)
    (dense : ∀ (V : Type) [DecidableEq V] [Fintype V] (f : V → V → V),
      Fintype.card V = M → (∀ x, Function.Bijective (f x)) →
      average p (fun A ↦ mark (¬Covers f A k ρ)) ≤ 1/2) :
    Witness n k (ratio L d j ρ) := by
  have km := sz.large
  have kk := sz.atLeast
  have dl := sz.delay
  have db := sz.helpers
  have ord := sz.order
  let _ : NeZero M := ⟨by omega⟩
  let _ : NeZero B := ⟨by omega⟩
  let _ : NeZero L := ⟨by omega⟩
  let m := modular sz.coprime sz.enough
  have szV := ZMod.card M
  have kv : k ≤ Fintype.card (ZMod M) := by rwa [szV]
  have h := dense (ZMod M) (address m L) szV (uniform_row m)
  have risk' := risk_bound (L:=L) (B:=B) (j:=j) m 0 hp
  rw [szV] at risk'
  obtain ⟨A,c,slow⟩ := outside hp (fun A ↦ Covers (address m L) A k ρ) (Short m 0 L B j)
    h (risk'.trans_lt sparse)
  have cover := lottery_cover m A 0 dl db kv (by omega) pr c
  have count : Fintype.card (Space (ZMod M) L B) = n := by
    simp [Space,ZMod.card,ord]
  have vp : 0 < Fintype.card (ZMod M) := by omega
  have size : k ≤ Fintype.card (Space (ZMod M) L B) := by
    rw [count]
    have le : M ≤ M*L := Nat.le_mul_of_pos_right M (by omega)
    omega
  have cost := lottery_cost (L:=L) m vp pr
  obtain ⟨w,hw,_⟩ := cover.reset kk size
  refine ⟨Space (ZMod M) L B,ZMod M, inferInstance,inferInstance,inferInstance,
    machine m A 0,trial m L,_,count,connected m A 0 dl (c.nonempty kv (by omega) pr 0),
    cover,?_,⟨w,hw⟩,?_⟩
  · rw [cost]
    positivity
  intro v hv
  have l : (j+1)*L ≤ v.length := by
    by_contra! bad
    exact slow ⟨v,bad,hv⟩
  rw [cost,ratio]
  calc
    _ = (j+1:ℝ)*L := by field_simp
    _ ≤ _ := by exact_mod_cast l

#print axioms Shape.gap

end Binary
end Cerny195
