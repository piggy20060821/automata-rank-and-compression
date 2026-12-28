/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Activity193
public import Charge193

/-!
# Uniform tests are needed only on small supports at the current scale
-/

@[expose] public section

noncomputable section

namespace Cerny193

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Activity

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b q K l m t s g d r H M N G B J₀ T₀ : ℕ} {ρ σ ε : ℝ}

open Cerny192.Game Cerny191.Two Cerny149 Cerny150
variable {I J : Type*} [Fintype I] [Fintype J]

def TestBudget (δ : A → Q → Q) (d s : ℕ) : Prop :=
  ∀ S : Finset Q, 0 < S.card → S.card ≤ 4*(s+1)*(s^3*d) →
    ∀ t : ℕ, 0 < t → HasLaw δ S t (Fintype.card Q*t*(d*S.card))

theorem TestBudget.price (h : TestBudget δ d s) (sc : TransitiveAction δ) (z : List A)
    (ps : 0 < s) (pd : 0 < d) (lg : 64*s^14*d^4 ≤ Fintype.card Q) :
    ShrinkBudget δ (out δ z).card s 10247 := by
  intro F pk ks light
  let n := Fintype.card Q
  let k := F.card
  let G := s^3*d
  let T := n*k/G+1
  let U := 128*k^2*(k+1)*G
  let C := n*U*(d*(4*(k+1)*G))
  obtain ⟨pg,room,toll,_,_,_⟩ := parameters ps pd pk ks lg
  have allowed : k ≤ 4*(s+1)*G :=
    (show k ≤ 4*(s+1) by dsimp [k]; omega).trans (Nat.le_mul_of_pos_right _ pg)
  have second (Y : Finset Q) (py : 0 < Y.card) (sm : Y.card ≤ 4*(k+1)*G) :
      HasLaw δ Y U C := by
    have lim := sm.trans (Nat.mul_le_mul_right G
      (Nat.mul_le_mul_left 4 (Nat.succ_le_succ ks)))
    have pu : 0 < U := by unfold U k; positivity
    exact (h Y py lim U pu).mono (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sm))
  obtain ⟨u,fee,drop⟩ := shrink sc z rfl pk light pg room toll
    (h F pk allowed T (Nat.succ_pos _)) second
  exact ⟨u,(Nat.mul_le_mul_left _ fee).trans (bill ps pd pk ks lg),drop⟩

theorem TestBudget.rank (h : TestBudget δ d s) (sc : TransitiveAction δ) (z : List A)
    (ps : 0 < s) (pd : 0 < d) (lg : 64*s^14*d^4 ≤ Fintype.card Q) :
    ∃ w, (out δ w).card ≤ (out δ z).card ∧
      s*w.length ≤ 20495*(Fintype.card Q)^3 := by
  obtain ⟨_,_,_,_,_,sn⟩ := parameters ps pd ps le_rfl lg
  exact (h.price sc z ps pd lg).finish sn

#print axioms TestBudget.price
#print axioms TestBudget.rank

end Activity

end Cerny193
