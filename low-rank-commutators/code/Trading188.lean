/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import AllGain188
public import Operator187

/-!
# Speedup for short chains and bounded-rank commutators
-/

@[expose] public section

noncomputable section

namespace Cerny188

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny167 Cerny169
open Cerny173.Scale Cerny174.Events Cerny177.Short Cerny180.Thin
open scoped Classical
open Cerny177 Cerny177.Quiet Cerny187.Low Cerny188.Join Cerny180.Bridge Cerny176.Design

namespace Rates

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {p z : List A} {a b d h k m n H K L U V W J B C R T : ℕ}
variable {e : ℕ}

theorem chain {u v : List A} (h : Relation.EqvGen (Step δ k H) u v) :
    Cover δ (Step δ k H) (out δ u) (out δ v) ∧
    Cover δ (Step δ k H) (out δ v) (out δ u) := by
  induction h with
  | rel _ _ edge =>
    exact ⟨.edge edge,.edge ⟨by rw [max_comm];exact edge.1,Cerny187.Low.flip edge.2⟩⟩
  | refl => exact ⟨.sub (Subset.refl _),.sub (Subset.refl _)⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ij jk => exact ⟨ij.1.trans jk.1,jk.2.trans ij.2⟩

theorem all_out (sc : TransitiveAction δ) (tr : Trades δ k H) :
    Cover δ (Step δ k H) univ (out δ z) := by
  apply full_of_input
  intro c _
  apply full_of_letters sc
  intro a
  obtain ⟨b,h⟩ := tr c a
  refine (chain h).1.trans (.sub ?_)
  change out δ ([b] ++ [c]) ⊆ _
  rw [out_append]
  exact go_mono δ (subset_univ _) _

theorem local_trades (tr : Trades δ k H) : Regions k H Q A δ z := by
  intro S cl sc
  refine ⟨z,le_rfl,[],Nat.zero_le _,?_⟩
  rw [show out (localAction cl) [] = univ by simp [out]]
  exact all_out (local_sc cl sc) (restrictTrades cl tr)

theorem operator (nq : n = Fintype.card Q)
    (br : BoundedBracket k Q A δ z) (ep : 20 ≤ e) (sn : 2^e ≤ n)
    (upper : n ≤ 2^(2^e:ℕ)) (dhi : k + 1 ≤ 2^e)
    (room : (2^e)^2*(2^(2500*e^2)*(n+(2*n+2)+1)) ≤ n^2) :
    ∃ u : List A, (out δ u).card ≤ (out δ z).card ∧ 2^e*u.length ≤ n^3 := by
  apply regional nq _ ep sn upper dhi room
  apply local_trades
  intro a b
  refine ⟨b,.rel _ _ ⟨by simp,by_rank.mpr ?_⟩⟩
  have aux := br a b
  rw [← Cerny187.Low.cat,← Cerny187.Low.cat] at aux
  exact aux

#print axioms all_out
#print axioms operator

end Rates

end Cerny188
