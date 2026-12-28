/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Trace192
public import Descent192

/-!
# Counting the number of blocks before a preimage has zero weight
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Many

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b q K l m t : ℕ} {ρ σ ε : ℝ}

open Cerny192.Game Cerny191.Two
variable {I J : Type*} [Fintype I] [Fintype J]

open Light
variable {P : Protocol δ q L I J} {π : I → ℝ} {N B M d Z : ℕ} {V : ℕ → List A}

/-- A coordinate bound on the averaged starting rows. -/
def Spread (P : Protocol δ q L I J) (π : I → ℝ) (N B : ℕ) : Prop :=
  ∀ (S : Finset Q) (i : I),
    (step P.T)^[N] (freq P.R S) i ≤ (B+1:ℝ) * test S (origin P.R π)

theorem Steady.mark (st : Steady P π) (tr : Trace δ F (origin P.R π) (N*L) V)
    (cap : Spread P π N B) (pos : 0 < K) (pay : 2*q*(B+1)*M ≤ K)
    (small : (Fintype.card Q:ℝ)*test F (origin P.R π) ≤ M) (j : ℕ)
    (drop : level δ F (origin P.R π) V (j+1) < level δ F (origin P.R π) V j) :
    ∃ s ∈ prices P.R π K,
      level δ F (origin P.R π) V (j+1) ≤ s ∧
        s - level δ F (origin P.R π) V j ≤
        level δ F (origin P.R π) V j - level δ F (origin P.R π) V (j+1) := by
  have bound := (mul_le_mul_of_nonneg_left (tr.first j)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card Q))).trans small
  obtain ⟨u,hu,grid,fee⟩ := st.near bound pos pay (cap _) drop
    (fun _ cost ↦ tr.next j cost)
  exact ⟨_,prices_mem π grid,tr.next j hu,fee⟩

theorem Steady.budget [Nonempty Q] (st : Steady P π) (sc : TransitiveAction δ)
    (tr : Trace δ F (origin P.R π) (N*L) V) (cap : Spread P π N B)
    (time : 1 ≤ N) (pos : 0 < K) (pay : 2*q*(B+1)*M ≤ K)
    (small : (Fintype.card Q:ℝ)*test F (origin P.R π) ≤ M)
    (light : (out δ z).card * test F (origin P.R π) < 1)
    (long : (d+1)*(Fintype.card Q*d+1)^Fintype.card I < 2^d)
    (hot : ∀ j < Z, 0 < level δ F (origin P.R π) V j) :
    Z < ((K+1)^q+1)*d := by
  have enough : L ≤ N*L := Nat.le_mul_of_pos_left L time
  have drop (j) (hj : j < Z) := st.trace_step sc enough tr light j (hot j hj)
  have bound (j : ℕ) (_ : j ≤ Z) (i) :
      digits P.R (pre δ (V j) F) i ≤ Fintype.card Q := card_le_univ _
  have e := descent_count (prices P.R π K) (coeff P.R π)
    (fun j ↦ digits P.R (pre δ (V j) F)) (level δ F (origin P.R π) V)
    bound (fun _ _ ↦ origin_count ..) drop
    (fun j hj ↦ st.mark tr cap pos pay small j (drop j hj)) long
  refine e.trans_le (Nat.mul_le_mul_right d (Nat.add_le_add_right ?_ 1))
  exact (prices_card ..).trans (Nat.pow_le_pow_right (by omega) P.count)

#print axioms Steady.budget

end Many

end Cerny192
