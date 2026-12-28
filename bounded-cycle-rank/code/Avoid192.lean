/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Capture192

/-!
# The first zero at a controlled cost and the bound on the averaged rows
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
variable {P : Protocol δ q L I J} {π : I → ℝ} {N B M d : ℕ}

/-- Avoid an entire test F by prefixing a return to the support to the
zero of the stationary reading. The budget includes this last cost. -/
theorem Steady.avoid [Nonempty Q] (st : Steady P π) (sc : TransitiveAction δ)
    (cap : Spread P π N B) (time : 1 ≤ N) (pos : 0 < K) (pay : 2*q*(B+1)*M ≤ K)
    (small : (Fintype.card Q:ℝ)*test F (origin P.R π) ≤ M)
    (light : (out δ z).card * test F (origin P.R π) < 1)
    (long : (d+1)*(Fintype.card Q*d+1)^Fintype.card I < 2^d) :
    ∃ u : List A, u.length ≤ (((K+1)^q+1)*d*N+1)*L ∧ ∀ x, run δ u x ∉ F := by
  obtain ⟨V,tr⟩ := trace_exists δ F (origin P.R π) (N*L)
  let Z := ((K+1)^q+1)*d
  obtain ⟨j,hj,zero⟩ : ∃ j < Z, level δ F (origin P.R π) V j = 0 := by
    by_contra! fail
    have hot (j) (hj : j < Z) : 0 < level δ F (origin P.R π) V j :=
      lt_of_le_of_ne (st.test_nn _) (fail j hj).symm
    exact (Nat.lt_irrefl Z) (st.budget sc tr cap time pos pay small light long hot)
  have miss := st.miss (S:=pre δ (V j) F) zero
  refine ⟨P.entry++V j,?_,?_⟩
  · have fee := (tr.short j).trans (Nat.mul_le_mul_right (N*L) hj.le)
    rw [List.length_append,add_comm,Nat.add_mul,one_mul,Nat.mul_assoc _ N L]
    exact Nat.add_le_add fee P.entry_cost
  · intro x hx
    exact miss x (mem_pre.mpr (by simpa only [run_cat,Function.comp_apply] using hx))

theorem Steady.spread [Nonempty Q] [DecidableEq I] (st : Steady P π) (hq : 1 ≤ q)
    {H : Finset I} (high : ∀ i ∈ H, 1 ≤ (B:ℝ) * π i)
    (mass : ∑ i ∈ Hᶜ, π i ≤ (m:ℝ)*(1/(2*(q:ℝ)^2*Fintype.card Q))*∑ i ∈ H, π i)
    (rounds : 1 ≤ (2:ℝ)^t*(1/(2*(q:ℝ)^2*Fintype.card Q))) :
    Spread P π (m*t) B := by
  have np := Fintype.card_pos (α:=Q)
  intro S i
  rw [origin_freq]
  refine Light.bound P.total P.floorT (by positivity) st.nn st.total st.invariant
    (Nat.cast_nonneg B) high mass rounds le_rfl ?_ i
  intro j
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

#print axioms Steady.avoid
#print axioms Steady.spread

end Many

end Cerny192
