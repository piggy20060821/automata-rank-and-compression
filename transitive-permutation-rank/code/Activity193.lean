/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Increase193
public import Selection193
public import Detectors193

/-!
# Inverse compression by reactivating disjoint tests
-/

@[expose] public section

noncomputable section

namespace Cerny193.Activity

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny150
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F : Finset Q} {u v w : List A}
    {n m k j t H L B J K T G N C : ℕ}
    {I : Type*} {P R Z : Finset I} {p : I → ℝ} {W : I → List A} {M : I → Finset Q}


/-- An integer score bounded by K cannot rise strictly in K+1 successive
steps. No assumption about the identities of the active indices is used. -/
theorem overflow (g : List A → ℕ)
    (cap : ∀ u : List A, u.length ≤ (K+1)*L → g u ≤ K)
    (step : ∀ u : List A, L+u.length ≤ (K+1)*L →
      ∃ w : List A, w.length ≤ L+u.length ∧ g u < g w) : False := by
  have grow (j : ℕ) (small : j ≤ K+1) :
      ∃ u : List A, u.length ≤ j*L ∧ j ≤ g u := by
    induction j with
    | zero => exact ⟨[],by simp,Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨u,h,high⟩ := ih (by omega)
      have lim : L+u.length ≤ (j+1)*L := by rw [Nat.succ_mul]; omega
      obtain ⟨w,cost,more⟩ := step u (lim.trans (Nat.mul_le_mul_right L small))
      exact ⟨w,cost.trans lim,Nat.succ_le_of_lt (high.trans_lt more)⟩
  obtain ⟨u,cost,large⟩ := grow (K+1) le_rfl
  exact Nat.not_succ_le_self K (large.trans (cap u cost))

/-- The two law hypotheses are separate. For the second one it suffices to
obtain a law for a single, adaptive union at each step. -/
theorem shrink (sc : TransitiveAction δ) (z : List A) (size : F.card=k) (pk : 0<k)
    (target : (out δ z).card*k < Fintype.card Q) (pg : 0<G)
    (room : 64*k^2*G ≤ Fintype.card Q) (toll : Fintype.card Q*k ≤ T*G)
    (first : HasLaw δ F T B)
    (fresh : ∀ Y : Finset Q, 0<Y.card → Y.card ≤ 4*(k+1)*G →
      HasLaw δ Y (128*k^2*(k+1)*G) C) :
    ∃ u : List A, u.length ≤ B+(4*G+1)*(C+Fintype.card Q) ∧ (inv δ F u).card<k := by
  have pn : 0 < Fintype.card Q := Nat.zero_lt_of_lt target
  obtain ⟨D,num,short,sense⟩ := detectors sc z pk target
  by_contra! safe
  have low : 8*G ≤ Fintype.card Q := by
    have kk : 1 ≤ k^2 := Nat.one_le_pow _ k pk
    exact (Nat.mul_le_mul_right G (show 8 ≤ 64*k^2 by omega)).trans room
  obtain ⟨I,M,P,pair,many,control⟩ := prepare pn pk size low toll first safe
  refine overflow (K:=4*G) (L:=C+Fintype.card Q) (score δ k M P)
    (fun u hu ↦ (control u hu).2) (fun u hu ↦ ?_)
  obtain ⟨now,cap⟩ := control u (by omega)
  exact increase pn pg room many pair num short sense fresh now cap
    fun w hw ↦ (control w (hw.trans hu)).1

#print axioms shrink

end Cerny193.Activity
