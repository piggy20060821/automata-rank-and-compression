/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Anchors192
public import CycleProtocol192

/-!
# One word with any bounded number of orbits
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

variable {s : ℕ}

/-- Uniformly for all periods and all attainable target ranks. -/
theorem few_sc [Nonempty Q] (sc : TransitiveAction δ) (cost : a.length ≤ b)
    (few : (circuits (run δ a)).card ≤ q)
    (h : Scale q (Fintype.card Q) t s) (z : List A) :
    ∃ w, (out δ w).card ≤ (out δ z).card ∧
      s*w.length ≤ (4*b+3)*(Fintype.card Q)^3 := by
  obtain ⟨I,J,hi,hj,live,⟨P⟩⟩ := cycle_protocol sc cost few
  obtain ⟨w,ok,len⟩ := P.rank_time sc h z
  exact ⟨w,ok,len.trans_eq (by ring)⟩

#print axioms few_sc

end Many

end Cerny192
