/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import CoverPair179

/-!
# A deletion of a monitored output requires many directions outside two compulsory atoms
-/

@[expose] public section

noncomputable section

namespace Cerny179.Priced

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

open Function

variable {D : Q → ℝ} {S U V : Finset Q} {m d : ℕ} {F : (Q → ℝ) → Prop}

variable {Λ Y : Finset ℝ} {ρ η X C : ℝ} {g' : Q → ℝ}

variable {Y₀ : Finset Q}

theorem Reserve.uncovered (s : Reserve δ v p f Y₀ H T ε X η)
    (sc : TransitiveAction δ) (hy : y ∈ Y₀) (mf : β*Fintype.card Q ≤ mass f)
    (defect : Fintype.card Q ≤ (out δ [b]).card+2)
    (cap : (2*K+5)*Fintype.card Q ≤ H)
    (freq : ∀ y ∈ Y₀, Frequencies δ b K v y)
    (tiny : 2^(K+1)*η < β)
    (r : Precision d {-1,0,1} ρ) (px : 0 < X)
    (pay : 2^(K+1)*η + M*η + M*(η+2^(K+1)*η) ≤ ρ*X)
    (yes : run δ (t++v) i = y) (no : ∀ z, run δ ([b]++t++v) z ≠ y) :
    ∃ j, i ≠ j ∧ univ \ out δ [b] = {i,j} ∧
      Balanced δ f (p.length+2*H) (2^(K+1)*η) i j ∧
      ∀ (w : List A), w.length ≤ H → i ∈ out δ w →
      ∀ S : Finset Q, S.card ≤ d → i ∈ S →
        ¬ PairCover δ M H (field δ b v Y₀ 0 ∩ out δ w) S i j := by
  obtain ⟨j,ne,eq,bal⟩ := s.omitted_companion sc hy mf defect cap (freq _ hy) tiny yes no
  refine ⟨j,ne,eq,bal,?_⟩
  intro w lw live S small hi cover
  obtain ⟨u,lu,raw⟩ := s.focus sc lw live
  have high : X ≤ act δ u f j + 2^(K+1)*η := by
    linarith only [raw.high,(abs_le.mp (bal u lu)).2]
  have dark (z : Q) (hz : z ∈ periodicPts (δ b)) : run δ (t++v) z ≠ y := by
    obtain ⟨q,_,hq⟩ := (bijOn_periodicPts (δ b)).surjOn hz
    rw [← hq]
    exact no q
  have bad := s.outside_mass lu raw (m:=0) (by omega) cap freq r px small hi hy yes dark
  rw [add_assoc (2^(K+1)*η)] at pay
  exact bad.not_ge ((add_le_add le_rfl (cover.bound raw high)).trans pay)

#print axioms Reserve.uncovered

end Cerny179.Priced
