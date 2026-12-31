/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkValue179

/-!
# A common absolute residual bounds means and probabilities
-/

@[expose] public section

noncomputable section

namespace Cerny179.Mark

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x d b r g₀ a k κ s B D E L M V γ ε τ ρ : ℝ} {j n l m H : ℕ}

variable {μ : Law A}

def size (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A) (y : Q) :=
  μ fun u ↦ |error δ (u++v) (ones P) y|

theorem raw_abs (δ : A → Q → Q) (P : Finset Q) (h : Prob μ) (v : List A) (y : Q) :
    |error δ v (raw δ P μ) y| ≤ size δ P μ v y := by
  rw [← raw_mean δ P h v y,abs_le,neg_le]
  constructor
  · rw [← map_neg]
    exact h.gen.mono fun _ ↦ neg_le_abs _
  exact h.gen.mono fun _ ↦ le_abs_self _

theorem miss_size (δ : A → Q → Q) (P : Finset Q) (h : Prob μ) (v : List A) (y : Q) :
    misses δ P μ v y ≤ size δ P μ v y := by
  apply h.gen.mono
  intro u
  obtain ⟨n,e⟩ := unit_err δ P (u++v) y
  rw [e]
  rcases n with _ | n
  · norm_num [bad]
  rcases n with _ | n
  · norm_num [bad]
  refine (bad_range _).2.trans (le_trans ?_ (le_abs_self _))
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) n]

theorem costAt_size (δ : A → Q → Q) (P : Finset Q) (h : Generated μ) (v : List A)
    (y : Q) (tp : 0 < τ) (φ : ℝ → ℝ) (lo : ∀ t, 0 ≤ φ t) (hi : ∀ t, φ t ≤ |t|) :
    costAt δ P μ v y τ φ ≤ (Fintype.card Q:ℝ)*size δ P μ v y := by
  have each (x : Q) : view τ (raw δ P μ x) (tagged δ P μ v y φ x) ≤
      size δ P μ v y := by
    refine (view_le tp (raw_nn δ P h x) (tagged_nn δ P h v y lo x)).trans ?_
    apply h.mono
    intro u
    have q : ones (go δ P u) x ≤ 1 := by rw [ones]; split <;> norm_num
    exact (mul_le_of_le_one_left (lo _) q).trans (hi _)
  simpa only [costAt,sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s:=univ) fun x _ ↦ each x

theorem held_le (δ : A → Q → Q) (P : Finset Q) (h : Generated μ) :
    held δ P μ ≤ raw δ P μ :=
  fun x ↦ h.mono fun u ↦ Cerny178.Physical.ones_move δ P u x

theorem raw_mass (δ : A → Q → Q) (P : Finset Q) (h : Prob μ) :
    mass (raw δ P μ) = (P.card : ℝ) := by
  rw [mass]
  unfold raw
  rw [← eval_sum μ univ (fun x u ↦ act δ u (ones P) x)]
  change μ (fun u ↦ mass (act δ u (ones P))) = _
  simp only [mass_act,mass_ones,h.fixed]

theorem held_mass (δ : A → Q → Q) (P : Finset Q) (μ : Law A) :
    mass (held δ P μ) = μ (fun u ↦ ((go δ P u).card:ℝ)) := by
  rw [mass]
  unfold held
  rw [← eval_sum μ univ (fun x u ↦ ones (go δ P u) x)]
  change μ (fun u ↦ mass (ones (go δ P u))) = _
  simp only [mass_ones]

theorem paid_mass (guard : Hard δ P γ) (h : Prob μ) :
    (P.card:ℝ) ≤ mass (held δ P μ) + γ*cost μ := by
  rw [held_mass,Mark.cost,← eval_mul,← eval_add,← h.fixed (P.card:ℝ)]
  apply h.gen.mono
  intro u
  linarith only [guard u]

#print axioms paid_mass

end Cerny179.Mark
