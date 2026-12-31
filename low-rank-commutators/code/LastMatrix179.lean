/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PackingLaw179

/-!
# A last discrepancy supplies exact simultaneous equalities on each surviving mask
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

theorem tap_dark {a : Q → Q} (supp : ∀ z ∉ S, D z = 0)
    (i : Q) (outside : i ∉ cuts a S m) : tap a D m i = 0 := by
  rw [tap,ret_comm]
  by_cases eq : ret a (a^[m] i) = a^[m] i
  · rw [eq,sub_self]
  have absent : ¬ (ret a (a^[m] i) ∈ S ∨ a^[m] i ∈ S) :=
    fun live ↦ outside (mem_filter.mpr ⟨mem_univ _,eq,live⟩)
  rw [supp _ (not_or.mp absent).1,supp _ (not_or.mp absent).2,sub_zero]

theorem Packed.away (h : Packed δ S i H g)
    (ne : j ≠ i) (lu : u.length ≤ H) (merge : run δ u j = run δ u i) : g j = 0 := by
  have bound := h.low u lu (run δ u i)
  rw [act_apply] at bound
  have z := (sum_le_sum_of_subset_of_nonneg (f:=fun k ↦
      if run δ u k = run δ u i then g k else 0) (subset_univ ({j,i} : Finset Q))
    (fun k _ _ ↦ by split; exact h.nn k; exact le_rfl)).trans bound
  rw [sum_pair ne,ite_eq_left merge,ite_eq_left rfl,h.mark] at z
  exact le_antisymm (by linarith only [z]) (h.nn j)

theorem Packed.cap (h : Packed δ S i H g) (j : Q) : g j ≤ 1 := by
  simpa using h.low [] (by simp) j

def LastMatrix (δ : A → Q → Q) (b : A) (S : Finset Q)
    (F : (Q → ℝ) → Prop) (d H m : ℕ) :=
  m ≤ Fintype.card Q ∧ (cuts (δ b) S m).Nonempty ∧
  cuts (δ b) S m ⊆ univ \ out δ [b] ∧ (cuts (δ b) S m).card ≤ d ∧
  ∀ w : List A, w.length ≤ H → ∀ i ∈ cuts (δ b) S m ∩ out δ w,
    ∃ g : Q → ℝ, Packed δ (cuts (δ b) S m ∩ out δ w) i H g ∧
      ∀ D, F D → reading g (tap (δ b) D m) = 0

/-- No cardinality bound on the set of columns or the active label set
is required. The coefficient alphabet and the number of periods per column
control the common precision. -/
theorem Reserve.last_matrix (s : Reserve δ v p f Y₀ H T ε X η)
    (sc : TransitiveAction δ) (dft : Fintype.card Q ≤ (out δ [b]).card+d)
    (r : Precision d (differences Λ) ρ) (px : 0 < X) (pay : η ≤ ρ*X)
    (support : ∀ D, F D → ∀ z ∉ S, D z = 0)
    (color : ∀ D, F D → ∀ z, D z ∈ Λ)
    (few : ∀ D, F D → (visiblePeriods (δ b) D).card ≤ K)
    (read : ∀ D, F D →
      QuietRow δ f (p.length+2*H+(2*K+2)*Fintype.card Q) e D)
    (tiny : 2^(K+1)*e ≤ ρ*X) :
    (∀ z ∈ S, z ∈ periodicPts (δ b) ∧ Alone δ b z) ∨
    ∃ m, LastMatrix δ b S F d H m := by
  by_cases live : (cuts (δ b) S 0).Nonempty
  · right
    obtain ⟨m,lm,ne,sub⟩ := last_cut δ b S live
    have sz : (cuts (δ b) S m).card ≤ d := by
      apply (card_le_card sub).trans
      rw [card_sdiff_of_subset (subset_univ _),card_univ]
      omega
    refine ⟨m,lm,ne,sub,sz,?_⟩
    intro w lw i hi
    obtain ⟨g,a,ok⟩ := s.matrix sc lw hi inter_subset_right
      ((card_le_card inter_subset_left).trans sz) r px pay
    refine ⟨g,a,fun D hd ↦ ok b m K D e lm (color D hd) (few D hd) (read D hd) tiny ?_⟩
    intro z yes out
    exact tap_dark (support D hd) z (fun q ↦ out (mem_inter.mpr ⟨q,yes⟩))
  exact Or.inl (cuts_zero live)

#print axioms Packed.away
#print axioms Reserve.last_matrix

end Cerny179.Priced
