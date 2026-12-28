/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Steady192

/-!
# A strict decrease below the reciprocal of every attainable rank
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

open Module

theorem source_span (δ : A → Q → Q) (prob : mass f = 1) :
    1 ≤ finrank ℝ (rows δ {f} 0) := by
  have live : act δ [] f ∈ rows δ {f} 0 := rows_mem (Set.mem_singleton f) le_rfl
  rw [act_nil] at live
  have nonzero : rows δ {f} 0 ≠ ⊥ := by
    intro empty
    rw [empty,Submodule.mem_bot] at live
    simp [live,mass] at prob
  have lt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr nonzero)
  rw [finrank_bot] at lt
  exact lt

variable {P : Protocol δ q L I J} {π : I → ℝ}

/-- At every positive reading strictly below the reciprocal rank, some genuine
prefix of cost at most L makes the reading strictly smaller. -/
theorem Steady.drop [Nonempty Q] (st : Steady P π) (sc : TransitiveAction δ)
    (pos : 0 < test S (origin P.R π))
    (small : (out δ z).card * test S (origin P.R π) < 1) :
    ∃ u : List A, u.length ≤ L ∧ test (pre δ u S) (origin P.R π) < test S (origin P.R π) := by
  by_contra! no
  let f := origin P.R π
  have tot : mass f = 1 := origin_total P.live st.total
  apply small.not_ge
  refine rank_from_test (F:=pre δ P.tail S) sc (origin_nn st.nn P.R) tot pos ?_ z
  have ib : Fintype.card Q ≤ finrank ℝ (rows δ {f} 0) + (Fintype.card Q - 1) := by
    have := source_span δ tot
    omega
  intro w
  refine test_extend ib ?_ ?_ (Set.mem_singleton f) w
  · rintro _ rfl
    exact tot
  · rintro _ rfl u short
    have np := Fintype.card_pos (α:=Q)
    obtain ⟨j,hj⟩ := P.support u (by omega)
    have eq : pre δ (u ++ P.tail) S = pre δ (P.W j) S := by
      unfold pre
      rw [hj]
    rw [← test_pre,← pre_cat,eq]
    exact st.tight no j

#print axioms Steady.drop

end Many

end Cerny192
