/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Physical152

/-!
# From a finite window to all attainable rank targets
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}

open Cerny110

theorem holes_small (b : Cerny151.Loss δ d) (a : A) :
    (holes δ a).card ≤ d := by
  rw [holes,card_sdiff_of_subset (subset_univ _),card_univ]
  have := b a
  omega

theorem permanent (ne : S.Nonempty)
    (test : ∀ ⦃a : A⦄ ⦃f : Q → ℝ⦄, f ∈ Cerny151.zone δ S → Away δ a f → 0 ≤ f → f = 0) :
    Essential δ S := by
  intro w
  induction w with
  | nil => exact ne
  | cons a w ih =>
    obtain ⟨x,m⟩ := ih
    by_contra! l
    have away : Away δ a (ones (inv δ S w)) := by
      intro y i
      obtain ⟨z,rfl⟩ := in_range.mp i
      have t : δ a z ∉ inv δ S w := by rw [Cerny149.mem_inv]; exact l z
      simp [ones,t]
    have r := congrFun (test (test_mem δ S w) away (ones_nonneg _)) x
    simp [ones,show x ∈ inv δ S w from Cerny149.mem_inv.mpr m] at r

theorem finite_window (sc : TransitiveAction δ) (ne : S.Nonempty)
    (col : collapse δ v S z) (loss : Cerny151.Loss δ d)
    (nn : Fintype.card Q ≤ n) (pl : 0 < L) (pq : 0 < q)
    (pack : n ≤ t*K) (many : n ≤ m*L)
    (cost : Fintype.card Q - 1 + v.length ≤ B)
    (req : Required δ S J) (rig : Rigid δ S U V)
    (time : bill n d K L q m t B ≤ J) (limit : bill n d K L q m t B + v.length ≤ V) :
    Essential δ S := by
  apply permanent ne
  intro a _ g h p
  exact physical sc ne col nn pl pq pack many cost req rig time limit
    (holes_small loss a) g h p

theorem finite_rank (sc : TransitiveAction δ) (ne : S.Nonempty)
    (col : collapse δ v S z) (loss : Cerny151.Loss δ d)
    (nn : Fintype.card Q ≤ n) (pl : 0 < L) (pq : 0 < q)
    (pack : n ≤ t*K) (many : n ≤ m*L)
    (cost : Fintype.card Q - 1 + v.length ≤ B)
    (req : Required δ S J) (rig : Rigid δ S U V)
    (time : bill n d K L q m t B ≤ J) (limit : bill n d K L q m t B + v.length ≤ V)
    (w : List A) (r : ℕ) (possible : ∃ u, (out δ u).card ≤ r) :
    ∃ t, t.length ≤ ((out δ w).card - r)*(Fintype.card Q - 1 + v.length) ∧
      (out δ (w++t)).card ≤ r :=
  (finite_window sc ne col loss nn pl pq pack many cost req rig time limit).rank
    sc ne col w r possible

#print axioms finite_window
#print axioms finite_rank

end Cerny152
