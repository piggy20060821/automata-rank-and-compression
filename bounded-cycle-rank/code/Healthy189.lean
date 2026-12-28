/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Carriers189

/-!
# A common subset with correct tests, and the cost of respecting an endpoint
-/

@[expose] public section

noncomputable section

namespace Cerny189.Follow

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Cerny188.Charts Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}
    {G S P E X : Finset Q} {x y b : Q} {m s j : ℕ} {p : List A}


/-- Remove all incompatible fibres simultaneously. -/
def healthy (δ : A → Q → Q) (z : List A) (L : Finset (List A))
    (R : Finset Q) (σ : Q → Fin K → Bool) :=
  R \ L.biUnion (fun v ↦ bad δ R σ (v++z))

omit [Fintype Q] [DecidableEq A] in
theorem healthy_sub (δ : A → Q → Q) (z : List A) (L : Finset (List A))
    (R : Finset Q) (σ : Q → Fin K → Bool) : healthy δ z L R σ ⊆ R := sdiff_subset

omit [Fintype Q] [DecidableEq A] in
theorem avoids (hx : x ∈ R) (hy : y ∈ R) (ne : x ≠ y)
    (a : x ∉ bad δ R σ w) (eq : run δ w x = run δ w y) (i : Fin K) : σ x i ≠ σ y i :=
  fun e ↦ a (mem_filter.mpr ⟨hx,x,hx,y,hy,ne,rfl,eq.symm,i,e⟩)

omit [Fintype Q] [DecidableEq A] in
theorem healthy_chart (δ : A → Q → Q) (z : List A) (L : Finset (List A))
    (R : Finset Q) (σ : Q → Fin K → Bool) : chart δ z L (healthy δ z L R σ) σ := by
  intro v hv x hx y hy ne eq i
  obtain ⟨xr,d⟩ := mem_sdiff.mp hx
  exact avoids xr (mem_sdiff.mp hy).1 ne
    (fun b ↦ d (mem_biUnion.mpr ⟨v,hv,b⟩)) eq i

theorem Library.defect (lib : Library δ z B h k e L)
    (ok : paid δ R σ θ) (pos : 0 < K) (nn : 0 ≤ θ) :
    ((R \ healthy δ z L R σ).card : ℝ) ≤
      ((h+1)^k : ℕ) * (3 * θ * (k*B + z.length : ℕ)) := by
  let f (v : List A) := bad δ R σ (v++z)
  have sub : R \ healthy δ z L R σ ⊆ L.biUnion f := by
    intro x hx
    obtain ⟨xr,d⟩ := mem_sdiff.mp hx
    by_contra bx
    exact d (mem_sdiff.mpr ⟨xr,bx⟩)
  have c := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at c
  refine c.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr lib.size) (by positivity)))
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ ?_
  intro v hv
  refine (ok.bad_card pos _).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ?_) (by positivity))
  rw [List.length_append]
  exact Nat.add_le_add_right (lib.cost v hv) _

/-- An incompatible terminal output or a return outside the chosen domain. -/
def outside (δ : A → Q → Q) (z : List A) (R : Finset Q)
    (σ : Q → Fin K → Bool) (G : Finset Q) (w : List A) :=
  bad δ R σ (w++z) ∪ sources δ (R \ bad δ R σ (w++z)) w (R \ G)

omit [Fintype Q] [DecidableEq A] in
theorem outside_few (δ : A → Q → Q) (z : List A) (R : Finset Q)
    (σ : Q → Fin K → Bool) (G : Finset Q) (w : List A) (i : Fin K) :
    (outside δ z R σ G w).card ≤ (bad δ R σ (w++z)).card + 2*(R \ G).card := by
  let P := sources δ (R \ bad δ R σ (w++z)) w (R \ G)
  have good : legal δ σ P w := by
    intro x hx y hy ne eq
    obtain ⟨a,b⟩ := mem_sdiff.mp (mem_sources.mp hx).1
    exact avoids a (mem_sdiff.mp (mem_sources.mp hy).1).1 ne b
      (by simp only [run_cat,Function.comp_apply,eq])
  have sub : go δ P w ⊆ R \ G := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_go.mp hy
    exact (mem_sources.mp hx).2
  exact (card_union_le ..).trans (Nat.add_le_add_left
    ((good.count (Nat.zero_lt_of_lt i.isLt)).trans
      (Nat.mul_le_mul_left _ (card_le_card sub))) _)

omit [Fintype Q] [DecidableEq A] in
theorem inside (xr : x ∈ R) (back : go δ R w ⊆ R) (a : x ∉ outside δ z R σ G w) :
    run δ w x ∈ G := by
  by_contra absent
  have nx : x ∉ bad δ R σ (w++z) := fun j ↦ a (mem_union_left _ j)
  exact a (mem_union_right _ (mem_sources.mpr
    ⟨mem_sdiff.mpr ⟨xr,nx⟩,mem_sdiff.mpr ⟨back (run_mem xr ..),absent⟩⟩))

end Cerny189.Follow
