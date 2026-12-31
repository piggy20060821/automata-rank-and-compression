/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Local177

/-!
# Every deletable column in the bounded-transient class incurs a loss
-/

@[expose] public section

noncomputable section

namespace Cerny177.Waves

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w t : List A} {b : A} {y z p q : Q} {f : Q → ℝ} {h : Q → Q} {P : Finset ℕ}
    {r e x β : ℝ} {L : ℕ}

variable {K M H n : ℕ} {l : List A} {B : Finset Q}

/-- The last change from nonempty to empty is witnessed by one letter.
No price is assigned to the following tail. -/
theorem deletion (visible : ∃ z, run δ v z = y) (gone : y ∈ mobile δ v) :
    ∃ (b : A) (t : List A), (∃ z, run δ (t++v) z = y) ∧
      ∀ z, run δ ([b]++t++v) z ≠ y := by
  obtain ⟨a,ha⟩ := mem_mobile.mp gone
  have no (z : Q) : run δ (a++v) z ≠ y :=
    fun eq ↦ ha (mem_go.mpr ⟨z,mem_univ _,eq⟩)
  clear ha gone
  induction a with
  | nil =>
    obtain ⟨z,hz⟩ := visible
    exact (no z hz).elim
  | cons b a ih =>
    by_cases h : ∃ z, run δ (a++v) z = y
    · exact ⟨b,a,h,no⟩
    exact ih (fun z eq ↦ h ⟨z,eq⟩)

omit [Fintype Q] [DecidableEq Q] in
theorem cycle_is (δ : A → Q → Q) (b : A) (z : Q)
    (c : ∃ d : ℕ, 0 < d ∧ run δ (List.replicate d b) z = z) :
    z ∈ Function.periodicPts (run δ [b]) := by
  obtain ⟨d,hd,h⟩ := c
  apply Function.mk_mem_periodicPts hd
  change (run δ [b])^[d] z = z
  rw [← run_copies]
  have eq (i : ℕ) : copies [b] i = List.replicate i b := by
    induction i with
    | zero => rfl
    | succ i ih => rw [copies,ih,List.replicate_succ]; rfl
  rwa [eq]

/-- Only the first letter of one suitable avoiding prefix requires a bound. -/
theorem single_scale (sc : TransitiveAction δ) (nn : 0 ≤ f) (pb : 0 ≤ β)
    (mass_floor : β * Fintype.card Q ≤ mass f)
    (s : Silent δ v y f x (1 - 1/(2*H*n:ℝ)) e)
    (live : ∃ z, run δ (t++v) z = y) (dark : ∀ z, run δ ([b]++t++v) z ≠ y)
    (card : B.card ≤ K)
    (cyc : ∀ z ∉ B, ∃ d : ℕ, 0 < d ∧ run δ (List.replicate d b) z = z)
    (size : Fintype.card Q = n) (pos : 0 < n) (one : 1 ≤ K) (budget : 4*K ≤ H) :
    β^2 ≤ 32*(loss K : ℝ)*H*n*e^2 :=
  local_scale sc nn pb mass_floor s live dark one card
    (fun z hz ↦ cycle_is δ b z (cyc z hz)) one (by simp) size pos budget

/-- If all letters have at most K off-cycle points, no deletable output
satisfies a common weighted estimate of order little-o of 1/sqrt(n) at fixed density. -/
theorem bounded_scale (sc : TransitiveAction δ) (nn : 0 ≤ f) (pb : 0 ≤ β)
    (mass_floor : β * Fintype.card Q ≤ mass f)
    (s : Silent δ v y f x (1 - 1/(2*H*n:ℝ)) e)
    (visible : ∃ z, run δ v z = y) (gone : y ∈ mobile δ v)
    (small : ∀ b : A, ∃ B : Finset Q, B.card ≤ K ∧
      ∀ z ∉ B, ∃ d : ℕ, 0 < d ∧ run δ (List.replicate d b) z = z)
    (size : Fintype.card Q = n) (pos : 0 < n) (one : 1 ≤ K) (budget : 4*K ≤ H) :
    β^2 ≤ 32*(loss K : ℝ)*H*n*e^2 := by
  obtain ⟨b,t,live,dark⟩ := deletion visible gone
  obtain ⟨B,card,cyc⟩ := small b
  exact single_scale sc nn pb mass_floor s live dark card cyc size pos one budget

#print axioms deletion
#print axioms single_scale
#print axioms bounded_scale

end Cerny177.Waves
