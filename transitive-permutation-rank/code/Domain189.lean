/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Capacity189

/-!
# One common physical domain for all sparse tests
-/

@[expose] public section

noncomputable section

namespace Cerny189.Small

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Cerny189.Follow Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}
    {G S P E X : Finset Q} {x y b : Q} {m s j q a c : ℕ} {p : List A}
    {I : Type*} [DecidableEq I] {J : Finset I} {g : I → Q → ℝ} {f : Q → ℝ}


def large (δ : A → Q → Q) (R : Finset Q) (w : List A) (q : ℕ) :=
  univ.filter fun y ↦ q < (R.filter fun x ↦ run δ w x = y).card

omit [DecidableEq A] in
theorem Cap.big (size : Cap δ R z B q c) (cost : w.length ≤ B) :
    (sources δ R (w++z) (large δ R (w++z) q)).card ≤ (q+1)*c := by
  let Y := large δ R (w++z) q
  let P := sources δ R (w++z) Y
  have bound : P.card ≤ q*Y.card+c := size w cost _
  have low : Y.card*(q+1) ≤ P.card := by
    rw [card_eq_sum_card_fiberwise (f:=run δ (w++z)) (t:=Y) (s:=P)
      (fun _ hx ↦ (mem_sources.mp hx).2)]
    rw [show Y.card*(q+1) = ∑ _ ∈ Y, (q+1 : ℕ) by simp]
    refine sum_le_sum ?_
    intro y hy
    have many : q+1 ≤ (R.filter fun x ↦ run δ (w++z) x = y).card := (mem_filter.mp hy).2
    refine many.trans (card_le_card ?_)
    intro x hx
    obtain ⟨m,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_sources.mpr ⟨m,by rwa [e]⟩,e⟩
  have small : Y.card ≤ c := by
    rw [Nat.mul_succ,Nat.mul_comm Y.card q] at low
    omega
  rw [Nat.succ_mul]
  exact bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ small) _)

/-- Width of all output tests after restriction to a common domain. -/
def thin (δ : A → Q → Q) (z : List A) (L : Finset (List A))
    (G : Finset Q) (q : ℕ) : Prop := narrow (L ×ˢ univ) (col δ z) G q

theorem domain (lib : Library δ z B h k e L) (size : Cap δ R z ((k+1)*B) q c) :
    ∃ G ⊆ R, (R \ G).card ≤ (h+1)^k*((q+1)*c) ∧ thin δ z L G q := by
  let W (v : List A) := sources δ R (v++z) (large δ R (v++z) q)
  let G := R \ L.biUnion W
  refine ⟨G,sdiff_subset,?_,?_⟩
  · have sub : R \ G ⊆ L.biUnion W := by
      intro x hx
      by_contra a
      exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,a⟩)
    refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ ((q+1)*c) ?_).trans
      (Nat.mul_le_mul_right _ lib.size))
    intro v hv
    exact size.big ((lib.cost v hv).trans (Nat.mul_le_mul_right _ (Nat.le_succ k)))
  rintro ⟨v,y⟩ hi
  have hv : v ∈ L := (mem_product.mp hi).1
  by_contra! wide
  let Y := G.filter fun x ↦ col δ z (v,y) x ≠ 0
  have sub : Y ⊆ R.filter fun x ↦ run δ (v++z) x = y := by
    intro x hx
    obtain ⟨xg,nz⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_sdiff.mp xg).1,
      by by_contra n; exact nz (ite_eq_right n)⟩
  have m : y ∈ large δ R (v++z) q :=
    mem_filter.mpr ⟨mem_univ _,wide.trans_le (card_le_card sub)⟩
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt wide)
  obtain ⟨r,eq⟩ := mem_filter.mp (sub hx)
  exact (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_biUnion.mpr
    ⟨v,hv,mem_sources.mpr ⟨r,by rwa [eq]⟩⟩)

end Cerny189.Small
