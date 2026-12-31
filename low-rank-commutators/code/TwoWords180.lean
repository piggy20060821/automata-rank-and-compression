/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PairTrace180

/-!
# Small disagreement between two words in a common physical frame
-/

@[expose] public section

noncomputable section

namespace Cerny180.Thin

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open Cerny179.Mark
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x b r g₀ a κ s B D E M V γ ε τ ρ : ℝ} {j n l m H k d K L : ℕ}

open Cerny177.Waves

variable {R a b t : List A} {x y : Q}

theorem splitShows (limit : R.length + max a.length b.length + Fintype.card Q ≤ L)
    (vis : ∃ z, run δ v z = y)
    (hit : run δ (t++v) (run δ a (run δ R x)) = y)
    (dark : ∀ i, run δ (t++v) (run δ b (run δ R i)) ≠ y)
    (mem : x ∈ go δ P u) :
    Shows δ P (splitRead δ P R a b) u L 2 v y := by
  let g := physical δ P R u
  have yes : run δ R x ∈ go δ P (u++R) := by
    rw [go_append]
    exact mem_go.mpr ⟨x,mem,rfl⟩
  have pos : 0 < g (run δ R x) := by
    have h := Cerny178.Physical.ones_move δ P (u++R) (run δ R x)
    rw [ones,ite_eq_left yes] at h
    exact zero_lt_one.trans_le h
  have skip : virtualAt δ (run δ b) g (t++v) y = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases m : i ∈ out δ R
    · obtain ⟨j,_,rfl⟩ := mem_go.mp m
      exact ite_eq_right (dark j)
    have off : g i = 0 := by
      unfold g physical
      rw [act_cat,act_apply]
      exact sum_eq_zero fun j _ ↦ ite_eq_right fun e ↦ m (mem_go.mpr ⟨j,mem_univ _,e⟩)
    rw [off,ite_self]
  have live : 0 < virtualAt δ (run δ a) g (t++v) y := by
    have nn : 0 ≤ g := act_nonneg δ _ (ones_nonneg _)
    let H := fun i ↦ if run δ (t++v) (run δ a i) = y then g i else 0
    have one : 0 < H (run δ R x) := by simpa [H,hit] using pos
    exact one.trans_le (single_le_sum (f:=H)
      (fun i _ ↦ by unfold H; split; exact nn i; exact le_rfl) (mem_univ _))
  have long : atCut δ v y ⬝ᵥ pairRow δ g a b t ≠ 0 := by
    rw [pairValue,skip,sub_zero]
    exact live.ne'
  obtain ⟨r,short,test⟩ := pairShort vis long
  let W : Finset (List A) := {R++a++r, R++b++r}
  refine ⟨pairRow δ g a b r,W,test,(card_insert_le ..).trans (by simp),?_,?_⟩
  · intro c hc
    simp only [W,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl <;> simp only [List.length_append] <;> omega
  intro s z picked
  refine ⟨splitTest δ R a b (r++s) z,by rwa [pairCut],?_⟩
  intro w hne
  rw [pairCut,pairValue] at hne
  by_contra! fail
  have same (p : List A) (m : R++p++r ∈ W) :
      virtualAt δ (run δ p) (physical δ P R w) (r++s) z = 1 := by
    have q := fail (R++p++r) m
    have e : virtualAt δ (run δ p) (physical δ P R w) (r++s) z =
        act δ (p++(r++s)) (physical δ P R w) z := by
      simp only [virtualAt,act_apply,run_cat,Function.comp_apply]
    rw [e,physical,← act_cat]
    simpa only [List.append_assoc] using q
  exact hne (sub_eq_zero.mpr ((same a (by simp [W])).trans (same b (by simp [W])).symm))

/-- All physical words and the long suffix may depend on the query. Only the number
of disagreements after the initial word and the prefix price enter the final bound. -/
theorem two_words (δ : A → Q → Q) (z : List A) (L m : ℕ)
    (can : ∀ (x : Q) (v : List A) (y : Q), y ∈ out δ v → y ∉ out δ (z++v) →
      ∃ (R a b t : List A), R.length + max a.length b.length + Fintype.card Q ≤ L ∧
        ((out δ R).filter fun i ↦ run δ a i ≠ run δ b i).card ≤ m ∧
        run δ (t++v) (run δ a (run δ R x)) = y ∧
        ∀ i, run δ (t++v) (run δ b (run δ R i)) ≠ y) :
    Attack δ z L (m+1) 2 := by
  apply combine_detectors
  intro P μ law x pos v y live gone
  obtain ⟨R,a,b,t,lim,width,hit,dark⟩ := can x v y live gone
  have dim : Fintype.card ↥(splitSet δ R a b) ≤ m := by rw [Fintype.card_coe]; exact width
  obtain ⟨j,_,vis⟩ := mem_go.mp live
  exact supply law pos (splitRead δ P R a b) dim fun _ mem ↦
    splitShows lim ⟨j,vis⟩ hit dark mem

#print axioms two_words

end Cerny180.Thin
