/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Swap187
public import TwoWords180

/-!
# Use the dimension of a difference, counting neither inputs nor occurrences
-/

@[expose] public section

noncomputable section

namespace Cerny187

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet Cerny179.Mark
open scoped Classical

open Cerny177.Waves Cerny180.Thin

namespace Low

universe uQ uA uI
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p r z : List A} {P Y X D : Finset Q} {L h m H : ℕ} {x y i : Q}
    {μ : Law A} {β κ ξ ε τ : ℝ} {I : Type uI}
variable {R a b t : List A} {U : Q → Fin m → ℝ}

def Factors (δ : A → Q → Q) (a b : List A) (U : Q → Fin m → ℝ) : Prop :=
  ∀ f : Q → ℝ, ∃ e : Fin m → ℝ, ∀ i, f (run δ a i) - f (run δ b i) = U i ⬝ᵥ e

/-- The two pullbacks differ by a map of rank at most m. -/
def Small (δ : A → Q → Q) (a b : List A) (m : ℕ) : Prop :=
  ∃ U : Q → Fin m → ℝ, Factors δ a b U

def compress (δ : A → Q → Q) (P : Finset Q) (R a b : List A)
    (U : Q → Fin m → ℝ) (w : List A) : Fin m → ℝ :=
  ∑ j : ↥(splitSet δ R a b), (physical δ P R w j.val) • U j.val

theorem contact {s : List A} {e : Fin m → ℝ}
    (rep : ∀ i, atCut δ s y (run δ a i) - atCut δ s y (run δ b i) = U i ⬝ᵥ e) :
    compress δ P R a b U w ⬝ᵥ e =
    splitRead δ P R a b w ⬝ᵥ splitTest δ R a b s y := by
  rw [compress, sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul, ← rep]
  rfl

theorem factoredShows (fac : Factors δ a b U) (limit : R.length + max a.length b.length + Fintype.card Q ≤ L)
    (vis : ∃ z, run δ v z = y)
    (hit : run δ (t++v) (run δ a (run δ R x)) = y)
    (dark : ∀ i, run δ (t++v) (run δ b (run δ R i)) ≠ y)
    (mem : x ∈ go δ P u) :
    Shows δ P (compress δ P R a b U) u L 2 v y := by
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
  obtain ⟨D,rep⟩ := fac (atCut δ (r++s) z)
  refine ⟨D,by rwa [contact rep,pairCut],?_⟩
  intro w hne
  rw [contact rep,pairCut,pairValue] at hne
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

/-- All physical words and the long suffix may depend on the query. Only the rank
of the full difference and the prefix price enter the final bound. -/
theorem two_maps (δ : A → Q → Q) (z : List A) (L m : ℕ)
    (can : ∀ (x : Q) (v : List A) (y : Q), y ∈ out δ v → y ∉ out δ (z++v) →
      ∃ (R a b t : List A), R.length + max a.length b.length + Fintype.card Q ≤ L ∧
        Small δ a b m ∧
        run δ (t++v) (run δ a (run δ R x)) = y ∧
        ∀ i, run δ (t++v) (run δ b (run δ R i)) ≠ y) :
    Attack δ z L (m+1) 2 := by
  apply combine_detectors
  intro P μ law x pos v y live gone
  obtain ⟨R,a,b,t,lim,width,hit,dark⟩ := can x v y live gone
  obtain ⟨U,fac⟩ := width
  have dim : Fintype.card (Fin m) ≤ m := by simp
  obtain ⟨j,_,vis⟩ := mem_go.mp live
  exact supply law pos (compress δ P R a b U) dim fun _ mem ↦
    factoredShows fac lim ⟨j,vis⟩ hit dark mem


#print axioms two_maps

end Low

end Cerny187
