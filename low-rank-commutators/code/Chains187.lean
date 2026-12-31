/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Factor187
public import Slide187

/-!
# Arbitrarily long chains of short low-rank identifications
-/

@[expose] public section

noncomputable section

namespace Cerny187

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet Cerny179.Mark
open scoped Classical

open Cerny177.Waves Cerny180.Thin

open Exchange Slide

namespace Low

universe uQ uA uI
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p r z : List A} {P Y X D : Finset Q} {L h m H : ℕ} {x y i : Q}
    {μ : Law A} {β κ ξ ε τ : ℝ} {I : Type uI}
variable {R a b t : List A} {U : Q → Fin m → ℝ}
variable {k : ℕ}

omit [Fintype Q] [DecidableEq Q] in
theorem flip (h : Small δ a b k) : Small δ b a k := by
  obtain ⟨U,eq⟩ := h
  refine ⟨U,?_⟩
  intro f
  obtain ⟨e,g⟩ := eq f
  exact ⟨-e,fun i ↦ by rw [dotProduct_neg,← g i,neg_sub]⟩

def Step (δ : A → Q → Q) (k H : ℕ) (a b : List A) : Prop :=
  max a.length b.length ≤ H ∧ Small δ a b k

/-- Replace c a by b c through any finite chain. No bound on its number of edges. -/
def Trades (δ : A → Q → Q) (k H : ℕ) : Prop :=
  ∀ c a : A, ∃ b : A, Relation.EqvGen (Step δ k H) [c,a] [b,c]

theorem see_edge (sc : TransitiveAction δ) (vis : y ∈ out δ v)
    (gone : y ∉ out δ (z++v)) (tr : Trades δ k H) :
    ∃ (r a b t : List A), r.length + 2 ≤ Fintype.card Q ∧ Step δ k H a b ∧
      Lands δ v y (r++a++t) ∧ ¬Lands δ v y (r++b++t) := by
  by_contra! no
  apply must_see sc vis gone
  intro r len c d t
  obtain ⟨b,chain⟩ := tr c d
  have gives : ∀ {a b : List A}, Relation.EqvGen (Step δ k H) a b →
      (Lands δ v y (r++a++t) ↔ Lands δ v y (r++b++t)) := by
    intro a b h
    induction h with
    | rel a b edge =>
      exact ⟨no r a b t len edge, no r b a t len
        ⟨by rw [max_comm];exact edge.1,flip edge.2⟩⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ij jk => exact ij.trans jk
  exact ⟨b,by simpa using gives chain⟩

theorem attack (z : List A) (sc : TransitiveAction δ) (tr : Trades δ k H) :
    Attack δ z (3*Fintype.card Q + H) (k+1) 2 := by
  apply two_maps
  intro x v y live gone
  obtain ⟨r,a,b,t,len,⟨cost,fac⟩,hit,dark⟩ := see_edge sc live gone tr
  obtain ⟨q,_,hq⟩ := mem_go.mp hit
  obtain ⟨d,short,link⟩ := short_path (sc x q)
  refine ⟨d++r,a,b,t,by rw [List.length_append];omega,fac,?_,?_⟩
  · simp only [run_cat,Function.comp_apply,link] at hq ⊢
    exact hq
  intro i eq
  apply dark
  exact mem_go.mpr ⟨run δ d i, mem_univ _, by
    simp only [run_cat,Function.comp_apply] at eq ⊢
    exact eq⟩

omit [Fintype Q] in
theorem inside {S : Finset Q} (cl : Closed δ S) (h : Small δ a b k) :
    Small (localAction cl) a b k := by
  obtain ⟨U,fac⟩ := h
  refine ⟨fun x ↦ U x.val,?_⟩
  intro f
  obtain ⟨e,eq⟩ := fac (Function.extend Subtype.val f 0)
  refine ⟨e,fun i ↦ ?_⟩
  have w := eq i.val
  rw [← local_run cl,← local_run cl,
    Subtype.val_injective.extend_apply,Subtype.val_injective.extend_apply] at w
  exact w

omit [Fintype Q] in
theorem restrictTrades {S : Finset Q} (cl : Closed δ S) (tr : Trades δ k H) :
    Trades (localAction cl) k H := by
  intro c d
  obtain ⟨b,chain⟩ := tr c d
  refine ⟨b, Relation.EqvGen.mono (r:=Step δ k H) ?_ _ _ chain⟩
  exact fun _ _ edge ↦ ⟨edge.1,inside cl edge.2⟩

#print axioms attack
#print axioms restrictTrades

end Low

end Cerny187
