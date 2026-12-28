/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Hits189

/-!
# Components on which every test is a matching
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


/-- All test fibres on G are singletons or opposite pairs. -/
def chart (δ : A → Q → Q) (z : List A) (L : Finset (List A))
    (G : Finset Q) (σ : Q → Fin K → Bool) :=
  ∀ v ∈ L, legal δ σ G (v++z)

/-- In a closed subset every label has a partner in every test. -/
structure Face (δ : A → Q → Q) (z : List A) (L : Finset (List A))
    (G S : Finset Q) : Prop where
  sub : S ⊆ G
  mate : ∀ x ∈ S, ∀ v ∈ L, ∃ y ∈ S, x ≠ y ∧ run δ (v++z) x = run δ (v++z) y

def core (δ : A → Q → Q) (z : List A) (L : Finset (List A)) (G : Finset Q)
    (m : ℕ) := G.filter fun x ↦ ∃ S, Face δ z L G S ∧ x ∈ S ∧ S.card ≤ m

def cell (δ : A → Q → Q) (z : List A) (L : Finset (List A)) (G : Finset Q)
    (x : Q) := G.filter fun y ↦ ∀ S, Face δ z L G S → x ∈ S → y ∈ S

omit [Fintype Q] [DecidableEq Q] [DecidableEq A] in
theorem unique (ok : legal δ σ G w) (i : Fin K) (hx : x ∈ G) (hy : y ∈ G)
    (hb : b ∈ G) (xy : x ≠ y) (xb : x ≠ b) (a : run δ w x = run δ w y)
    (c : run δ w x = run δ w b) : y = b := by
  by_contra ne
  have p := ok _ hx _ hy xy a i
  have q := ok _ hx _ hb xb c i
  have r := ok _ hy _ hb ne (a.symm.trans c) i
  cases a₁ : σ x i <;> cases a₂ : σ y i <;> cases a₃ : σ b i <;> grind

omit [Fintype Q] [DecidableEq A] in
theorem Face.closed (F : Face δ z L G S) (ok : chart δ z L G σ) (i : Fin K)
    (hx : x ∈ S) (hy : y ∈ G) (hv : v ∈ L) (d : run δ (v++z) x = run δ (v++z) y) :
    y ∈ S := by
  by_cases eq : x = y
  · exact eq ▸ hx
  obtain ⟨b,hb,xb,eb⟩ := F.mate x hx v hv
  rwa [unique (ok v hv) i (F.sub hx) hy (F.sub hb) eq xb d eb]

omit [Fintype Q] [DecidableEq A] in
theorem Face.diff (F : Face δ z L G S) (P' : Face δ z L G P)
    (ok : chart δ z L G σ) (i : Fin K) : Face δ z L G (S \ P) := by
  refine ⟨Subset.trans sdiff_subset F.sub,?_⟩
  intro x hx v hv
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  obtain ⟨y,hy,ne,eq⟩ := F.mate x a v hv
  exact ⟨y,mem_sdiff.mpr ⟨hy,fun c ↦ b (P'.closed ok i c (F.sub a) hv eq.symm)⟩,ne,eq⟩

omit [DecidableEq A] in
theorem Face.cell_sub (F : Face δ z L G S) (hx : x ∈ S) :
    cell δ z L G x ⊆ S := fun _ hy ↦ (mem_filter.mp hy).2 S F hx

omit [DecidableEq A] in
theorem cell_face (ok : chart δ z L G σ) (i : Fin K) (hx : x ∈ core δ z L G m) :
    Face δ z L G (cell δ z L G x) ∧ x ∈ cell δ z L G x ∧
      (cell δ z L G x).card ≤ m := by
  obtain ⟨xg,S,F,xs,small⟩ := mem_filter.mp hx
  refine ⟨⟨filter_subset ..,?_⟩,mem_filter.mpr ⟨xg,fun _ _ h ↦ h⟩,
    (card_le_card (F.cell_sub xs)).trans small⟩
  intro y hy v hv
  obtain ⟨b,hb,ne,eq⟩ := F.mate y (F.cell_sub xs hy) v hv
  refine ⟨b,mem_filter.mpr ⟨F.sub hb,?_⟩,ne,eq⟩
  exact fun T H xt ↦ H.closed ok i ((mem_filter.mp hy).2 T H xt) (F.sub hb) hv eq

omit [DecidableEq A] in
theorem cell_swap (ok : chart δ z L G σ) (i : Fin K) (hx : x ∈ core δ z L G m)
    (hy : y ∈ cell δ z L G x) : x ∈ cell δ z L G y ∧ y ∈ core δ z L G m := by
  obtain ⟨F,a,b⟩ := cell_face ok i hx
  refine ⟨mem_filter.mpr ⟨F.sub a,?_⟩,
    mem_filter.mpr ⟨F.sub hy,_,F,hy,b⟩⟩
  intro T H yt
  by_contra xt
  have d := (mem_filter.mp hy).2 _ (F.diff H ok i) (mem_sdiff.mpr ⟨a,xt⟩)
  exact (mem_sdiff.mp d).2 yt

end Cerny189.Follow
