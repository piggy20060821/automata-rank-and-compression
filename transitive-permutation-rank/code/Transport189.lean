/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Flight189

/-!
# No external merger, and a complete collapse or a bijection at a return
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


omit [Fintype Q] [DecidableEq A] in
theorem clear_fibre (hx : x ∉ bad δ R σ w) (xr : x ∈ R) :
    legal δ σ (R.filter fun y ↦ run δ w y = run δ w x) w := by
  intro a ha b hb ne _ i e
  obtain ⟨ar,ae⟩ := mem_filter.mp ha
  obtain ⟨br,be⟩ := mem_filter.mp hb
  exact hx (mem_filter.mpr ⟨xr,a,ar,b,br,ne,ae,be,i,e⟩)

omit [DecidableEq A] in
theorem Flight.no_cross (a : Flight δ z L U R G E σ) (ok : chart δ z L G σ)
    (i : Fin K) (sub : G ⊆ R) (base : [] ∈ L) (F : Face δ z L G S)
    (clean : Disjoint S E) (hu : u ∈ U) (xs : x ∈ S) (yr : y ∈ R)
    (eq : run δ (u++z) x = run δ (u++z) y) : y ∈ S := by
  by_cases xy : x = y
  · exact xy ▸ xs
  have q := a.wave ok i sub F clean hu
  obtain ⟨b,hb,xb,be⟩ := q.partner ((wave_ne σ i S x).mpr xs) base
  have bs := (wave_ne ..).mp hb
  have xr := sub (F.sub xs)
  have nf : x ∉ bad δ R σ (u++z) :=
    fun d ↦ a.safe x xr (disjoint_left.mp clean xs) _ hu (mem_union_left _ d)
  have yb := unique (clear_fibre nf xr) i (mem_filter.mpr ⟨xr,rfl⟩)
    (mem_filter.mpr ⟨yr,eq.symm⟩) (mem_filter.mpr ⟨sub (F.sub bs),be.symm⟩) xy xb eq be
  rwa [yb]

omit [Fintype Q] [DecidableEq A] in
theorem matched_size (ok : legal δ σ S w) (i : Fin K)
    (all : ∀ x ∈ S, ¬single δ S w x) : S.card = (go δ S w).card * 2 := by
  rw [card_eq_sum_card_fiberwise (s:=S) (t:=go δ S w) (f:=run δ w)
    (fun _ hx ↦ run_mem hx ..)]
  refine sum_const_nat ?_
  intro y hy
  refine le_antisymm (few_labels ok (Nat.zero_lt_of_lt i.isLt) y) ?_
  obtain ⟨x,hx,rfl⟩ := mem_go.mp hy
  have t := all x hx
  unfold single at t
  push Not at t
  obtain ⟨b,hb,eq,ne⟩ := t
  exact one_lt_card.mpr ⟨b,mem_filter.mpr ⟨hb,eq⟩,x,mem_filter.mpr ⟨hx,rfl⟩,ne⟩

omit [DecidableEq A] in
theorem Flight.bifurcate (a : Flight δ z L U R G E σ) (ok : chart δ z L G σ)
    (i : Fin K) (sub : G ⊆ R) (F : Face δ z L G S) (clean : Disjoint S E)
    (hu : u ∈ U) (back : go δ R u ⊆ R)
    (large : Disjoint (go δ S u) (core δ z L G (S.card-1))) :
    (Set.InjOn (run δ u) S ∧ Face δ z L G (go δ S u)) ∨
      (S.card = (go δ S u).card * 2 ∧ ∀ x ∈ S, ¬single δ S u x) := by
  by_cases many : ∀ x ∈ S, ¬single δ S u x
  · have lp : legal δ σ S u := by
      intro x hx y hy ne eq
      have xr := sub (F.sub hx)
      have good : x ∉ bad δ R σ (u++z) :=
        fun d ↦ a.safe x xr (disjoint_left.mp clean hx) _ hu (mem_union_left _ d)
      exact avoids xr (sub (F.sub hy)) ne good (by simp only [run_cat,Function.comp_apply,eq])
    exact Or.inr ⟨matched_size lp i many,many⟩
  push Not at many
  obtain ⟨x,hx,one⟩ := many
  have M := a.moves ok i sub F clean hu back
  let Y := bearing (act δ u (Follow.wave σ i S))
  have ss : Y ⊆ go δ S u := carrier_sub ..
  have yr : Y.card ≤ (go δ S u).card := card_le_card ss
  have rs : S.card ≤ Y.card := by
    by_contra! lt
    have xy := one.survives σ i hx
    exact disjoint_left.mp large (ss xy) (mem_filter.mpr
      ⟨M.sub xy,_,M,xy,Nat.le_sub_one_of_lt lt⟩)
  have inj : Set.InjOn (run δ u) S :=
    card_image_iff.mp (le_antisymm (go_le ..) (rs.trans yr))
  have eq : Y = go δ S u := eq_of_subset_of_card_le ss ((go_le ..).trans rs)
  exact Or.inl ⟨inj,eq ▸ (show Face δ z L G Y from M)⟩

end Cerny189.Follow
