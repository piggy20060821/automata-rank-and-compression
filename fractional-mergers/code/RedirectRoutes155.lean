/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectBill155

/-!
# Automatic construction of the routes for a fixed interval

Select the smallest set containing S, closed except at the discarded
vertices. Each new vertex of its rooted forest then costs at most
one additional letter, and pays at most its depth times the allowed
missing-preimage charge.
-/

@[expose] public section

noncomputable section

namespace Cerny155.Redirect

open Finset Cerny104
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V : Finset Q} {L h d i : ℕ}

/-- This condition only requires a cheap arrow at each proper cut. -/
def Spans (δ : A → Q → Q) (S V : Finset Q) (d : ℕ) : Prop :=
  ∀ U, S ⊆ U → U ⊆ V → U.card < V.card →
    ∃ a, ∃ x ∈ U, δ a x ∈ V ∧ δ a x ∉ U ∧ (holes δ S V a).card ≤ d

/-- The smallest remnant admits cheap spanning paths whenever every
letter meets the corresponding budget. -/
theorem Window.smallest (w : Window δ S L h) :
    ∃ V, Remnant δ S V L ∧ ∀ d, (∀ a, (holes δ S V a).card ≤ d) → Spans δ S V d := by
  let B := univ \ S.biUnion (near δ L)
  let F := B.powerset.filter (fun U ↦ Remnant δ S U L)
  have ins (U : Finset Q) (r : Remnant δ S U L) : U ∈ F := by
    exact mem_filter.mpr ⟨mem_powerset.mpr
      (fun _ m ↦ mem_sdiff.mpr ⟨mem_univ _,r.ok _ m⟩),r⟩
  have u : Remnant δ S B L := by
    exact ⟨fun _ m ↦ mem_sdiff.mpr ⟨mem_univ _,w.guard.outside _ m⟩,
      fun _ m ↦ (mem_sdiff.mp m).2,fun _ _ _ m ↦ mem_sdiff.mpr ⟨mem_univ _,m⟩⟩
  obtain ⟨V,m,best⟩ := exists_min_image F card ⟨B,ins _ u⟩
  have r := (mem_filter.mp m).2
  refine ⟨V,r,?_⟩
  intro d b U su uv lt
  by_contra! no
  apply lt.not_ge
  apply best U
  apply ins U
  refine ⟨su,fun _ z ↦ r.ok _ (uv z),?_⟩
  intro a x hx e
  by_contra c
  exact (no a x hx (r.closed a x (uv hx) e) c).not_ge (b a)

omit [Fintype Q] in
private theorem build (sub : S ⊆ V) (r : Spans δ S V d) (len : S.card+i ≤ V.card) :
    ∃ U ⊆ V, S ⊆ U ∧ U.card = S.card+i ∧ ∃ f : Q → ℕ,
      (∀ x ∈ U, ∃ j ≤ i, ∃ c ≤ f x, Paid δ S V x j c ∧ c ≤ d*i) ∧
      2*(∑ x ∈ U, f x) ≤ d*i*(i+1) := by
  induction i with
  | zero =>
    refine ⟨S,sub,Subset.rfl,rfl,fun _ ↦ 0,?_,by simp⟩
    exact fun _ hx ↦ ⟨0,le_rfl,0,le_rfl,Paid.start hx,Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨U,uv,su,cnt,f,p,tot⟩ := ih (by omega)
    obtain ⟨a,x,hx,v,n,b⟩ := r U su uv (by omega)
    let g (z : Q) := if z ∈ U then f z else d*(i+1)
    refine ⟨insert (δ a x) U,insert_subset_iff.mpr ⟨v,uv⟩,
      su.trans (subset_insert _ _),?_,g,?_,?_⟩
    · rw [card_insert_of_notMem n,cnt,Nat.add_assoc]
    · intro z hz
      rcases mem_insert.mp hz with rfl|e
      · obtain ⟨j,hj,c,_,t,l⟩ := p x hx
        have le : c + (holes δ S V a).card ≤ d*(i+1) := by rw [Nat.mul_succ];omega
        exact ⟨j+1,by omega,_,by simpa [g,n] using le,Paid.step t a v,le⟩
      obtain ⟨j,hj,c,w,t,l⟩ := p z e
      exact ⟨j,by omega,c,by simpa [g,e] using w,t,by rw [Nat.mul_succ];omega⟩
    have prev : (∑ z ∈ U, g z) = ∑ z ∈ U, f z :=
      sum_congr rfl (fun z e ↦ by simp [g,e])
    have new : g (δ a x) = d*(i+1) := by simp [g,n]
    rw [sum_insert n,prev,new,Nat.mul_add]
    calc
      _ ≤ 2*(d*(i+1)) + d*i*(i+1) := Nat.add_le_add_left tot _
      _ = _ := by ring

omit [Fintype Q] in
/-- A forest chosen one vertex at a time bounds the sum of all path charges. -/
theorem Spans.routes (r : Spans δ S V d) (sub : S ⊆ V) :
    ∃ f : Q → ℕ,
      (∀ x ∈ V, ∃ i ≤ V.card-S.card, ∃ c ≤ f x, Paid δ S V x i c) ∧
      2*(∑ x ∈ V, f x) ≤ d*(V.card-S.card)*(V.card-S.card+1) := by
  have le := card_le_card sub
  obtain ⟨U,uv,_,c,f,p,z⟩ := build (i:=V.card-S.card) sub r (by omega)
  have e := eq_of_subset_of_card_le uv (by omega)
  subst U
  refine ⟨f,?_,z⟩
  intro x hx
  obtain ⟨j,hj,c,hc,t,_⟩ := p _ hx
  exact ⟨j,hj,c,hc,t⟩

/-- If every cut admits a letter with at most d missing preimages, the
survivors outside S pay the following quadratic price. In particular,
zero charge along a spanning forest gives a linear bound. -/
theorem Window.forest (w : Window δ S L h)
    (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ v : List A, ∀ x y, run δ v x = run δ v y)
    (size : 2 ≤ Fintype.card Q) (pos : S.Nonempty)
    (r : Remnant δ S V L) (span : Spans δ S V d) :
    4*h ≤ 4*(V.card-S.card) + d*(V.card-S.card)*(V.card-S.card+1) := by
  by_cases le : V.card-S.card ≤ h
  · obtain ⟨f,p,z⟩ := span.routes r.sub
    have t := w.bill sc reset size pos r f le p
    omega
  omega

#print axioms Window.smallest
#print axioms Window.forest

end Cerny155.Redirect
