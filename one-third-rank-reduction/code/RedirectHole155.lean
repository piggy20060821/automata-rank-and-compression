/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectScale155

/-!
# Missing preimages in a long window

The proof grows a protected set one point per unit of time. Strict Hall
prevents the transfer of *every* new point to the discarded set.
-/

@[expose] public section

noncomputable section

namespace Cerny155.Redirect

open Finset Cerny104

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S Z V : Finset Q} {L h : ℕ}

private theorem escapes (w : Window δ S L h)
    (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ v : List A, ∀ x y, run δ v x = run δ v y)
    (size : 2 ≤ Fintype.card Q) (pos : S.Nonempty)
    (sub : S ⊆ Z) (safe : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → Apart δ (L+1) x y) :
    ∃ a, ∃ x ∈ Z, δ a x ∉ Z ∧ δ a x ∉ S.biUnion (near δ L) := by
  by_contra! no
  have inj (a : A) : Set.InjOn (δ a) ↑Z := by
    intro x hx y hy e
    by_contra ne
    exact safe x hx y hy ne [a] (by simp) e
  have closed (a : A) : Z.image (δ a) ⊆ Z := by
    by_contra c
    let I := Z.image (δ a)
    have m : I \ Z ⊆ S.biUnion (near δ L) := by
      intro y hy
      obtain ⟨d,b⟩ := mem_sdiff.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp d
      exact no a x hx b
    have smaller := w.strict _ m (sdiff_nonempty.mpr c)
    have cover : (I \ Z).biUnion (slotsOf (near δ L) S) ⊆ Z \ I := by
      intro z hz
      obtain ⟨y,hy,hzy⟩ := mem_biUnion.mp hz
      obtain ⟨hzs,hm⟩ := mem_filter.mp hzy
      refine mem_sdiff.mpr ⟨sub hzs,?_⟩
      intro hzi
      obtain ⟨x,hx,ex⟩ := mem_image.mp hzi
      obtain ⟨u,hu,eu⟩ := mem_image.mp (mem_sdiff.mp hy).1
      obtain ⟨n,v,hv,e⟩ := mem_near.mp hm
      have ne : x ≠ u := by
        intro f
        exact n (ex.symm.trans ((congrArg (δ a) f).trans eu))
      apply safe x hx u hu ne (a :: v) (by simp;omega)
      change run δ v (δ a x) = run δ v (δ a u)
      rw [ex,eu,e]
    have t := smaller.trans_le (card_le_card cover)
    have same : I.card = Z.card := card_image_of_injOn (inj a)
    have l := card_sdiff_add_card_inter I Z
    have r := card_sdiff_add_card_inter Z I
    rw [inter_comm Z I] at r
    omega
  have every (y : Q) : y ∈ Z := by
    obtain ⟨x,hx⟩ := pos
    obtain ⟨v,rfl⟩ := sc x y
    have m := sub hx
    clear hx
    induction v generalizing x with
    | nil => exact m
    | cons a v ih => exact ih _ (closed a (mem_image.mpr ⟨_,m,rfl⟩))
  have keep (v : List A) (x y : Q) (ne : x ≠ y) : run δ v x ≠ run δ v y := by
    induction v generalizing x y with
    | nil => exact ne
    | cons a v ih => exact ih _ _ (fun e ↦ ne (inj a (every x) (every y) e))
  obtain ⟨x,y,ne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card Q)
  obtain ⟨v,e⟩ := reset
  exact keep v x y ne (e x y)

/-- Every survivor set closed up to the deleted points has a missing preimage
outside the protected set if the window lasts longer than the number of other survivors. -/
theorem Window.hole (w : Window δ S L h)
    (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ v : List A, ∀ x y, run δ v x = run δ v y)
    (size : 2 ≤ Fintype.card Q) (pos : S.Nonempty)
    (sub : S ⊆ V) (ok : ∀ x ∈ V, x ∉ S.biUnion (near δ L))
    (closed : ∀ a x, x ∈ V → δ a x ∉ S.biUnion (near δ L) → δ a x ∈ V)
    (price : V.card < S.card + h) :
    ∃ a, ∃ y ∈ V, y ∉ S ∧ ∀ x ∈ V, δ a x ≠ y := by
  by_contra! full
  have grow (i : ℕ) (b : i ≤ h) :
      ∃ Z ⊆ V, S ⊆ Z ∧ Z.card = S.card + i ∧
        ∀ x ∈ Z, ∀ y ∈ V, x ≠ y → Apart δ (L+(h-i)) x y := by
    induction i with
    | zero =>
      exact ⟨S,sub,Subset.rfl,rfl,fun x hx y hy n ↦ w.guard.separated x hx y (ok _ hy) n⟩
    | succ i ih =>
      obtain ⟨Z,zv,sz,c,p⟩ := ih (by omega)
      obtain ⟨a,x,hx,out,d⟩ :=
        escapes w sc reset size pos sz (fun u hu y hy n ↦ (p u hu y (zv hy) n).down (by omega))
      refine ⟨insert (δ a x) Z,insert_subset_iff.mpr ⟨closed a x (zv hx) d,zv⟩,
        sz.trans (subset_insert _ _),?_,?_⟩
      · rw [card_insert_of_notMem out,c,Nat.add_assoc]
      intro u hu y hy n
      rcases mem_insert.mp hu with rfl|m
      · by_cases m : y ∈ S
        · exact (w.guard.separated y m _ d n.symm).symm.down (by omega)
        obtain ⟨q,hq,rfl⟩ := full a y hy m
        have t := p x hx q hq (fun e ↦ n (congrArg (δ a) e))
        exact (t.down (by omega : L+(h-(i+1))+1 ≤ L+(h-i))).next a
      exact (p u m y hy n).down (by omega)
  obtain ⟨Z,zv,_,c,_⟩ := grow h le_rfl
  have := card_le_card zv
  omega

#print axioms Window.hole

end Cerny155.Redirect
