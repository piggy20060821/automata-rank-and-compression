/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Redirect155

/-!
# Disjoint slots from strict expansion

This finite matching argument avoids additional imports outside the checkpoint's
existing dependency closure. First reserve a prescribed slot and match all the
omitted states. Then allow the prescribed slot as a second output at one state.
-/

@[expose] public section

namespace Cerny155.Redirect

open Finset Cerny104

variable {Q : Type*} {D Y : Finset Q} {N : Q → Finset Q} {f g : Q → Q} {d s : Q}

/-- A choice of one distinct permitted endpoint per member of the finite domain. -/
structure Matching (D : Finset Q) (N : Q → Finset Q) (f : Q → Q) : Prop where
  fits : ∀ d ∈ D, f d ∈ N d
  unique : ∀ d ∈ D, ∀ e ∈ D, f d = f e → d = e

variable [DecidableEq Q]

private theorem patch (p : Matching Y N f)
    (q : Matching (D \ Y) (fun x ↦ N x \ Y.biUnion N) g) :
    Matching D N (fun x ↦ if x ∈ Y then f x else g x) := by
  have inside (x : Q) (a : x ∈ Y) : f x ∈ Y.biUnion N :=
    mem_biUnion.mpr ⟨x,a,p.fits x a⟩
  constructor
  · intro x hx
    split
    · exact p.fits _ ‹_›
    · exact (mem_sdiff.mp (q.fits x (mem_sdiff.mpr ⟨hx,‹_›⟩))).1
  intro x hx y hy h
  split at h <;> split at h
  · exact p.unique _ ‹_› _ ‹_› h
  · have a := (mem_sdiff.mp (q.fits y (mem_sdiff.mpr ⟨hy,‹_›⟩))).2
    exact (a (h ▸ inside x ‹_›)).elim
  · have a := (mem_sdiff.mp (q.fits x (mem_sdiff.mpr ⟨hx,‹_›⟩))).2
    exact (a (h.symm ▸ inside y ‹_›)).elim
  · exact q.unique _ (mem_sdiff.mpr ⟨hx,‹_›⟩) _ (mem_sdiff.mpr ⟨hy,‹_›⟩) h

private theorem extend (m : s ∈ N d)
    (q : Matching (D.erase d) (fun x ↦ (N x).erase s) g) :
    Matching D N (fun x ↦ if x = d then s else g x) := by
  constructor
  · intro x hx
    split
    · subst x
      exact m
    · exact (mem_erase.mp (q.fits x (mem_erase.mpr ⟨‹_›,hx⟩))).2
  intro x hx y hy h
  split at h <;> split at h
  · exact Eq.trans (by assumption : x = d) (by assumption : y = d).symm
  · exact ((mem_erase.mp (q.fits y (mem_erase.mpr ⟨‹_›,hy⟩))).1 h.symm).elim
  · exact ((mem_erase.mp (q.fits x (mem_erase.mpr ⟨‹_›,hx⟩))).1 h).elim
  · exact q.unique _ (mem_erase.mpr ⟨‹_›,hx⟩) _ (mem_erase.mpr ⟨‹_›,hy⟩) h

private theorem shrink (s : Q) (b : ∀ X ⊆ D, X.Nonempty → X.card < (X.biUnion N).card) :
    ∀ X ⊆ D, X.card ≤ (X.biUnion fun x ↦ (N x).erase s).card := by
  intro X h
  rw [← erase_biUnion]
  rcases eq_empty_or_nonempty X with rfl | non
  · simp
  have t := b X h non
  by_cases k : s ∈ X.biUnion N
  · rw [card_erase_of_mem k]
    omega
  · rw [erase_eq_of_notMem k]
    exact t.le

/-- Finite Hall selection on an explicitly bounded domain. -/
theorem select (b : ∀ X ⊆ D, X.card ≤ (X.biUnion N).card) : ∃ f, Matching D N f := by
  induction D using Finset.strongInductionOn generalizing N with
  | _ D ih =>
    by_cases has : ∃ Y ⊂ D, Y.Nonempty ∧ Y.card = (Y.biUnion N).card
    · obtain ⟨Y,hY,nY,e⟩ := has
      obtain ⟨f,p⟩ := ih Y hY (N:=N) (fun X h ↦ b X (h.trans hY.1))
      have cut (X : Finset Q) (k : X ⊆ D \ Y) :
          X.card ≤ (X.biUnion fun x ↦ N x \ Y.biUnion N).card := by
        have dis : Disjoint X Y := disjoint_left.mpr (fun _ m ↦ (mem_sdiff.mp (k m)).2)
        have t := b (X ∪ Y) (union_subset (k.trans sdiff_subset) hY.1)
        rw [card_union_of_disjoint dis, union_biUnion] at t
        have v : X.biUnion N ∪ Y.biUnion N ⊆
            (X.biUnion (fun x ↦ N x \ Y.biUnion N)) ∪ Y.biUnion N := by
          intro z hz
          rcases mem_union.mp hz with i | j
          · by_cases r : z ∈ Y.biUnion N
            · exact mem_union.mpr (.inr r)
            obtain ⟨x,hx,n⟩ := mem_biUnion.mp i
            exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨x,hx,mem_sdiff.mpr ⟨n,r⟩⟩))
          exact mem_union.mpr (.inr j)
        have r := t.trans ((card_le_card v).trans (card_union_le ..))
        omega
      obtain ⟨g,q⟩ := ih (D \ Y) (sdiff_ssubset hY.1 nY) cut
      exact ⟨_,patch p q⟩
    rcases eq_empty_or_nonempty D with rfl | ⟨d,hd⟩
    · exact ⟨id, by constructor <;> simp⟩
    have t := b {d} (singleton_subset_iff.mpr hd)
    rw [card_singleton, singleton_biUnion] at t
    obtain ⟨s,m⟩ := card_pos.mp t
    have r (X : Finset Q) (h : X ⊆ D.erase d) (non : X.Nonempty) :
        X.card < (X.biUnion N).card := by
      have l : X ⊂ D := (ssubset_iff_of_subset (h.trans (erase_subset _ _))).mpr
        ⟨d,hd,fun q ↦ (mem_erase.mp (h q)).1 rfl⟩
      exact lt_of_le_of_ne (b X l.1) (fun k ↦ has ⟨X,l,non,k⟩)
    obtain ⟨g,q⟩ := ih (D.erase d) (erase_ssubset hd) (shrink s r)
    exact ⟨_,extend m q⟩

/-- Strict expansion reserves any prescribed right vertex for a second option. -/
theorem reserve (s : Q) (b : ∀ X ⊆ D, X.Nonempty → X.card < (X.biUnion N).card) :
    ∃ f, Matching D N f ∧ ∀ d ∈ D, f d ≠ s := by
  obtain ⟨f,p⟩ := select (shrink s b)
  exact ⟨f, ⟨fun x h ↦ (mem_erase.mp (p.fits _ h)).2,p.unique⟩,
    fun x h ↦ (mem_erase.mp (p.fits _ h)).1⟩

private def spare (f : Q → Q) (d s x : Q) : Finset Q :=
  if x = d then {f x,s} else {f x}

private theorem spare_mem {x y : Q} : y ∈ spare f d s x ↔ y = f x ∨ (x = d ∧ y = s) := by
  by_cases h : x = d <;> simp [spare,h]

variable {A : Type*} {δ : A → Q → Q} {S : Finset Q} {L : ℕ}

/-- A total branching choice. Only the output for the specified deleted state is doubled. -/
theorem branch (a : A)
    (good : ∀ y ∈ D, ∀ z ∈ N y, z ∈ S ∧
      ∃ v : List A, v.length ≤ L ∧ run δ v y = run δ v z)
    (b : ∀ X ⊆ D, X.Nonempty → X.card < (X.biUnion N).card)
    (hd : d ∈ D) (m : s ∈ N d) :
    ∃ c : Choice δ S D L, c.key = a ∧ s ∈ c.slots d ∧ (c.slots d).card = 2 ∧
      ∀ x ∈ D, x ≠ d → (c.slots x).card = 1 := by
  obtain ⟨f,p,n⟩ := reserve s b
  have fits : ∀ y ∈ D, ∀ z ∈ spare f d s y, z ∈ S ∧
      ∃ v : List A, v.length ≤ L ∧ run δ v y = run δ v z := by
    intro y hy z hz
    rcases spare_mem.mp hz with rfl | ⟨rfl,rfl⟩
    · exact good _ hy _ (p.fits _ hy)
    exact good _ hy _ m
  have inj : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ spare f d s x, z ∈ spare f d s y → x = y := by
    intro x hx y hy z i j
    rcases spare_mem.mp i with e | ⟨k,e⟩ <;> rcases spare_mem.mp j with v | ⟨r,v⟩
    · exact p.unique _ hx _ hy (e.symm.trans v)
    · exact (n _ hx (e.symm.trans v)).elim
    · exact (n _ hy (v.symm.trans e)).elim
    · exact k.trans r.symm
  refine ⟨⟨a,spare f d s,fits,inj⟩,rfl,spare_mem.mpr (.inr ⟨rfl,rfl⟩),?_,?_⟩
  · change (spare f d s d).card = 2
    simp [spare,n d hd]
  intro x _ nx
  change (spare f d s x).card = 1
  simp [spare,nx]

#print axioms reserve
#print axioms branch

end Cerny155.Redirect
