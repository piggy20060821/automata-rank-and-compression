/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import BlockLogic157

/-!
# Origin blocks persist under arbitrary continuations
-/

@[expose] public section

noncomputable section

namespace Cerny157.Block

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny149 Cerny151 Cerny154 Cerny156.Rigid
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {𝒞 : Finset Q → Prop} {W F X Y I J P R : Finset Q} {a b x y z : Q}
    {u p v q w : List A} {h H L T M t k j : ℕ}

theorem Pack.keeps (pack : Pack δ H L T w X) (win : Window δ 𝒞 h L) (hh : h ≤ H)
    (wl : w.length + u.length ≤ T) (ix : x ∈ X) (iy : y ∈ X) (ne : x ≠ y) :
    run δ u x ≠ run δ u y := by
  obtain ⟨D,src,sep⟩ := pack
  intro e
  apply sep x ix y iy
  apply merge_joined win hh (w:=w ++ u) (by rw [List.length_append]; exact wl)
  · apply disjoint_left.mpr
    exact fun z i j ↦ ne (((src x ix).2 _ i).symm.trans ((src y iy).2 _ j))
  intro a ia b ib
  rw [run_cat,Function.comp_apply,Function.comp_apply,(src x ix).2 _ ia,(src y iy).2 _ ib]
  exact e

theorem Pack.same (pack : Pack δ H L T w X) (win : Window δ 𝒞 h L) (hh : h ≤ H)
    (wl : w.length + u.length ≤ T) : (go δ X u).card = X.card := by
  apply card_image_of_injOn
  intro x ix y iy eq
  exact by_contra fun ne ↦ pack.keeps win hh wl ix iy ne eq

theorem Pack.after (pack : Pack δ H L T w X) (u : List A) :
    Pack δ H L T (w ++ u) (go δ X u) := by
  obtain ⟨D,src,sep⟩ := pack
  have rep (x : Q) (i : x ∈ go δ X u) : ∃ z ∈ X, run δ u z = x := mem_go.mp i
  by_cases non : X.Nonempty
  · have : Nonempty Q := ⟨non.choose⟩
    choose! f use hit using rep
    refine ⟨fun y ↦ D (f y),?_,fun x ix y iy ↦ sep _ (use _ ix) _ (use _ iy)⟩
    intro x ix
    have h := src _ (use _ ix)
    refine ⟨h.1,fun z iz ↦ ?_⟩
    rw [run_cat,Function.comp_apply,h.2 _ iz,hit _ ix]
  have no (x : Q) (i : x ∈ go δ X u) : False := by
    obtain ⟨z,iz,_⟩ := rep x i
    exact non ⟨z,iz⟩
  exact ⟨D,fun x i ↦ (no x i).elim,fun x i ↦ (no x i).elim⟩

theorem start (win : Window δ 𝒞 h L) (hh : h ≤ H) (wl : w.length ≤ T)
    (safe : SafeSet δ H L T X) :
    (go δ X w).card = X.card ∧ Pack δ H L T w (go δ X w) := by
  have e : Pack δ H L T [] X := by
    refine ⟨fun x ↦ {x},?_,fun x ix y iy m ↦ safe x ix y iy (joined_singletons.mp m)⟩
    intro x _
    exact ⟨singleton_nonempty _, fun z i ↦ mem_singleton.mp i⟩
  exact ⟨e.same win hh (by simpa using wl),e.after w⟩

#print axioms Pack.keeps
#print axioms Pack.after
#print axioms start

end Cerny157.Block
