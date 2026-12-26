/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import BlockBasis157

/-!
# Strict enlargement and elimination of a compulsory binary choice
-/

@[expose] public section

noncomputable section

namespace Cerny157.Block

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny149 Cerny151 Cerny154 Cerny156.Rigid
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {𝒞 : Finset Q → Prop} {W F X Y I J P R : Finset Q} {a b x y z : Q}
    {u p v q w : List A} {h H L T M t k j : ℕ}

theorem Kept.ne (e : Kept δ H p I) : I.Nonempty := by
  obtain ⟨x,ix,_⟩ := e [] (Nat.zero_le _)
  exact ⟨x,ix⟩

/-- The entire inverse image of the block meets every relevant image. -/
theorem Kept.required (e : Kept δ H p I) (hh : h ≤ H) :
    Required δ (univ.filter fun x ↦ run δ p x ∈ I) h := by
  intro u l
  obtain ⟨x,ix,hit⟩ := e u (l.trans hh)
  obtain ⟨y,hy⟩ := in_range.mp hit
  rw [run_cat,Function.comp_apply] at hy
  exact ⟨y,mem_filter.mpr ⟨mem_univ _,hy ▸ ix⟩⟩

theorem merge_excludes (win : Window δ 𝒞 h L) (hh : h ≤ H) (wl : w.length ≤ T)
    (dis : Disjoint I J)
    (coal : ∀ x ∈ I, ∀ y ∈ J, run δ w x = run δ w y) :
    Excludes δ H L T I J := by
  intro p budget m y iy ip
  obtain ⟨z,hz⟩ := in_range.mp ip
  have iz : z ∈ univ.filter (fun a ↦ run δ p a ∈ I) := by
    apply win.rigid (m.required hh) (w:=p ++ w) (by rw [List.length_append]; omega)
    intro u hu
    rw [run_cat,Function.comp_apply,Function.comp_apply,hz]
    exact coal _ (mem_filter.mp hu).2 _ iy
  have i := (mem_filter.mp iz).2
  rw [hz] at i
  exact disjoint_left.mp dis i iy

theorem merge_joined (win : Window δ 𝒞 h L) (hh : h ≤ H) (wl : w.length ≤ T)
    (dis : Disjoint I J)
    (coal : ∀ x ∈ I, ∀ y ∈ J, run δ w x = run δ w y) :
    Joined δ H L T I J :=
  ⟨merge_excludes win hh wl dis coal,
    merge_excludes win hh wl dis.symm fun y iy x ix ↦ (coal x ix y iy).symm⟩

/-- The union of the two candidate blocks is required even after the
entire earlier input allowed in the block predicate. -/
theorem candidate_hit (hit : Required δ F (H+L)) (wl : (w ++ q).length ≤ T)
    (two : F ∩ out δ q ⊆ {a,b}) (budget : p.length + T ≤ L) :
    Kept δ H p (pull δ (w ++ q) a ∪ pull δ (w ++ q) b) := by
  intro u ul
  obtain ⟨x,ix⟩ := hit ((u ++ p) ++ (w ++ q)) (by
    rw [List.length_append,List.length_append]; omega)
  have m := left_sub δ w q (in_range.mpr ⟨run δ (u ++ p) x,rfl⟩)
  rw [run_cat δ (u ++ p),Function.comp_apply] at ix
  refine ⟨_,?_,in_range.mpr ⟨x,rfl⟩⟩
  have e := two (mem_inter.mpr ⟨ix,m⟩)
  simpa only [mem_union,in_pull,mem_insert,mem_singleton] using e

/-- This operation uses the same real history p throughout and incurs no
additional cost in the conflict parameter T. -/
theorem resolve (hit : ∀ p : List A, p.length + T ≤ L → Kept δ H p (P ∪ R))
    (left : Joined δ H L T I P) (right : Joined δ H L T J R) :
    Joined δ H L T I J := by
  constructor
  · intro p budget keep
    apply right.2 p budget
    intro u ul
    obtain ⟨x,ix,m⟩ := hit p budget u ul
    exact ⟨x,(mem_union.mp ix).resolve_left
      (fun i ↦ left.1 p budget keep x i (left_sub _ _ _ m)),m⟩
  · intro p budget keep
    apply left.2 p budget
    intro u ul
    obtain ⟨x,ix,m⟩ := hit p budget u ul
    exact ⟨x,(mem_union.mp ix).resolve_right
      (fun i ↦ right.1 p budget keep x i (left_sub _ _ _ m)),m⟩

#print axioms merge_joined
#print axioms candidate_hit
#print axioms resolve

end Cerny157.Block
