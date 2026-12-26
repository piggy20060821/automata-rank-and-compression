/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import BlockMarks157
public import BlockIteration157

/-!
# Recovering high-price origin witnesses only at the terminal cut
-/

@[expose] public section

noncomputable section

namespace Cerny157.Block

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny149 Cerny151 Cerny154 Cerny156.Rigid
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {𝒞 : Finset Q → Prop} {W F X Y I J P R : Finset Q} {a b x y z : Q}
    {u p v q w : List A} {h H L T M t k j : ℕ}

theorem all_exclude (tri : NoTri δ h L M W) (sc : TransitiveAction δ)
    (nw : W.Nonempty) (must : holds δ W (2 * Fintype.card Q))
    (hh : h + 2 * Fintype.card Q ≤ H) (tl : t + 2 * Fintype.card Q ≤ T)
    (price : t + L ≤ T + M)
    (clique : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Mutual δ h L t a b)
    (all : ∀ a ∈ I, ∀ b ∈ J, Mutual δ h L t a b) :
    Excludes δ H L T I J := by
  intro p pl keep y iy hit
  obtain ⟨q,ql,fy⟩ := mark (q:=[]) (p:=p) sc nw hit
  rw [List.append_nil] at fy
  obtain ⟨x,ix,m⟩ := keep q (by omega)
  obtain ⟨u,ul,fx⟩ := mark sc nw m
  have l : (u ++ q).length ≤ 2 * Fintype.card Q := by rw [List.length_append]; omega
  have e := go_mono δ (forced_more δ W u q) p fy
  have unique (z : Q) (iz : z ∈ I) (mz : z ∈ out δ ((u ++ q) ++ p)) : z = x :=
    tri.unique sc nw (by omega) l ix fx e clique (fun a ia ↦ all a ia y iy) iz mz
  apply (all x ix y iy).1 ((u ++ q) ++ p) (by rw [List.length_append]; omega)
    (keep.only (by omega) unique)
  rw [out_append]
  exact go_mono δ (must.here l) p e

/-- Only two extra prepends are charged, no matter how many blocks were
inserted. The third prepend is used only to rule out a triangle. -/
theorem Pack.apart (pack : Pack δ H L T w X) (win : Window δ 𝒞 h L)
    (tri : NoTri δ h L M W) (sc : TransitiveAction δ)
    (nw : W.Nonempty) (must : holds δ W (2 * Fintype.card Q))
    (hh : h + 2 * Fintype.card Q ≤ H) (tl : t + 2 * Fintype.card Q ≤ T)
    (price : t + L ≤ T + M) (wl : w.length ≤ t) :
    Apart δ h L t w X := by
  obtain ⟨D,src,sep⟩ := pack
  have clique (x : Q) (ix : x ∈ X) (a : Q) (ia : a ∈ D x)
      (b : Q) (ib : b ∈ D x) (ne : a ≠ b) : Mutual δ h L t a b :=
    (merge_edge win ne (((src x ix).2 _ ia).trans ((src x ix).2 _ ib).symm)).more wl
  intro x ix y iy _
  by_contra no
  have e (a : Q) (ia : a ∈ D x) (b : Q) (ib : b ∈ D y) : Mutual δ h L t a b :=
    by_contra fun m ↦ no ⟨a,b,(src x ix).2 _ ia,(src y iy).2 _ ib,m⟩
  exact sep x ix y iy
    ⟨all_exclude tri sc nw must hh tl price (clique x ix) e,
     all_exclude tri sc nw must hh tl price (clique y iy)
       (fun a ia b ib ↦ (e b ib a ia).flip)⟩

#print axioms all_exclude
#print axioms Pack.apart

end Cerny157.Block
