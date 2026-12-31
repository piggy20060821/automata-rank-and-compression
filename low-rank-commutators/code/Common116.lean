/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Payment116

/-!
# A single prescribed terminal state for all accessible images at once
-/

@[expose] public section

noncomputable section

namespace Cerny116

open Finset Cerny104 Cerny105 Cerny110 Cerny114

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

/-- When sending an extra point to q, the very same word w also sends some
member of every short full image to q. The member can depend on that image. -/
def Covers (δ : A → Q → Q) (q : Q) (b t : ℕ) : Prop :=
  ∀ x, ∃ w : List A, w.length ≤ b ∧ run δ w x = q ∧
    ∀ v : List A, v.length ≤ t → q ∈ out δ (v++w)

theorem obstruction (sc : TransitiveAction δ)
    (cheap : Exclude δ k l) (fail : ¬ Exclude δ (k+1) (t + (Fintype.card Q - 1 + l))) :
    ∃ q, Covers δ q (Fintype.card Q - 1 + l) t := by
  unfold Exclude at fail
  push Not at fail
  obtain ⟨S,h,bad⟩ := fail
  have pos : S.Nonempty := nonempty_iff_ne_empty.mpr (fun empty ↦
    bad [] (by simp) (by simp [empty]))
  obtain ⟨q,mq⟩ := pos
  obtain ⟨v,c,miss⟩ := cheap (S.erase q) (by have := card_erase_add_one mq; omega)
  have pin (u : List A) (d : u.length ≤ t + (Fintype.card Q - 1)) : q ∈ out δ (u++v) := by
    by_contra no
    apply bad (u++v) (by rw [List.length_append]; omega)
    refine disjoint_left.mpr ?_
    intro y my h
    have ne : y ≠ q := fun eq ↦ no (eq ▸ my)
    rw [out_append] at my
    exact disjoint_left.mp miss (go_sub _ _ _ my) (mem_erase.mpr ⟨ne,h⟩)
  have m := pin [] (by simp)
  rw [List.nil_append] at m
  obtain ⟨p,_,e⟩ := mem_go.mp m
  refine ⟨q,fun x ↦ ?_⟩
  obtain ⟨u,d,r⟩ := sc.short x p
  refine ⟨u++v,by rw [List.length_append]; omega,
    by rw [run_cat,Function.comp_apply,r,e],?_⟩
  intro w cw
  rw [← List.append_assoc]
  exact pin (w++u) (by rw [List.length_append]; omega)

theorem Covers.after (H : Covers δ x b t) (v : List A)
    (q : Q) :
    ∃ w : List A, w.length ≤ b ∧ run δ (v++w) q = x ∧
      ∀ u : List A, u.length + v.length ≤ t → x ∈ out δ (u++v++w) := by
  obtain ⟨w,c,e,h⟩ := H (run δ v q)
  refine ⟨w,c,by rw [run_cat,Function.comp_apply,e],?_⟩
  intro u cu
  exact h _ (by rwa [List.length_append])

/-- A continuation at a single endpoint attaches an occupied representative
from each possible paid image to its whole incoming fibre. -/
theorem Covers.join (H : Covers δ x b t)
    (f : List A) (y : Q) :
    ∃ w : List A, w.length ≤ b ∧ run δ w y = x ∧
      (∀ r, run δ f r = y → run δ (f++w) r = x) ∧
      ∀ u : List A, u.length + f.length ≤ t →
        ∃ s ∈ out δ u, run δ (f++w) s = x := by
  obtain ⟨w,c,e,h⟩ := H y
  refine ⟨w,c,e,fun r hr ↦ by rw [run_cat,Function.comp_apply,hr,e],?_⟩
  intro u cu
  have m := h (u++f) (by rw [List.length_append]; omega)
  rw [List.append_assoc,out_append] at m
  exact mem_go.mp m

/-- Distances relative to a particular paid image suffice for exclusion. -/
theorem by_relative (sc : TransitiveAction δ) (cheap : Exclude δ k l)
    (cost : v.length ≤ t)
    (separate : ∀ w : List A, w.length ≤ Fintype.card Q - 1 + l →
      run δ w y ∉ go δ (out δ v) w) :
    Exclude δ (k+1) (t + (Fintype.card Q - 1 + l)) := by
  by_contra fail
  obtain ⟨q,H⟩ := obstruction sc cheap fail
  obtain ⟨w,c,e,h⟩ := H y
  apply separate w c
  rw [e,← out_append]
  exact h v cost

#print axioms obstruction
#print axioms by_relative

end Cerny116
