/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Links124

/-!
# A subcubic price from two words with a common oriented disagreement
-/

@[expose] public section

noncomputable section

namespace Cerny124

open Finset Cerny104 Cerny105 Cerny123

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y z : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t s : ℝ}

open Cerny110
variable {p q : Q} {T : Finset (List A)} {j : ℕ}

/-- Every differing row moves from the same p to the same q. -/
def Transfer (δ : A → Q → Q) (u v : List A) (p q : Q) : Prop :=
  (∃ x, run δ u x = p ∧ run δ v x = q) ∧
  ∀ y, run δ u y = run δ v y ∨ (run δ u y = p ∧ run δ v y = q)

omit [Fintype Q] [DecidableEq Q] in
theorem Transfer.before (H : Transfer δ u v p q) (b : run δ w z = x)
    (t : run δ u x = p ∧ run δ v x = q) :
    run δ (w++u) z = p ∧ run δ (w++v) z = q ∧
    ∀ y, run δ (w++u) y = run δ (w++v) y ∨ (run δ (w++u) y = p ∧ run δ (w++v) y = q) := by
  simp only [run_cat,Function.comp_apply,b]
  exact ⟨t.1,t.2,fun y ↦ H.2 _⟩

omit [Fintype Q] [DecidableEq Q] in
theorem split_cuts [DecidableEq A]
    (a : run δ u z = p) (b : run δ v z = q)
    (j : ∀ y, run δ u y = run δ v y ∨ (run δ u y = p ∧ run δ v y = q))
    (h : ∀ C : Q → Prop, (∃ x, C x) → (∃ x, ¬ C x) →
        ∃ w ∈ T, ¬ (C (run δ w p) ↔ C (run δ w q))) :
    Cuts δ z (T.image (u++·) ∪ T.image (v++·)) := by
  intro C m l
  obtain ⟨w,hw,sp⟩ := h _ m l
  have su : u++w ∈ T.image (u++·) ∪ T.image (v++·) :=
    mem_union_left _ (mem_image_of_mem _ hw)
  have sv : v++w ∈ T.image (u++·) ∪ T.image (v++·) :=
    mem_union_right _ (mem_image_of_mem _ hw)
  by_cases hp : C (run δ w p)
  · have hq : ¬ C (run δ w q) := fun e ↦ sp (iff_of_true hp e)
    refine ⟨_,su,_,sv,?_⟩
    simp only [run_cat,Function.comp_apply,a,b,hp,hq,true_and,not_false_eq_true]
    intro y e
    rcases j y with k|⟨k,_⟩
    · rwa [k]
    rwa [k]
  have hq : C (run δ w q) := by_contra fun e ↦ sp (iff_of_false hp e)
  refine ⟨_,sv,_,su,?_⟩
  simp only [run_cat,Function.comp_apply,a,b,hp,hq,true_and,not_false_eq_true]
  intro y e
  rcases j y with k|⟨_,k⟩
  · rwa [← k]
  rwa [k]

omit [Fintype Q] [DecidableEq Q] in
theorem split_cost [DecidableEq A] (T : Finset (List A)) (u v : List A) :
    ∑ w ∈ (T.image (u++·) ∪ T.image (v++·)), w.length ≤
      T.card * (u.length+v.length) + 2 * ∑ w ∈ T, w.length := by
  have one (w : List A) : ∑ t ∈ T.image (w++·), t.length =
      T.card * w.length + ∑ t ∈ T, t.length := by
    rw [sum_image (fun _ _ _ _ h ↦ List.append_cancel_left h)]
    simp [List.length_append,sum_add_distrib]
  have r := sum_union_inter (f:=List.length) (s₁:=T.image (u++·)) (s₂:=T.image (v++·))
  rw [one u,one v] at r
  rw [Nat.mul_add]
  omega

theorem Transfer.paid (H : Transfer δ u v p q) (sc : TransitiveAction δ)
    (e : Links δ p q) :
    Price δ (Fintype.card Q * (u.length + v.length + 3*(Fintype.card Q - 1))) := by
  classical
  intro z
  obtain ⟨x,m⟩ := H.1
  obtain ⟨w,c,a⟩ := sc.short z x
  obtain ⟨d,b,g⟩ := H.before a m
  obtain ⟨S,b1,b2,l⟩ := e.short
  refine ⟨_,split_cuts d b g l,(split_cost ..).trans ?_⟩
  rw [List.length_append,List.length_append]
  let n := Fintype.card Q
  have t : 2*(∑ t ∈ S, t.length) ≤ n*(n-1) := by
    rw [Nat.choose_two_right] at b2
    unfold n
    omega
  have q : w.length + u.length + (w.length + v.length) ≤
      u.length + v.length + 2*(n-1) := by unfold n; omega
  have r := Nat.add_le_add (Nat.mul_le_mul b1 q) t
  apply r.trans
  unfold n
  exact le_of_eq (by ring)

/-- The alphabet, the common set of changed inputs, and the rest of both
transformations are arbitrary. -/
theorem Transfer.bound (H : Transfer δ u v p q) (sc : TransitiveAction δ)
    (e : Links δ p q) (size : 2 ≤ Fintype.card Q) (t : List A) :
    ∃ w, (out δ w).card ≤ (out δ t).card ∧
      2*w.length^3 ≤ 27*(Fintype.card Q * (u.length + v.length + 3*(Fintype.card Q - 1))) *
        (Fintype.card Q)^2*((Fintype.card Q).choose 2)^2 :=
  (H.paid sc e).cost size t

theorem Transfer.simple (H : Transfer δ u v p q) (sc : TransitiveAction δ)
    (e : Simple δ) (ne : p ≠ q) (size : 2 ≤ Fintype.card Q) (t : List A) :
    ∃ w, (out δ w).card ≤ (out δ t).card ∧
      2*w.length^3 ≤ 27*(Fintype.card Q * (u.length + v.length + 3*(Fintype.card Q - 1))) *
        (Fintype.card Q)^2*((Fintype.card Q).choose 2)^2 :=
  H.bound sc (simple_links e ne) size t

#print axioms Transfer.bound
#print axioms Transfer.simple

end Cerny124
