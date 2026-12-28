/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Step173

/-!
# Simultaneous right-ideal requests and logical implication after an actual prefix
-/

@[expose] public section

noncomputable section

namespace Cerny175.Requests

open Finset Cerny104 Cerny105 Cerny110 Cerny171 Cerny173
open scoped Classical

universe uQ uI
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S P B Z : Finset Q} {u v w : List A} {q x y : Q}
    {s t a b c d p h σ θ ε : ℝ} {k j n J D r : ℕ}
    {I : Type uI} [Fintype I] {L : I → List A → Prop} {F G C : Finset I}

/-- Success persists. Each single request can be solved after every prefix,
in at most D further letters. The alphabet and request type may be unrelated. -/
structure Local (L : I → List A → Prop) (D : ℕ) : Prop where
  persists : ∀ i u v, L i u → L i (u ++ v)
  short : ∀ i u, ∃ v, v.length ≤ D ∧ L i (u ++ v)

/-- All named requests are met by one and the same word. -/
def Solves (L : I → List A → Prop) (F : Finset I) (w : List A) : Prop :=
  ∀ i ∈ F, L i w

/-- After u, every solution of G also finishes F. No shortest-word restriction. -/
def Suffices (L : I → List A → Prop) (F : Finset I) (u : List A) (G : Finset I) : Prop :=
  ∀ v, Solves L G v → Solves L F (u ++ v)

/-- A common price after all possible prefixes and logical simplifications. -/
def Hard (L : I → List A → Prop) (F : Finset I) (c : ℝ) : Prop :=
  ∀ u G, Suffices L F u G → c * ((#F : ℝ) - #G) ≤ u.length

/-- The minimum actual cost, using a dummy value if no solution exists. -/
def fee (L : I → List A → Prop) (F : Finset I) : ℝ :=
  if ex : ∃ n : ℕ, ∃ w, Solves L F w ∧ w.length = n then
    (Nat.find ex : ℝ)
  else 0

omit [Fintype I] in
theorem Local.finish (hL : Local L D) (F : Finset I) (u : List A) :
    ∃ v, v.length ≤ D * #F ∧ Solves L F (u ++ v) := by
  classical
  induction F using Finset.induction_on generalizing u with
  | empty => exact ⟨[],by simp,by simp [Solves]⟩
  | @insert i F hi ih =>
    obtain ⟨z,hz,ok⟩ := hL.short i u
    obtain ⟨v,hv,done⟩ := ih (u ++ z)
    refine ⟨z ++ v,?_,?_⟩
    · rw [List.length_append,card_insert_of_notMem hi,Nat.mul_succ]
      omega
    · intro l hl
      rw [← List.append_assoc]
      rcases mem_insert.mp hl with eq|hm
      · subst l
        exact hL.persists i _ v ok
      · exact done l hm

omit [Fintype I] in
theorem Local.find (hL : Local L D) (F : Finset I) :
    ∃ w, Solves L F w ∧ (w.length : ℝ) = fee L F := by
  obtain ⟨v,_,hv⟩ := hL.finish F []
  have ex : ∃ n : ℕ, ∃ w, Solves L F w ∧ w.length = n :=
    ⟨v.length,v,hv,rfl⟩
  obtain ⟨w,hw,he⟩ := Nat.find_spec ex
  exact ⟨w,hw,by rw [fee,dite_eq_left ex,he]⟩

omit [Fintype I] in
theorem Solves.pays (hw : Solves L F w) : fee L F ≤ w.length := by
  have ex : ∃ n : ℕ, ∃ w, Solves L F w ∧ w.length = n :=
    ⟨w.length,w,hw,rfl⟩
  rw [fee,dite_eq_left ex]
  exact Nat.cast_le.mpr (Nat.find_min' ex ⟨w,hw,rfl⟩)

omit [Fintype I] in
theorem Local.cap (hL : Local L D) (F : Finset I) :
    fee L F ≤ D * (#F : ℝ) := by
  obtain ⟨v,hv,ok⟩ := hL.finish F []
  simpa using ok.pays.trans (show (([] ++ v).length : ℝ) ≤ D * (#F : ℝ) by
    rw [List.nil_append]; exact_mod_cast hv)

omit [Fintype I] in
theorem Suffices.charge (h : Suffices L F u G) (hL : Local L D) :
    fee L F ≤ u.length + fee L G := by
  obtain ⟨w,hw,he⟩ := hL.find G
  have pay := (h w hw).pays
  rw [List.length_append,Nat.cast_add,he] at pay
  exact pay

omit [Fintype I] in
theorem Hard.no_free (hard : Hard L F c) (pc : 0 < c)
    (h : Suffices L F [] G) : #F ≤ #G := by
  have bd := hard [] G h
  rw [List.length_nil,Nat.cast_zero] at bd
  have hq : (#F : ℝ) ≤ #G := by
    by_contra! lt
    exact (not_lt_of_ge bd) (mul_pos pc (sub_pos.mpr lt))
  exact_mod_cast hq

#print axioms Local.finish
#print axioms Hard.no_free

end Cerny175.Requests
