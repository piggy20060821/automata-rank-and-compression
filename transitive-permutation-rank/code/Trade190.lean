/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Ordered190

/-!
# Two against two is sufficient
-/

@[expose] public section

noncomputable section

namespace Cerny190

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Waves Cerny177.Quiet Cerny177.Short
open scoped Classical

namespace SignalTest

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y : Q} {u v w z : List A} {F : Finset Q}
    {I : Type} [Fintype I] {t : I → List A} {a : I → ℝ}
    {q s f : Q → ℝ} {b e r β C B : ℝ} {L H K l n : ℕ}

theorem four (U : u.length ≤ L) (V : v.length ≤ L) (W : w.length ≤ L) (Z : z.length ≤ L)
    (comp : ∀ p : Q, (if p = x then (1:ℝ) else 0) ≤
      hit δ F u p + hit δ F v p - (hit δ F w p + hit δ F z p)) :
    Exposes δ L 16 F := by
  let words : Bool × Bool → List A := fun i ↦
    if i.1 then (if i.2 then u else v) else (if i.2 then w else z)
  let costs : Bool × Bool → ℝ := fun i ↦ if i.1 then 1 else -1
  refine ⟨Bool × Bool,inferInstance,words,costs,x,?_,?_,?_,?_⟩
  · rintro ⟨i,j⟩
    cases i <;> cases j <;> simp only [words,Bool.false_eq_true,ite_true,ite_false] <;> assumption
  · simp [costs,Fintype.sum_prod_type]
  · have : (1:ℝ) ≤ Fintype.card Q := by
      exact_mod_cast (show 1 ≤ Fintype.card Q from Fintype.card_pos_iff.mpr ⟨x⟩)
    simp [costs,Fintype.sum_prod_type]
    linarith
  · intro p
    refine (comp p).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    simp [SignalTest.read,words,costs,Fintype.sum_prod_type]
    linarith

theorem Strict.exposes (s : Strict δ F L) : Exposes δ L 16 F := by
  obtain ⟨u,v,U,V,inc,x,h,g⟩ := s
  refine four (x:=x) U U V U ?_
  intro p
  by_cases hp : p = x
  · subst p
    simp [hit,h,g]
  · have a := inc p
    by_cases t : run δ v p ∈ F
    · simp [hit,hp,t,a t]
    · simp [hit,hp,t]
      split <;> norm_num

#print axioms four
#print axioms Strict.exposes

end SignalTest

end Cerny190
