/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TwinEntry180
public import Swap187

/-!
# A decisive exchange at the beginning, against every word ending in the lost letter
-/

@[expose] public section

noncomputable section

namespace Cerny188

open Finset Cerny104 Cerny105 Cerny110
open scoped Classical

open Cerny187.Exchange

namespace Entry

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p r z : List A} {y : Q} {m n k H : ℕ} {t a b R : List A} {c d : A} {X Y S : Finset Q}

/-- A nonempty journey can be shortened from its left until its first
letter is indispensable. We never need to rearrange the rest. -/
theorem trim (p : List A) (dark : ¬ Lands δ v y ([c]++t))
    (lit : Lands δ v y ([c]++p++t)) :
    ∃ (a : A) (s : List A), Lands δ v y ([c,a]++s) ∧ ¬ Lands δ v y ([c]++s) := by
  induction p with
  | nil => exact (dark (by simpa using lit)).elim
  | cons a p ih =>
    by_cases h : Lands δ v y ([c]++p++t)
    · exact ih h
    exact ⟨a,p++t,by simpa using lit,by simpa using h⟩

theorem first (sc : TransitiveAction δ) (vis : y ∈ out δ v)
    (gone : y ∉ out δ (z++v)) :
    ∃ c ∈ z, ∃ (a : A) (s : List A), Lands δ v y ([c,a]++s) ∧ ¬ Lands δ v y ([c]++s) := by
  obtain ⟨c,hc,t,i,hit,dark⟩ := Cerny180.Twin.deletion_in vis gone
  obtain ⟨p,path⟩ := sc (run δ [c] i) i
  refine ⟨c,hc,trim p (t:=t) ?_ ?_⟩
  · intro h
    obtain ⟨j,_,hj⟩ := mem_go.mp h
    exact dark j hj
  apply mem_go.mpr
  exact ⟨i,mem_univ _,by
    simp only [run_cat,Function.comp_apply,path] at hit ⊢
    exact hit⟩

theorem weaken (sub : out δ a ⊆ out δ b) (hit : Lands δ v y (a++t)) :
    Lands δ v y (b++t) := by
  unfold Lands at *
  rw [List.append_assoc,out_append] at hit ⊢
  exact go_mono δ sub _ hit

theorem decisive (sc : TransitiveAction δ) (vis : y ∈ out δ v)
    (gone : y ∉ out δ (z++v)) :
    ∃ c ∈ z, ∃ (a : A) (s : List A), Lands δ v y ([c,a]++s) ∧
      ∀ b : List A, out δ b ⊆ out δ [c] → ¬ Lands δ v y (b++s) := by
  obtain ⟨c,hc,a,s,live,miss⟩ := first sc vis gone
  exact ⟨c,hc,a,s,live,fun _ sub h ↦ miss (weaken sub h)⟩

theorem any_prefix (sc : TransitiveAction δ) (vis : y ∈ out δ v)
    (gone : y ∉ out δ (z++v)) :
    ∃ c ∈ z, ∃ (a : A) (s : List A), Lands δ v y ([c,a]++s) ∧
      ∀ b : List A, ¬ Lands δ v y ((b++[c])++s) := by
  obtain ⟨c,hc,a,s,live,miss⟩ := decisive sc vis gone
  refine ⟨c,hc,a,s,live,fun b ↦ miss _ ?_⟩
  rw [out_append]
  exact go_mono δ (subset_univ _) _

#print axioms decisive
#print axioms any_prefix

end Entry

end Cerny188
