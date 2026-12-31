/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PreparedTime188

/-!
# Transitions among any collection of cheap images modulo support implications
-/

@[expose] public section

noncomputable section

namespace Cerny188

open Finset Cerny104 Cerny105 Cerny110
open scoped Classical

open Cerny187.Exchange

open Cerny187.Low Cerny180.Thin

open Cerny123 Cerny149 Cerny174.Events Cerny175.Grid Cerny176.Design
open Cerny177 Cerny177.Quiet Cerny177.Short Cerny180.Bridge

open Cerny177.Waves Cerny179.Mark

namespace Join

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p r z : List A} {y : Q} {m n k H : ℕ} {t a b R : List A} {c d : A} {X Y S : Finset Q}
variable {F B : Finset Q} {E : List A → List A → Prop} {x : Q}
variable {P : Finset Q} {μ : Law A} {g : List A} {L : ℕ}

universe uI
variable {I : Type uI} {S₀ : I → Finset Q}

theorem walk (start : ∃ i, Cover δ E (S₀ i) X)
    (step : ∀ c ∈ z, ∀ i, ∃ j, Cover δ E (S₀ j) (go δ (S₀ i) [c])) :
    ∃ i, Cover δ E (S₀ i) (go δ X z) := by
  induction z generalizing X with
  | nil => rwa [go_nil]
  | cons c z ih =>
    obtain ⟨i,old⟩ := start
    obtain ⟨j,curr⟩ := step c List.mem_cons_self i
    change ∃ j, Cover δ E (S₀ j) (go δ X ([c]++z))
    rw [go_append]
    exact ih ⟨j,curr.trans (old.post [c])⟩ (fun d h ↦ step d (List.mem_cons_of_mem _ h))

theorem family (i : I) (g : I → List A)
    (cheap : ∀ j, (g j).length ≤ 2*Fintype.card Q + H)
    (h : ∀ c ∈ z, ∀ j, ∃ l, Cover δ (Step δ k H) (out δ (g l)) (out δ (g j++[c]))) :
    PreparedCases k H Q A δ z := by
  have st : ∃ j, Cover δ (Step δ k H) (out δ (g j)) univ := ⟨i,.sub (subset_univ _)⟩
  have nxt (c : A) (hc : c ∈ z) (j : I) :
      ∃ l, Cover δ (Step δ k H) (out δ (g l)) (go δ (out δ (g j)) [c]) := by
    simp only [← out_append]
    exact h c hc j
  obtain ⟨j,cv⟩ := walk (S₀:=fun j ↦ out δ (g j)) st nxt
  exact ⟨_,cheap j,cv⟩

theorem single (cheap : g.length ≤ 2*Fintype.card Q + H)
    (h : ∀ c ∈ z, Cover δ (Step δ k H) (out δ g) (out δ (g++[c]))) :
    PreparedCases k H Q A δ z :=
  family () (fun _ ↦ g) (fun _ ↦ cheap) (fun c hc _ ↦ ⟨(),h c hc⟩)

#print axioms family
#print axioms single

end Join

end Cerny188
