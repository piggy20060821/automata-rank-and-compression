/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import UniformShort177

/-!
# Explicit physical witnesses for every requested accuracy
-/

@[expose] public section

noncomputable section

namespace Cerny177.Short

open Finset Cerny104 Cerny105 Cerny110 Cerny171 Cerny173 Cerny173.Scale Cerny176.Traces
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w : List A} {c x b E : ℝ} {a i j k d h m n r K L U V W T B : ℕ}

open Cerny174.Events

/-- If uniform subcubic time fails, the same two positive integers work at
every accuracy. The class H and both type universes can be chosen freely. -/
theorem failure_samples {H : ClassTest.{uQ,uA}} (bad : ¬ Uniform H) :
    ∃ a L : ℕ, 1 ≤ a ∧ 1 ≤ L ∧ ∀ j : ℕ,
      ∃ (Q : Type uQ) (A : Type uA) (_ : Fintype Q) (_ : DecidableEq Q)
        (_ : Nonempty Q) (δ : A → Q → Q) (z p : List A),
      H Q A δ z ∧ TransitiveAction δ ∧ Slow δ a #(out δ z) ∧ j ≤ Fintype.card Q ∧
        Hard δ (out δ p) ((L:ℝ)/(Fintype.card Q:ℝ)^2) ∧
        j*p.length ≤ (Fintype.card Q)^3 ∧
        Fintype.card Q ≤ 2*a*(#(out δ p)-#(out δ z)) := by
  obtain ⟨a,L,pa,pl,miss⟩ := on_failure bad
  refine ⟨a,L,pa,pl,?_⟩
  intro j
  have wrong := miss j
  unfold Excludes at wrong
  push Not at wrong
  obtain ⟨Q,A,f,d,ne,action,z,p,ok,sc,slow,big,hard,cheap,large,_⟩ := wrong
  exact ⟨Q,A,f,d,ne,action,z,p,ok,sc,slow,big,hard,cheap,large⟩

#print axioms failure_samples

end Cerny177.Short
