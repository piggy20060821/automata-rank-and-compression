/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ReturnLaw192

/-!
# Rank from one flat interval for arbitrary source families
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Game

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b J K l m : ℕ} {q ρ σ ε : ℝ}

open Module
variable {X R : Set (Q → ℝ)} {U : Finset (Finset Q)} {t : ℕ}

/-- Every candidate in R has some test attaining at least the price h. -/
def floorAt (R : Set (Q → ℝ)) (U : Finset (Finset Q)) (h : ℝ) : Prop :=
  ∀ g ∈ R, ∃ S ∈ U, h ≤ test S g

omit [Fintype Q] [DecidableEq Q] in
theorem common_face (mid : midClosed R) (low : floorAt R U h)
    (live : ∃ g ∈ R, capped U h g) :
    ∃ S ∈ U, ∀ g ∈ R, capped U h g → test S g = h := by
  have e : {g | g ∈ R ∧ capped U h g}.Nonempty := live
  obtain ⟨S,s,eq⟩ := covered _ e
    (fun x hx y hy ↦ ⟨mid x hx.1 y hy.1,hx.2.mid hy.2⟩) U test
    (fun _ hx ↦ hx.2) (fun g hg ↦ low g hg.1)
  exact ⟨S,s,fun g hg cap ↦ eq g ⟨hg,cap⟩⟩

/-- The rows X need not belong to R. A single lower bound in R, a collection
of upper bounds on X, and the cost of a common return suffice. -/
theorem plateau (sc : TransitiveAction δ) (mid : midClosed R)
    (ret : Returns δ R p b) (pos : 0 < h) (low : floorAt R (deck δ U t) h)
    (live : X.Nonempty) (nn : ∀ f ∈ X, 0 ≤ f) (prob : ∀ f ∈ X, mass f = 1)
    (bound : Fintype.card Q ≤ finrank ℝ (rows δ X 0) + k)
    (upper : ∀ f ∈ X, capped (deck δ U (k+(b+t))) h f) (z : List A) :
    1 ≤ (out δ z).card*h := by
  obtain ⟨f,hf⟩ := live
  obtain ⟨g,hg,cg,_⟩ := ret.cap (nn f hf) (prob f hf) (t:=t) (U:=U) (h:=h) (by
    have e := (upper f hf).act (u:=[]) (n:=b+t) (by simp)
    rwa [act_nil] at e)
  obtain ⟨S,hs,tight⟩ := common_face mid low ⟨g,hg,cg⟩
  apply rank_from_test (F:=pre δ p S) sc (nn f hf) (prob f hf) pos _ z
  refine test_extend bound prob ?_ hf
  intro x hx u hu
  obtain ⟨y,hy,cy,must⟩ := ret.cap (act_nonneg δ u (nn x hx))
    ((mass_act δ u x).trans (prob x hx)) (t:=t) (U:=U) (h:=h)
    ((upper x hx).act (Nat.add_le_add_right hu _))
  exact must S hs (tight y hy cy)

#print axioms plateau

end Game

end Cerny192
