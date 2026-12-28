/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Split189

/-!
# Finite assembly from a physical price, a rank estimate and strong connectivity
-/

@[expose] public section

noncomputable section

namespace Cerny189.Follow

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Cerny188.Charts Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}
    {G S P E X : Finset Q} {x y b : Q} {m s j : ℕ} {p : List A}


open Cerny169

/-- One library and the same set G work for every support threshold and menu. -/
theorem package [Nonempty Q] (sc : TransitiveAction δ) (frame : R = out δ p)
    (paid₀ : paid δ R σ θ) (pos : 0 < K) (nn : 0 ≤ θ) (z : List A)
    (room : Fintype.card Q < (e+1)*k) (ph : 1 ≤ h)
    (budget : j*mixingCost (Fintype.card Q)+p.length ≤ B)
    (keep : ∀ w : List A, w.length ≤ j*mixingCost (Fintype.card Q) →
      R.card ≤ (go δ R (w++p)).card + s) :
    ∃ L G, Library δ z B h k e L ∧ chart δ z L G σ ∧ G ⊆ R ∧
      ((R \ G).card : ℝ) ≤ ((h+1)^k : ℕ) * (3 * θ * (k*B + z.length : ℕ)) ∧
      (∀ m : ℕ, min ((core δ z L G m).card : ℝ) (R \ core δ z L G m).card ≤
        2*(bill189 B h k e z.length θ (R \ G).card * m + 3*s + R.card/(4:ℝ)^j)) ∧
      ∀ U, menu B h U → ∀ m : ℕ, ∃ X : Finset Q, (X.card : ℝ) ≤
        bill189 B h k e z.length θ (R \ (G \ core δ z L G (m-1))).card * m ∧
        ∀ x ∈ core δ z L G m, x ∉ X →
          let C := cell δ z L G x
          ∀ u ∈ U,
            (∀ a ∈ C, ∀ y ∈ R, run δ (u++z) a = run δ (u++z) y → y ∈ C) ∧
            (go δ R u ⊆ R →
              (Set.InjOn (run δ u) C ∧ Face δ z L G (go δ C u)) ∨
              (C.card = (go δ C u).card * 2 ∧ ∀ a ∈ C, ¬single δ C u a)) := by
  obtain ⟨L,lib⟩ := library δ z B h room
  have ok := healthy_chart δ z L R σ
  have sub := healthy_sub δ z L R σ
  exact ⟨L,_,lib,ok,sub,lib.defect paid₀ pos nn,
    lib.dichotomy sc frame paid₀ pos nn ok sub ph budget keep,
    fun _ mv ↦ lib.alternatives paid₀ pos nn ok sub mv⟩

#print axioms search
#print axioms library
#print axioms Delta.follows
#print axioms Delta.transmit
#print axioms visit_price
#print axioms Library.charge
#print axioms cell_face
#print axioms Face.silent
#print axioms single_iff
#print axioms Library.defect
#print axioms Library.flight
#print axioms Flight.moves
#print axioms Flight.no_cross
#print axioms Flight.bifurcate
#print axioms Flight.escape
#print axioms either_mass
#print axioms Library.dichotomy
#print axioms Library.alternatives
#print axioms package

end Cerny189.Follow
