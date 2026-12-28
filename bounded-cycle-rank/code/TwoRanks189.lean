/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Every189

/-!
# Finite arbitrary-ratio criterion with two genuine rank hypotheses
-/

@[expose] public section

noncomputable section

namespace Cerny189.Small

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Cerny189.Follow Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}
    {G S P E X : Finset Q} {x y b : Q} {m s j q a c : ℕ} {p : List A}
    {I : Type*} [DecidableEq I] {J : Finset I} {g : I → Q → ℝ} {f : Q → ℝ}


open Cerny169

theorem dichotomy [Nonempty Q] (lib : Library δ z B h k e L) (ph : 1 ≤ h)
    (sc : TransitiveAction δ) (frame : R = out δ p)
    (sz : Cap δ R z ((k+1)*B) q c) (sub : G ⊆ R) (ok : thin δ z L G q)
    (budget : j*mixingCost (Fintype.card Q)+p.length ≤ B)
    (keep : ∀ w : List A, w.length ≤ j*mixingCost (Fintype.card Q) →
      R.card ≤ (go δ R (w++p)).card + s) (m : ℕ) :
    min ((live δ z L G m).card : ℝ) (R \ live δ z L G m).card ≤
      2*(fee q e h k c m (R \ G).card + 3*s + R.card/(4:ℝ)^j) := by
  have l := (live_sub δ z L G m).trans sub
  have inv (w : List A) (time : w.length ≤ j*mixingCost (Fintype.card Q)) :
      ((sources δ (live δ z L G m) (w++p) (R \ live δ z L G m)).card : ℝ) ≤
        fee q e h k c m (R \ G).card + 2*s := by
    have cheap : (w++p).length ≤ B := by rw [List.length_append]; omega
    have back : go δ R (w++p) ⊆ R := by rw [go_append]; exact (go_sub ..).trans frame.ge
    exact_mod_cast escape lib ph sz sub ok cheap back (keep _ time) m
  exact (either_mass sc frame l (by positivity) keep inv).trans (le_of_eq (by ring))

/-- The same tests work at all support thresholds, with no colour or orbit hypothesis. -/
theorem two_ranks [Nonempty Q] (sc : TransitiveAction δ) (pr : R = out δ p)
    (pz : X = out δ z) {ρ : ℝ} (nn : 0 ≤ ρ) (bal : (R.card : ℝ) = ρ*X.card)
    (room : Fintype.card Q < (e+1)*k) (ph : 1 ≤ h)
    (budget : j*mixingCost (Fintype.card Q)+p.length ≤ B)
    (charge : (s:ℝ) + ρ*a + R.card/(4:ℝ)^j + max 0 ((R.card : ℝ) - q*X.card) ≤ c)
    (first : ∀ w : List A, w.length ≤ j*mixingCost (Fintype.card Q) →
      R.card ≤ (go δ R (w++p)).card + s)
    (second : ∀ w : List A, w.length ≤ j*mixingCost (Fintype.card Q) →
      ∀ u : List A, u.length ≤ (k+1)*B →
        X.card ≤ (go δ X ((w++p)++(u++z))).card + a) :
    Cap δ R z ((k+1)*B) q c ∧
      ∃ L G, Library δ z B h k e L ∧ G ⊆ R ∧
        (R \ G).card ≤ (h+1)^k*((q+1)*c) ∧ thin δ z L G q ∧
        ∀ m : ℕ, min ((live δ z L G m).card : ℝ) (R \ live δ z L G m).card ≤
          2*(fee q e h k c m (R \ G).card + 3*s + R.card/(4:ℝ)^j) := by
  have sz := from_returns sc pr pz nn bal charge first second
  obtain ⟨L,lib⟩ := library δ z B h room
  obtain ⟨G,sub,num,ok⟩ := domain lib sz
  exact ⟨sz,L,G,lib,sub,num,ok,dichotomy lib ph sc pr sz sub ok budget first⟩

#print axioms restrictions
#print axioms narrow.layer
#print axioms narrow.shell
#print axioms from_returns
#print axioms domain
#print axioms visits
#print axioms route
#print axioms full_push
#print axioms alternatives
#print axioms escape
#print axioms dichotomy
#print axioms two_ranks

end Cerny189.Small
