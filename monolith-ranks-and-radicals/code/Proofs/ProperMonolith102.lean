/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import LeastImage102

/-!
# An action with a proper monolith cannot have simple complex augmentation algebra

This gives a negative answer to Rodaro and Venturi, arXiv:2612.02285v1, Remark 4.11.
The monolith need only be proper. Its saturated ideal is unrestricted.
-/

@[expose] public section

noncomputable section

namespace Cerny102

namespace Action

open Function

variable {Q : Type*} (M : Action Q)

/-- The exact extra saturation condition from Section 2 of Rodaro and Venturi.
A transformation collapsing every class must be constant. -/
def QuasiSimple : Prop :=
  ∃ s, M.Monolith s ∧ ∀ f, M.mem f →
    ((∀ x y, s x y → f x = f y) ↔ ∀ x y, f x = f y)

/-- A single test at a selected output, pulled back by every preceding word. -/
def pull (f : Q → Q) (b : Q) (x y : Q) : Prop :=
  ∀ u, M.mem u → (f (u x) = b ↔ f (u y) = b)

theorem pull_eqv (f : Q → Q) (b : Q) : Equivalence (M.pull f b) where
  refl _ _ _ := Iff.rfl
  symm h u hu := (h u hu).symm
  trans h₁ h₂ u hu := (h₁ u hu).trans (h₂ u hu)

theorem pull_stable (f : Q → Q) (b : Q) : M.Stable (M.pull f b) :=
  fun _ mw _ _ h _ mu ↦ h _ (M.seq mw mu)

variable [Fintype Q] [DecidableEq Q] (o : Q)

/-- The main result for any finite transformation monoid, with no connectivity,
synchronization or alphabet assumption. -/
theorem proper_monolith_not_simple {s : Q → Q → Prop} (hs : M.Monolith s) :
    ¬IsSimpleRing (M.algebra o) := by
  intro simple
  have fix : ∀ u, M.mem u → ∃ x, u x = x := fun _ hu ↦ M.fixed_of_monolith o hs hu
  obtain ⟨f, hf⟩ := M.has_least hs
  obtain ⟨p, q, npq, spq⟩ := hs.pair
  obtain ⟨w, mw, nw⟩ := M.distinguishes o hf.mem hf.var npq
  let a := land f (w p)
  let b := land f (w q)
  have ab : a.val ≠ b.val := nw
  have sab : s a.val b.val := hs.stable _ (M.seq mw hf.mem) _ _ spq
  obtain ⟨x, y, hxy⟩ := M.across o hs hf.mem hf.var
  obtain ⟨c, hc⟩ : ∃ c : Y f, ¬s a.val c.val := by
    by_cases h : s a.val (f x)
    · exact ⟨land f y, fun hy ↦ hxy (hs.eqv.trans (hs.eqv.symm h) hy)⟩
    · exact ⟨land f x, h⟩
  have ac : a.val ≠ c.val := fun e ↦ hc (e ▸ hs.eqv.refl a.val)
  have cb : c.val ≠ b.val := fun e ↦ hc (e.symm ▸ sab)
  have related : M.pull f b.val a.val c.val := by
    intro u hu
    by_cases v : Varies (localMap f u)
    · have hi := hf.rigid o fix hu v
      change (localMap f u a).val = b.val ↔ (localMap f u c).val = b.val
      rw [hi]
      simp [ab, cb]
    · have e : localMap f u a = localMap f u c :=
        Classical.byContradiction fun h ↦ v ⟨a, c, h⟩
      rw [show f (u a.val) = f (u c.val) from congrArg Subtype.val e]
  have forced := hs.least _ (M.pull_eqv f b.val) (M.pull_stable f b.val)
    ⟨a.val, c.val, ac, related⟩ _ _ sab
  obtain ⟨v, mv, nv⟩ := M.distinguishes o hf.mem hf.var ab
  have hi := hf.rigid o fix mv ⟨a, b, fun e ↦ nv (congrArg Subtype.val e)⟩
  have bad : (localMap f v a).val = b.val ↔ (localMap f v b).val = b.val := forced v mv
  rw [hi] at bad
  exact ab (bad.mpr rfl)

/-- Quasi-simplicity in the sense of Rodaro and Venturi excludes simple algebra. -/
theorem quasi_simple_not_simple (hq : M.QuasiSimple) : ¬IsSimpleRing (M.algebra o) := by
  obtain ⟨_, hs, _⟩ := hq
  exact M.proper_monolith_not_simple o hs

/-- Transition-table form of the result, using the complex augmentation algebra of all words. -/
theorem quasiDFA {A : Type*} (δ : A → Q → Q) (hq : (words δ).QuasiSimple) :
    ¬IsSimpleRing ((words δ).algebra o) :=
  (words δ).quasi_simple_not_simple o hq

end Action

#print axioms Action.proper_monolith_not_simple
#print axioms Action.quasi_simple_not_simple
#print axioms Action.quasiDFA

end Cerny102

