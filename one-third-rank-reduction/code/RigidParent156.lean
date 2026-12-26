/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RigidPair156

/-!
# A single predecessor for all price thresholds and inherited weights
-/

@[expose] public section

noncomputable section

namespace Cerny156.Rigid

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny151 Cerny154


variable {Q K : Type*} [LinearOrder K] {X : Finset Q} {D : Q → Q → K}
  {x y : Q} {P : Q → Q → K}

/-- The two possible parents and children are compared at their first
contact with the old set. The predecessor chosen in this way works at
all later thresholds as well. -/
theorem choose_parent (non : X.Nonempty)
    (flip : ∀ a ∈ X, ∀ b ∈ X, D a b = D b a)
    (inherit : ∀ a ∈ X, ∀ b ∈ X, D a b ≤ max (P a x) (P b y)) :
    ∃ z ∈ X, ∃ c, (c = x ∨ c = y) ∧ ∀ u ∈ X, D z u ≤ P u c := by
  obtain ⟨a, ia, ma⟩ := exists_min_image X (fun a ↦ P a x) non
  obtain ⟨b, ib, mb⟩ := exists_min_image X (fun b ↦ P b y) non
  rcases le_total (P a x) (P b y) with l | l
  · refine ⟨a, ia, y, .inr rfl, fun u iu ↦ ?_⟩
    exact (inherit a ia u iu).trans (max_le (l.trans (mb u iu)) le_rfl)
  · refine ⟨b, ib, x, .inl rfl, fun u iu ↦ ?_⟩
    rw [flip b ib u iu]
    exact (inherit u iu b ib).trans (max_le le_rfl (l.trans (ma u iu)))

/-- If the pair test is a capacity, inherit the entire weight of the
chosen parent. The self-pair hypothesis only asks for twice the weight
to lie below the diagonal capacity, which may be the upper cap. -/
theorem copy_weight {f : Q → ℝ} {φ : K → ℝ}
    (non : X.Nonempty) (inc : Monotone φ)
    (flip : ∀ a ∈ X, ∀ b ∈ X, D a b = D b a)
    (inherit : ∀ a ∈ X, ∀ b ∈ X, D a b ≤ max (P a x) (P b y))
    (fits : ∀ a ∈ X, ∀ b ∈ X, f a + f b ≤ φ (D a b)) :
    ∃ z ∈ X, ∃ c, (c = x ∨ c = y) ∧
      ∀ u ∈ X, D z u ≤ P u c ∧ f z + f u ≤ φ (P u c) := by
  obtain ⟨z, iz, c, i, a⟩ := choose_parent non flip inherit
  exact ⟨z, iz, c, i, fun u hu ↦
    ⟨a u hu, (fits z iz u hu).trans (inc (a u hu))⟩⟩

section Physical

variable {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
  {𝒞 : Finset Q → Prop} {B : Finset Q} {p q u : List A}
  {h L M t : ℕ}

/-- A symmetric conflict at the indicated cost, in the sense of real
held labels at all allowed prefixes. -/
def Mutual (δ : A → Q → Q) (h L t : ℕ) (x y : Q) :=
  Separated δ h L t x y ∧ Separated δ h L t y x

theorem Mutual.flip (m : Mutual δ h L t x y) : Mutual δ h L t y x := m.symm

theorem Separated.more (s : Separated δ h L t x y) (l : t ≤ M) :
    Separated δ h L M x y :=
  fun p b i ↦ s p (by omega) i

theorem Separated.pull (s : Separated δ h L t (run δ u x) (run δ u y)) :
    Separated δ h L (u.length+t) x y := by
  intro p cost i j
  exact s (p ++ u) (by rw [List.length_append]; omega) (i.append u) (after j u)

theorem Mutual.pull (s : Mutual δ h L t (run δ u x) (run δ u y)) :
    Mutual δ h L (u.length+t) x y :=
  ⟨s.1.pull, s.2.pull⟩

theorem Mutual.more (s : Mutual δ h L t x y) (l : t ≤ M) :
    Mutual δ h L M x y :=
  ⟨s.1.more l, s.2.more l⟩

theorem resolve_physical {z w : Q} (g : Window δ 𝒞 h L) (use : 𝒞 B)
    (two : B ∩ out δ q ⊆ {x,y})
    (one : Mutual δ h L t (run δ (u ++ q) z) x)
    (other : Mutual δ h L t (run δ (u ++ q) w) y) :
    Mutual δ h L ((u ++ q).length+t) z w := by
  rw [run_cat, Function.comp_apply] at one other
  have swap : B ∩ out δ q ⊆ {y,x} := by rw [pair_comm]; exact two
  rw [List.length_append, Nat.add_assoc]
  apply Mutual.pull
  exact ⟨suffix_resolve g use two one.1 other.2, suffix_resolve g use swap other.1 one.2⟩

/-- A single predecessor works simultaneously for every natural-number
threshold, with the entire real input charged once. Large costs that no
longer fit in the horizon impose no condition. -/
theorem parent_physical (g : Window δ 𝒞 h L) (use : 𝒞 B)
    (two : B ∩ out δ q ⊆ {x,y}) (non : X.Nonempty) (u : List A) :
    ∃ z ∈ X, ∃ c, (c = x ∨ c = y) ∧
      ∀ w ∈ X, ∀ t, Mutual δ h L t (run δ (u ++ q) w) c →
        Mutual δ h L ((u ++ q).length+t) z w := by
  classical
  let E := fun t ↦ ∃ z ∈ X, Mutual δ h L t (run δ (u ++ q) z) x ∨
      Mutual δ h L t (run δ (u ++ q) z) y
  have ne : ∃ t, E t := by
    obtain ⟨a, ia⟩ := non
    refine ⟨L+1, a, ia, .inl ?_⟩
    constructor <;> intro p cost <;> omega
  obtain ⟨z, iz, m | m⟩ := show E (Nat.find ne) from Nat.find_spec ne
  · refine ⟨z, iz, y, .inr rfl, ?_⟩
    intro w iw t e
    have low := Nat.find_min' ne (show E t from ⟨w, iw, .inr e⟩)
    exact resolve_physical g use two (m.more low) e
  · refine ⟨z, iz, x, .inl rfl, ?_⟩
    intro w iw t e
    have low := Nat.find_min' ne (show E t from ⟨w, iw, .inl e⟩)
    exact (resolve_physical g use two e (m.more low)).flip

end Physical

#print axioms choose_parent
#print axioms copy_weight
#print axioms resolve_physical
#print axioms parent_physical

end Cerny156.Rigid
