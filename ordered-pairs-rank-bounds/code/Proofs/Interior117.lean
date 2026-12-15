/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Motion117

/-!
# A first compression discounted by a count of the actual interior marks
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny104 Cerny105 Cerny110 Cerny114

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

variable {p : ℕ}

theorem moving_count (P : Stable δ v e) (G : Trail δ b L T' E)
    (enough : Fintype.card Q ≤ j*(e+1)) (err : (e+1)*Fintype.card Q ≤ h*h)
    (scale : 4*e+3 ≤ h) (limit : (out δ v).card ≤ 2^p*h) :
    ((range L).filter fun t ↦ E t ⊆ out δ v).card ≤
      ((6*p+2)*((out δ v).card-2*b)+19*h)*(out δ v).card + width Q v*(j+1) := by
  have core := (moving_run P G err).adaptive (by omega) limit
  have loss := calm_exceptions δ v enough L
  have sub : ((range L).filter fun t ↦ E t ⊆ out δ v) ⊆
      ((range L).filter fun t ↦ E t ⊆ out δ v ∧ Calm δ v e t) ∪
        ((range L).filter fun t ↦ ¬Calm δ v e t) := by
    intro t m
    obtain ⟨mt,a⟩ := mem_filter.mp m
    by_cases c : Calm δ v e t
    · exact mem_union_left _ (mem_filter.mpr ⟨mt,a,c⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mt,c⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add core loss))

/-- In this statement the order of the alphabet is unrestricted and X need
not be a full image. Original letters, including the exceptional times,
are counted. -/
theorem compress (P : Stable δ v e) (drop : ∃ w, (go δ X w).card < X.card)
    (big : 2 ≤ X.card) (station : X.card ≤ (out δ v).card)
    (enough : Fintype.card Q ≤ j*(e+1)) (err : (e+1)*Fintype.card Q ≤ h*h)
    (scale : 4*e+3 ≤ h) (limit : (out δ v).card ≤ 2^p*h) :
    ∃ w : List A, (go δ X w).card < X.card ∧
      w.length + ((out δ v).card-X.card+2).choose 2 ≤ (Fintype.card Q-X.card+2).choose 2 +
        (((6*p+2)*((out δ v).card-2*X.card)+19*h)*(out δ v).card + width Q v*(j+1)) := by
  obtain ⟨w,a,T,E,G⟩ := trail_exists drop
  exact ⟨w,a,(G.discount big station).trans
    (Nat.add_le_add_left (moving_count P G enough err scale limit) _)⟩

#print axioms moving_count
#print axioms compress

end Cerny117
