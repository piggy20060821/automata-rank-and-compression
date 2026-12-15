/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Series117
public import Motion117

/-!
# Linear dependence on the deficit in the physical compression problem
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny104 Cerny105 Cerny110 Cerny114

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

omit [Fintype Q] in
theorem enlarge {Y : Finset Q} {N : ℕ → Q → Finset Q} {K : ℕ → ℕ}
    {C : ℕ → Finset Q} {a c : ℕ} (H : Run E N K C J Y c h a) (ah : a ≤ h) (ch : c ≤ h) :
    Run E N K C J Y h h h :=
  ⟨H.pair,H.ground,H.simple,H.nested,H.stays,H.prior,H.cap,H.bound,H.pivot,
    fun i m x u ↦ (H.outside i m x u).trans (Nat.add_le_add_left ah _),
    fun i m ↦ (H.budget i m).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ch) _)⟩

theorem moving_sparse (P : Stable δ v e) (G : Trail δ b L T' E)
    (err : (e+1)*Fintype.card Q ≤ h*h) (localE : 2*e+1 ≤ h) (z : (out δ v).card-2*b ≤ h) :
    Sparse E (near δ (out δ v)) (peak δ (out δ v)) (fun i ↦ label δ v (T' i))
      ((range L).filter (fun t ↦ E t ⊆ out δ v ∧ Calm δ v e t))
      (out δ v) h := by
  refine ⟨enlarge (moving_run P G err) localE z,?_⟩
  intro i mi
  let I := (range L).filter (fun t ↦ E t ⊆ out δ v ∧ Calm δ v e t)
  let S := label δ v (T' i)
  have valid : i<L := mem_range.mp (mem_filter.mp mi).1
  have time : Calm δ v e i := (mem_filter.mp mi).2.2
  have past : earlier I i ⊆ range i := fun _ m ↦ mem_range.mpr (mem_filter.mp m).2
  have two : 2*(positive E (earlier I i) S).card ≤ links δ i S S :=
    G.both valid.le past S
  have a : links δ i S S ≤ Fintype.card Q*(2*e+1) := by
    apply le_trans (b:=∑ _ ∈ S, (2*e+1))
    · exact sum_le_sum fun _ m ↦ P.crowd (G.hard _ valid) time m
    rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    exact Nat.mul_le_mul_right _ (card_le_univ _)
  change (positive E (earlier I i) S).card ≤ _
  nlinarith only [two,a,err,Nat.zero_le (Fintype.card Q),Nat.zero_le (h*h)]

theorem interior_linear (P : Stable δ v e) (G : Trail δ b L T' E)
    (enough : Fintype.card Q ≤ j*(e+1)) (err : (e+1)*Fintype.card Q ≤ h*h)
    (scale : 2*e+1 ≤ h) (z : (out δ v).card-2*b ≤ h) :
    ((range L).filter fun t ↦ E t ⊆ out δ v).card ≤
      3145984*h*(out δ v).card + width Q v*(j+1) := by
  have core := (moving_sparse P G err scale z).linear (by omega)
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

theorem compress_linear (P : Stable δ v e) (drop : ∃ w, (go δ X w).card < X.card)
    (big : 2 ≤ X.card) (station : X.card ≤ (out δ v).card)
    (enough : Fintype.card Q ≤ j*(e+1)) (err : (e+1)*Fintype.card Q ≤ h*h)
    (scale : 2*e+1 ≤ h) (z : (out δ v).card-2*X.card ≤ h) :
    ∃ w : List A, (go δ X w).card < X.card ∧
      w.length + ((out δ v).card-X.card+2).choose 2 ≤ (Fintype.card Q-X.card+2).choose 2 +
        (3145984*h*(out δ v).card + width Q v*(j+1)) := by
  obtain ⟨w,a,T,E,G⟩ := trail_exists drop
  exact ⟨w,a,(G.discount big station).trans
    (Nat.add_le_add_left (interior_linear P G enough err scale z) _)⟩

#print axioms compress_linear

end Cerny117
