/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import BoundedTime177
public import OneWave177

/-!
# One reachable word whose letters have either bounded transient part or defect one
-/

@[expose] public section

noncomputable section

namespace Cerny177

open Finset Cerny104 Cerny105 Cerny123 Cerny149 Cerny174.Events Cerny175.Grid Cerny176.Design
open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D : ℝ} {f g : Q → ℝ}

namespace Quiet

open Cerny177.Short Cerny110
universe uA
variable {K H : ℕ}

def Mixed (K : ℕ) : ClassTest.{uQ,uA} := fun Q _ _ _ δ z ↦
  ∀ b ∈ z, Small δ K b ∨ Fintype.card Q ≤ (out δ [b]).card+1

theorem restricted_mixed (K : ℕ) : Restricted (Mixed.{uQ,uA} K) := by
  intro Q A _ _ δ z ok S cl b hb
  rcases ok b hb with thin | few
  · left
    have h : ThinWord K Q A δ [b] := by
      intro a ha
      rwa [List.mem_singleton.mp ha]
    exact restricted_thin K δ [b] h S cl b (by simp)
  right
  rw [local_rank,Fintype.card_coe]
  have h := restrict_size δ [b] S
  have := card_le_univ S
  omega

def mixedPrice (K H : ℕ) : ℝ := constant K H + 32*H

theorem mixed_detection (kh : 1 ≤ K) (big : 4*K ≤ H) (big' : 5 ≤ H)
    (sc : TransitiveAction δ) (np : 0 < Fintype.card Q) (hz : Mixed K Q A δ z) :
    Detect H (mixedPrice K H) δ z := by
  apply by_letters
  intro b hb v t y f β ε x nn bp mb _ quiet live dark
  have hk : 0 ≤ constant K H := by unfold constant; positivity
  rcases hz b hb with ⟨D,dk,hd⟩ | few
  · have t := Waves.single_scale sc nn bp mb quiet live dark dk hd rfl np kh big
    apply t.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold mixedPrice constant
    linarith only [Nat.cast_nonneg (α:=ℝ) H]
  have t := Waves.one_scale sc nn bp mb quiet live dark (Waves.one_missing few) rfl np big'
  exact t.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hk) (Nat.cast_nonneg _)) (sq_nonneg _))

theorem mixed_time (kh : 1 ≤ K) : Entire (Mixed.{uQ,uA} K) := by
  let H := 5+4*K
  have tp : 0 < mixedPrice K H := by unfold mixedPrice constant; positivity
  apply all_components _ (restricted_mixed K)
  exact uniform_detection (show 1 ≤ H by unfold H;omega) tp
    (fun _ _ h sc ↦ mixed_detection kh (by unfold H;omega) (by unfold H;omega)
      sc Fintype.card_pos h)

#print axioms mixed_time

end Quiet

end Cerny177
