/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Peeling149
public import Pinning116

/-!
# From two slow processes to an obstruction on an individual letter
-/

@[expose] public section

noncomputable section

namespace Cerny149

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A}
    {n m k j t H L B J K D T G N : ℕ} {d b ε : ℝ} {f g h r : Q → ℝ} 
    {a : A} {w₀ : List A}

theorem force_twin (sc : TransitiveAction δ)
    (mix : Spread δ (ones univ - b • ones X) B ε) (hb : 0 ≤ b)
    (hard : Hard δ X H) (drop : ∃ w, (go δ X w).card < X.card)
    (pin : Cerny116.Pinned δ v z J)
    (enough : b+ε < (k:ℝ)) (pk : 1 ≤ k)
    (width : Fintype.card Q + v.length + D ≤ N)
    (time : B + 9*k*N ≤ H) (limit : B + 9*k*N ≤ J) :
    ∃ a P R, Twin δ D (4*N) a P R := by
  have c : N ≤ k*N := Nat.le_mul_of_pos_left N pk
  have l : k*(5*N + (Fintype.card Q - 1)) ≤ k*(6*N) :=
    Nat.mul_le_mul_left _ (by omega)
  have h : (k-1)*(5*N + (Fintype.card Q - 1)) ≤ k*(6*N) :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans l
  rw [show 9*k*N = 9*(k*N) by ring] at time limit
  rw [show k*(6*N) = 6*(k*N) by ring] at l h
  have req : Required δ (pull δ v z) J := by
    intro w t
    obtain ⟨x,_,e⟩ := mem_go.mp (pin w t)
    exact ⟨x,in_pull.mpr (by simpa only [run_cat,Function.comp_apply] using e)⟩
  have col : collapse δ v (pull δ v z) z := fun _ h ↦ in_pull.mp h
  have rigid₀ : Rigid δ (pull δ v z) (3*N) (5*N) :=
    rigid sc mix hb hard req enough (by omega) (by omega)
  exact omitted sc rigid₀ col req hard drop (by omega) (by omega) (by omega)
    (by omega) (by omega)

/-- Pay one level of subset avoidance. All constants refer to physical
letters. The set on the right can be chosen independently at every level. -/
theorem exclude_next (sc : TransitiveAction δ) (safe : Safe δ D)
    (mix : Spread δ (ones univ - b • ones X) B ε) (hb : 0 ≤ b)
    (hard : Hard δ X H) (drop : ∃ w, (go δ X w).card < X.card)
    (enough : b+ε < (k:ℝ)) (pk : 1 ≤ k)
    (width : Fintype.card Q + L + D ≤ N)
    (time : B + 9*k*N ≤ H) (limit : B + 9*k*N + L ≤ J)
    (low : Cerny116.Exclude δ j L) : Cerny116.Exclude δ (j+1) J := by
  by_contra bad
  have fail : ¬Cerny116.Exclude δ (j+1) (B+9*k*N+L) :=
    fun h ↦ bad (h.mono le_rfl limit)
  obtain ⟨v,c,z,t⟩ := Cerny116.pin low fail
  obtain ⟨a,P,R,e⟩ := force_twin (D:=D) sc mix hb hard drop t enough pk (by omega) time le_rfl
  exact safe a P R (4*N) (by omega) e

#print axioms force_twin
#print axioms exclude_next

end Cerny149
