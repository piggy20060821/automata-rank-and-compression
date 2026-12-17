/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Advance146

/-!
# The triangular invariant for arbitrary two-sided choices
-/

@[expose] public section

noncomputable section

namespace Cerny146

open Finset Cerny104 Cerny105 Cerny112

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S P X Y D G Z : Finset Q} {x y z : Q} {a : A} {u v w : List A}
    {s t c d j k m n r h b g : ℕ}

theorem race (root : Root δ P) (ri : Inward δ P) (possible : CanMiss δ P)
    (g : ℕ) (lo : Front δ (k+g) t) (hi : Back δ P k t)
    (idx : j+g = size P) (cap : k+g ≤ Fintype.card Q)
    (fee : 2*t + (Fintype.card Q-(k+g)) + 1 + b ≤ tri j) :
    Miss δ P (tri (size P)-b) := by
  induction g using Nat.strong_induction_on generalizing j k t with
  | h g ih =>
    cases g with
    | zero =>
      rw [Nat.add_zero] at lo idx
      exact (Back.finish possible lo hi cap).mono (by rw [idx] at fee; omega)
    | succ g =>
      have idx' := idx
      unfold size at idx'
      have n := card_le_univ P
      rcases hi.next (r:=k+(g+1)) (j:=j) root (by omega) (by omega) with low|high
      · apply ih g (by omega) (j:=j+1) (k:=k) (t:=t) ?_ hi (by omega) (by omega)
        · rw [tri]
          omega
        · rwa [show k+(g+1)-1=k+g by omega] at low
      cases g with
      | zero =>
        have last := Back.finish possible lo high cap
        apply last.mono
        rw [← idx,tri]
        omega
      | succ g =>
        rcases lo.next (k:=k) (j:=j) ri (by omega) (by omega) with low|up
        · have ok : Front δ (k+1+g) (t+(j+1)) := by
            rw [show k+1+g = k+(g+1+1)-1 by omega]
            exact low
          apply ih g (by omega) (j:=j+2) (k:=k+1) (t:=t+(j+1)) ok
            (high.wait (by omega)) (by omega) (by omega)
          rw [tri,tri]
          omega
        have ok : Front δ (k+2+g) (t+(j+1)) := by
          obtain ⟨v,p,q⟩ := lo
          exact ⟨v,by omega,by omega⟩
        apply ih g (by omega) (j:=j+2) (k:=k+2) (t:=t+(j+1)) ok up
          (by omega) (by omega)
        rw [tri,tri]
        omega

theorem both (root : Root δ P) (ri : Inward δ P) (possible : CanMiss δ P) :
    Miss δ P (tri (size P)) := by
  have s := card_le_univ P
  have e : (out δ []).card = Fintype.card Q := by simp [out]
  apply race root ri possible (Fintype.card Q-P.card)
    (j:=1) (k:=P.card) (t:=0) (b:=0)
  · exact ⟨[],le_rfl,by omega⟩
  · exact ⟨[],P,Guard.start δ P,le_rfl⟩
  · unfold size
    omega
  · omega
  · simp only [tri]
    omega

#print axioms race
#print axioms both

end Cerny146
