/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Gain188
public import PreparedTime188
public import Family188

/-!
# Quantitative speedup via a prepared image on terminal components
-/

@[expose] public section

noncomputable section

namespace Cerny188

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny167 Cerny169
open Cerny173.Scale Cerny174.Events Cerny177.Short Cerny180.Thin
open scoped Classical
open Cerny177 Cerny177.Quiet Cerny187.Low Cerny188.Join Cerny180.Bridge Cerny176.Design

namespace Rates

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {p z : List A} {a b d h k m n H K L U V W J B C R T : ℕ}
variable {e : ℕ}

theorem regional (nq : n = Fintype.card Q)
    (ok : Regions k H Q A δ z) (ep : 20 ≤ e) (sn : 2^e ≤ n)
    (upper : n ≤ 2^(2^e:ℕ)) (dhi : k + 1 ≤ 2^e)
    (room : (2^e)^2*(2^(2500*e^2)*(n+(2*n+H)+1)) ≤ n^2) :
    ∃ u : List A, (out δ u).card ≤ (out δ z).card ∧ 2^e*u.length ≤ n^3 := by
  subst n
  let n := Fintype.card Q
  have ps : 0 < (2:ℕ)^e := by positivity
  have fee (S : Finset Q) (cl : Closed δ S) (sc : Inside δ S) :
      RegionCost δ S (2^e) (n*n) z := by
    by_cases small : 2^e*S.card ≤ n
    · exact small_price cl small z
    have ne : 0 < S.card := Nat.pos_of_ne_zero fun eq ↦ small (by rw [eq,mul_zero];omega)
    have hh : Nonempty (↥S) := by
      obtain ⟨x,hx⟩ := card_pos.mp ne
      exact ⟨⟨x,hx⟩⟩
    obtain ⟨w,target,g,lg,cov⟩ := ok S cl sc
    let N := Fintype.card (↥S)
    have above : n ≤ 2^e * N := by unfold N;rw [Fintype.card_coe];exact le_of_not_ge small
    have le : N ≤ n := by unfold N;rw [Fintype.card_coe];exact card_le_univ _
    have fit : 2^(2500*e^2)*(N+(2*N+H)+1)≤N^2 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (2^e : ℕ)^2 by positivity)
      calc
        _ ≤ (2^e)^2*(2^(2500*e^2)*(n+(2*n+H)+1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ ≤ n^2 := room
        _ ≤ (2^e*N)^2 := Nat.pow_le_pow_left above _
        _ = _ := by rw [mul_pow]
    have hi : (3:ℕ) ≤ 2^e :=
      (by norm_num : 3 ≤ 2^20).trans (Nat.pow_le_pow_right (by decide) ep)
    obtain ⟨u,hit,c⟩ := gain (local_sc cl sc) rfl ep (le.trans upper)
      (Nat.succ_pos k) (by decide : 1≤3) dhi hi (prepared (local_sc cl sc) cov lg le_rfl) fit
    have hh₁ := hit.trans target
    rw [local_rank,local_rank] at hh₁
    rw [Fintype.card_coe,pow_succ',sq] at c
    exact ⟨u,c.le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (card_le_univ _) (card_le_univ _))),hh₁⟩
  obtain ⟨u,c,hit⟩ := combine (Nat.mul_le_mul_right n sn) fee
    (S:=univ) (fun _ ↦ subset_univ _)
  rw [card_univ] at c
  exact ⟨u,hit,by rw [pow_succ',sq];exact c⟩

#print axioms regional

end Rates

end Cerny188
