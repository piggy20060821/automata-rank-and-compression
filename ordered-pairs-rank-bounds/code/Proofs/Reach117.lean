/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cover117
public import Mathlib.Data.Nat.Sqrt

/-!
# The corank-squared estimate with linear deficit and square-root tolerance
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny104 Cerny105 Cerny110 Cerny114 Cerny115

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

private theorem integer_choice {r h b n e : ℕ}
    (err : (2*e+1)*n ≤ h*h) (scale : 4*e+1 ≤ h)
    (z : r-2*b ≤ h) (rn : r≤n) (hn : h≤n) :
    ∃ k, (1+(r-2*b))*r ≤ k*k ∧ (2*e+1)*n*n ≤ k*k*k ∧
        2*e+1 ≤ k ∧ k*k ≤ 7*h*n := by
  let k := (2*h*n).sqrt.succ
  have hp : 1 ≤ h := by omega
  have lo : 2*h*n < k*k := Nat.lt_succ_sqrt _
  have h2 := Nat.mul_le_mul_left h hn
  have hk : h ≤ k := by
    by_contra! q
    have d := Nat.mul_le_mul q.le q.le
    linarith only [lo,d,h2,Nat.zero_le (h*n)]
  have s := Nat.mul_le_mul (show 1+(r-2*b) ≤ 2*h by omega) rn
  have c := Nat.mul_le_mul_right n err
  have d := Nat.mul_le_mul (show h*n ≤ k*k by linarith only [lo,Nat.zero_le (h*n)]) hk
  refine ⟨k,s.trans lo.le,by linarith only [c,d],by omega,?_⟩
  have a := Nat.sqrt_le (2*h*n)
  have b := Nat.sqrt_le_self (2*h*n)
  have t := Nat.mul_le_mul hp (hp.trans hn)
  unfold k
  rw [Nat.succ_eq_add_one]
  linarith only [a,b,t]

theorem global_marks (P : Reserve δ v e) (G : Trail δ b L T' E)
    (enough : Fintype.card Q ≤ j*(e+1)) (err : (2*e+1)*Fintype.card Q ≤ h*h)
    (scale : 4*e+1 ≤ h) (z : (out δ v).card-2*b ≤ h) (hn : h ≤ Fintype.card Q) :
    L ≤ (Fintype.card Q - (out δ v).card)^2 + 6292318*h*Fintype.card Q +
      window Q v*(j+1) := by
  let J := (range L).filter (Steady δ v e)
  have n := card_le_univ (out δ v)
  obtain ⟨k,c,d,t,u⟩ := integer_choice err scale z n hn
  have good := full_count P G (J:=J) (filter_subset ..)
    (fun _ m ↦ (mem_filter.mp m).2) err scale z c d t
  have w := Nat.mul_le_mul_right (Fintype.card Q - (out δ v).card)
    (show e ≤ 6291968*h by omega)
  have add := congrArg (fun i ↦ 6291968*h*i) (Nat.sub_add_cancel n)
  rw [Nat.mul_add] at add
  have count : J.card + ((range L).filter fun t ↦ ¬Steady δ v e t).card = L :=
    (card_filter_add_card_filter_not _).trans (card_range _)
  have lost := exceptions δ v enough L
  linarith only [good,w,add,u,count,lost]

theorem first_linear (P : Reserve δ v e) (drop : ∃ w, (go δ X w).card < X.card)
    (enough : Fintype.card Q ≤ j*(e+1)) (err : (2*e+1)*Fintype.card Q ≤ h*h)
    (scale : 4*e+1 ≤ h) (z : (out δ v).card-2*X.card ≤ h) (hn : h ≤ Fintype.card Q) :
    ∃ w, (go δ X w).card < X.card ∧
      w.length ≤ (Fintype.card Q - (out δ v).card)^2 + 6292318*h*Fintype.card Q +
        window Q v*(j+1) := by
  obtain ⟨w,c,_,_,G⟩ := trail_exists drop
  exact ⟨w,c,global_marks P G enough err scale z hn⟩

#print axioms first_linear

end Cerny117
