/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Retire113

/-!
# A universal quadratic coefficient one third for the compress-with-another threshold
-/

@[expose] public section

noncomputable section

namespace Cerny113

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

variable {p : Q} {P S : Finset Q} {n r : ℕ} [Fintype Q]

open Cerny110 Cerny111 Cerny112

theorem maximum_loss (δ : A → Q → Q) (l : ℕ) :
    ∃ d : ℕ, (∀ w : List A, w.length ≤ l →
        Fintype.card Q ≤ (out δ w).card + d) ∧
      ∃ w : List A, w.length ≤ l ∧ (out δ w).card + d = Fintype.card Q := by
  classical
  let P := fun (d : ℕ) ↦ ∃ w : List A, w.length ≤ l ∧
    (out δ w).card + d = Fintype.card Q
  have h : P 0 := ⟨[],by simp,by simp [out]⟩
  refine ⟨Nat.findGreatest P (Fintype.card Q),?_,Nat.findGreatest_spec (Nat.zero_le _) h⟩
  intro w d
  have b := card_le_univ (out δ w)
  have f : P (Fintype.card Q - (out δ w).card) := ⟨w,d,by omega⟩
  have g := Nat.le_findGreatest (Nat.sub_le ..) f
  omega

/-- The alphabet is arbitrary. The assumptions on order rule out
trivial cases with no distinct partner. -/
theorem two_bounds (sc : TransitiveAction δ) (sz : 2 ≤ Fintype.card Q)
    (small : (out δ v).card ≤ 1) (p : Q) (sz' : Fintype.card Q = n) :
    ∃ d : ℕ, (∀ w : List A, w.length ≤ n-1 → n ≤ (out δ w).card + d) ∧
      (∃ w : List A, w.length ≤ n-1 ∧ (out δ w).card + d = n) ∧
      Catch δ p (min (n+n*d/2) (n*n-(n-2)*d-1)) := by
  subst n
  obtain ⟨d,h,ex⟩ := maximum_loss δ (Fintype.card Q-1)
  refine ⟨d,h,ex,?_⟩
  obtain ⟨w,dw,h₁⟩ := ex
  obtain ⟨y,no,q,_,e⟩ := basic_catch sz p small
  have a : Catch δ p (Fintype.card Q+Fintype.card Q*d/2) :=
    cwa sc h ⟨y,no,q,e⟩
  have b := from_word sc sz small p w
  rcases le_total (Fintype.card Q+Fintype.card Q*d/2)
      (Fintype.card Q*Fintype.card Q-(Fintype.card Q-2)*d-1) with h|h
  · rwa [min_eq_left h]
  rw [min_eq_right h]
  apply b.extend
  have r := free_count δ p w
  have z : ((out δ w).card-1) * (Fintype.card Q-2) +
      (Fintype.card Q-2)*d + 3*Fintype.card Q = Fintype.card Q*Fintype.card Q+2 := by
    rw [Nat.mul_comm (Fintype.card Q-2) d,← Nat.add_mul,
      show (out δ w).card-1+d=Fintype.card Q-1 by omega]
    obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le sz
    rw [eq,show 2+m-1=m+1 by omega,show 2+m-2=m by omega]
    ring
  omega

def third (n : ℕ) := (n*(n*n+2*n-5))/(3*n-4)

theorem third_cost {d : ℕ} (sz : 2 ≤ n) :
    min (n+n*d/2) (n*n-(n-2)*d-1) ≤ third n := by
  by_contra! b
  have first : 2*(third n + 1) ≤ 2*n + n*d := by omega
  have second : third n + 1 + (n-2)*d + 1 ≤ n*n := by omega
  have bound : n*(n*n+2*n-5) < (3*n-4)*(third n+1) := Nat.lt_mul_div_succ _ (by omega)
  have g : n*n+2*n = n*n+2*n-5+5 := by
    have : 5 ≤ n*n+2*n := by nlinarith
    omega
  have z := congrArg (fun v ↦ n*v) g
  have j := congrArg (fun v ↦ v*(third n+1)) (show 3*n=3*n-4+4 by omega)
  have i := congrArg (fun v ↦ v*(third n+1)) (show n=n-2+2 by omega)
  have r := congrArg (fun v ↦ v*n) (show n=n-2+2 by omega)
  linarith only [Nat.mul_le_mul_left (n-2) first,Nat.mul_le_mul_left n second,bound,z,j,i,r]

theorem catch_third (sc : TransitiveAction δ) (sz : 2 ≤ Fintype.card Q)
    (small : (out δ v).card ≤ 1) (p : Q) :
    Catch δ p (third (Fintype.card Q)) := by
  obtain ⟨_,_,_,h⟩ := two_bounds sc sz small p rfl
  exact h.extend (third_cost sz)

#print axioms two_bounds
#print axioms catch_third

end Cerny113
