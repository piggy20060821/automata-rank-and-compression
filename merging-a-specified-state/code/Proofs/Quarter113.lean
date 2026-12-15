/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Plate113
public import Wallet113

/-!
# A coefficient of one quarter in the universal specified-state collision bound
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

variable {g : Q → Q} {I : Q → Finset Q} {F' : Q → List A} {L W H' : ℕ}

def allowance (n j e k : ℕ) :=
  n*n + 2*(e+k)*n + 6*(2*j*n) + 4*(2*j*n)*(n/k)

/-- If the state is still alone through time t, the obstruction pays
twice: through the initial pair count and through the prefix prices. -/
theorem quarter_expense (sc : TransitiveAction δ) (sz : 2 ≤ Fintype.card Q)
    (small : (out δ v).card ≤ 1) (safe : Alone δ p t)
    (enough : Fintype.card Q ≤ j*(e+1)) (pos : 0 < k) :
    4*(t+1) ≤ allowance (Fintype.card Q) j e k := by
  let n := Fintype.card Q
  let L := 2*j*n
  change 4*(t+1) ≤ n*n + 2*(e+k)*n + 6*L + 4*L*(n/k)
  by_cases early : t < L
  · omega
  obtain ⟨w,d,test_w⟩ := level δ sz enough
  change w.length+2*n ≤ L at d
  have paid : Alone δ p (w.length+2*Fintype.card Q+(t-L)) :=
    safe.lower (by change w.length+2*n+(t-L) ≤ t;omega)
  obtain ⟨f,g,G,sm,short,cost⟩ := plate_budget sc sz small k paid test_w
  have sh : ∀ i, (f i).length ≤ L := fun i ↦ by
    have := short i
    change (f i).length ≤ w.length+(n-1) at this
    omega
  obtain ⟨y,no,u,b,z⟩ := cover_catch (w:=w) sc sz small p G sm sh pos le_rfl
  have low : t < u.length := lt_of_not_ge (fun a ↦ no (safe u a (mem_singleton_self _) z).symm)
  have x : 2*L*((out δ w).card/k) ≤ 2*L*(n/k) :=
    Nat.mul_le_mul_left _ (Nat.div_le_div_right (card_le_univ _))
  have factor : 4*L*(n/k) = 2*(2*L*(n/k)) := by ring
  change 2*reserve g k (out δ w).card (out δ w).card + 2*(t-L) ≤ n*n+2*(e+k)*n at cost
  change u.length ≤ 2*w.length + reserve g k (out δ w).card (out δ w).card +
    2*L*((out δ w).card/k) + (n-1) at b
  change 2 ≤ n at sz
  omega

theorem quarter_bound (sc : TransitiveAction δ) (sz : 2 ≤ Fintype.card Q)
    (small : (out δ v).card ≤ 1) (p : Q)
    (enough : Fintype.card Q ≤ j*(e+1)) (pos : 0 < k) :
    Catch δ p (allowance (Fintype.card Q) j e k / 4) := by
  by_contra b
  have := quarter_expense sc sz small (no_hit b) enough pos
  omega

theorem cubic_param (size : n ≤ j*j*j) (jp : 0 < j) :
    allowance n j (j*j) (2*j*j) ≤ n*n + (10*j*j+12*j)*n := by
  have s := (Nat.mul_div_le n (2*j*j)).trans size
  have b : 2*(n/(2*j*j)) ≤ j := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos jp jp)
    linarith only [s]
  unfold allowance
  linarith only [Nat.mul_le_mul_left (4*j*n) b]

/-- Take j to be the ceiling of the cube root. This gives
n²/4 + O(n^(5/3)) for every strongly connected synchronizing DFA. -/
theorem catch_quarter (sc : TransitiveAction δ) (sz : 2 ≤ Fintype.card Q)
    (small : (out δ v).card ≤ 1) (p : Q) (eq : n=Fintype.card Q)
    (cube : n ≤ j*j*j) :
    ∃ y, y ≠ p ∧ ∃ w : List A, 4*w.length ≤ n*n + (10*j*j+12*j)*n ∧
      run δ w p = run δ w y := by
  subst n
  have jp : 0 < j := by
    by_contra! h
    rw [show j=0 by omega] at cube
    simp at cube
    omega
  have b : Fintype.card Q ≤ j*(j*j+1) := cube.trans (by nlinarith)
  obtain ⟨y,no,w,d,h⟩ := quarter_bound sc sz small p b (Nat.mul_pos (Nat.mul_pos
    (show 0 < 2 by omega) jp) jp)
  have e := cubic_param cube jp
  exact ⟨y,no,w,by omega,h⟩

#print axioms quarter_bound
#print axioms catch_quarter

end Cerny113

