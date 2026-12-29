/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
-/
module

public import Quarter113

/-!
# A coupled length and rank estimate for prescribed-state merging

The stopping index controls two costs in opposite directions.  Retaining
the index through the entire argument reduces the finite error term.
-/

@[expose] public section
noncomputable section
namespace Cerny113
open Finset Cerny104 Cerny105 Cerny110 Cerny111 Cerny112

variable {Q A : Type*} [DecidableEq Q] [Fintype Q]
  {δ : A → Q → Q} {j i n e t r : ℕ} {p : Q} {v : List A}

theorem indexed_level (δ : A → Q → Q) (p : Q)
    (enough : Fintype.card Q ≤ j*(e+1)) :
    ∃ i < j, ∃ w : List A, w.length ≤ 2*i*Fintype.card Q ∧
      (out δ w).card + i*(e+1) ≤ Fintype.card Q ∧
      ∀ v : List A, v.length ≤ w.length + 2*Fintype.card Q →
        (out δ w).card ≤ (out δ v).card + e := by
  by_contra! bad
  have more (i : ℕ) (le : i ≤ j) : ∃ w : List A, w.length ≤ 2*i*Fintype.card Q ∧
      (out δ w).card + i*(e+1) ≤ Fintype.card Q := by
    induction i with
    | zero => exact ⟨[], by simp, by simp [out]⟩
    | succ i ih =>
      obtain ⟨u,d,h⟩ := ih (by omega)
      obtain ⟨v,f,t⟩ := bad i le u d h
      exact ⟨v,by rw [Nat.mul_succ, Nat.add_mul]; omega, by rw [Nat.succ_mul]; omega⟩
  obtain ⟨w,_,d⟩ := more j le_rfl
  have b := free_count δ p w
  omega

private theorem twice_prod (a b : ℕ) : 2*a*b ≤ a*a+b*b := by
  rcases le_total a b with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    ring_nf
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    ring_nf
    omega

theorem coupled_price (h : i+r ≤ j) :
    4*(2*i+1)*r + 6*(2*i+1) ≤ 2*(j+2)*(j+2) := by
  have a := twice_prod (2*i+1) (2*r+3)
  have b := Nat.mul_le_mul (Nat.add_le_add_right h 2) (Nat.add_le_add_right h 2)
  linarith only [a,b]

def coupledBudget (n j : ℕ) := n*n + (6*j*j+8*j+6)*n

theorem coupled_expense (sc : TransitiveAction δ) (sz : 2 ≤ Fintype.card Q)
    (small : (out δ v).card ≤ 1) (safe : Alone δ p t)
    (cube : Fintype.card Q ≤ j*j*j) :
    4*(t+1) ≤ coupledBudget (Fintype.card Q) j := by
  let n := Fintype.card Q
  let k := j*j
  let e := k-1
  have jp : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega] at cube
    simp at cube
    omega
  have kp : 0 < k := Nat.mul_pos jp jp
  have ek : e+1 = k := Nat.sub_add_cancel kp
  have enough : Fintype.card Q ≤ j*(e+1) := by rw [ek]; unfold k; rwa [← Nat.mul_assoc]
  obtain ⟨i,ij,w,d,loss,test⟩ := indexed_level δ p enough
  let r := (out δ w).card
  let H := 2*(i+1)*n
  let L := (2*i+1)*n
  change w.length ≤ 2*i*n at d
  have l : w.length + 2*n ≤ H := by unfold H; linarith
  have f : w.length + n ≤ L := by unfold L; linarith
  have hl : H = L + n := by unfold H L;ring
  have rank : i+r/k ≤ j := by
    apply Nat.le_of_mul_le_mul_left _ kp
    rw [Nat.mul_add,mul_comm k i]
    rw [ek] at loss enough
    have a := Nat.mul_div_le r k
    change r+i*k ≤ n at loss
    rw [mul_comm k j]
    exact le_trans (by omega : i*k + k*(r/k) ≤ r+i*k) (loss.trans enough)
  have main : n*n + 2*(e+k)*n + 6*L + 4*L*(r/k) ≤ coupledBudget n j := by
    have a := Nat.mul_le_mul_right n (coupled_price rank)
    have b := congrArg (fun x : ℕ ↦ x*n) ek
    unfold L coupledBudget
    unfold k at a b ⊢
    linarith only [a,b]
  change 4*(t+1) ≤ coupledBudget n j
  by_cases early : t < H
  · have nl : n ≤ L := by unfold L; nlinarith
    have pad : 2*n ≤ 2*(e+k)*n := Nat.mul_le_mul_right n (by omega)
    omega
  have paid : Alone δ p (w.length+2*Fintype.card Q+(t-H)) :=
    safe.lower (by change w.length+2*n+(t-H) ≤ t;omega)
  obtain ⟨u,g,G,sm,short,cost⟩ := plate_budget sc sz small k paid test
  have sh : ∀ a, (u a).length ≤ L := fun a ↦ by
    have := short a
    change (u a).length ≤ w.length+(n-1) at this
    omega
  obtain ⟨y,no,z,b,m⟩ := cover_catch (w:=w) sc sz small p G sm sh kp le_rfl
  have low : t < z.length := lt_of_not_ge (fun a ↦ no (safe z a (mem_singleton_self _) m).symm)
  have factor : 4*L*(r/k) = 2*(2*L*(r/k)) := by ring
  change 2*reserve g k r r + 2*(t-H) ≤ n*n+2*(e+k)*n at cost
  change z.length ≤ 2*w.length + reserve g k r r + 2*L*(r/k) + (n-1) at b
  change 2 ≤ n at sz
  omega

theorem catch_coupled (sc : TransitiveAction δ) (sz : 2 ≤ Fintype.card Q)
    (small : (out δ v).card ≤ 1) (p : Q) (eq : n = Fintype.card Q)
    (cube : n ≤ j*j*j) :
    ∃ y, y ≠ p ∧ ∃ w : List A, 4*w.length ≤ n*n + (6*j*j+8*j+6)*n ∧
      run δ w p = run δ w y := by
  subst n
  have h : Catch δ p (coupledBudget (Fintype.card Q) j / 4) := by
    by_contra b
    have := coupled_expense sc sz small (no_hit b) cube
    omega
  obtain ⟨y,no,w,d,m⟩ := h
  exact ⟨y,no,w,by unfold coupledBudget at d; omega,m⟩

#print axioms catch_coupled
end Cerny113
