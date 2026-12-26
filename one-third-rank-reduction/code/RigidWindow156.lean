/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RigidExtend156

/-!
# Selecting the graph time and the cost of the frame
-/

@[expose] public section

noncomputable section

namespace Cerny156.Rigid

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny151 Cerny154

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
  {𝒞 : Finset Q → Prop} {W B Y : Finset Q} {a b x y z : Q} {u p v q w : List A}
  {h j k L H M U t s c d n r : ℕ}

variable {m i : ℕ}

theorem doubling (f : ℕ → ℕ) (start : 0 < f 0) (last : f m < 2^m) :
    ∃ i < m, f (i+1) ≤ 2*f i := by
  by_contra! bad
  have g (i : ℕ) (l : i ≤ m) : 2^i ≤ f i := by
    induction i with
    | zero => rw [Nat.pow_zero]; omega
    | succ i ih =>
      have a := ih (by omega)
      have b := bad i l
      rw [Nat.pow_succ]
      omega
  exact last.not_ge (g m le_rfl)

theorem slow (f : ℕ → ℕ) (start : 0 < f 0)
    (last : f k ≤ r*(2*f 0)) (kr : 64*r ≤ k) :
    ∃ i < k, 32*f (i+1) ≤ 33*f i := by
  by_contra! bad
  have g (i : ℕ) (l : i ≤ k) : 32*f 0 + i*f 0 ≤ 32*f i ∧ f 0 ≤ f i := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨a, b⟩ := ih (by omega)
      have e := bad i l
      rw [Nat.succ_mul i]
      omega
  have p := (g k le_rfl).1
  have b := Nat.mul_le_mul_right (f 0) kr
  rw [Nat.mul_assoc] at b
  rw [← Nat.mul_assoc, Nat.mul_comm r, Nat.mul_assoc] at last
  omega

def frameBudget (r k M : ℕ) := 20*(16^k*M) + 100*r*(9*(16^k*M))

def graphBudget (n k m M h U : ℕ) := h + M + n + m*((3*k+2)*U)

theorem frameBudget.mono (r : ℕ) (l : i ≤ k) (M : ℕ) :
    frameBudget r i M ≤ frameBudget r k M := by
  have b := Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide : 16 > 0) l)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ b)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b))

theorem frameBudget.lo (r k M : ℕ) : 20*M ≤ frameBudget r k M := by
  have a := frameBudget.mono r (Nat.zero_le k) M
  simp only [frameBudget, Nat.pow_zero, Nat.one_mul] at a ⊢
  omega

theorem frameBudget.big (r k M : ℕ) : 20*(16^k*M) ≤ frameBudget r k M :=
  Nat.le_add_right _ _

/-- The first fold chooses a graph-time interval; the second chooses the
cost of the frame. Only the first count depends on n. -/
theorem choose_span (sc : TransitiveAction δ) (must : holds δ W U)
    (nw : W.Nonempty) (density : Fintype.card Q ≤ r * W.card)
    (km : 64*r ≤ k) (mn : Fintype.card Q < 2^m)
    (mc : Fintype.card Q ≤ M) (money : frameBudget r k M ≤ U)
    (start : 0 < peak δ 𝒞 W M h) :
    ∃ c H L d, M ≤ c ∧ h ≤ H ∧
      L ≤ graphBudget (Fintype.card Q) k m M h U ∧ Span δ 𝒞 W c H U L r d := by
  let n := Fintype.card Q
  let V := (3*k+2)*U
  let j := h+M+n
  let f := fun i ↦ peak δ 𝒞 W n (j+i*V)
  have low := (frameBudget.lo r k M).trans money
  have pos : 0 < f 0 := by
    have b := peak_bound sc must nw density 𝒞
      (by omega : M + Fintype.card Q ≤ U) (le_refl (h + M + Fintype.card Q))
    simp only [f, j, n, Nat.zero_mul, Nat.add_zero]
    by_contra! a
    rw [Nat.eq_zero_of_le_zero a, Nat.mul_zero] at b
    omega
  obtain ⟨i, im, step⟩ := doubling f pos ((peak_upper ..).trans_lt mn)
  let y := j+i*V
  let g := fun l ↦ peak δ 𝒞 W (16^l*M) (y+3*l*U)
  have iv : (i+1)*V ≤ m*V := Nat.mul_le_mul_right _ im
  rw [Nat.succ_mul] at iv
  have iy : h ≤ y := by unfold y j; omega
  have yz : y+V ≤ graphBudget (Fintype.card Q) k m M h U := by
    unfold y j n graphBudget
    exact Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left iv _
  have big := (frameBudget.big r k M).trans money
  have v₁ : V = 3*k*U + 2*U := Nat.add_mul _ _ _
  have outer : peak δ 𝒞 W n (y+V) ≤ 2 * g 0 := by
    simp only [f, Nat.succ_mul i, ← Nat.add_assoc] at step
    apply step.trans
    apply Nat.mul_le_mul_left
    simp only [g, Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    exact peak_mono nw mc le_rfl
  have sub : g k ≤ r * (2 * g 0) := by
    refine le_trans (peak_bound sc must nw density 𝒞 ?_ ?_) (Nat.mul_le_mul_left r outer)
    · omega
    · omega
  have first : 0 < g 0 := by
    simp only [g, Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    exact start.trans_le (peak_mono nw le_rfl iy)
  obtain ⟨l, lk, steady⟩ := slow g first sub km
  have base : M ≤ 16^l*M := by
    simpa using Nat.mul_le_mul_right M (Nat.one_le_pow l 16 (by decide))
  have hl : h ≤ y+3*l*U := by omega
  have nl : 3*(l+1)*U ≤ 3*k*U := Nat.mul_le_mul_right U (Nat.mul_le_mul_left 3 lk)
  rw [Nat.mul_succ, Nat.add_mul] at nl
  have large : g 0 ≤ g l := by
    simp only [g, Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    exact peak_mono nw base (by omega)
  refine ⟨16^l*M, y+3*l*U, y+V, g l, base, hl, yz,
    mc.trans base, (frameBudget.mono r lk.le M).trans money, by omega,
    first.trans_le large, rfl, ?_, outer.trans (Nat.mul_le_mul_left _ large)⟩
  have pow : 16^(l+1)*M = 16*(16^l*M) := by
    rw [Nat.pow_succ, Nat.mul_comm (16^l) 16, Nat.mul_assoc]
  have clk : y+3*(l+1)*U = y+3*l*U+3*U := by rw [Nat.mul_succ, Nat.add_mul]; omega
  unfold g at steady ⊢
  rw [pow, clk] at steady
  exact steady

#print axioms choose_span

end Cerny156.Rigid
