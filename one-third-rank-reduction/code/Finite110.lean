/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Scale110

/-!
# A finite uniform alternative to long compression time, with explicit thresholds
-/

@[expose] public section

noncomputable section

namespace Cerny110

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

variable {M n a₀ C₀ d L : ℕ}

variable [Fintype Q] {g : ℕ → ℕ} {r K : ℕ}

/-- No assumptions at horizons after the finitely many cuts. -/
def Tests (δ : A → Q → Q) (g : ℕ → ℕ) (K : ℕ) :=
  ∀ k : ℕ, 0 < k → k ≤ K → ∀ w : List A,
    g k * w.length ≤ Fintype.card Q * Fintype.card Q →
      Fintype.card Q ≤ (out δ w).card + Fintype.card Q / k

theorem Tests.plan (pass : Tests δ g K) (pa : 0 < a₀)
    (above : threshold g b i a₀ ≤ K) (enough : threshold g b i a₀ ≤ Fintype.card Q) :
    ∃ t, a₀*t ≤ Fintype.card Q * Fintype.card Q ∧ Windows δ b i t := by
  induction i generalizing a₀ with
  | zero => exact ⟨0,by simp,.nil 0⟩
  | succ i ih =>
    rw [threshold] at above enough
    obtain ⟨u,v⟩ := max_le_iff.mp enough
    obtain ⟨u',v'⟩ := max_le_iff.mp above
    obtain ⟨h,price,p⟩ := ih (inward_pos g pa b) v' v
    obtain ⟨s,c,m,d,last⟩ := arithmetic g pa u price
    refine ⟨_,last,.more p c m ?_ d (le_refl _)⟩
    intro w hw
    apply pass _ (width_pos pa b) ((width_le g pa b).trans u') w
    exact (Nat.mul_le_mul_left _ hw).trans (inward_room g u price).1

theorem Tests.short (pass : Tests δ g K) (sc : TransitiveAction δ)
    (pa : 0 < a₀) (above : threshold g b i a₀ ≤ K)
    (enough : threshold g b i a₀ ≤ Fintype.card Q)
    (large : (b+i)*Fintype.card Q < (i+1)*(b*X.card))
    (drop : ∃ v, (go δ X v).card < X.card) :
    ∃ w : List A, a₀*w.length ≤ Fintype.card Q * Fintype.card Q ∧
      (go δ X w).card < X.card := by
  obtain ⟨t,c,p⟩ := pass.plan pa above enough
  obtain ⟨w,c',l⟩ := p.fast sc large drop
  exact ⟨w,(Nat.mul_le_mul_left _ c').trans c,l⟩

theorem Tests.progress (pass : Tests δ g K) (sc : TransitiveAction δ)
    (pa : 0 < a₀) (pb : 0 < b)
    (above : threshold g b b a₀ ≤ K) (enough : threshold g b b a₀ ≤ Fintype.card Q)
    (large : 2*Fintype.card Q < (b+1)*X.card)
    (drop : ∃ v, (go δ X v).card < X.card) :
    ∃ w : List A, a₀*w.length ≤ Fintype.card Q * Fintype.card Q ∧
      (go δ X w).card < X.card := by
  apply pass.short sc pa above enough _ drop
  rw [Nat.mul_left_comm (b+1) b, ← Nat.two_mul, Nat.mul_comm 2 b, Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left large pb

/-- If compression is slow, some explicit rank test has to fail. -/
theorem alternative (sc : TransitiveAction δ) (g : ℕ → ℕ)
    (pa : 0 < a₀) (pb : 0 < b) (enough : threshold g b b a₀ ≤ Fintype.card Q)
    (large : 2*Fintype.card Q < (b+1)*X.card)
    (drop : ∃ v, (go δ X v).card < X.card)
    (late : ∀ w : List A, a₀*w.length ≤ Fintype.card Q * Fintype.card Q →
      (go δ X w).card = X.card) :
    ∃ k ≤ threshold g b b a₀, 0 < k ∧ ∃ v : List A,
      g k * v.length ≤ Fintype.card Q * Fintype.card Q ∧
      (out δ v).card + Fintype.card Q / k < Fintype.card Q := by
  by_contra bad
  have pass : Tests δ g (threshold g b b a₀) := by
    intro k kpos up w c
    exact le_of_not_gt fun m ↦ bad ⟨k,up,kpos,w,c,m⟩
  obtain ⟨w,c,t⟩ := pass.progress sc pa pb le_rfl enough large drop
  exact t.ne (late w c)

#print axioms Cerny110.alternative

end Cerny110

