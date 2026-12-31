/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Supported188
public import Slope173
public import WindowSlope182

/-!
# At most logarithmically many relative rank intervals are needed
-/

@[expose] public section

noncomputable section

namespace Cerny188

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny167 Cerny169
open Cerny173.Scale Cerny174.Events Cerny177.Short Cerny180.Thin
open scoped Classical
namespace Rates

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {p z : List A} {a b d h k m n H K L U V W J B C R T : ℕ}

/-- Three hundred consecutive large relative drops more than halve the rank. -/
theorem halves (f : ℕ → ℕ) (mono : Antitone f) (i : ℕ)
    (jump : ∀ j, i ≤ j → j < i+300 → f (j+1) < 300*(f j-f (j+1))) :
    2*f (i+300) < f i := by
  have aux (s : ℕ) (hs : s ≤ 300) :
      s*(f (i+300)+1) + 300*f (i+s) ≤ 300*f i := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.succ_mul]
      have d := jump (i+s) (by omega) (by omega)
      have u := mono (show i+s+1 ≤ i+300 by omega)
      have v := mono (show i+s ≤ i+s+1 by omega)
      have w := ih (by omega)
      rw [show i+s.succ = i+s+1 by omega]
      omega
  have := aux 300 le_rfl
  omega

theorem few (f : ℕ → ℕ) (mono : Antitone f) (hp : 0 < m)
    (bound : f 0 ≤ 2^m*f (300*m)) :
    ∃ i < 300*m, 300*(f i-f (i+1)) ≤ f (i+1) := by
  by_contra! big
  have dbl (j : ℕ) (hj : j < m) : 2*f (300*(j+1)) < f (300*j) := by
    rw [Nat.mul_add,Nat.mul_one]
    exact halves f mono _ fun i _ _ ↦ big i (by omega)
  have power (j : ℕ) (hj : j ≤ m) : 2^j*f (300*j)+j ≤ f 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := dbl j (by omega)
      have k := Nat.mul_le_mul_left (2^j) h
      have t := ih (by omega)
      have p : 0 < (2:ℕ)^j := by positivity
      rw [pow_succ,Nat.mul_assoc]
      rw [Nat.mul_succ] at k
      omega
  have := power m le_rfl
  omega

theorem band (slow : Slow δ a b) (nq : n = Fintype.card Q) (np : 0 < n)
    (hp : 0 < m) (marg : 2*a ≤ 2^m) (rp : 1 ≤ R)
    (bill : 2*a*(T*R^(300*m)) ≤ n^3) :
    ∃ U : ℕ, T ≤ U ∧ 2*a*(U*R) ≤ n^3 ∧ 300*(best δ U-best δ (U*R)) ≤ best δ (U*R) := by
  let t := fun i : ℕ ↦ T*R^i
  have mo : Monotone t :=
    fun _ _ lt ↦ Nat.mul_le_mul_left T (Nat.pow_le_pow_right rp lt)
  have nn := rank_floor slow nq np bill
  have top : best δ (t 0) ≤ 2^m*best δ (t (300*m)) :=
    (best_bound δ _).trans (nq.ge.trans (nn.trans (Nat.mul_le_mul marg (Nat.sub_le ..))))
  obtain ⟨i,hi,thin⟩ := few (best δ ∘ t) ((best_anti δ).comp_monotone mo) hp top
  have e : t (i+1) = t i*R := by simp [t,pow_succ,mul_assoc]
  have hi' : t (i+1) ≤ t (300*m) := mo hi
  refine ⟨t i,by simpa [t] using mo (Nat.zero_le i),?_,?_⟩
  · rw [← e]
    exact (Nat.mul_le_mul_left _ hi').trans bill
  rw [← e]
  exact thin

#print axioms band

end Rates

end Cerny188
