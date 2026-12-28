/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Scale152

/-!
# A dichotomy for every cheaply merged set in bounded-defect actions
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}

open Cerny110

def MaximalWithin (δ : A → Q → Q) (S : Finset Q) (V : ℕ) :=
  ∀ ⦃w : List A⦄, w.length ≤ V → ∀ ⦃x⦄, collapse δ w S (run δ w x) → x ∈ S

theorem MaximalWithin.rigid (m : MaximalWithin δ S V) : Rigid δ S 0 V := by
  intro u k w b x h
  obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero k)
  rw [inv_nil] at h ⊢
  exact m b h

theorem exclusion (sc : TransitiveAction δ) (ne : S.Nonempty) (col : collapse δ v S z)
    (hs : 0 < s) (big : threshold d s ≤ Fintype.card Q)
    (cost : Fintype.card Q - 1 + v.length ≤ s*Fintype.card Q)
    (req : Required δ S (Fintype.card Q*Fintype.card Q/s))
    (maxi : MaximalWithin δ S (Fintype.card Q*Fintype.card Q/s))
    (dA : (holes δ a).card ≤ d)
    (m₀ : f ∈ Cerny151.zone δ S) (a₀ : Away δ a f) (p : 0 ≤ f) : f = 0 := by
  let n := Fintype.card Q
  let L := density d s
  let q := layers d L
  have h : 0 < L := Nat.succ_pos _
  have j : 0 < q := Nat.succ_pos _
  have k : bill n d L L q (batches n L) (batches n L) (n-1+v.length) + v.length ≤
      n*n/s := by
    apply (Nat.le_div_iff_mul_le hs).mpr
    rw [Nat.mul_comm]
    exact fee big cost (Nat.le_add_left ..)
  exact physical sc ne col le_rfl h j (enough_batches n h) (enough_batches n h)
    le_rfl req maxi.rigid ((Nat.le_add_right ..).trans k) k dA m₀ a₀ p

theorem bounded (sc : TransitiveAction δ) (ne : S.Nonempty) (col : collapse δ v S z)
    (b : Cerny151.Loss δ d) (hs : 0 < s) (big : threshold d s ≤ Fintype.card Q)
    (cost : Fintype.card Q - 1 + v.length ≤ s*Fintype.card Q)
    (req : Required δ S (Fintype.card Q*Fintype.card Q/s))
    (maxi : MaximalWithin δ S (Fintype.card Q*Fintype.card Q/s)) :
    Essential δ S :=
  permanent ne fun a _ ↦ exclusion sc ne col hs big cost req maxi (holes_small b a)

theorem rank_target (sc : TransitiveAction δ) (ne : S.Nonempty) (col : collapse δ v S z)
    (b : Cerny151.Loss δ d) (hs : 0 < s) (big : threshold d s ≤ Fintype.card Q)
    (cost : Fintype.card Q - 1 + v.length ≤ s*Fintype.card Q)
    (req : Required δ S (Fintype.card Q*Fintype.card Q/s))
    (maxi : MaximalWithin δ S (Fintype.card Q*Fintype.card Q/s))
    (w : List A) (r : ℕ) (possible : ∃ u, (out δ u).card ≤ r) :
    ∃ t, t.length ≤ ((out δ w).card - r)*(Fintype.card Q - 1 + v.length) ∧
      (out δ (w++t)).card ≤ r :=
  (bounded sc ne col b hs big cost req maxi).rank sc ne col w r possible

theorem avoid_or_enlarge (sc : TransitiveAction δ) (ne : S.Nonempty)
    (col : collapse δ v S z) (b : Cerny151.Loss δ d) (hs : 0 < s)
    (big : threshold d s ≤ Fintype.card Q)
    (cost : Fintype.card Q - 1 + v.length ≤ s*Fintype.card Q)
    (miss : ¬Essential δ S) :
    (∃ w, w.length ≤ Fintype.card Q*Fintype.card Q/s ∧ ∀ x, run δ w x ∉ S) ∨
    (∃ w, w.length ≤ Fintype.card Q*Fintype.card Q/s ∧
      ∃ x ∉ S, collapse δ w (insert x S) (run δ w x)) := by
  by_cases h : Required δ S (Fintype.card Q*Fintype.card Q/s)
  · right
    by_contra no
    apply miss (bounded sc ne col b hs big cost h ?_)
    intro w l x f
    by_contra u
    apply no
    refine ⟨w,l,x,u,?_⟩
    intro y m
    rcases mem_insert.mp m with rfl | r
    · rfl
    exact f y r
  left
  unfold Required at h
  push Not at h
  exact h

#print axioms exclusion
#print axioms rank_target
#print axioms avoid_or_enlarge

end Cerny152
