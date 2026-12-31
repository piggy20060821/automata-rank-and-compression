/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Limits153

/-!
# Permanent presence and all rank targets at bounded activation cost
-/

@[expose] public section

noncomputable section

namespace Cerny153

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny152

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}
    {p : ℕ → ℕ} {i : ℕ}
    {Z : Q → Finset Q} {ℋ : Finset Q → Prop} {Dct : Finset (Finset Q)}
    {g : Q → Q} {w₀ : List A} {a₀ b₀ e l c : ℕ}


/-- No hypothesis on the number, rank or individual defects of the letters. -/
theorem forever (sc : TransitiveAction δ) (ne : S.Nonempty)
    (col : collapse δ v S z) (hs : 0 < s) (big : cutoff s ≤ Fintype.card Q)
    (cost : Fintype.card Q - 1 + v.length ≤ s*Fintype.card Q)
    (req : Required δ S (Fintype.card Q*Fintype.card Q/s))
    (maxi : MaximalWithin δ S (Fintype.card Q*Fintype.card Q/s)) :
    Essential δ S := by
  let n := Fintype.card Q
  let K := blockSize s
  let m := samples s K
  let e := batches n m
  let q := batches n K
  let G := e*(K+1)*(K+1)
  obtain ⟨a,c⟩ := max_le_iff.mp big
  obtain ⟨x,y⟩ := max_le_iff.mp a
  have pos : 0 < K := by unfold K blockSize; positivity
  have pn : 0 < n := pos.trans_le x
  have pm : 0 < m := by unfold m samples; positivity
  have f : n ≤ m*e := by rw [mul_comm]; exact enough_batches n pm
  exact presence sc ne col cost req maxi (q:=q) (K:=K) (k:=q) (H:=2*(slots n s+1))
    (j:=8*s*G) (t:=slots n s) (enough_batches n pos) f (observation_time pn hs c)
    (slot_count hs n G) (query_count pos y)
    (charge_time hs x ((Nat.le_add_left ..).trans cost))

theorem all_targets (sc : TransitiveAction δ) (ne : S.Nonempty)
    (col : collapse δ v S z) (hs : 0 < s) (big : cutoff s ≤ Fintype.card Q)
    (cost : Fintype.card Q - 1 + v.length ≤ s*Fintype.card Q)
    (req : Required δ S (Fintype.card Q*Fintype.card Q/s))
    (maxi : MaximalWithin δ S (Fintype.card Q*Fintype.card Q/s))
    (w : List A) (r : ℕ) (possible : ∃ u, (out δ u).card ≤ r) :
    ∃ t, t.length ≤ ((out δ w).card - r)*(Fintype.card Q - 1 + v.length) ∧
      (out δ (w++t)).card ≤ r :=
  (forever sc ne col hs big cost req maxi).rank sc ne col w r possible

theorem alternative (sc : TransitiveAction δ) (ne : S.Nonempty)
    (col : collapse δ v S z) (hs : 0 < s) (big : cutoff s ≤ Fintype.card Q)
    (cost : Fintype.card Q - 1 + v.length ≤ s*Fintype.card Q)
    (miss : ¬Essential δ S) :
    (∃ u : List A, u.length ≤ Fintype.card Q*Fintype.card Q/s ∧
      ∀ x, run δ u x ∉ S) ∨
    (∃ u : List A, u.length ≤ Fintype.card Q*Fintype.card Q/s ∧
      ∃ x ∉ S, collapse δ u S (run δ u x)) := by
  by_contra! no
  apply miss (forever sc ne col hs big cost _ _)
  · exact no.1
  intro w c x h
  by_contra i
  exact no.2 _ c _ i h

#print axioms forever
#print axioms all_targets
#print axioms alternative

end Cerny153
