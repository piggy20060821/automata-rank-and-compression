/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ScaleChoice157
public import BlockDirect157

/-!
# Any two-representative trigger is permanent under the window hypotheses
-/

@[expose] public section

noncomputable section

namespace Cerny157

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny149 Cerny151 Cerny154
open scoped Classical
variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {𝒞 : Finset Q → Prop} {W B Y X S : Finset Q} {a b x y z : Q} {u p v q w : List A}
    {h j k L H M U t s c d n r m i T l g J K : ℕ}
open Cerny156.Rigid Cerny156.Reserve Cerny156.Book Cerny156.Crossing
open Cerny157.Block
variable {F : Finset Q} {e b₀ m₀ a₀ t₀ r₀ ρ κ N P D V : ℕ}
open Cerny114
variable {π : ℕ → ℕ}

/-- This iteration needs no forced-set density, no compulsory pair and
no triangle hypothesis. The only pointwise choices are made after the
last word. The activating word and the merger may be different. -/
theorem Ledger.direct (z : Ledger (Fintype.card Q) L ρ U P)
    (sc : TransitiveAction δ) (win : Window δ 𝒞 h L)
    (pin : Held δ h p x) (cost : p.length ≤ P) (reserve : P + Fintype.card Q ≤ h)
    (hit : Required δ F (h+L)) (two : F ∩ out δ q = {a,b})
    (coal : ∀ x ∈ F, ∀ y ∈ F, run δ u x = run δ u y) (paid : u.length ≤ P)
    (short : q.length ≤ 2*Fintype.card Q) :
    ∀ s : List A, ¬ Disjoint F (out δ (s ++ q)) := by
  have : Nonempty Q := ⟨x⟩
  let n := Fintype.card Q
  choose X safe top using fun l ↦ maximal_safe δ h L l
  obtain ⟨i,base,bnd,limit⟩ := Cerny156.Redirect.calm (fun l ↦ (X l).card)
    (t:=z.l) (gap:=z.D) (card_le_univ _) z.many
  have endtime := z.last
  have clear : ∀ y, ¬ Mutual δ h L (i+z.D) y y := clear_diagonal sc pin (by omega)
  let t := i + (n*z.e+z.g)
  have dline := z.time
  unfold graphBudget at dline
  have reach := z.reach
  have fc := z.first
  have tl : t + z.b + (P+n) ≤ i + z.D := by unfold t n; omega
  obtain ⟨v,vb,sparse⟩ := low_frame (L:=L) (b:=z.b) (M:=z.j*(3*n)) (T:=t) sc pin z.kpos
    ((Nat.mul_le_mul_right _ (Nat.add_le_add_right cost _)).trans z.table)
    (by unfold t n at *; omega)
  intro s miss
  obtain ⟨same,init⟩ := Block.start win le_rfl (w:=v) (by omega) (safe (i+z.D))
  obtain ⟨w,Y,wl,eq,pack⟩ := Pack.repeat win le_rfl hit init two ⟨s,miss⟩ coal
    (j:=z.j) (k:=3*n) (by unfold n;omega) (by unfold n at *;omega) clear
  have apart := pack.direct (t:=t+z.b) sc pin (by omega) (by unfold n at *;omega)
  have small : ∀ y, ¬ Mutual δ h L i y y := clear_diagonal sc pin (by omega)
  obtain ⟨Z,ok,size⟩ := Descent.thin (t:=t) (g:=z.g) (r:=z.r) z.dpos z.rows apart small
    (by omega) (by unfold t n;omega)
    ((Nat.mul_le_mul_right z.e (Nat.add_le_add_right wl 1)).trans z.cuts)
    (fun u hu ↦ sparse u (hu.trans wl)) z.thin
  have last := (top i Z ok).trans limit
  have := z.growth
  omega

#print axioms Ledger.direct

end Cerny157
