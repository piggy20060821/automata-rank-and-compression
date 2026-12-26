/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import DiagonalBand157

/-!
# A finite exclusion bound for a compulsory two-way choice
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

/-- A finite budget. The two independent clocks vary along a band of
length D, with m₀ different possible bands. The horizon for the final
triangle test is M, separate from the word actually played. -/
structure Ledger (n L ρ U P : ℕ) where
  k : ℕ
  m : ℕ
  M : ℕ
  j : ℕ
  r : ℕ
  m₀ : ℕ
  l : ℕ
  D : ℕ
  b : ℕ
  K : ℕ
  d : ℕ
  e : ℕ
  g : ℕ
  rpos : 0 < ρ
  scale : 64*ρ ≤ k
  log : n < 2^m
  marks : frameBudget ρ k (3*n) ≤ U
  time : P + n + graphBudget n k m (3*n) M U ≤ L
  table : (P+n)*n ≤ b*K
  kpos : 0 < K
  dpos : 0 < d
  rows : n ≤ e*d
  thin : ((n*K : ℕ) : ℝ) < gain d * (n : ℝ)^2
  cuts : (j*(3*n)+1)*e ≤ r*g
  many : n < m₀*(r+1)
  growth : 3*r < j
  first : b + j*(3*n) + P ≤ l
  last : P + n + b + j*(3*n) + (l + m₀*D) ≤ L
  width : b + (n*e+g) + 2*n ≤ D
  reach : b + (n*e+g) + L ≤ D + M

set_option maxHeartbeats 600000 in
/-- The test cannot be avoided by any history with the specified suffix.
Its collapse need only be available within the activation budget. -/
theorem Ledger.permanent (z : Ledger (Fintype.card Q) L ρ U P)
    (sc : TransitiveAction δ) (must : holds δ W U)
    (density : Fintype.card Q ≤ ρ * W.card)
    (win : Window δ 𝒞 h L)
    (common : ∀ ⦃I⦄, 𝒞 I → Required δ I (h+2*L))
    {x₀ y₀ : Q} (pair : 𝒞 {x₀,y₀})
    (pin : Held δ (h+L) p x) (cost : p.length ≤ P)
    (hit : Required δ F (h+2*L)) (two : F ∩ out δ q = {a,b})
    (coal : ∀ x ∈ F, ∀ y ∈ F, run δ p x = run δ p y)
    (short : q.length ≤ 2*Fintype.card Q) :
    ∀ s : List A, ¬ Disjoint F (out δ (s ++ q)) := by
  have : Nonempty Q := ⟨x⟩
  let n := Fintype.card Q
  have nw : W.Nonempty := by
    have nn := Fintype.card_pos (α:=Q)
    apply card_pos.mp
    by_contra! a
    rw [Nat.eq_zero_of_le_zero a, Nat.mul_zero] at density
    omega
  obtain ⟨i,X,base,bnd,safe,top⟩ := two_times δ h L z.l z.D z.many
  have endtime := z.last
  have hi : i + z.D ≤ L := by omega
  have wh : Window δ 𝒞 (h+i) L := window_raise win (by omega)
    (fun _ a v b ↦ common a _ (by omega))
  have ready : Held δ (h+i) p x := hold_lower pin (by omega)
  have tri := Gauge.physical_triangle (M:=z.M) sc must z.rpos density z.scale z.log z.marks wh
    pair ready (by have := z.time; omega)
  have alive : ∀ y, ¬ Mutual δ (h+(i+z.D)) L (i+z.D) y y :=
    clear_diagonal sc (hold_lower pin (by omega)) (by omega)
  let t := i + (n*z.e+z.g)
  have wid := z.width
  have reach := z.reach
  have fc := z.first
  have tl : t + z.b + 2*n ≤ i + z.D := by unfold t n; omega
  obtain ⟨v,vb,sparse⟩ := low_frame (L:=L) (b:=z.b) (M:=z.j*(3*n)) (T:=t) sc ready z.kpos
    ((Nat.mul_le_mul_right _ (Nat.add_le_add_right cost _)).trans z.table)
    (by unfold t n at *; omega)
  have pre : holds δ W (2*n) := by
    have a := (frameBudget.lo ρ z.k (3*n)).trans z.marks
    exact fun w wl ↦ must w (by omega)
  intro s miss
  obtain ⟨w,Y,wl,eq,apart⟩ := expensive_many (p:=p) (v:=v) (j:=z.j) (k:=3*n)
    (t:=t+z.b) (H:=h+(i+z.D)) sc wh pre nw tri (fun w a ↦ hit w (by omega)) two
    ⟨s,miss⟩ coal alive safe (by unfold n; omega)
    (by unfold t n at *; omega) (by unfold n at *; omega)
    (by unfold n at *; omega) (by unfold t n at *; omega)
  have clear : ∀ y, ¬ Mutual δ (h+i) L i y y := clear_diagonal sc ready (by omega)
  obtain ⟨Z,ok,size⟩ := Descent.thin (t:=t) (g:=z.g) (r:=z.r) z.dpos z.rows apart clear
    (by omega) (by unfold t n;omega)
    ((Nat.mul_le_mul_right z.e (Nat.add_le_add_right wl 1)).trans z.cuts)
    (fun u hu ↦ sparse u (hu.trans wl)) z.thin
  have := top Z ok
  have := z.growth
  omega

#print axioms Ledger.permanent

end Cerny157
