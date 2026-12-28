/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import SignedRead184

/-!
# From an early image and later loss price to one signed row
-/

@[expose] public section

noncomputable section

namespace Cerny184

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149
open scoped Classical

open Cerny174 Cerny174.Events

namespace Fill
universe uQ uA
variable {Q : Type uQ} {A : Type uA} {I : Type uQ}
    [Fintype Q] [DecidableEq Q] [Fintype I] {δ : A → Q → Q}
    {f g h G w : Q → ℝ} {p : I → ℝ} {W : I → List A}
    {u v : List A} {L T k j : ℕ} {d b c B a γ θ ρ ε : ℝ} {x : Q}
    {X R S : Finset Q} {Y : I → Finset Q}
    {J : Type uQ} [Fintype J] {q : J → ℝ} {Z : J → Finset Q}
variable {U V : Finset Q} {η α κ : ℝ}

/-- The middle hypothesis is just a comparison of the ranks, time and two
smoothing parameters. The activation, the completion and the deterministic
split all count their actual lengths separately. -/
theorem signed_frame [Nonempty Q] (sc : TransitiveAction δ) (nx : X.Nonempty)
    (hard : Cerny174.Events.Hard δ X γ) (hg : 0 ≤ γ) (ht : 0 ≤ θ)
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hd : 0 < d) (long : 1 ≤ j)
    {r : List A} {i : ℕ}
    (gap : (Fintype.card Q:ℝ)*d ≤ b * X.card - (out δ r).card)
    (steps : ((out δ r).card:ℝ) ≤ d + j*(d/2))
    (kk : Real.log (Fintype.card Q) < (k:ℝ))
    (level : a*(k*(b+d)) ≤ (k:ℝ)-Real.log (Fintype.card Q))
    (hc : 0 ≤ κ) (small : (2*(i:ℝ)+1)*(1-2*a+2*η) < 1)
    (l : 0 ≤ α) (upper : α ≤ 1) (hn : α^i*Fintype.card Q < 1) (he : 0 < η) :
    ∃ (u v w : List A) (f : Q → ℝ),
      u.length ≤ k*(r.length+j*(Fintype.card Q-1)) ∧
      (θ-γ)*v.length ≤ γ*((k*(r.length+j*(Fintype.card Q-1)):ℕ):ℝ) ∧
      (κ-θ/η)*w.length ≤ (1-α)*Fintype.card Q ∧
      let S := out δ ((u++v)++w)
      Split δ S κ ∧ (∀ x, |f x| = ones S x) ∧
        ∀ t : List A,
          2*((go δ S t).card:ℝ) ≤ (S.card:ℝ) + size₁ (act δ t f) ∧
          (S.card:ℝ) + size₁ (act δ t f) ≤ 2*((go δ S t).card:ℝ) + 2*κ*t.length := by
  obtain ⟨u,v,hu,hv,flat⟩ := concentrate sc nx hard hg ht ha ha' hb hd long gap steps kk level
  have sz : ((out δ (u++v)).card:ℝ) ≤ Fintype.card Q :=
    Nat.cast_le.mpr (card_le_univ _)
  obtain ⟨w,c,s⟩ := flat.partition hc small l
    ((mul_le_mul_of_nonneg_left sz (pow_nonneg l i)).trans_lt hn) he
  rw [← out_append] at s
  obtain ⟨f, support, good⟩ := s.row
  exact ⟨u,v,w,f,hu,hv,c.trans (mul_le_mul_of_nonneg_left sz (sub_nonneg.mpr upper)),s,support,good⟩

#print axioms Shade.cover
#print axioms Shade.Bill.cap
#print axioms from_shortage
#print axioms from_raw
#print axioms concentrate
#print axioms Flat.odd
#print axioms Flat.majority
#print axioms Flat.isolated
#print axioms Flat.partition
#print axioms signed_frame

end Fill

end Cerny184
