/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ScaleChoice157
public import All153

/-!
# Uniform subcubic time to one third of the states on a transitive action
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

open Cerny110

/-- The elementary pair bound is used only for a final small number of drops. -/
theorem trim (goal : (out δ u).card ≤ r) (near : (out δ w).card ≤ max r (r+e)) :
    ∃ v : List A, v.length ≤ e*Fintype.card Q^2 ∧ (out δ (w++v)).card ≤ r := by
  let n := Fintype.card Q
  let fee := n*(n-1)/2
  obtain ⟨v,c,l⟩ := two_parts (k:=0) (L:=fee) (U:=0) (δ:=δ) (r:=r)
    (fun _ big ↦ cheap (possible_drop ⟨u,goal⟩ (by omega)))
    (fun _ big small ↦ by omega) (out δ w)
  refine ⟨v,?_,by rw [out_append]; exact l⟩
  simp only [payment, Nat.max_zero, Nat.mul_zero, Nat.add_zero] at c
  rw [sq]
  exact c.trans (Nat.mul_le_mul (by omega)
    ((Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))))

theorem Scale.near (b : Scale (Fintype.card Q) s t J ρ U P) (ps : 3 ≤ s)
    (pr : 2 ≤ ρ) (sc : TransitiveAction δ) (u : List A) :
    ∃ w, w.length ≤ Fintype.card Q * J ∧
      (out δ w).card ≤ max (out δ u).card (Fintype.card Q/3 + Fintype.card Q/ρ) := by
  let n := Fintype.card Q
  let endRank := n/3 + n/ρ
  have q : n/ρ ≤ n/2 := Nat.div_le_div_left pr (by decide)
  have small : endRank ≤ n := by unfold endRank; omega
  obtain ⟨π,c⟩ := get_prices δ u
  obtain ⟨w,l,h⟩ := c.witness (n-endRank)
  have g := b.price ps sc c (i:=n-endRank)
    (by change n-endRank+endRank ≤ n;omega)
  refine ⟨w,l.le.trans (g.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))),?_⟩
  unfold reaches at h
  change (out δ w).card ≤ max (out δ u).card endRank
  change (out δ w).card ≤ (out δ u).card ∨ (out δ w).card+(n-endRank) ≤ n at h
  omega

private theorem quota (n a r : ℕ) {v : ℕ} (hw : r ≤ n * (4*(n^2/(8*a))))
    (c : v ≤ n/(2*a)*n^2) : a*(r+v) ≤ n^3 := by
  have p : 2*a*r ≤ n^3 := by
    calc
      _ ≤ 2*a*(n*(4*(n^2/(8*a)))) := Nat.mul_le_mul_left _ hw
      _ = n*(8*a*(n^2/(8*a))) := by ring
      _ ≤ n*n^2 := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
      _ = n^3 := by ring
  have q : 2*a*v ≤ n^3 := by
    calc
      _ ≤ 2*a*(n/(2*a)*n^2) := Nat.mul_le_mul_left _ c
      _ = 2*a*(n/(2*a))*n^2 := by ring
      _ ≤ n*n^2 := Nat.mul_le_mul_right _ (Nat.mul_div_le ..)
      _ = n^3 := by ring
  rw [Nat.mul_assoc] at p q
  rw [Nat.mul_add]
  omega

theorem connected_third (ps : 0 < s) :
    ∃ N : ℕ, s ≤ N ∧ ∀ {Q A : Type*} [Fintype Q] [DecidableEq Q] (δ : A → Q → Q),
      N ≤ Fintype.card Q → TransitiveAction δ → ∀ u : List A,
      ∃ w, s*w.length ≤ Fintype.card Q^3 ∧
        (out δ w).card ≤ max (out δ u).card (Fintype.card Q/3) := by
  obtain ⟨N,hn,c⟩ := Size.scale (s:=8*s) (ρ:=2*s) (by omega) (by omega)
  refine ⟨N,by omega,?_⟩
  intro Q A _ _ δ big sc u
  let n := Fintype.card Q
  obtain ⟨t,U,P,⟨b⟩⟩ := c n big
  obtain ⟨w,hw,ok⟩ := b.near (by omega) (by omega) sc u
  let r := max (out δ u).card (n/3)
  obtain ⟨v,l,h⟩ := trim (w:=w) (r:=r) (e:=n/(2*s)) (le_max_left (out δ u).card _)
    (by unfold r n;omega)
  exact ⟨w++v,by rw [List.length_append]; exact quota n s _ hw l,h⟩

#print axioms connected_third

end Cerny157
