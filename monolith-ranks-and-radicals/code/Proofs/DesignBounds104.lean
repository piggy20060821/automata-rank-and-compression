/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Multiplicity104

/-!
# Sharp numerical restrictions for regular minimum-image families
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset

namespace Design

variable {Q : Type*} [DecidableEq Q] [Fintype Q] {D : Finset (Finset Q)}
  {r k : ℕ} {f : Q → Q}

/-- The incidence bound uses regularity and linearity only. -/
theorem Linear.scale (l : Linear D r) (g : Regular D k) (hr : 3 ≤ r)
    (hk : 2 ≤ k) (ne : D.Nonempty) :
    k*(r*r)+r ≤ Fintype.card Q*k+r*r ∧ r*(r+1) ≤ 2*Fintype.card Q := by
  have b := l.balance g
  have d := l.neighbours g ne
  have z : k*(r*r)+r ≤ Fintype.card Q*k+r*r := by
    linarith only [b,Nat.mul_le_mul_right r d]
  refine ⟨z, Nat.le_of_mul_le_mul_right (c := k) ?_ (by omega)⟩
  have p : 2*(r*r)+k*r ≤ k*(r*r)+2*r := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
    ring_nf
    omega
  linarith only [p,z]

/-- Subtract the counts for one large and one small colour. The statement includes
the sharper square-minus-one inequality when regularity equals the rank. -/
theorem Colour.divisibility (c : Colour D r f) (l : Linear D r) (g : Regular D k)
    (hk : 2 ≤ k) (small : Fintype.card Q < r*r) (nt : (live D f).Nonempty)
    (m : ∃ y ∈ colours f, (mono D f y).Nonempty) :
    k ∣ r ∧ (k = r → r*r = Fintype.card Q + 1) := by
  obtain ⟨z,hz,large⟩ := m
  obtain ⟨y,hy,s⟩ := c.short small
  obtain ⟨a,low⟩ := c.short_bound l g hy s
  have h := c.atMostOne l g hk small nt hz
  have pos := card_pos.mpr large
  have ei := c.count l g hz
  have ej := c.count l g hy
  rw [show (mono D f z).card = 1 by omega,one_mul] at ei
  rw [a,zero_mul,add_zero] at ej
  have u : k ∣ (live D f).card + r := ei ▸ dvd_mul_left _ _
  have v : k ∣ (live D f).card := ej ▸ dvd_mul_left _ _
  have diff := Nat.dvd_sub u v
  rw [Nat.add_sub_cancel_left] at diff
  refine ⟨diff,?_⟩
  intro e
  subst k
  obtain ⟨E,he⟩ := large
  obtain ⟨d,p⟩ := mem_mono.mp he
  have sz := card_le_card p
  rw [l.uniform _ d] at sz
  have ysize : r ≤ (cell f y).card + 1 := by
    apply Nat.le_of_mul_le_mul_right (c := r) _ (by omega)
    rw [Nat.add_mul,one_mul]
    have add := Nat.mul_le_mul_right r sz
    omega
  omega

theorem Colour.primeScale (c : Colour D r f) (l : Linear D r) (g : Regular D k)
    (hk : 2 ≤ k) (nt : (live D f).Nonempty)
    (m : ∃ y ∈ colours f, (mono D f y).Nonempty)
    (hp : Nat.Prime r) : r*r ≤ Fintype.card Q + 1 := by
  by_cases a : Fintype.card Q < r*r
  · obtain ⟨divs,h⟩ := c.divisibility l g hk a nt m
    rcases hp.eq_one_or_self_of_dvd _ divs with e|e
    · omega
    exact (h e).le
  omega

theorem Colour.upperCell (c : Colour D r f) (l : Linear D r) (g : Regular D k)
    (hk : 2 ≤ k) (small : Fintype.card Q < r*r) (nt : (live D f).Nonempty)
    {y : Q} (hy : y ∈ colours f) : (cell f y).card + 2 ≤ 2*r := by
  have h := c.atMostOne l g hk small nt hy
  have inc := Nat.mul_le_mul_right r h
  have t := c.count l g hy
  have d := l.tight g hk small
  have i := partition_le D f y
  have hr := c.hr
  have q : r+k ≤ r*k := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
    ring_nf
    omega
  apply Nat.succ_le_of_lt
  apply Nat.lt_of_mul_lt_mul_right (a := k)
  linarith only [inc,t,d,i,q]

end Design

end Cerny104
