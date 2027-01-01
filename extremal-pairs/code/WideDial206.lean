/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideNumber206

/-!
# Taking the actual binary alphabet to the relative map
-/

@[expose] public section

namespace Cerny206.Wide

open Function Cerny104 Cerny202.Pressure Finset

/-- A genuine binary pair numbering expressed in terms of its relative map. -/
structure Dial (Q : Type*) where
  u : Equiv.Perm Q
  F : Q → Q
  d : Q → Q → ℕ
  zero : ∀ x, d x x = 0
  pos : ∀ {x y}, x ≠ y → 0 < d x y
  flip : ∀ x y, d x y = d y x
  sep : ∀ {x y a b}, x ≠ y → d x y = d a b → Match x y a b
  step : ∀ {x y}, x ≠ y →
    d x y = min (d (u x) (u y)) (d (F (u x)) (F (u y))) + 1

variable {Q : Type*} {δ : Bool → Q → Q} {x y : Q} {d : Q → Q → ℕ}

/-- Unfold the first actual letter of a shortest word. -/
theorem binary_step (g : ∀ a b, ExactPair δ a b (d a b)) (ne : x ≠ y) :
    d x y = min (d (δ false x) (δ false y)) (d (δ true x) (δ true y)) + 1 := by
  have upper (s : Bool) : d x y ≤ d (δ s x) (δ s y) + 1 := by
    obtain ⟨v, hv, e⟩ := (g (δ s x) (δ s y)).1
    have l := (g x y).2 (s :: v) e
    rw [List.length_cons, hv] at l
    exact l
  have l := upper false
  have r := upper true
  obtain ⟨w, hw, e⟩ := (g x y).1
  cases w with
  | nil => exact (ne e).elim
  | cons a w =>
    rw [List.length_cons] at hw
    have le := (g (δ a x) (δ a y)).2 w e
    cases a <;> omega

theorem binary_unit [Fintype Q] (n : 3 ≤ Fintype.card Q)
    (g : ∀ a b, ExactPair δ a b (d a b))
    (sep : ∀ {a b c e}, a ≠ b → d a b = d c e → Match a b c e) :
    ∃ s, Injective (δ s) := by
  classical
  by_contra! h
  have test (s : Bool) (hn : ¬Injective (δ s)) :
      ∃ x y, x ≠ y ∧ δ s x = δ s y ∧ d x y = 1 := by
    rw [Function.Injective] at hn
    push Not at hn
    obtain ⟨x,y,he,ne⟩ := hn
    have h1 : d x y ≤ 1 := (g x y).2 [s] he
    obtain ⟨v,hv,hv'⟩ := (g x y).1
    cases v with
    | nil => exact (ne hv').elim
    | cons a w =>
      rw [List.length_cons] at hv
      exact ⟨x,y,ne,he,by omega⟩
  obtain ⟨a,b,ab,f,df⟩ := test false (h false)
  obtain ⟨c,e,_,t,dt⟩ := test true (h true)
  have t' : δ true a = δ true b := by
    rcases sep ab (df.trans dt.symm) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact t
    · exact t.symm
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset Q).card < (univ : Finset Q).card by
      rw [card_pair ab, card_univ]
      exact n)
  simp only [mem_insert, mem_singleton, not_or] at hz
  have left := binary_step g (Ne.symm hz.1)
  rw [f, t', ← binary_step g (Ne.symm hz.2)] at left
  exact (sep (Ne.symm hz.1) left).left.elim ab (Ne.symm hz.1)

/-- Extract a relative map with honest one-key costs from the distance assumption. -/
theorem dial_of_pair [Fintype Q] (n : 3 ≤ Fintype.card Q)
    (h : ExactPair δ x y ((Fintype.card Q).choose 2)) :
    ∃ B : Dial Q, ∃ s : Bool, δ s = B.u ∧ δ (!s) = B.F ∘ B.u ∧
      ∀ a b, ExactPair δ a b (B.d a b) := by
  obtain ⟨d,g,sep⟩ := numbered h
  obtain ⟨s,hs⟩ := binary_unit n g sep
  let u := Equiv.ofBijective (δ s) ⟨hs, Finite.surjective_of_injective hs⟩
  let F := δ (!s) ∘ u.symm
  have eF (x : Q) : F (u x) = δ (!s) x := by
    simp [F]
  let B : Dial Q := {
    u := u
    F := F
    d := d
    zero := fun x ↦ exact_unique (g x x) (exact_diagonal δ x)
    pos := by
      intro a b ne
      rw [binary_step g ne]
      omega
    flip := fun a b ↦ exact_unique (g a b) (exact_reverse (g b a))
    sep := sep
    step := by
      intro a b ne
      rw [eF,eF]
      change d a b = min (d (δ s a) (δ s b)) (d (δ (!s) a) (δ (!s) b)) + 1
      cases s
      · exact binary_step g ne
      · rw [min_comm]
        exact binary_step g ne
  }
  exact ⟨B,s,rfl,funext fun x ↦ (eF x).symm,g⟩

#print axioms dial_of_pair

end Cerny206.Wide
