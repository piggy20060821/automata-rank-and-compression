/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Convert146

/-!
# Two units of progress when the deadlines coincide
-/

@[expose] public section

noncomputable section

namespace Cerny146

open Finset Cerny104 Cerny105 Cerny112

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S P X Y D G Z : Finset Q} {x y z : Q} {a : A} {u v w : List A}
    {s t c d j k m n r h b g : ℕ}

def Front (δ : A → Q → Q) (r t : ℕ) :=
  ∃ v, List.length v ≤ t ∧ (out δ v).card ≤ r

def Back (δ : A → Q → Q) (P : Finset Q) (k t : ℕ) :=
  ∃ w D, Guard δ P D w t ∧ k ≤ D.card

theorem Back.wait (h : Back δ P k t) (le : t ≤ s) : Back δ P k s := by
  obtain ⟨w,D,e,c⟩ := h
  exact ⟨w,D,e.wait le,c⟩

theorem Back.finish (possible : CanMiss δ P)
    (lo : Front δ r s) (hi : Back δ P r t) (bound : r ≤ Fintype.card Q) :
    Miss δ P (s+t+(Fintype.card Q-r+1)) := by
  obtain ⟨v,d,b⟩ := lo
  obtain ⟨w,D,h,c⟩ := hi
  exact (h.close possible v b c bound).mono (by omega)

theorem Back.next (root : Root δ P) (hi : Back δ P k t)
    (gap : k < r) (price : Fintype.card Q+k < r+P.card+j) :
    Front δ (r-1) t ∨ Back δ P (k+1) (t+j) := by
  obtain ⟨w,D,e,c⟩ := hi
  rcases c.eq_or_lt with eq|lt
  · by_cases h : (out δ w).card < r
    · exact Or.inl ⟨w,e.small,by omega⟩
    obtain ⟨u,E,a,b⟩ := e.expand (j:=j) root (by omega) (by omega)
    exact Or.inr ⟨u,E,a,by omega⟩
  exact Or.inr ⟨w,D,e.wait (by omega),lt⟩

theorem Front.next (ri : Inward δ P) (lo : Front δ r t)
    (idx : r + j = Fintype.card Q - P.card + 1 + k)
    (room : k+2 ≤ r) :
    Front δ (r-1) (t+(j+1)) ∨ Back δ P (k+2) (t+(j+1)) := by
  obtain ⟨v,l,h⟩ := lo
  by_cases lower : Front δ (r-1) (t+(j+1))
  · exact Or.inl lower
  have eq : (out δ v).card = r := by
    apply h.antisymm
    by_contra! b
    exact lower ⟨v,by omega,by omega⟩
  have stable (u : List A) (du : u.length ≤ j+1) :
      (out δ v).card ≤ (go δ (out δ v) u).card := by
    by_contra! d
    exact lower ⟨v++u,by rw [List.length_append]; omega,by rw [out_append]; omega⟩
  have a := card_le_univ P
  have b := card_le_univ (out δ v)
  have large := many_near (v:=v) (c:=Fintype.card Q-r) (d:=j+1) ri (by omega) (by omega)
  exact Or.inr ⟨v,_,convert l stable,by omega⟩

#print axioms Front.next
#print axioms Back.next

end Cerny146
