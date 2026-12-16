/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Launch132

/-!
# Charging the actual gains on fibres of size at least two
-/

@[expose] public section

noncomputable section

namespace Cerny132

open Finset Cerny104 Cerny105 Cerny106

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {x y z : Q} {t u v w f : List A} {C I J R S T Y Z : Finset Q}
    {r i j k K q e B n : ℕ}

/-- Growth is charged only on fibres already containing two or more origins. -/
def Repair (δ : A → Q → Q) (C : Finset Q) (K B : ℕ) : Prop :=
  ∀ w, Fits δ C w → ∀ y, 2 ≤ mass δ C w y → mass δ C w y < K →
    ∃ u : List A, Fits δ C u ∧ mass δ C w y < mass δ C (u++w) y ∧
      u.length ≤ (mass δ C (u++w) y - mass δ C w y) * B

def Tests (δ : A → Q → Q) (C : Finset Q) (K B : ℕ) : Prop :=
  ∀ S ⊆ C, 2 ≤ S.card → S.card < K →
    ∃ u : List A, Fits δ C u ∧ u.length ≤ B ∧ S.card < (back δ C u S).card

theorem Tests.repair (h : Tests δ C K B) : Repair δ C K B := by
  intro w _ y l k
  obtain ⟨u,a,c,m⟩ := h _ cell_sub l k
  rw [← mass_cat a] at m
  refine ⟨u,a,m,c.trans ?_⟩
  exact (Nat.one_mul B).symm.le.trans (Nat.mul_le_mul_right B (Nat.sub_pos_of_lt m))

theorem free (δ : A → Q → Q) (C : Finset Q) (B : ℕ) :
    Repair δ C 2 B := fun _ _ _ a b ↦ (b.not_ge a).elim

variable [Fintype Q]

namespace Capacity

variable (P : Capacity δ C r K)
include P

theorem finish (E : Repair δ C K B) (a : Fits δ C w) (l : 2 ≤ mass δ C w y)
    (i : ℕ) (d : K - mass δ C w y ≤ i) :
    ∃ u : List A, Fits δ C u ∧ mass δ C (u++w) y = K ∧
      u.length ≤ (K - mass δ C w y)*B := by
  induction i generalizing w with
  | zero =>
    have m := P.bound w y
    exact ⟨[],fits_nil ..,show mass δ C w y = K by omega,Nat.zero_le _⟩
  | succ i ih =>
    by_cases b : mass δ C w y < K
    · obtain ⟨u,c,g,h⟩ := E w a y l b
      have z := P.bound (u++w) y
      obtain ⟨v,f,e,q⟩ := ih (c.cat a) (l.trans g.le) (by omega)
      refine ⟨v++u,f.cat c,by rwa [List.append_assoc],?_⟩
      rw [List.length_append]
      have diff : K - mass δ C w y =
          (K - mass δ C (u++w) y) + (mass δ C (u++w) y - mass δ C w y) := by omega
      rw [diff,Nat.add_mul]
      exact Nat.add_le_add q h
    exact ⟨[],fits_nil ..,le_antisymm (P.bound w y) (le_of_not_gt b),Nat.zero_le _⟩

theorem next (E : Repair δ C K B) (ht : out δ t = C) (st : go δ C t = C)
    (k : r < C.card) (a : Fits δ C w) (h : Filled δ C K w Y) (j : Y.card < r) :
    ∃ v : List A, Fits δ C v ∧ v.length ≤
        w.length + (Fintype.card Q - C.card + 1 + t.length + (K-2)*B) + Y.card ∧
      ∃ Z, Filled δ C K v Z ∧ Z.card = Y.card + 1 := by
  obtain ⟨u,b,c,y,uY,m⟩ := P.launch ht st k a h j
  obtain ⟨d,f,e,l⟩ := P.finish E (b.cat a) m K (Nat.sub_le ..)
  refine ⟨d++(u++w),f.cat (b.cat a),?_,insert y Y,?_,card_insert_of_notMem uY⟩
  · rw [List.length_append,List.length_append]
    have ll := l.trans (Nat.mul_le_mul_right B (Nat.sub_le_sub_left m K))
    omega
  intro z hz
  rcases mem_insert.mp hz with rfl|i
  · exact e
  exact P.more (P.more h b) f _ i

theorem terminal (h : Filled δ C K w Y) (j : Y.card = r) :
    (go δ C w).card = r := by
  have e := h.count
  rw [j,← P.size] at e
  have empty : rest δ C w Y = ∅ := card_eq_zero.mp (by omega)
  have sub : go δ C w ⊆ Y := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_go.mp hz
    by_contra bad
    exact notMem_empty x (empty ▸ in_rest.mpr ⟨hx,bad⟩)
  exact le_antisymm ((card_le_card sub).trans j.le) (P.hub.floor _)

end Capacity

end Cerny132
