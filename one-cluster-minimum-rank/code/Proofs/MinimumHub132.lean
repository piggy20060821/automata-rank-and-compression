/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Bill132

/-!
# The rank square on a transitive part with short growth of nontrivial tests
-/

@[expose] public section

noncomputable section

namespace Cerny132

open Finset Cerny104 Cerny105 Cerny106

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {x y z : Q} {t u v w f : List A} {C I J R S T Y Z : Finset Q}
    {r i j k K q e B n : ℕ}

theorem Capacity.sharp (P : Capacity δ C r K) (ht : out δ t = C) (st : go δ C t = C)
    (l : t.length ≤ Fintype.card Q - C.card) (k : r < C.card)
    (E : Repair δ C K (Fintype.card Q + t.length)) :
    ∃ v : List A, (out δ v).card = r ∧
      v.length + r*(r-1)/2 + (Fintype.card Q-C.card)*(Fintype.card Q-C.card-1) +
        (Fintype.card Q-C.card-t.length)*(C.card-r+1) ≤ (Fintype.card Q-r)^2 := by
  obtain ⟨v,h,c⟩ := P.total E ht st k
  have e : Fintype.card Q = C.card+(Fintype.card Q-C.card) :=
    (Nat.add_sub_of_le (card_le_univ _)).symm
  have a : 2*r ≤ C.card := by
    rw [P.size,Nat.mul_comm 2]
    exact Nat.mul_le_mul_left r (P.large k)
  exact ⟨v,h,account e a l c⟩

theorem Capacity.square (P : Capacity δ C r K) (ht : out δ t = C) (st : go δ C t = C)
    (l : t.length ≤ Fintype.card Q - C.card)
    (E : Repair δ C K (Fintype.card Q + t.length)) :
    ∃ v : List A, (out δ v).card = r ∧ v.length ≤ (Fintype.card Q-r)^2 := by
  have le := P.hub.mn.lower t
  rw [ht] at le
  rcases le.eq_or_lt with e|k
  · refine ⟨t,by rw [ht,e],?_⟩
    rw [e,pow_two]
    exact l.trans (by nlinarith [fall (Fintype.card Q-C.card)])
  obtain ⟨v,h,c⟩ := P.sharp ht st l k E
  exact ⟨v,h,by omega⟩

/-- A criterion involving no knowledge of the sizes of specific minimum fibres. -/
theorem Hub.square (H : Hub δ C r) (ht : out δ t = C) (st : go δ C t = C)
    (l : t.length ≤ Fintype.card Q - C.card)
    (E : ∀ K, Capacity δ C r K → Tests δ C K (Fintype.card Q + t.length)) :
    ∃ v : List A, (out δ v).card = r ∧ v.length ≤ (Fintype.card Q-r)^2 := by
  obtain ⟨K,P⟩ := H.capacity
  exact P.square ht st l (E K P).repair

theorem Hub.twice (H : Hub δ C r) (ht : out δ t = C) (st : go δ C t = C)
    (e : C.card = 2*r) :
    ∃ v : List A, (out δ v).card = r ∧
      2*v.length ≤ 2*t.length + 2*r*(Fintype.card Q - C.card + t.length) + r*(r+1) := by
  obtain ⟨K,P⟩ := H.capacity
  have k : K = 2 := Nat.eq_of_mul_eq_mul_left H.pos
    (by rw [← P.size,e,Nat.mul_comm])
  subst K
  have a := H.pos
  obtain ⟨v,h,c⟩ := P.total (free δ C 0) ht st (by omega)
  exact ⟨v,h,by simpa using c⟩

/-- At a sufficiently high minimum rank on this part only the cases K=1 and K=2 occur. -/
theorem Hub.high (H : Hub δ C r) (ht : out δ t = C) (st : go δ C t = C)
    (l : t.length ≤ Fintype.card Q - C.card) (hi : C.card < 3*r) :
    ∃ v : List A, (out δ v).card = r ∧ v.length ≤ (Fintype.card Q-r)^2 := by
  apply H.square ht st l
  intro K P S _ b k
  have e := Nat.mul_le_mul_left r (show 3 ≤ K by omega)
  rw [← P.size,Nat.mul_comm] at e
  exact (hi.not_ge e).elim

end Cerny132
