/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Routes166
public import Transpose166

/-!
# Charging all faults except a return to the candidate start
-/

@[expose] public section

noncomputable section

namespace Cerny166

open Finset Pressure
open scoped Classical

variable {m V t k n : ℕ} [NeZero m]
variable {σ τ : Plan m V} {l : List (Step m)} {x y z : Fin m}
    {s : Step m} {A B : Finset (Fin m)} {a b : List (Fin m)}

def exposed (σ : Plan m V) (l : List (Step m)) (A : Finset (Fin m)) :=
  A.biUnion (answers σ l)

/-- Faults with a deterministic bound, including a hit already recorded. -/
def simpleFault (σ : Plan m V) (l : List (Step m)) (A : Finset (Fin m)) :=
  univ.filter (fun x ↦ ¬intact σ l x) ∪ ({0} : Finset (Fin m)) ∪ exposed σ l A ∪
    univ.filter (fun x ↦ ∃ z ∈ answers σ l x, z ∈ insert 0 A)

def reject (σ : Plan m V) (l : List (Step m)) (A : Finset (Fin m)) (x : Fin m) :=
  x ∈ simpleFault σ l A ∨ x ∈ answers σ l x

theorem reject_iff : reject σ l A x ↔
    ((¬intact σ l x ∨ x = 0) ∨ x ∈ exposed σ l A) ∨
      (∃ z ∈ answers σ l x, z ∈ insert 0 A) ∨ x ∈ answers σ l x := by
  simp only [reject,simpleFault,mem_union,mem_filter,mem_univ,true_and,mem_singleton,or_assoc]

theorem exposed_size (σ : Plan m V) (l : List (Step m)) (A : Finset (Fin m)) :
    (exposed σ l A).card ≤ A.card*l.length := by
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s:=A) (fun x _ ↦ answers_le σ l x)

theorem simple_size (σ : Plan m V) (l : List (Step m)) (A : Finset (Fin m))
    (hv : 0 < V) (hm : m = V*V) :
    (simpleFault σ l A).card ≤ V*l.length+1+A.card*l.length+(A.card+1)*l.length := by
  have b := (card_union_le _ _).trans (Nat.add_le_add (damaged σ l hv hm)
    (card_singleton (0 : Fin m)).le)
  have c := (card_union_le _ _).trans (Nat.add_le_add b (exposed_size σ l A))
  exact (card_union_le _ _).trans (Nat.add_le_add c
    ((inbound σ l (insert 0 A)).trans (Nat.mul_le_mul_right _ (card_insert_le ..))))

def agrees (σ τ : Plan m V) (l : List (Step m)) (A : Finset (Fin m)) :=
  ∀ z ∈ A, answers τ l z = answers σ l z ∧ (intact τ l z ↔ intact σ l z)

theorem agrees.sub (e : agrees σ τ l A) (j : B ⊆ A) : agrees σ τ l B :=
  fun w g ↦ e w (j g)

theorem agrees.reject_eq (e : agrees σ τ l A) (j : B ⊆ A) (h : z ∈ A) :
    reject τ l B z ↔ reject σ l B z := by
  have same : exposed τ l B = exposed σ l B :=
    biUnion_congr rfl (fun i m ↦ (e i (j m)).1)
  rw [reject_iff,reject_iff,same,(e z h).1,(e z h).2]

theorem unchanged (e : y ∈ row V x) (a : x ∉ exposed σ l A) (b : y ∉ exposed σ l A) :
    agrees σ (exchange x y σ) l A := by
  intro z h
  exact untouched e (fun u ↦ a (mem_biUnion.mpr ⟨z,h,u⟩))
    (fun u ↦ b (mem_biUnion.mpr ⟨z,h,u⟩))

theorem keep (i : ¬reject σ l A x) (j : ¬reject σ l B x) :
    x ≠ 0 ∧ Survives V σ.val (insert 0 (insert x (A ∪ B))) l x := by
  rw [reject_iff] at i j
  refine ⟨fun e ↦ i (Or.inl (Or.inl (Or.inr e))),live ?_ ?_⟩
  · by_contra a
    exact i (Or.inl (Or.inl (Or.inl a)))
  · intro u qu p
    rcases mem_insert.mp p with e|h
    · exact i (Or.inr (Or.inl ⟨u,qu,mem_insert.mpr (Or.inl e)⟩))
    rcases mem_insert.mp h with rfl|g
    · exact i (Or.inr (Or.inr qu))
    rcases mem_union.mp g with g|g
    · exact i (Or.inr (Or.inl ⟨u,qu,mem_insert_of_mem g⟩))
    · exact j (Or.inr (Or.inl ⟨u,qu,mem_insert_of_mem g⟩))

#print axioms simple_size
#print axioms keep

end Cerny166
