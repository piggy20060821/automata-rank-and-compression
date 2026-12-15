/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Minimum106
public import Mathlib.Data.Fintype.Prod

/-!
# Occurrence cuts as separation relations, with the genuinely reversed input action
-/

@[expose] public section

noncomputable section

namespace Cerny106

open Finset Cerny104 Cerny105

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {r : ℕ} {I J D X : Finset Q}
    {x y z : Q} {u v w : List A}

/-- Encoding the cut by separated pairs means complementation is automatic. -/
abbrev Cut (Q : Type*) := Finset (Finset Q × Finset Q)

def obs (δ : A → Q → Q) (r : ℕ) (w : List A) (x : Q) : Cut Q := by
  classical
  exact univ.filter (fun p ↦ IsMin δ r p.1 ∧ IsMin δ r p.2 ∧
    ¬ (x ∈ go δ p.1 w ↔ x ∈ go δ p.2 w))

theorem mem_obs : (I,J) ∈ obs δ r w x ↔
    IsMin δ r I ∧ IsMin δ r J ∧ ¬ (x ∈ go δ I w ↔ x ∈ go δ J w) := by
  classical
  simp [obs]

def labels (δ : A → Q → Q) (r : ℕ) (w : List A) :=
  (univ.image (obs δ r w)).erase ∅

theorem mem_labels {C : Cut Q} :
    C ∈ labels δ r w ↔ C ≠ ∅ ∧ ∃ x, obs δ r w x = C := by
  simp [labels,mem_erase]

theorem not_empty_label : ∅ ∉ labels δ r w := notMem_erase _ _

theorem obs_zero : obs δ r w x = ∅ ↔ ∀ I, IsMin δ r I → ∀ J, IsMin δ r J →
    (x ∈ go δ I w ↔ x ∈ go δ J w) := by
  constructor
  · intro h I hI J hJ
    by_contra ne
    have e := mem_obs.mpr ⟨hI,hJ,ne⟩
    simp [h] at e
  intro h
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨I,J⟩ p
  obtain ⟨i,j,n⟩ := mem_obs.mp p
  exact n (h I i J j)

theorem obs_agree (e : ∀ I, IsMin δ r I → (x ∈ go δ I v ↔ y ∈ go δ I w)) :
    obs δ r v x = obs δ r w y := by
  ext ⟨I,J⟩
  rw [mem_obs,mem_obs]
  by_cases a : IsMin δ r I
  · by_cases b : IsMin δ r J
    · rw [e I a,e J b]
    simp [b]
  simp [a]

theorem obs_flip (e : ∀ I, IsMin δ r I → (x ∈ go δ I v ↔ y ∉ go δ I w)) :
    obs δ r v x = obs δ r w y := by
  ext ⟨I,J⟩
  rw [mem_obs,mem_obs]
  by_cases a : IsMin δ r I
  · by_cases b : IsMin δ r J
    · rw [e I a,e J b,not_iff_not]
    simp [b]
  simp [a]

/-- Pull a cut back under the maps I ↦ Ia of the family of minimum images. -/
def pull (δ : A → Q → Q) (r : ℕ) (a : A) (C : Cut Q) : Cut Q := by
  classical
  exact univ.filter (fun p ↦ IsMin δ r p.1 ∧ IsMin δ r p.2 ∧
    (go δ p.1 [a],go δ p.2 [a]) ∈ C)

theorem mem_pull {a : A} {C : Cut Q} : (I,J) ∈ pull δ r a C ↔
    IsMin δ r I ∧ IsMin δ r J ∧ (go δ I [a],go δ J [a]) ∈ C := by
  classical
  simp only [pull,mem_filter,mem_univ,true_and]

@[simp] theorem pull_zero (δ : A → Q → Q) (r : ℕ) (a : A) : pull δ r a ∅ = ∅ := by
  ext ⟨I,J⟩
  simp [mem_pull]

namespace Minimum

variable (M : Minimum δ r)
include M

theorem read (a : A) (w : List A) (x : Q) :
    pull δ r a (obs δ r w x) = obs δ r (a::w) x := by
  ext ⟨I,J⟩
  rw [mem_pull,mem_obs,mem_obs]
  by_cases i : IsMin δ r I
  · by_cases j : IsMin δ r J
    · change _ ↔ IsMin δ r I ∧ IsMin δ r J ∧
        ¬ (x ∈ go δ I ([a]++w) ↔ x ∈ go δ J ([a]++w))
      rw [go_append,go_append]
      simp only [i,j,M.steps i [a],M.steps j [a],true_and]
    simp [j]
  simp [i]

theorem reverse (v w : List A) (x : Q) :
    run (pull δ r) v (obs δ r w x) = obs δ r (v.reverse++w) x := by
  induction v generalizing w with
  | nil => simp
  | cons a v ih => rw [run_cons,M.read,ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem erased (hw : (out δ v).card = r) (w : List A) (x : Q) :
    obs δ r (v++w) x = ∅ := by
  apply obs_zero.mpr
  intro I i J j
  rw [go_append,go_append,M.bij i hw,M.bij j hw]

theorem live (big : r < (go δ (body δ r) w).card) :
    (labels δ r w).Nonempty := by
  obtain ⟨I,hI⟩ := M.existsSet
  obtain ⟨x,hx,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show (go δ I w).card < (go δ (body δ r) w).card by rw [(M.steps hI w).1]; exact big)
  obtain ⟨J,hJ,hit⟩ := cover.mp hx
  exact ⟨obs δ r w x,mem_labels.mpr
    ⟨fun e ↦ miss ((obs_zero.mp e J hJ I hI).mp hit),_,rfl⟩⟩

theorem fall (alive : obs δ r w x ≠ ∅) (dead : obs δ r (v++w) x = ∅) :
    (go δ (body δ r) (v++w)).card < (go δ (body δ r) w).card := by
  apply card_lt_card
  have sub : go δ (body δ r) (v++w) ⊆ go δ (body δ r) w := by
    rw [go_append]
    exact go_mono δ (M.closed.words v) w
  refine ⟨sub,?_⟩
  intro h
  apply alive
  apply obs_zero.mpr
  have all (I : Finset Q) (i : IsMin δ r I) (p : x ∈ go δ I w) :
      ∀ J, IsMin δ r J → x ∈ go δ J w := by
    obtain ⟨K,k,u⟩ := cover.mp (h (go_mono δ i.sub w p))
    exact M.persistence (Subset.antisymm sub h)
      (fun J j ↦ (obs_zero.mp dead K k J j).mp u)
  intro I i J j
  exact ⟨fun p ↦ all I i p J j,fun p ↦ all J j p I i⟩

end Minimum

#print axioms Minimum.fall

end Cerny106
