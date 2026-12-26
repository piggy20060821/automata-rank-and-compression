/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Query166

/-!
# Deterministic bounds for the rejected rows and for early hits
-/

@[expose] public section

noncomputable section

namespace Cerny166

open Finset Pressure
open scoped Classical

variable {m V t k n : ℕ} [NeZero m]
variable {σ τ : Plan m V} {l : List (Step m)} {x y z : Fin m}
    {s : Step m} {A B : Finset (Fin m)} {a b : List (Fin m)}

omit [NeZero m] in
theorem smallByMap {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (f : α → β) (i : Function.Injective f)
    (h : ∀ x, P x → Q (f x)) :
    (univ.filter P).card ≤ (univ.filter Q).card := by
  apply card_le_card_of_injOn f
  · exact fun x hx ↦ mem_filter.mpr ⟨mem_univ _,h x (mem_filter.mp hx).2⟩
  · exact i.injOn

theorem damaged (σ : Plan m V) (l : List (Step m)) (hv : 0 < V) (hm : m = V*V) :
    (univ.filter (fun x ↦ ¬ intact σ l x)).card ≤ V*l.length := by
  induction l with
  | nil => simp [intact]
  | cons s l ih =>
    let P (z : Fin m) := ¬Clear V s.2 z
    let Q (z : Fin m) := ¬intact σ l z
    have a := smallByMap (fun x ↦ ¬clean V s x) P (fun x ↦ x+s.1)
      (fun _ _ e ↦ add_right_cancel e) (fun _ h ↦ h)
    have b := smallByMap (fun x ↦ Q (walk σ s x)) Q (walk σ s) (walk_inj _ _)
      (fun _ h ↦ h)
    have c : (univ.filter P).card ≤ V := unclear_card_one hv hm s.2
    have sub : univ.filter (fun x ↦ ¬intact σ (s::l) x) ⊆
        (univ.filter (fun x ↦ ¬clean V s x)) ∪ (univ.filter (fun x ↦ Q (walk σ s x))) := by
      intro x h
      have g := (mem_filter.mp h).2
      rw [intact] at g
      by_cases e : clean V s x
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun m ↦ g ⟨e,m⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (a.trans c) (b.trans ih)))

theorem answers_le (σ : Plan m V) (l : List (Step m)) (x : Fin m) :
    (answers σ l x).card ≤ l.length := by
  induction l generalizing x with
  | nil => simp [answers]
  | cons s l ih =>
    rw [answers,List.length_cons]
    split
    · exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih _))
    · exact Nat.le_succ_of_le (ih _)

/-- Each step contributes at most one preimage of any prescribed answer. -/
theorem inbound (σ : Plan m V) (l : List (Step m)) (A : Finset (Fin m)) :
    (univ.filter (fun x ↦ ∃ z ∈ answers σ l x, z ∈ A)).card ≤ A.card*l.length := by
  induction l with
  | nil => simp [answers]
  | cons s l ih =>
    let P (x : Fin m) := σ.val (x+s.1) ∈ A
    let Q (x : Fin m) := ∃ z ∈ answers σ l x, z ∈ A
    have a := smallByMap P (fun z ↦ z ∈ A) (fun x ↦ σ.val (x+s.1))
      (fun _ _ e ↦ add_right_cancel (σ.val.injective e)) (fun _ h ↦ h)
    rw [show univ.filter (fun z ↦ z ∈ A) = A by ext; simp] at a
    have b := smallByMap (fun x ↦ Q (walk σ s x)) Q (walk σ s) (walk_inj _ _)
      (fun _ h ↦ h)
    have sub : univ.filter (fun x ↦ ∃ z ∈ answers σ (s::l) x, z ∈ A) ⊆
        (univ.filter P) ∪ (univ.filter (fun x ↦ Q (walk σ s x))) := by
      intro x h
      obtain ⟨_,z,hz,za⟩ := mem_filter.mp h
      rw [answers] at hz
      simp only [mem_filter,mem_union,mem_univ,true_and]
      split at hz
      · rcases mem_insert.mp hz with rfl|r
        · exact Or.inl za
        · exact Or.inr ⟨_,r,za⟩
      · exact Or.inr ⟨_,hz,za⟩
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add a (b.trans ih)))

#print axioms inbound
#print axioms damaged

end Cerny166
