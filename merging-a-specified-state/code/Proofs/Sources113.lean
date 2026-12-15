/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Pieces113

/-!
# Short prefixes either remove a batch of endpoints or give a shorter path to one
-/

@[expose] public section

noncomputable section

namespace Cerny113

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

variable {p : Q} {P S : Finset Q} {n r : ℕ} [Fintype Q]

open Cerny110 Cerny111 Cerny112

variable {g : Q → Q} {I : Q → Finset Q} {F' : Q → List A} {L W H' : ℕ}

def sources (δ : A → Q → Q) (w : List A) (h : ℕ) : Finset Q :=
  univ.filter fun x ↦ run δ w x ∈ live δ w h

theorem mem_sources : x ∈ sources δ w h ↔ run δ w x ∈ live δ w h := by simp [sources]

theorem sources_hit (δ : A → Q → Q) (u w : List A) (h : ℕ) :
    (live δ (u++w) h).card ≤ (out δ u ∩ sources δ w h).card := by
  have sb : live δ (u++w) h ⊆ go δ (out δ u ∩ sources δ w h) w := by
    intro y my
    have m := live_sub _ _ _ my
    rw [out_append] at m
    obtain ⟨x,mx,rfl⟩ := mem_go.mp m
    exact run_mem (mem_inter.mpr ⟨mx,mem_sources.mpr (live_left _ _ _ _ my)⟩) _ _
  exact (card_le_card sb).trans (go_le ..)

/-- The number of points outside a set that has many representatives
in every image of the cover. -/
theorem wait_cost (G : ∀ i, piece g i ⊆ I i) (sm : ∀ i, (I i).card ≤ r)
    (hits : ∀ i, b ≤ (I i ∩ X).card+k) :
    Fintype.card Q - X.card ≤ ask g (r-b+k) := by
  have pay (i : Q) : (piece g i ∩ Xᶜ).card ≤ min (piece g i).card (r-b+k) := by
    apply le_min (card_le_card inter_subset_left)
    have l := card_le_card (show piece g i ∩ Xᶜ ⊆ I i ∩ Xᶜ from inter_subset_inter_right (G i))
    have u := card_le_card (show (I i ∩ X) ∪ (I i ∩ Xᶜ) ⊆ I i from
      union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint (disjoint_left.mpr (fun _ a b ↦
      mem_compl.mp (mem_inter.mp b).2 (mem_inter.mp a).2))] at u
    have h := hits i
    have j := sm i
    omega
  rw [← card_compl,← piece_sum g]
  exact sum_le_sum fun i _ ↦ pay i

theorem reach_one (sc : TransitiveAction δ) (p : Q)
    (ne : (live δ w h).Nonempty) :
    ∃ u : List A, u.length ≤ Fintype.card Q - (sources δ w h).card ∧
      run δ (u++w) p ∈ live δ w h := by
  obtain ⟨x,mx⟩ := ne
  obtain ⟨y,_,rfl⟩ := mem_go.mp (live_sub _ _ _ mx)
  have n : (sources δ w h).Nonempty := ⟨y,mem_sources.mpr mx⟩
  have b : sources δ w h ⊆ out δ [] := by simp [out]
  obtain ⟨u,d,e⟩ := many_targets sc p b n
  rw [List.append_nil] at e
  exact ⟨u,d,by rw [run_cat,Function.comp_apply];exact mem_sources.mp e⟩

theorem hit_drop (safe : Alone δ p ((u++w).length+h))
    (m : run δ (u++w) p ∈ live δ w h) :
    (live δ (u++w) h).card + 2 ≤ (live δ w h).card := by
  obtain ⟨mx,y,my,l,e⟩ := mem_live.mp m
  obtain ⟨i,j,_⟩ := two_absent safe rfl l e
  have f : run δ (u++w) p ∉ live δ (u++w) h := fun b ↦ i (live_small safe b)
  have g : y ∉ live δ (u++w) h := fun b ↦ j (live_small safe b)
  have t : y ∈ live δ w h := mem_live.mpr ⟨my,_,mx,l.swap,e.symm⟩
  have c := card_le_card (show insert (run δ (u++w) p) (insert y (live δ (u++w) h)) ⊆
      live δ w h from insert_subset m (insert_subset t (live_left ..)))
  rw [card_insert_of_notMem (by simp [e,f]),card_insert_of_notMem g] at c
  exact c

theorem choice (sc : TransitiveAction δ) (p : Q)
    (G : ∀ i, piece g i ⊆ out δ (F' i)) (sm : ∀ i, (out δ (F' i)).card ≤ r)
    (ne : (live δ w h).Nonempty) (k : ℕ) :
    (∃ i, (live δ (F' i++w) h).card + k ≤ (live δ w h).card) ∨
    (∃ u : List A, u.length ≤ ask g (r-(live δ w h).card+k) ∧
      run δ (u++w) p ∈ live δ w h) := by
  by_cases big : ∃ i, (live δ (F' i++w) h).card + k ≤ (live δ w h).card
  · exact Or.inl big
  push Not at big
  have bound (i : Q) : (live δ w h).card ≤ (out δ (F' i) ∩ sources δ w h).card + k :=
    (big i).le.trans (Nat.add_le_add_right (sources_hit ..) _)
  obtain ⟨u,d,e⟩ := reach_one sc p ne
  exact Or.inr ⟨u,d.trans (wait_cost G sm bound),e⟩

end Cerny113
