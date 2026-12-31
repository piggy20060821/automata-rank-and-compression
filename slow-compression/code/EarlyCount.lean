/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import WideLoss204

/-! # Counting the rows avoiding three forbidden pairs -/

@[expose] public section

namespace Cerny204.ThreeSteps

open Finset Cerny202.Wide Cerny203.Wide Cerny204.Wide
open scoped Classical

variable {Q : Type*} [DecidableEq Q] [Fintype Q] {k : ℕ} {e f g : Finset Q}

/-- Number of k-sets containing a particular set of d points, written by complements. -/
def through (n k d : ℕ) := (n - d).choose (n - k)

def bound (n k : ℕ) := n.choose k + 2 * through n k 3 - 3 * through n k 2

def includes (k : ℕ) (e : Finset Q) :=
  (univ.powersetCard k).filter fun S ↦ e ⊆ S

@[simp] theorem mem_includes {S : Finset Q} :
    S ∈ includes k e ↔ S.card = k ∧ e ⊆ S := by
  simp [includes, mem_powersetCard]

theorem includes_card (h : k ≤ Fintype.card Q) (e : Finset Q) :
    (includes k e).card = through (Fintype.card Q) k e.card := by
  have eq : (includes k e).card = (eᶜ.powersetCard (Fintype.card Q - k)).card := by
    refine card_bij' (fun s _ ↦ sᶜ) (fun s _ ↦ sᶜ) ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨a,b⟩ := mem_includes.mp hs
      exact mem_powersetCard.mpr ⟨compl_subset_compl.mpr b, by rw [card_compl,a]⟩
    · intro s hs
      obtain ⟨a,b⟩ := mem_powersetCard.mp hs
      exact mem_includes.mpr ⟨by rw [card_compl,b]; omega,
        by simpa using (compl_subset_compl.mpr a)⟩
    · intros; simp
    · intros; simp
  rw [eq, card_powersetCard, card_compl, through]

theorem both (k : ℕ) (e f : Finset Q) :
    includes k e ∩ includes k f = includes k (e ∪ f) := by
  ext s
  simp only [mem_inter, mem_includes, union_subset_iff]
  tauto

def free (k : ℕ) (e f g : Finset Q) :=
  univ.powersetCard k \ (includes k e ∪ includes k f ∪ includes k g)

@[simp] theorem mem_free {S : Finset Q} :
    S ∈ free k e f g ↔ S.card = k ∧ ¬e ⊆ S ∧ ¬f ⊆ S ∧ ¬g ⊆ S := by
  simp only [free, mem_sdiff, mem_powersetCard, subset_univ, mem_union, mem_includes]
  tauto

theorem triple_counts {α : Type*} [DecidableEq α] (a b c : Finset α) :
    (a ∪ b ∪ c).card + (a ∩ b).card + (a ∩ c).card + (b ∩ c).card =
    a.card + b.card + c.card + (a ∩ b ∩ c).card := by
  have e1 := card_union_add_card_inter a b
  have e2 := card_union_add_card_inter (a ∪ b) c
  have e3 := card_union_add_card_inter (a ∩ c) (b ∩ c)
  rw [union_inter_distrib_right] at e2
  have eq : a ∩ c ∩ (b ∩ c) = a ∩ b ∩ c := by
    ext; simp only [mem_inter]; tauto
  rw [eq] at e3
  omega

theorem free_counts (h : k ≤ Fintype.card Q) (he : e.card = 2)
    (hf : f.card = 2) (hg : g.card = 2) :
    let n := Fintype.card Q
    (free k e f g).card + 3 * through n k 2 + through n k (e ∪ f ∪ g).card =
      n.choose k + through n k (e ∪ f).card + through n k (e ∪ g).card +
        through n k (f ∪ g).card := by
  dsimp only
  have sub : includes k e ∪ includes k f ∪ includes k g ⊆ univ.powersetCard k :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have s := card_sdiff_add_card_eq_card sub
  rw [card_powersetCard, card_univ] at s
  have t := triple_counts (includes k e) (includes k f) (includes k g)
  rw [both,both,both,both,includes_card h, includes_card h, includes_card h,
    includes_card h, includes_card h, includes_card h, includes_card h, he,hf,hg] at t
  unfold free
  omega

omit [Fintype Q] in
theorem pair_union (he : e.card = 2) (hf : f.card = 2) (diff : e ≠ f) :
    (e ∪ f).card = 3 ∨ (e ∪ f).card = 4 := by
  have low : 3 ≤ (e ∪ f).card := by
    by_contra! bad
    have a := eq_of_subset_of_card_le (show e ⊆ e ∪ f from subset_union_left) (by omega)
    have b := eq_of_subset_of_card_le (show f ⊆ e ∪ f from subset_union_right) (by omega)
    exact diff (a.trans b.symm)
  have := card_union_le e f
  omega

theorem convex_step (n k i : ℕ) (hi : i + 2 ≤ n) :
    through n k i + through n k (i+2) ≥ 2 * through n k (i+1) := by
  unfold through
  generalize n-k = r
  cases r with
  | zero => simp
  | succ r =>
    have a := Nat.choose_succ_succ (n-(i+1)) r
    have b := Nat.choose_succ_succ (n-(i+2)) r
    have c := Nat.choose_le_choose r (show n-(i+2) ≤ n-(i+1) by omega)
    rw [show (n-(i+1)).succ = n-i by omega] at a
    rw [show (n-(i+2)).succ = n-(i+1) by omega] at b
    simp only [Nat.succ_eq_add_one] at a b
    omega

/-- If the three pairs have no common point, each extra point of their union
costs at most the first difference of the binomial coefficient. -/
theorem free_bound (h : k ≤ Fintype.card Q) (he : e.card = 2)
    (hf : f.card = 2) (hg : g.card = 2) (ab : e ≠ f) (ac : e ≠ g) (bc : f ≠ g)
    (empty : e ∩ f ∩ g = ∅) :
    (free k e f g).card ≤ bound (Fintype.card Q) k := by
  have eq := free_counts h he hf hg
  have u := triple_counts e f g
  rw [empty, card_empty] at u
  have x := card_union_add_card_inter e f
  have y := card_union_add_card_inter e g
  have z := card_union_add_card_inter f g
  have t : (e ∪ f ∪ g).card + 6 = (e ∪ f).card + (e ∪ g).card + (f ∪ g).card := by
    omega
  have m := card_le_univ (e ∪ f ∪ g)
  have c : through (Fintype.card Q) k (e ∪ f).card +
      through (Fintype.card Q) k (e ∪ g).card + through (Fintype.card Q) k (f ∪ g).card ≤
      2 * through (Fintype.card Q) k 3 + through (Fintype.card Q) k (e ∪ f ∪ g).card := by
    clear eq u x y z
    rcases pair_union he hf ab with a|a <;>
      rcases pair_union he hg ac with b|b <;>
      rcases pair_union hf hg bc with d|d <;>
      rw [a,b,d] at t ⊢
    all_goals first
      | rw [show (e ∪ f ∪ g).card = 3 by omega]; omega
      | rw [show (e ∪ f ∪ g).card = 4 by omega]; omega
      | rw [show (e ∪ f ∪ g).card = 5 by omega]
        have s := convex_step (Fintype.card Q) k 3 (by omega)
        norm_num at s
        omega
      | rw [show (e ∪ f ∪ g).card = 6 by omega]
        have s := convex_step (Fintype.card Q) k 3 (by omega)
        have w := convex_step (Fintype.card Q) k 4 (by omega)
        norm_num at s w
        omega
  unfold bound
  omega

/-- A three-edge path attains the same count as a triangle. -/
theorem free_path (h : k ≤ Fintype.card Q) (he : e.card = 2)
    (hf : f.card = 2) (hg : g.card = 2)
    (ab : (e ∪ f).card = 3) (ac : (e ∪ g).card = 4) (bc : (f ∪ g).card = 3)
    (all : (e ∪ f ∪ g).card = 4) :
    (free k e f g).card = bound (Fintype.card Q) k := by
  have eq := free_counts h he hf hg
  rw [ab,ac,bc,all] at eq
  unfold bound
  omega

end Cerny204.ThreeSteps
