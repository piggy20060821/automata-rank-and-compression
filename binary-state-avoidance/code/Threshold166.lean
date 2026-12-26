/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Reset166

/-!
# The cost of collapsing a core fibre
-/

@[expose] public section

namespace Cerny166.Pressure

open Cerny104 Finset

variable {m L : ℕ} [NeZero m]

def coreSet (m L : ℕ) [NeZero m] : Finset (State m L) :=
  insert (G L 0) (univ.image (q m))

theorem mem_core {x : State m L} : x ∈ coreSet m L ↔ Core x := by
  simp only [coreSet, mem_insert, mem_image, mem_univ, true_and, Core]
  exact or_congr Iff.rfl (exists_congr fun _ ↦ eq_comm)

theorem core_card : (coreSet m L).card = L + 1 := by
  have hi : Function.Injective (q m : Fin L → State m L) := fun _ _ h ↦ Sum.inl.inj h
  have hne : G L 0 ∉ (univ : Finset (Fin L)).image (q m) := by
    intro h
    obtain ⟨i, -, hi⟩ := mem_image.mp h
    cases hi
  rw [coreSet, card_insert_of_notMem hne, card_image_of_injective _ hi, card_univ,
    Fintype.card_fin]

theorem next_inj (i j : Fin L) (h : next m i = next m j) : i = j := by
  unfold next at h
  split at h <;> split at h
  · have h' := congrArg Fin.val (Sum.inl.inj h)
    change i.val + 1 = j.val + 1 at h'
    exact Fin.ext (by omega)
  · cases h
  · cases h
  · exact Fin.ext (by omega)

variable [NeZero L] {σ : Equiv.Perm (Fin m)} {Y : Finset (Fin m)}
    {x y : State m L} {w : List Bool}

theorem next_ne_escape (n : ℕ) (i : Fin L) :
    run (act σ Y L) (block n) (G L 0) ≠ next m i := by
  rw [block_G]
  unfold next
  split <;> split <;> intro h
  · cases h
  · cases h
  · have h' := congrArg Fin.val (Sum.inl.inj h)
    change 0 = i.val + 1 at h'
    omega
  · cases h

theorem block_core_inj (n : ℕ) (hx : Core x) (hy : Core y)
    (h : run (act σ Y L) (block n) x = run (act σ Y L) (block n) y) : x = y := by
  rcases hx with rfl | ⟨i, rfl⟩ <;> rcases hy with rfl | ⟨j, rfl⟩
  · rfl
  · rw [block_q] at h
    exact (next_ne_escape n j h).elim
  · rw [block_q] at h
    exact (next_ne_escape n i h.symm).elim
  · rw [block_q, block_q] at h
    rw [next_inj _ _ h]

theorem ticks_core_inj (n : ℕ) (hx : Core x) (hy : Core y)
    (h : run (act σ Y L) (ticks n) x = run (act σ Y L) (ticks n) y) : x = y := by
  rcases hx with rfl | ⟨i, rfl⟩ <;> rcases hy with rfl | ⟨j, rfl⟩
  · rfl
  · rw [ticks_q, ticks_G] at h
    cases h
  · rw [ticks_q, ticks_G] at h
    cases h
  · rw [ticks_q, ticks_q] at h
    exact h

def origins (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m)) (w : List Bool)
    (z : State m L) := (coreSet m L).filter (fun x ↦ run (act σ Y L) w x = z)

theorem from_block (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m)) (w : List Bool)
    (z : State m L) (n : ℕ) :
    (origins σ Y (block n ++ w) z).card ≤
      (origins σ Y w z).card + (if n % (20 * m) = 18 * m then 1 else 0) := by
  let S := origins σ Y w z
  let A := origins σ Y (block n ++ w) z
  let B := if n % (20 * m) = 18 * m then insert (Oa L (0 : Fin m)) S else S
  let f := run (act σ Y L) (block n)
  have hmap : Set.MapsTo f (↑A) (↑B) := by
    intro a ha
    obtain ⟨hc, he⟩ := mem_filter.mp ha
    rw [run_cat, Function.comp_apply] at he
    have hs (h : Core (f a)) : f a ∈ S := mem_filter.mpr ⟨mem_core.mpr h, he⟩
    change f a ∈ B
    unfold B
    split
    next h =>
      rcases mem_core.mp hc with rfl | ⟨i, rfl⟩
      · apply mem_insert.mpr
        left
        simp only [f, block_G, h, ite_true]
      · apply mem_insert.mpr
        right
        exact hs (by rw [show f (q m i) = next m i from block_q _ _ _ _]; exact core_next i)
    next h => exact hs ((mem_core.mp hc).inactive h)
  have hinj : Set.InjOn f (↑A) := by
    intro a ha b hb he
    exact block_core_inj n (mem_core.mp (mem_filter.mp ha).1)
      (mem_core.mp (mem_filter.mp hb).1) he
  apply (card_le_card_of_injOn f hmap hinj).trans
  unfold B
  split
  · exact card_insert_le _ _
  · exact le_rfl

theorem first_block (w : List Bool) :
    (∃ n, w = ticks n) ∨ (∃ n u, w = block n ++ u) := by
  induction w with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons c w ih =>
    cases c with
    | false => exact Or.inr ⟨0, w, rfl⟩
    | true =>
      rcases ih with ⟨n, rfl⟩ | ⟨n, u, rfl⟩
      · exact Or.inl ⟨n + 1, by rw [ticks, ticks, List.replicate_succ]⟩
      · exact Or.inr ⟨n + 1, u, by simp only [block, ticks, List.replicate_succ,
          List.cons_append]⟩

theorem origin_bound (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m)) (z : State m L)
    (w : List Bool) :
    (origins σ Y w z).card * (18 * m + 1) ≤ w.length + (18 * m + 1) := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    rcases first_block w with ⟨n, rfl⟩ | ⟨n, u, rfl⟩
    · have hc : (origins σ Y (ticks n) z).card ≤ 1 := by
        refine card_le_one.mpr ?_
        intro a ha b hb
        obtain ⟨ha₁, ha₂⟩ := mem_filter.mp ha
        obtain ⟨hb₁, hb₂⟩ := mem_filter.mp hb
        exact ticks_core_inj n (mem_core.mp ha₁) (mem_core.mp hb₁) (ha₂.trans hb₂.symm)
      exact (Nat.mul_le_mul_right _ hc).trans (by rw [Nat.one_mul]; omega)
    · have hu := ih u (by
        change u.length < (block n ++ u).length
        rw [List.length_append, block_length]
        omega)
      have hc := Nat.mul_le_mul_right (18 * m + 1) (from_block σ Y u z n)
      rw [Nat.add_mul] at hc
      rw [List.length_append, block_length]
      split at hc
      next h =>
        have := Nat.mod_le n (20 * m)
        rw [Nat.one_mul] at hc
        omega
      next =>
        rw [Nat.zero_mul] at hc
        omega

theorem reset_lower (z : State m L) (he : ∀ x, run (act σ Y L) w x = z) :
    L * (18 * m + 1) ≤ w.length := by
  have h := origin_bound σ Y z w
  have hs : origins σ Y w z = coreSet m L := by
    ext x
    simp only [origins, mem_filter, he, and_true]
  rw [hs, core_card, Nat.succ_mul] at h
  omega

#print axioms origin_bound
#print axioms reset_lower

end Cerny166.Pressure
