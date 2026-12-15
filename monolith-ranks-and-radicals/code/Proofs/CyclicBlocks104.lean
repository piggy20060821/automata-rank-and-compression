/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Regular104

/-!
# Overlapping equal-sized blocks of one full cycle coincide
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset

namespace Design

variable {Q : Type*} [DecidableEq Q] {f : Q → Q} {E F : Finset Q}

def OrbitAll (f : Q → Q) := ∀ x y, ∃ i : ℕ, f^[i] x = y

omit [DecidableEq Q] in
theorem OrbitAll.injective [Fintype Q] (c : OrbitAll f) : Function.Injective f := by
  apply Finite.injective_iff_surjective.mpr
  intro y
  obtain ⟨i,h⟩ := c (f y) y
  exact ⟨f^[i] y, by rw [← Function.iterate_succ_apply' f i y,Function.iterate_succ_apply f i y]; exact h⟩

def shift (f : Q → Q) (i : ℕ) (E : Finset Q) := E.image (f^[i])

@[simp] theorem shift_zero : shift f 0 E = E := image_id

theorem shift_add (i j : ℕ) : shift f (i+j) E = shift f i (shift f j E) := by
  simp only [shift,Function.iterate_add,image_image]

theorem shift_comm (i j : ℕ) : shift f i (shift f j E) = shift f j (shift f i E) := by
  rw [← shift_add,Nat.add_comm,shift_add]

theorem shift_inj (h : Function.Injective f) (i : ℕ) : Function.Injective (shift f i) :=
  image_injective (h.iterate i)

/-- Any two translates are equal or disjoint. -/
def Block (f : Q → Q) (E : Finset Q) :=
  ∀ i j, (shift f i E ∩ shift f j E).Nonempty → shift f i E = shift f j E

theorem Block.returns (b : Block f E) {x} (hx : x ∈ E) (n : ℕ) :
    f^[n] x ∈ E ↔ shift f n E = E := by
  have s : f^[n] x ∈ shift f n E := mem_image_of_mem _ hx
  constructor
  · intro h
    have j : f^[n] x ∈ shift f 0 E := by simpa
    simpa using b n 0 ⟨_,mem_inter.mpr ⟨s,j⟩⟩
  intro t
  exact t ▸ s

theorem Block.period [Fintype Q] (c : OrbitAll f) (b : Block f E) {x} (hx : x ∈ E)
    (size : 1 < E.card) :
    ∃ p : ℕ, 0 < p ∧ p * E.card = Fintype.card Q ∧
      ∀ i, f^[i] x ∈ E ↔ i % p = 0 := by
  have visit : ∃ n, 0 < n ∧ shift f n E = E := by
    have ex : ∃ y ∈ E, y ≠ x := by
      by_contra! no
      exact size.not_ge (card_le_one.mpr (fun i hi j hj ↦ (no _ hi).trans (no _ hj).symm))
    obtain ⟨y,hy,ne⟩ := ex
    obtain ⟨n,e⟩ := c x y
    refine ⟨n,Nat.pos_of_ne_zero ?_,(b.returns hx n).mp (e.symm ▸ hy)⟩
    rintro rfl
    exact ne e.symm
  let p := Nat.find visit
  have h : 0 < p ∧ shift f p E = E := Nat.find_spec visit
  have mn (n : ℕ) (l : n < p) (e : shift f n E = E) : n = 0 := by
    by_contra nz
    exact Nat.find_min visit l ⟨Nat.pos_of_ne_zero nz,e⟩
  have repeats (j : ℕ) : shift f (p*j) E = E := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,shift_add,h.2,ih]
  have md (i : ℕ) : shift f i E = shift f (i % p) E := by
    calc
      _ = shift f (i%p + p*(i/p)) E := by rw [Nat.mod_add_div]
      _ = _ := by rw [shift_add,repeats]
  have sep (i j : ℕ) (lt : i < j) (hi : j < p) : shift f i E ≠ shift f j E := by
    intro e
    have v : shift f (j-i) E = E := by
      apply shift_inj c.injective i
      rw [← shift_add,Nat.add_sub_of_le lt.le,e]
    have u := mn (j-i) (by omega) v
    omega
  have dj : (↑(range p) : Set ℕ).PairwiseDisjoint (fun i ↦ shift f i E) := by
    intro i hi j hj ne
    have a := mem_range.mp hi
    have d := mem_range.mp hj
    refine disjoint_left.mpr fun y hy hv ↦ ?_
    have e := b i j ⟨y,mem_inter.mpr ⟨hy,hv⟩⟩
    rcases lt_or_gt_of_ne ne with hlt|hlt
    · exact sep i j hlt d e
    exact sep j i hlt a e.symm
  have all : (range p).biUnion (fun i ↦ shift f i E) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨i,rfl⟩ := c x y
    exact mem_biUnion.mpr ⟨i%p,mem_range.mpr (Nat.mod_lt i h.1),
      md i ▸ (show f^[i] x ∈ shift f i E from mem_image_of_mem _ hx)⟩
  refine ⟨p,h.1,?_,?_⟩
  · have a := congrArg card all
    rw [card_biUnion dj,card_univ,
      sum_const_nat (f := fun i ↦ (shift f i E).card) (m := E.card) (fun i _ ↦ card_image_of_injective _ (c.injective.iterate i)),
      card_range] at a
    exact a
  intro i
  rw [b.returns hx,md]
  exact ⟨mn _ (Nat.mod_lt i h.1),fun e ↦ by rw [e,shift_zero]⟩

theorem Block.unique [Fintype Q] (c : OrbitAll f) (b : Block f E) (a : Block f F)
    {x} (hx : x ∈ E) (fx : x ∈ F) (sz : E.card = F.card) (size : 1 < E.card) : E = F := by
  obtain ⟨p,_,h,e⟩ := b.period c hx size
  obtain ⟨q,_,j,t⟩ := a.period c fx (size.trans_eq sz)
  rw [← sz] at j
  have eq := Nat.mul_right_cancel (show 0 < E.card by omega) (h.trans j.symm)
  subst q
  ext y
  obtain ⟨i,rfl⟩ := c x y
  exact (e i).trans (t i).symm

end Design

end Cerny104
