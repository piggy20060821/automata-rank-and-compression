/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Expense111
public import Suffix112

/-!
# Marked outputs exclude all cheap partners, even after an arbitrary left extension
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

def free (δ : A → Q → Q) (p : Q) (w : List A) :=
  out δ w \ forced δ {p} w

theorem free_sub (δ : A → Q → Q) (p : Q) (u w : List A) :
    free δ p (u++w) ⊆ free δ p w := by
  intro x hx
  obtain ⟨m,no⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨left_sub _ _ _ m,fun k ↦ no (forced_more _ _ _ _ k)⟩

theorem free_count (δ : A → Q → Q) (p : Q) (w : List A) :
    (free δ p w).card < (out δ w).card := by
  apply card_lt_card
  refine ⟨sdiff_subset,fun h ↦ ?_⟩
  exact (mem_sdiff.mp (h (run_mem (mem_univ p) δ w))).2
    (forced_self δ {p} w (run_mem (mem_singleton_self p) δ w))

/-- Compare the later launch with the other path at the launch time. -/
theorem distant (safe : Cerny111.Safe δ {p} (w.length + h))
    (mx : x ∈ forced δ {p} w) (my : y ∈ out δ w)
    (pay : MeetBy δ h x y) : x = y := by
  obtain ⟨v,⟨l,rfl⟩,m⟩ := mem_forced.mp mx
  obtain ⟨q,mq,rfl⟩ := mem_go.mp m
  obtain rfl := mem_singleton.mp mq
  rw [out_append] at my
  obtain ⟨r,_,rfl⟩ := mem_go.mp my
  obtain ⟨a,d,e⟩ := pay.before (w:=v) (j:=(l++v).length+h)
    (by rw [List.length_append];omega)
  have eq := safe a d (mem_singleton_self _) e
  exact congrArg (run δ v) eq

theorem leaves_pair (safe : Cerny111.Safe δ {p} (w.length + h))
    (mx : x ∈ out δ w) (my : y ∈ out δ w)
    (pay : MeetBy δ h x y) (ne : x ≠ y) : x ∈ free δ p w ∧ y ∈ free δ p w := by
  exact ⟨mem_sdiff.mpr ⟨mx,fun e ↦ ne (distant safe e my pay)⟩,
    mem_sdiff.mpr ⟨my,fun e ↦ ne (distant safe e mx pay.swap).symm⟩⟩

/-- At least two possible targets save one letter. -/
theorem path_to_pair (sc : TransitiveAction δ) (p : Q) (ne : x ≠ y) :
    ∃ u : List A, u.length ≤ Fintype.card Q - 2 ∧
      (run δ u p = x ∨ run δ u p = y) := by
  let B := ball δ {p} (Fintype.card Q-2)
  by_cases m : x ∈ B
  · obtain ⟨u,d,h⟩ := ball_point.mp m
    exact ⟨u,d,Or.inl h⟩
  by_cases l : y ∈ B
  · obtain ⟨u,d,h⟩ := ball_point.mp l
    exact ⟨u,d,Or.inr h⟩
  obtain ⟨v,h⟩ := sc p x
  have large : ({p} : Finset Q).card + (Fintype.card Q-2) ≤ B.card :=
    ball_growth ⟨v,fun sub ↦ m (h ▸ sub (run_mem (mem_singleton_self p) δ v))⟩
  have small : B ⊆ ({x,y} : Finset Q)ᶜ := by
    intro z mz
    exact mem_compl.mpr (by
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl) <;> contradiction)
  have c := card_le_card small
  rw [card_compl,card_insert_of_notMem (by simpa using ne),card_singleton] at c
  rw [card_singleton] at large
  omega

theorem pair_prefix (sc : TransitiveAction δ) (p : Q)
    (mx : x ∈ out δ w) (my : y ∈ out δ w) (ne : x ≠ y) :
    ∃ u : List A, u.length ≤ Fintype.card Q - 2 ∧
      (run δ (u++w) p = x ∨ run δ (u++w) p = y) := by
  obtain ⟨x,_,rfl⟩ := mem_go.mp mx
  obtain ⟨y,_,rfl⟩ := mem_go.mp my
  obtain ⟨u,d,e⟩ := path_to_pair sc p (fun h ↦ ne (congrArg (run δ w) h))
  exact ⟨u,d,by rw [run_cat,Function.comp_apply]; exact e.imp (congrArg _) (congrArg _)⟩

theorem two_absent (safe : Cerny111.Safe δ {p} ((u++w).length + h))
    (aim : run δ (u++w) p = x)
    (pay : MeetBy δ h x y) (ne : x ≠ y) :
    x ∉ free δ p (u++w) ∧ y ∉ free δ p (u++w) ∧ y ∉ out δ (u++w) := by
  have hit : x ∈ forced δ {p} (u++w) := forced_self _ _ _
    (mem_go.mpr ⟨p,mem_singleton_self _,aim⟩)
  have miss : y ∉ out δ (u++w) := fun m ↦ ne (distant safe hit m pay)
  exact ⟨fun e ↦ (mem_sdiff.mp e).2 hit,fun e ↦ miss (mem_sdiff.mp e).1,miss⟩

/-- One physical prefix moves a marked trajectory to one endpoint.
The other endpoint disappears, and neither can be free ever again. -/
theorem retire (sc : TransitiveAction δ)
    (safe : Cerny111.Safe δ {p} (Fintype.card Q - 2 + w.length + h))
    (mx : x ∈ out δ w) (my : y ∈ out δ w)
    (pay : MeetBy δ h x y) (ne : x ≠ y) :
    ∃ u : List A, u.length ≤ Fintype.card Q - 2 ∧
      (free δ p (u++w)).card + 2 ≤ (free δ p w).card ∧
      (out δ (u++w)).card < (out δ w).card := by
  obtain ⟨u,d,e⟩ := pair_prefix sc p mx my ne
  have b : Cerny111.Safe δ {p} ((u++w).length + h) :=
    safe.lower (by rw [List.length_append];omega)
  have no : x ∉ free δ p (u++w) ∧ y ∉ free δ p (u++w) ∧
      ¬ out δ w ⊆ out δ (u++w) := by
    rcases e with ex|ey
    · obtain ⟨i,j,k⟩ := two_absent b ex pay ne
      exact ⟨i,j,fun sb ↦ k (sb my)⟩
    · obtain ⟨i,j,k⟩ := two_absent b ey pay.swap ne.symm
      exact ⟨j,i,fun sb ↦ k (sb mx)⟩
  obtain ⟨i,j,k⟩ := no
  obtain ⟨a,c⟩ := leaves_pair (p:=p) (safe.lower (by omega)) mx my pay ne
  have l := card_le_card (show insert x (insert y (free δ p (u++w))) ⊆ free δ p w from
    insert_subset a (insert_subset c (free_sub ..)))
  rw [card_insert_of_notMem (by simp [ne,i]),card_insert_of_notMem j] at l
  exact ⟨u,d,l,card_lt_card ⟨left_sub ..,k⟩⟩

#print axioms retire

end Cerny113
