/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Suffix112

/-!
# An exact triangular cost for moving into a closed region
-/

@[expose] public section

noncomputable section

namespace Cerny112

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

variable {p : Q} {P S : Finset Q} {n r : ℕ} [Fintype Q]

theorem entry (access : ∀ x, ∃ w, run δ w x ∈ G)
    (pos : X.Nonempty) (cost : Fintype.card Q < X.card + j + G.card) :
    ∃ u : List A, u.length ≤ j ∧ ∃ x ∈ X, run δ u x ∈ G := by
  by_contra! h
  have sub : ball δ X j ⊆ Gᶜ := by
    intro y hy
    obtain ⟨v,d,m⟩ := mem_ball.mp hy
    obtain ⟨x,mx,rfl⟩ := mem_go.mp m
    exact mem_compl.mpr (h v d x mx)
  obtain ⟨x,mx⟩ := pos
  obtain ⟨v,d⟩ := access x
  have lim := card_le_card sub
  rw [card_compl] at lim
  have b : X.card+j ≤ (ball δ X j).card := ball_growth
    ⟨v,fun sb ↦ mem_compl.mp (sub (sb (run_mem mx δ v))) d⟩
  have := card_le_univ G
  omega

/-- Send all but at most m−k occupants into G in at most k(k+1)/2
letters. No synchronizing assumption occurs. -/
theorem drain (cl : Closed δ G) (access : ∀ x, ∃ w, run δ w x ∈ G)
    (cap : Fintype.card Q ≤ m+G.card) (within : k ≤ m) :
    ∃ u : List A, 2*u.length ≤ k*(k+1) ∧ (out δ u \ G).card ≤ m-k := by
  induction k with
  | zero =>
    have sb : out δ [] \ G ⊆ Gᶜ := fun _ h ↦ mem_compl.mpr (mem_sdiff.mp h).2
    have lim := card_le_card sb
    rw [card_compl] at lim
    exact ⟨[],by simp,by omega⟩
  | succ k ih =>
    obtain ⟨w,d,h⟩ := ih (by omega)
    by_cases enough : (out δ w \ G).card ≤ m-(k+1)
    · exact ⟨w,d.trans (Nat.mul_le_mul (by omega) (by omega)),enough⟩
    obtain ⟨u,du,x,mx,here⟩ := entry (X:=out δ w \ G) (j:=k+1) access
      (card_pos.mp (by omega)) (by omega)
    have sb : go δ (out δ w) u \ G ⊆ go δ ((out δ w \ G).erase x) u := by
      intro y hy
      obtain ⟨a,b⟩ := mem_sdiff.mp hy
      obtain ⟨z,mz,rfl⟩ := mem_go.mp a
      have ne : z ≠ x := by rintro rfl; exact b here
      exact run_mem (mem_erase.mpr ⟨ne,mem_sdiff.mpr
        ⟨mz,fun t ↦ b (cl.run u t)⟩⟩) _ _
    have small := (card_le_card sb).trans (go_le ..)
    rw [card_erase_of_mem mx] at small
    refine ⟨w++u,?_,by rw [out_append];omega⟩
    rw [List.length_append]
    rw [Nat.mul_succ, Nat.succ_mul k (k+1)]
    omega

/-- After a short word all remaining occupants of the complement will
stay outside S forever. -/
theorem isolate (cl : Closed δ S) (mdef : m=Fintype.card Q-S.card) :
    ∃ u : List A, 2*u.length ≤ m*(m+1) ∧
      ∀ x ∈ out δ u, x ∈ S ∨ ∀ v, run δ v x ∉ S := by
  classical
  let G := S ∪ univ.filter fun y ↦ ∀ w, run δ w y ∉ S
  have mem (x : Q) : x ∈ G ↔ x ∈ S ∨ ∀ w, run δ w x ∉ S := by simp [G]
  have cg : Closed δ G := by
    intro a y hy
    obtain ⟨x,mx,rfl⟩ := mem_image.mp hy
    rcases (mem x).mp mx with h|h
    · exact (mem _).mpr (Or.inl (cl.run [a] h))
    · exact (mem _).mpr (Or.inr (fun v ↦ h (a::v)))
  have reach (x : Q) : ∃ w, run δ w x ∈ G := by
    by_cases a : ∃ w, run δ w x ∈ S
    · obtain ⟨w,mw⟩ := a
      exact ⟨w,(mem _).mpr (Or.inl mw)⟩
    exact ⟨[],(mem x).mpr (Or.inr (fun w m ↦ a ⟨w,m⟩))⟩
  have sz := card_le_card (show S ⊆ G from subset_union_left)
  obtain ⟨u,d,c⟩ := drain (m:=m) (k:=m) cg reach (by omega) le_rfl
  have sb : out δ u ⊆ G := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  exact ⟨u,d,fun x mx ↦ (mem x).mp (sb mx)⟩

end Cerny112
