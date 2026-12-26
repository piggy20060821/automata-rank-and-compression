/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Components147

/-!
# A surviving set forces one class of small diameter
-/

@[expose] public section

noncomputable section

namespace Cerny147

open Finset Cerny104 Cerny105 Cerny110

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V S D E : Finset Q} {x y z p q : Q} {u v w : List A}
    {n m r t i j k h l d e s a b c L B C H R K T : ℕ}

variable [Fintype Q]

def disk (δ : A → Q → Q) (L t : ℕ) (x : Q) (r : ℕ) : Finset Q := by
  classical
  exact univ.filter (Walk δ L t x r)

omit [DecidableEq Q] in
theorem mem_disk : y ∈ disk δ L t x r ↔ Walk δ L t x r y := by
  classical
  simp [disk]

omit [DecidableEq Q] in
theorem disk_large (c : Same δ L t x y) (far : ¬ Walk δ L t x r y) :
    r+1 ≤ (disk δ L t x r).card := by
  induction r with
  | zero => exact card_pos.mpr ⟨x,mem_disk.mpr .zero⟩
  | succ r ih =>
    have p := ih fun m ↦ far (m.weaken (by omega))
    have sub : disk δ L t x r ⊂ disk δ L t x (r+1) := by
      refine ⟨fun _ m ↦ mem_disk.mpr ((mem_disk.mp m).weaken (by omega)),
        fun e ↦ far ((mem_disk.mp ?_).weaken (Nat.le_succ r))⟩
      obtain ⟨i,q⟩ := c
      clear far ih
      induction q with
      | zero => exact mem_disk.mpr (Walk.zero.weaken (by omega))
      | add _ f a => exact e (mem_disk.mpr ((mem_disk.mp a).add f))
    exact lt_of_le_of_lt p (card_lt_card sub)

omit [DecidableEq Q] in
theorem disk_disjoint (survive : Hard δ X H)
    (time : (r+r)*L ≤ t+L) (cost : (r+r)*L ≤ H)
    (mx : x ∈ X) (my : y ∈ X) (ne : x ≠ y) :
    Disjoint (disk δ L t x r) (disk δ L t y r) := by
  refine disjoint_left.mpr fun z p q ↦ ?_
  have m := (mem_disk.mp p).join (mem_disk.mp q).flip
  exact ne (survive mx my ((m.pay time).extend cost))

theorem small (survive : Hard δ X H)
    (time : (r+r)*L ≤ t+L) (cost : (r+r)*L ≤ H) (many : Fintype.card Q < X.card*(r+1)) :
    ∃ x ∈ X, (disk δ L t x r).card ≤ r := by
  by_contra! bad
  apply Nat.not_le_of_lt many
  calc
    X.card*(r+1) = ∑ _x ∈ X, (r+1) := by simp
    _ ≤ ∑ x ∈ X, (disk δ L t x r).card := sum_le_sum bad
    _ = (X.biUnion (fun x ↦ disk δ L t x r)).card :=
      (card_biUnion (fun _ mx _ my n ↦ disk_disjoint survive time cost mx my n)).symm
    _ ≤ _ := card_le_univ _

omit [DecidableEq Q] in
theorem shortcut (smallBall : (disk δ L t x r).card ≤ r) (c : Same δ L t x y) :
    Walk δ L t x r y := by
  by_contra h
  have := disk_large c h
  omega

/-- Any pair in a common class can be sent to a small class using the same prefix. -/
theorem internal (sc : TransitiveAction δ) (flat : ClosedAt δ L t)
    (survive : Hard δ X H) (time : (r+r)*L ≤ t+L) (cost : (r+r)*L ≤ H)
    (many : Fintype.card Q < X.card*(r+1)) (c : Same δ L t x y) :
    MeetBy δ (Fintype.card Q - 1 + r*L) x y := by
  obtain ⟨z,_,sz⟩ := small survive time cost many
  obtain ⟨w,d,e⟩ := sc.short x z
  have h := flat.words c w
  rw [e] at h
  have v := shortcut sz h
  rw [Nat.add_mul] at time
  exact (show MeetBy δ (r*L) (run δ w x) (run δ w y) by
    rw [e]; exact v.pay (by omega)).before (by omega)

#print axioms internal

end Cerny147
