/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Adaptive117
public import Count114

/-!
# All cheap pairs in a short image, including those the path never marks
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny104 Cerny105 Cerny110 Cerny114

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

omit [Fintype Q] in
theorem near_count (sub : S ⊆ Y) (δ : A → Q → Q) (t : ℕ) :
    mono (near δ Y t) S Y = links δ t S S + links δ t (Y \ S) (Y \ S) := by
  unfold links mono
  rw [← sum_sdiff sub, Nat.add_comm]
  congr 1
  · apply sum_congr rfl
    intro x mx
    congr 1
    ext y
    simp only [same,mem_filter,mem_near,mx,true_iff]
    exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨sub h.1,h.2⟩,h.1⟩⟩
  apply sum_congr rfl
  intro x mx
  congr 1
  ext y
  have n : x ∉ S := (mem_sdiff.mp mx).2
  simp only [same,mem_filter,mem_near,mem_sdiff,n,false_iff]
  tauto

theorem moving_budget (P : Stable δ v e) (H : Hard δ X t) (time : Calm δ v e t)
    (err : (e+1)*Fintype.card Q ≤ h*h) :
    mono (near δ (out δ v) t) (label δ v X) (out δ v) ≤
      ((out δ v).card-2*X.card)*peak δ (out δ v) t + 6*(h*h) := by
  rw [near_count (label_sub ..)]
  have c := links_total (label_sub δ v X) δ t
  have l := P.tally H time
  have m := Nat.mul_le_mul_right (peak δ (out δ v) t)
    (show (out δ v).card ≤ (out δ v).card-2*X.card+2*X.card by omega)
  nlinarith

theorem moving_run (P : Stable δ v e) (G : Trail δ b L T' E)
    (err : (e+1)*Fintype.card Q ≤ h*h) :
    Run E (near δ (out δ v)) (peak δ (out δ v)) (fun i ↦ label δ v (T' i))
      ((range L).filter (fun t ↦ E t ⊆ out δ v ∧ Calm δ v e t))
      (out δ v) ((out δ v).card-2*b) h (2*e+1) := by
  let I := (range L).filter fun t ↦ E t ⊆ out δ v ∧ Calm δ v e t
  have valid (i : ℕ) (hi : i ∈ I) : i<L := mem_range.mp (mem_filter.mp hi).1
  have inner (i : ℕ) (hi : i ∈ I) : E i ⊆ out δ v := (mem_filter.mp hi).2.1
  have calm (i : ℕ) (hi : i ∈ I) : Calm δ v e i := (mem_filter.mp hi).2.2
  have act (i : ℕ) (hi : i ∈ I) : E i ⊆ label δ v (T' i) :=
    fun _ m ↦ label_mem (G.live _ (valid _ hi) m) (inner _ hi m)
  refine ⟨fun i hi ↦ G.pair _ (valid i hi),inner,
    fun i hi j hj ↦ G.simple (valid i hi) (valid j hj),fun _ _ l x ↦ near_mono _ _ x l,
    fun _ _ _ _ ↦ near_sub ..,?_,fun _ _ _ m ↦ card_near m ..,fun _ _ ↦ peak_cap ..,act,?_,?_⟩
  · intro i _ j hj lt x hx y hy
    exact mem_near.mpr ⟨inner j hj hy,(G.meet _ (valid j hj) x hx y hy).extend lt⟩
  · intro i hi x hx
    apply (P.cross_one (G.hard _ (valid _ hi)) (calm _ hi) (act _ hi hx)).trans
    apply Nat.add_le_add_right
    apply card_le_card
    intro y my
    obtain ⟨g,c⟩ := mem_near.mp my
    exact mem_sdiff.mpr ⟨mem_near.mpr ⟨(mem_sdiff.mp g).1,c⟩,(mem_sdiff.mp g).2⟩
  intro i hi
  have d := moving_budget P (G.hard _ (valid _ hi)) (calm _ hi) err
  rwa [G.size _ (valid _ hi)] at d

end Cerny117
