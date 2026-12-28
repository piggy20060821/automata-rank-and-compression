/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Combine110

/-!
# Large closed subactions inherit the tests at rescaled tolerances
-/

@[expose] public section

noncomputable section

namespace Cerny110

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

variable {S : Finset Q} {g : ℕ → ℕ} {K : ℕ}

def localAction (cl : Closed δ S) : A → ↥S → ↥S :=
  fun a p ↦ ⟨δ a p.val,cl a (mem_image_of_mem _ p.property)⟩

theorem local_run (cl : Closed δ S) (w : List A) (x : ↥S) :
    (run (localAction cl) w x).val = run δ w x.val := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (localAction cl a x)

theorem local_rank (cl : Closed δ S) (w : List A) :
    (out (localAction cl) w).card = (go δ S w).card := by
  have e : (out (localAction cl) w).image Subtype.val = go δ S w := by
    ext x
    constructor
    · intro m
      obtain ⟨p,mp,rfl⟩ := mem_image.mp m
      obtain ⟨q,_,rfl⟩ := mem_go.mp mp
      rw [local_run]
      exact run_mem q.property _ _
    intro m
    obtain ⟨y,my,rfl⟩ := mem_go.mp m
    let p : ↥S := ⟨y,my⟩
    exact mem_image.mpr ⟨_,run_mem (mem_univ p) _ w,local_run cl w p⟩
  rw [← e,card_image_of_injective _ Subtype.val_injective]

theorem local_sc (cl : Closed δ S) (sc : Inside δ S) :
    TransitiveAction (localAction cl) := by
  intro x y
  obtain ⟨w,e⟩ := sc x.property y.property
  exact ⟨w,Subtype.ext ((local_run cl w x).trans e)⟩

variable [Fintype Q]

theorem restrict_size (δ : A → Q → Q) (w : List A) (S : Finset Q) :
    (out δ w).card ≤ (go δ S w).card + (Fintype.card Q - S.card) := by
  have e : go δ univ w = go δ S w ∪ go δ Sᶜ w := by
    rw [go,go,go,← image_union,union_compl]
  rw [out,e]
  exact (card_union_le ..).trans (Nat.add_le_add le_rfl (by
    simpa only [card_compl] using go_le δ Sᶜ w))

theorem Tests.transfer (pass : Tests δ g K) (cl : Closed δ S) (pos : 0 < k)
    (big : Fintype.card Q ≤ k*S.card) (width : k*i ≤ K) :
    Tests (localAction cl) (fun m ↦ g (k*m)) i := by
  intro j jp jl w c
  rw [Fintype.card_coe] at c
  rw [Fintype.card_coe,local_rank]
  have sz := card_le_univ S
  have b := pass (k*j) (Nat.mul_pos pos jp)
    ((Nat.mul_le_mul_left k jl).trans width) w (c.trans (Nat.mul_le_mul sz sz))
  have x := restrict_size δ w S
  have small : Fintype.card Q / (k*j) ≤ S.card / j := by
    apply (Nat.le_div_iff_mul_le jp).mpr
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_comm (Fintype.card Q / (k*j)) j, ← Nat.mul_assoc]
    exact (Nat.mul_div_le ..).trans big
  omega

/-- Every closed piece with k times its order at most n is small enough to
finish at the elementary pair price. No strong connectivity is needed here. -/
theorem small_price (cl : Closed δ S) (sm : k*S.card ≤ Fintype.card Q) (v : List A) :
    RegionCost δ S k (Fintype.card Q * Fintype.card Q) v := by
  let p := localAction cl
  let r := (out p v).card
  have poss : ∃ w, (out p w).card ≤ r := ⟨v,le_rfl⟩
  let U := Fintype.card (↥S)*(Fintype.card (↥S) - 1)/2
  obtain ⟨w,c,l⟩ := two_parts (k:=0) (L:=U) (U:=0) (δ:=p) (r:=r)
    (fun _ big ↦ cheap (possible_drop poss (by omega)))
    (fun _ big small ↦ by omega) univ
  change (out (localAction cl) w).card ≤ (out (localAction cl) v).card at l
  rw [local_rank,local_rank] at l
  refine ⟨w,?_,l⟩
  have l₁ : w.length ≤ S.card*(S.card*S.card) := by
    simp only [payment,card_univ,Fintype.card_coe, Nat.mul_zero,Nat.add_zero,U] at c
    exact c.trans (Nat.mul_le_mul (Nat.sub_le ..)
      ((Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))))
  calc
    k*w.length ≤ k*(S.card*(S.card*S.card)) := Nat.mul_le_mul_left k l₁
    _ = S.card * (k*S.card*S.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left S.card (Nat.mul_le_mul sm (card_le_univ S))

end Cerny110

