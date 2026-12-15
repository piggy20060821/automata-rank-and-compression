/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Add117

/-!
# A second image turns a per-vertex error into a squared error
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny104 Cerny105 Cerny110 Cerny114 Cerny115

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

variable {c q a : ℕ}

private theorem finish_cost (rest : d+q=c) :
    2*(d*(d+e)) + q*q + 2*(q*(a+(d+e)+d)) ≤ 2*c^2+2*e*c+a^2 := by
  subst c
  rcases le_total a q with u|u
  · have r := Nat.mul_le_mul_left (q-a) u
    rw [Nat.sub_mul,Nat.sub_mul] at r
    nlinarith only [r,Nat.mul_le_mul_right a u,Nat.mul_le_mul_left q u]
  · have r := Nat.mul_le_mul_left (a-q) u
    rw [Nat.sub_mul,Nat.sub_mul] at r
    nlinarith only [r,Nat.mul_le_mul_right q u,Nat.mul_le_mul_left a u]

omit [Fintype Q] in
theorem internal (G : Trail δ b L T' E) (valid : J ⊆ range L) (U : Finset Q) :
    arcs E J U U = 2*(kept E J U).card := by
  have sub : kept E J U ⊆ J := filter_subset ..
  have m := touch_twice (E:=E) (J:=kept E J U) (Y:=U)
    (fun _ u ↦ G.pair _ (mem_range.mp (valid (sub u)))) (fun _ u ↦ (mem_filter.mp u).2)
  rw [← m]
  apply sum_congr rfl
  intro x mx
  rw [partners_card G valid mx]
  have eq : incident E J U x = touches E (kept E J U) x := by
    ext i
    simp only [incident,touches,kept,mem_filter]
    tauto
  rw [eq]

theorem two (G : Trail δ b L T' E) (valid : J ⊆ range L)
    (size : Fintype.card Q - U.card = c)
    (side : (U \ V).card ≤ (V \ U).card + e)
    (base : (kept E J U).card ≤ D) (next : (kept E J V).card ≤ D)
    (each : ∀ x, (partners E J U x).card ≤ a+((V \ U).card+e)) :
    2*J.card ≤ 2*c^2 + 2*e*c + 4*D + a^2 := by
  let W := univ \ (U ∪ V)
  let d := (V \ U).card
  have split : d + W.card = c := by
    have m1 := card_union_add_card_inter U V
    rw [inter_comm] at m1
    have m2 := card_sdiff_add_card_inter V U
    have m3 : W.card + (U ∪ V).card = Fintype.card Q :=
      (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
    unfold d
    omega
  have bill : arcs E J (U ∪ V) (U ∪ V) ≤ 4*D + 2*(d*(d+e)) := by
    have u := arcs_two E J U V
    rw [internal G valid U,internal G valid V] at u
    have cmp : (V \ U).card*(U \ V).card ≤ d*(d+e) := Nat.mul_le_mul_left _ side
    omega
  have touch : arcs E J W (U ∪ V) ≤ W.card * (a+(d+e)+d) := by
    have u := arcs_union E J W U (V \ U)
    rw [show U ∪ (V\U) = U ∪ V by ext; simp] at u
    rw [Nat.mul_add]
    exact u.trans (Nat.add_le_add (arcs_bound _ _ _ _ each) (arcs_full ..))
  have f := arcs_add E J (U ∪ V) W
  rw [show U ∪ V ∪ W = univ by ext; simp [W],arcs_total G valid] at f
  have u := arcs_full E J W W
  have endgame := finish_cost (e:=e) (a:=a) split
  omega

end Cerny117
