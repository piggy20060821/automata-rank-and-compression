/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Two117

/-!
# Choosing a second image with largest gain among the chosen witnesses
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny104 Cerny105 Cerny110 Cerny114 Cerny115

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

variable {a : ℕ}

theorem double_cover (G : Trail δ b L T' E) (valid : J ⊆ range L)
    (base : (kept E J U).card ≤ D)
    (cover : ∀ x : Q, ∃ W : Finset Q, x ∈ W ∧ U.card ≤ W.card+e ∧
      (kept E J W).card ≤ D ∧ (incident E J W x).card ≤ a) :
    2*J.card ≤ 2*(Fintype.card Q - U.card)^2 + 2*e*(Fintype.card Q - U.card) +
      4*D + a^2 := by
  by_cases nil : J = ∅
  · simp [nil]
  obtain ⟨i,mi⟩ := nonempty_iff_ne_empty.mpr nil
  obtain ⟨x,_,_,_⟩ := card_eq_two.mp (G.pair i (mem_range.mp (valid mi)))
  choose W hit size count one using cover
  obtain ⟨y,_,best⟩ := univ.exists_max_image (fun z ↦ (W z \ U).card) ⟨x,mem_univ _⟩
  have off (z : Q) : (U \ W z).card ≤ (W y \ U).card + e := by
    have r := best z (mem_univ z)
    change (W z \ U).card ≤ (W y \ U).card at r
    have u := card_sdiff_add_card_inter U (W z)
    have v := card_sdiff_add_card_inter (W z) U
    rw [inter_comm] at v
    have w := size z
    omega
  exact two G valid rfl (off y) base (count y) fun z ↦
    (remove_missing G valid (hit z) U).trans (Nat.add_le_add (one z) (off z))

theorem local_linear (P : Reserve δ v e) (G : Trail δ b L T' E)
    (valid : J ⊆ range L) (steady : ∀ i ∈ J, Steady δ v e i)
    (err : (2*e+1)*Fintype.card Q ≤ h*h)
    (scale : 4*e+1 ≤ h) (z : (out δ v).card-2*b ≤ h)
    (cost : u.length ≤ Fintype.card Q) (mx : x ∈ out δ (v++u)) :
    (kept E J (out δ (v++u))).card ≤ 3145984*h*(out δ v).card := by
  have sub := translated δ v u
  have r := (moving_sparse (P.shift cost) G err (by omega)
    ((Nat.sub_le_sub_right sub _).trans z)).linear (by omega)
  apply le_trans _ (Nat.mul_le_mul_left _ sub)
  apply le_trans _ r
  apply card_le_card
  intro i m
  obtain ⟨mi,s⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨valid mi,s,P.common cost mx (steady _ mi)⟩

theorem full_count (P : Reserve δ v e) (G : Trail δ b L T' E)
    (valid : J ⊆ range L) (steady : ∀ i ∈ J, Steady δ v e i)
    (err : (2*e+1)*Fintype.card Q ≤ h*h)
    (scale : 4*e+1 ≤ h) (z : (out δ v).card-2*b ≤ h)
    (small : (1+((out δ v).card-2*b))*(out δ v).card ≤ k*k)
    (cube : (2*e+1)*Fintype.card Q*Fintype.card Q ≤ k*k*k) (ok : 2*e+1 ≤ k) :
    J.card ≤ (Fintype.card Q - (out δ v).card)^2 + e*(Fintype.card Q - (out δ v).card) +
      6291968*h*(out δ v).card + 50*(k*k) := by
  by_cases nil : J = ∅
  · simp [nil]
  obtain ⟨i,mi⟩ := nonempty_iff_ne_empty.mpr nil
  obtain ⟨x,_,_,_⟩ := card_eq_two.mp (G.pair i (mem_range.mp (valid mi)))
  have base : (kept E J (out δ v)).card ≤ 3145984*h*(out δ v).card := by
    have h0 : run δ v x ∈ out δ (v++[]) := by rw [List.append_nil]; exact run_mem (mem_univ x) ..
    simpa using local_linear P G valid steady err scale z (by simp) h0
  have cover (x : Q) : ∃ W : Finset Q, x ∈ W ∧ (out δ v).card ≤ W.card+e ∧
      (kept E J W).card ≤ 3145984*h*(out δ v).card ∧ (incident E J W x).card ≤ 10*k := by
    obtain ⟨u,cost,mx⟩ := P.center x
    have a := translated δ v u
    refine ⟨_,mx,P.rank (v++u) (by rw [List.length_append]; omega),
      local_linear P G valid steady err scale z cost mx,?_⟩
    exact Cerny115.star (P.shift cost) G valid (fun _ m ↦ P.common cost mx (steady _ m)) x
      ((Nat.mul_le_mul (Nat.add_le_add_left (Nat.sub_le_sub_right a (2*b)) 1) a).trans small)
      cube ok
  have result := double_cover G valid base cover
  linarith only [result]
#print axioms full_count

end Cerny117
