/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import PowerGroups

/-!
# Coverage on exactly k points and the endpoint k = n
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

variable {Q A I : Type} [Fintype Q] [DecidableEq Q] [Fintype I]
    {δ : A → Q → Q} {p : I → ℝ} {w : I → List A} {k n : ℕ}

theorem exact_size (hk : 2 ≤ k) (kn : k ≤ Fintype.card Q) :
    Joint δ k p w ↔ (∀ i, 0 ≤ p i) ∧ ∀ S : Finset Q, S.card = k →
      1 ≤ ∑ i, p i * (if (go δ S (w i)).card = 1 then 1 else 0) := by
  constructor
  · intro h
    exact ⟨h.1,fun S he ↦ h.2 S (he.symm ▸ hk) he.le⟩
  rintro ⟨nn,h⟩
  refine ⟨nn,?_⟩
  intro S sp sk
  obtain ⟨T,st,tk⟩ := exists_superset_card_eq sk kn
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  refine (h T tk).trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (nn i))
  split
  next he =>
    have l := card_le_card (go_mono δ st (w i))
    have g : 0 < (go δ S (w i)).card := card_pos.mpr ⟨_,run_mem hx ..⟩
    rw [ite_eq_left (by omega : (go δ S (w i)).card = 1)]
  split <;> norm_num

theorem all_upper (hn : 2 ≤ n) : Upper n n 1 := by
  intro Q A I _ _ _ δ w p num h
  have cover := h.2 univ (by rw [card_univ,num]; exact hn) (by rw [card_univ,num])
  obtain ⟨i,_,pos,le⟩ := affordable h.1 w _ one_pos cover
  split at pos
  next he =>
    refine ⟨w i,he,?_⟩
    simpa only [ite_eq_left he,div_one] using le
  exact (lt_irrefl _ pos).elim

def ladder (hn : 2 ≤ n) (b : Bool) (x : Fin n) : Fin n :=
  if b then ⟨(x.val+1)%n,Nat.mod_lt _ (by omega)⟩ else ⟨0,by omega⟩

theorem ladder_strong (hn : 2 ≤ n) : Strong (ladder hn) := by
  intro x y
  have climb : ∀ j : ℕ, ∀ h : j < n, ∃ u, run (ladder hn) u x = ⟨j,h⟩ := by
    intro j
    induction j with
    | zero =>
      intro h
      exact ⟨[false],rfl⟩
    | succ j ih =>
      intro h
      obtain ⟨u,hu⟩ := ih (by omega)
      refine ⟨u++[true],?_⟩
      rw [run_cat,Function.comp_apply,hu]
      apply Fin.ext
      exact Nat.mod_eq_of_lt h
  exact climb y.val y.isLt

theorem basic_witness (hn : 2 ≤ n) (k : ℕ) : Witness n k 1 := by
  let _ : NeZero n := ⟨by omega⟩
  have reset (S : Finset (Fin n)) (sp : 2 ≤ S.card) :
      (go (ladder hn) S [false]).card = 1 := by
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
    refine card_eq_one.mpr ⟨⟨0,by omega⟩,?_⟩
    ext y
    rw [mem_go,mem_singleton]
    exact ⟨fun ⟨_,_,h⟩ ↦ h.symm, fun h ↦ ⟨x,hx,h.symm⟩⟩
  have full := reset univ (by rw [card_univ,Fintype.card_fin]; exact hn)
  refine ⟨Fin n,Unit,inferInstance,inferInstance,inferInstance,ladder hn,
    fun _ ↦ [false],fun _ ↦ 1,Fintype.card_fin _,ladder_strong hn,
    ⟨fun _ ↦ zero_le_one,?_⟩,?_,⟨_,full⟩,?_⟩
  · intro S sp _
    simp only [reset S sp, ↓reduceIte, mul_one]
    simp
  · simp [bill]
  intro v hv
  cases v with
  | nil =>
    simp [out] at hv
    omega
  | cons => simp [bill]

theorem all_groups :
    Sharp (fun n ↦ n) 1 (fun _ ↦ 1) := by
  refine ⟨one_pos,?_⟩
  intro l u _ lc cu
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n h
  rw [mul_one,mul_one]
  exact ⟨(basic_witness h n).weaken lc.le,(all_upper h).weaken cu.le⟩

#print axioms exact_size
#print axioms all_groups

end Limit
end Cerny195
