/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cycle133

/-!
# Real words staying on the unique cycle
-/

@[expose] public section

noncomputable section

namespace Cerny133

open Finset Function Cerny104 Cerny105 Cerny106 Cerny132

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {σ : Q → Q} {a : A} {x y z : Q} {t u v w : List A} {S T : Finset Q}
    {r i j k K q e B n m : ℕ}

omit [Fintype Q] [DecidableEq Q] in
theorem run_power (δ : A → Q → Q) (a : A) (i : ℕ) (x : Q) :
    run δ (List.replicate i a) x = (δ a)^[i] x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ,run_cons,ih,iterate_succ_apply]

omit [DecidableEq Q] in
theorem loop_pre (hy : y ∈ loopSet σ) (i : ℕ) :
    ∃ x ∈ loopSet σ, σ^[i] x = y := by
  obtain ⟨j,g⟩ := loop_return hy i
  exact ⟨_,loop_pow hy j,by rw [← iterate_add_apply,add_comm,iterate_add_apply,g]⟩

theorem loop_go (δ : A → Q → Q) (a : A) (i : ℕ) :
    go δ (loopSet (δ a)) (List.replicate i a) = loopSet (δ a) := by
  ext y
  rw [mem_go]
  simp only [run_power]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact loop_pow hx _
  exact fun hy ↦ loop_pre hy _

theorem loop_spin (δ : A → Q → Q) (a : A) (i : ℕ) :
    Spin δ (loopSet (δ a)) (List.replicate i a) := by
  intro b hb
  rw [(List.mem_replicate.mp hb).2]
  exact loop_go δ a 1

def Entry (σ : Q → Q) (e : ℕ) : Prop := ∀ x, σ^[e] x ∈ loopSet σ

theorem Entry.out_eq (l : Entry (δ a) e) :
    out δ (List.replicate e a) = loopSet (δ a) := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_go.mp hy
    rw [run_power]
    exact l x
  exact (loop_go δ a e).symm.subset.trans (go_sub ..)

theorem OneCluster.hub [Nonempty Q] (H : OneCluster (δ a)) (M : Minimum δ r) :
    Hub δ (loopSet (δ a)) r := by
  refine ⟨M,loop_ne _,⟨_,Entry.out_eq (δ := δ) (a := a) (entered (δ a))⟩,?_⟩
  intro x _ y hy
  obtain ⟨i,g⟩ := H.reach hy x
  exact ⟨_,loop_spin δ a i,by rwa [run_power]⟩

theorem OneCluster.periodic (H : OneCluster (δ a)) (l : Entry (δ a) e)
    (u : List A) (x : Q) :
    run δ ((u ++ List.replicate (loopSet (δ a)).card a) ++ List.replicate e a) x =
      run δ (u ++ List.replicate e a) x := by
  simp only [run_cat,Function.comp_apply,run_power]
  rw [← iterate_add_apply,add_comm,iterate_add_apply,H.exact_period (l _)]

end Cerny133
