/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TestRadical104

/-!
# The converse minimum test and the state bound for linear combinations
-/

@[expose] public section

noncomputable section

namespace Cerny104

namespace Layers

open Augmentation

variable {Q A K : Type*} [DecidableEq Q] [Fintype Q] [Field K]
  {δ : A → Q → Q} {r : ℕ} {a b : List A}

/-- All linear combinations of differences passing the combinatorial test. -/
def space (δ : A → Q → Q) (K : Type*) [Field K] (r : ℕ) :
    Submodule K (Module.End K (V Q K)) :=
  Submodule.span K {z | ∃ a b : List A, Parallel δ r a b ∧
    z = action K (run δ a) - action K (run δ b)}

theorem span_closed (m : Minimum δ r) (y : R δ K) :
    ∀ z ∈ space δ K r, y.val * z ∈ space δ K r := by
  obtain ⟨w,hw⟩ := y
  change ∀ z ∈ space δ K r, w * z ∈ space δ K r
  change w ∈ Algebra.adjoin K
    (Set.range (fun a : List A ↦ (action K (run δ a) : Module.End K (V Q K)))) at hw
  induction hw using Algebra.adjoin_induction with
  | mem t ht =>
    obtain ⟨v,rfl⟩ := ht
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,b,h,rfl⟩ := hx
      refine Submodule.subset_span ⟨a++v,b++v,m.prop h v,?_⟩
      rw [run_cat,run_cat]
      apply LinearMap.ext
      intro p
      simp only [Module.End.mul_apply,LinearMap.sub_apply,map_sub,action_comp]
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul k a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  | algebraMap k =>
    intro z hz
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hz
  | add a b _ _ ha hb =>
    intro z hz
    rw [add_mul]
    exact Submodule.add_mem _ (ha z hz) (hb z hz)
  | mul a b _ _ ha hb =>
    intro z hz
    rw [mul_assoc]
    exact ha _ (hb _ hz)

theorem vanish (m : Minimum δ r) (s : Simple δ)
    (z : List (Module.End K (V Q K))) (ok : ∀ x ∈ z, x ∈ space δ K r)
    (l : List (List A × List A)) (pairs : ∀ p ∈ l, Parallel δ r p.1 p.2)
    (small : Fintype.card Q < 1+(2^(z.length+l.length+1)-1)*(r-1)) :
    z.prod * (chain δ K l : Module.End K (V Q K)) = 0 := by
  induction z using List.reverseRecOn generalizing l with
  | nil =>
    rw [List.prod_nil,one_mul]
    by_contra nz
    simp only [List.length_nil,zero_add] at small
    exact (not_lt_of_ge (depth m s l pairs nz)) small
  | append_singleton z y ih =>
    have first : ∀ x ∈ z, x ∈ space δ K r := fun x hx ↦ ok x (List.mem_append_left _ hx)
    have hy := ok y (by simp)
    simp only [List.length_append,List.length_singleton] at small
    rw [List.prod_append,List.prod_singleton,mul_assoc]
    clear ok
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,b,h,rfl⟩ := hx
      have ps : ∀ p ∈ (a,b)::l, Parallel δ r p.1 p.2 := by
        intro p hp
        rcases List.mem_cons.mp hp with e|q
        · subst p;exact h
        exact pairs p q
      exact ih first ((a,b)::l) ps (by
        rw [List.length_cons,show z.length+(l.length+1)+1=z.length+1+l.length+1 by omega]
        exact small)
    | zero => rw [zero_mul,mul_zero]
    | add a b _ _ ha hb => rw [add_mul,mul_add,ha,hb,add_zero]
    | smul k a _ ha => rw [smul_mul_assoc,mul_smul_comm,ha,smul_zero]

theorem span_depth (m : Minimum δ r) (s : Simple δ)
    (z : List (Module.End K (V Q K))) (ok : ∀ x ∈ z, x ∈ space δ K r)
    (h : z.prod ≠ 0) : 1+(2^(z.length+1)-1)*(r-1) ≤ Fintype.card Q := by
  by_contra! small
  have hm := vanish m s z ok [] (by simp) small
  change z.prod * 1 = 0 at hm
  rw [mul_one] at hm
  exact h hm

theorem test_radical (m : Minimum δ r) (s : Simple δ)
    (K : Type*) [Field K] (h : Parallel δ r a b) : ModRad δ K a b := by
  rw [ModRad,← Ideal.jacobson_bot,Ideal.mem_jacobson_iff]
  intro y
  let x := letterWord δ K a - letterWord δ K b
  have hy : (y*x).val ∈ space δ K r :=
    span_closed m y _ (Submodule.subset_span ⟨a,b,h,rfl⟩)
  have nil : IsNilpotent (y*x) := by
    let n := Fintype.card Q
    refine ⟨n,?_⟩
    have res : (List.replicate n (y*x).val).prod = 0 := by
      by_contra hne
      have c := span_depth m s (List.replicate n (y*x).val) (by
        intro v hv
        rw [(List.mem_replicate.mp hv).2]
        exact hy) hne
      rw [List.length_replicate] at c
      have lo := m.lower
      have e := Nat.lt_two_pow_self (n := n+1)
      have u : (2^(n+1)-1) * 1 ≤ (2^(n+1)-1)*(r-1) := Nat.mul_le_mul_left _ (by omega)
      rw [mul_one] at u
      change _ ≤ n at c
      omega
    rw [List.prod_replicate] at res
    exact Subtype.ext (by rw [Subalgebra.coe_pow];exact res)
  obtain ⟨z,hz⟩ := nil.isUnit_one_add.exists_left_inv
  refine ⟨z,Ideal.mem_bot.mpr (sub_eq_zero.mpr ?_)⟩
  rw [mul_add,mul_one,← mul_assoc,add_comm] at hz
  exact hz

theorem test_iff (m : Minimum δ r) (s : Simple δ) (K : Type*) [Field K] [CharZero K] :
    ModRad δ K a b ↔ Parallel δ r a b :=
  ⟨m.radical_test s,test_radical m s K⟩

#print axioms test_iff
#print axioms span_depth

end Layers

end Cerny104
