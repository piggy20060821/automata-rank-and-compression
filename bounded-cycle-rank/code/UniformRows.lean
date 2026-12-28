/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module
public import ExactCycleBound

/-!
# An exponent bound for abstract finite families of uniform probability rows
-/

@[expose] public section
noncomputable section
namespace Cerny192.Many
open Cerny104 Cerny105 Cerny110 Cerny192.Light
open scoped Classical
universe u v i j

theorem row_power (q : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℕ, ∀ {Q : Type u} {A : Type v} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      {I : Type i} {J : Type j} [Fintype I] [Fintype J] [Nonempty I]
      (δ : A → Q → Q) (L : ℕ), Protocol δ q L I J → TransitiveAction δ →
        ∃ w, (∀ z, (out δ w).card ≤ (out δ z).card) ∧
          w.length ^ denominator q ≤ (C*(2*L+Fintype.card Q)) ^ denominator q *
            (Fintype.card Q) ^ (2*denominator q-1) := by
  have pd := denominator_pos hq
  obtain ⟨base,params⟩ := parameters_aux hq pd
  refine ⟨base+2,?_⟩
  intro Q A _ _ _ I J _ _ _ δ L experiment sc
  let n := Fintype.card Q
  let D := denominator q
  have hn : 0 < n := Fintype.card_pos
  have hd : 1 ≤ D := pd
  let p := fun k ↦ ∃ z, (out δ z).card = k
  have ex : ∃ k, p k := ⟨_,[],rfl⟩
  obtain ⟨z,eq⟩ := Nat.find_spec ex
  have best (w : List A) (ok : (out δ w).card ≤ (out δ z).card) (x : List A) :
      (out δ w).card ≤ (out δ x).card := by
    rw [eq] at ok
    exact ok.trans (Nat.find_min' ex ⟨x,rfl⟩)
  rcases le_or_gt n base with small|large
  · obtain ⟨w,ok,fee⟩ := cubic δ z
    refine ⟨w,best w ok,?_⟩
    calc
      w.length^D ≤ base^D*n^(3*D-1) := power_small hd small fee
      _ = (base*n)^D*n^(2*D-1) := by
        rw [mul_pow, mul_assoc, ← pow_add, show D+(2*D-1) = 3*D-1 by omega]
      _ ≤ ((base+2)*(2*L+n))^D*n^(2*D-1) := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) _)
  obtain ⟨t,s,tp,sp,height,bits,top⟩ := params n large.le
  obtain ⟨w,ok,fee⟩ := experiment.rank_time sc (t:=t) (s:=s) ⟨hq,tp,sp,height,bits⟩ z
  have h : 2*(s*w.length) ≤ ((base+2)*(2*L+n))*n^2 := by
    calc
      _ ≤ 2*(2*n^2*L+n^3) := Nat.mul_le_mul_left _ fee
      _ = (2*(2*L+n))*n^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  refine ⟨w,best w ok,?_⟩
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    w.length^D*n ≤ w.length^D*(2*s)^D := Nat.mul_le_mul_left _ top
    _ = (2*(s*w.length))^D := by rw [← mul_pow, mul_comm w.length, mul_assoc]
    _ ≤ (((base+2)*(2*L+n))*n^2)^D := Nat.pow_le_pow_left h _
    _ = ((base+2)*(2*L+n))^D*n^(2*D) := by rw [mul_pow, pow_mul]
    _ = ((base+2)*(2*L+n))^D*n^(2*D-1)*n := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2*D)]

end Cerny192.Many
