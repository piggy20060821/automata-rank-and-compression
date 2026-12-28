/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Times152

/-!
# Explicit selection budgets for the shifted equations
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}

def width (d K L : ℕ) := d * 2^(2*(d*K)*L+1)

def steps (d K L : ℕ) := d * (2*(width d K L*K)*L)^2

def charge (n d K L q : ℕ) :=
  (chunk q (steps d K L) + (n+1)/q)*width d K L

def price (n d K L q m : ℕ) := charge n d K L q + (1+d)*m + 1

theorem lit_size (a : A) (ok : ∀ C ∈ I, Seen δ S n C) (dI : I.card ≤ d)
    (s : Sparse (Seen δ S (5*n)) R K) (t : ℕ) (b : t < 2*n) :
    (R.filter (fun x ↦ lit I ((δ a)^[t] x))).card ≤ d*K := by
  let block (C : Finset Q) := R.filter (fun x ↦ x ∈ pre (δ a) C t)
  have sub : R.filter (fun x ↦ lit I ((δ a)^[t] x)) ⊆ I.biUnion block := by
    intro y m
    obtain ⟨c,C,u,l⟩ := mem_filter.mp m
    exact mem_biUnion.mpr ⟨C,u,mem_filter.mpr ⟨c,mem_pre.mpr l⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul I block K ?_).trans
    (Nat.mul_le_mul_right _ dI))
  intro C h
  obtain ⟨w,x,e⟩ := seen_pre (ok C h) a t
  exact s ⟨w,by omega,e⟩

theorem width_bound (a : A) (L : ℕ) (nn : Fintype.card Q ≤ n) (pos : 0 < n)
    (ok : ∀ C ∈ I, Seen δ S n C) (dI : I.card ≤ d)
    (s : Sparse (Seen δ S (5*n)) R K) :
    I.card * 2^(factors (δ a) I R L).length ≤ width d K L :=
  Nat.mul_le_mul dI (Nat.pow_le_pow_right (by omega)
    (factors_count nn pos (lit_size a ok dI s)))

theorem area (a : A) (L : ℕ) (nn : Fintype.card Q ≤ n) (pos : 0 < n)
    (ok : ∀ C ∈ I, Seen δ S n C) (dI : I.card ≤ d)
    (s : Sparse (Seen δ S (5*n)) R K) (t : ℕ) (b : t < 2*n) :
    (R.filter (Occurs I (rows (δ a) (factors (δ a) I R L)) t)).card ≤ width d K L * K := by
  have u := factors_sum (δ a) I R L
  exact time_size a ok (by omega) s (width_bound a L nn pos ok dI s)

theorem run_charge (g : Game (Seen δ S (5*n)) 𝒢) (a : A) (L : ℕ)
    (nn : Fintype.card Q ≤ n) (pos : 0 < n) (ok : ∀ C ∈ I, Seen δ S n C)
    (dI : I.card ≤ d) (s : Sparse (Seen δ S (5*n)) R K) :
    CanCharge (Seen δ S (5*n)) 𝒢 I (rows (δ a) (factors (δ a) I R L))
      (range (n+1)) (width d K L) := by
  apply time_price (l:=factors (δ a) I R L) g a ok _ (List.cons_ne_nil _ _) (width_bound a L nn pos ok dI s)
  intro t l
  have r := mem_range.mp l
  have u := factors_sum (δ a) I R L
  omega

#print axioms run_charge

end Cerny152
