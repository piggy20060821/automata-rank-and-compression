/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectDrop155

/-!
# A finite price for the alternative between a short collision and a fixed window

No optimal row need be supplied. Starting from any sufficiently heavy feasible
row, the argument first forces additional mass, then selects a short interval
where the gain is bounded.
-/

@[expose] public section

noncomputable section

namespace Cerny155.Redirect

open Finset Cerny104
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {r : Q → ℕ} {H T M j k l p q b e E h : ℕ} {X : Finset Q}

/-- A full two-unit row is an absolute upper bound. -/
theorem Safe.total_bound (s : Safe δ H r) : total r ≤ Fintype.card Q * 2 := by
  have a : ∑ x, r x ≤ ∑ _x : Q, (2 : ℕ) := sum_le_sum (fun x _ ↦ s.cap x)
  simpa [total] using a

theorem earlier (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ w : List A, ∀ x y, run δ w x = run δ w y)
    (size : 3 ≤ Fintype.card Q)
    (s : Safe δ (H + j * (Fintype.card Q - 1)) r) (large : Fintype.card Q ≤ total r) :
    ∃ w, Safe δ H w ∧ total r + j ≤ total w := by
  induction j generalizing r with
  | zero => exact ⟨r,by simpa using s,by simp⟩
  | succ j ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at s
    obtain ⟨u,t,z⟩ := drop sc reset size s large
    obtain ⟨w,a,m⟩ := ih t (by omega)
    exact ⟨w,a,by omega⟩

/-- Above the prescribed threshold, the given row must eventually overload some output. -/
theorem triple (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ w : List A, ∀ x y, run δ w x = run δ w y)
    (size : 3 ≤ Fintype.card Q) (large : Fintype.card Q ≤ total r) :
    ∃ v : List A, v.length ≤ (Fintype.card Q + 1) * (Fintype.card Q - 1) ∧
      ∃ x, 2 < send δ v r x := by
  by_contra! no
  have a : Safe δ (0 + (Fintype.card Q + 1) * (Fintype.card Q - 1)) r := by
    rw [Nat.zero_add]
    exact no
  obtain ⟨w,t,z⟩ := earlier sc reset size a large
  have b := t.total_bound
  omega

private theorem bounded_gain
    (s : Safe δ (H + l * (Fintype.card Q - 1)) r)
    (cap : 2 * Fintype.card Q < total r + l * (e+1)) :
    ∃ T w, H ≤ T ∧ Safe δ (T + (Fintype.card Q - 1)) w ∧ total r ≤ total w ∧
      ∀ u, Safe δ T u → total u ≤ total w + e := by
  induction l generalizing r with
  | zero =>
    rw [Nat.zero_mul] at cap
    have b := s.total_bound
    omega
  | succ l ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at s
    rw [Nat.succ_mul l (e+1)] at cap
    by_cases ok : ∀ w, Safe δ (H + l * (Fintype.card Q - 1)) w → total w ≤ total r + e
    · exact ⟨_,r,Nat.le_add_right ..,s,le_rfl,ok⟩
    push Not at ok
    obtain ⟨w,t,z⟩ := ok
    obtain ⟨T,u,c,a,d,m⟩ := ih t (by omega)
    exact ⟨T,u,c,a,by omega,m⟩

/-- Integer constraints for choosing the number of intervals and permitted deleted endpoints. -/
structure Scale (n M j l e p q E k b : ℕ) : Prop where
  positive : 0 < j
  enough : n < j + l*(e+1)
  ratio : p < q
  degree : q*e < (q-p)*(2*(E+1))
  price : n*E < k*(b+1)
  keep : M + p*b + (q-p)*n ≤ q*j

/-- A large protected row at the true composed cost forces the fixed physical window. -/
theorem obstruction (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ w : List A, ∀ x y, run δ w x = run δ w y)
    (size : 3 ≤ Fintype.card Q)
    (scale : Scale (Fintype.card Q) M j l e p q E k b)
    (s : Safe δ (k*h + (l+j)*(Fintype.card Q-1)) r) (large : Fintype.card Q ≤ total r) :
    ∃ L S, M ≤ p*S.card ∧ Window δ S L h := by
  rw [Nat.add_mul,← Nat.add_assoc] at s
  obtain ⟨u,a,z⟩ := earlier sc reset size s large
  have e₁ := scale.enough
  obtain ⟨T,v,t,r',b',cap⟩ := bounded_gain (e:=e) a (by omega)
  have b₀ := scale.positive
  have sum := Nat.mul_le_mul_left q (show Fintype.card Q + j ≤ total v by omega)
  rw [Nat.mul_add] at sum
  have keep := scale.keep
  obtain ⟨L,S,_,i,w⟩ := pressure (M:=M) sc r' cap (by omega) scale.ratio t
    scale.degree scale.price (by omega)
  exact ⟨L,S,i,w⟩

def twice (X : Finset Q) (x : Q) : ℕ := if x ∈ X then 2 else 0

theorem total_twice (X : Finset Q) : total (twice X) = 2*X.card := by
  unfold total twice
  rw [← sum_filter]
  simp [Nat.mul_comm]

/-- The same price applies to arbitrary half-size subsets unless a window exists. -/
theorem half (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ w : List A, ∀ x y, run δ w x = run δ w y)
    (size : 3 ≤ Fintype.card Q)
    (scale : Scale (Fintype.card Q) M j l e p q E k b)
    (large : Fintype.card Q ≤ 2*X.card)
    (no : ¬ ∃ L S, M ≤ p*S.card ∧ Window δ S L h) :
    ∃ v : List A, v.length ≤ k*h + (l+j)*(Fintype.card Q-1) ∧
      ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ run δ v x = run δ v y := by
  by_contra! bad
  apply no
  apply obstruction (r:=twice X) sc reset size scale _ (by rw [total_twice];exact large)
  intro v hv z
  by_cases hit : ∃ x ∈ X, run δ v x = z
  · obtain ⟨x,m,c⟩ := hit
    unfold send
    rw [sum_eq_single_of_mem x (mem_filter.mpr ⟨mem_univ _,c⟩)]
    · simp [twice,m]
    intro y hy d
    have a : y ∉ X := fun i ↦ bad v hv y i x m d ((mem_filter.mp hy).2.trans c.symm)
    simp [twice,a]
  unfold send
  rw [sum_eq_zero]
  · omega
  intro y hy
  have a : y ∉ X := fun i ↦ hit ⟨y,i,(mem_filter.mp hy).2⟩
  simp [twice,a]

#print axioms triple
#print axioms obstruction
#print axioms half

end Cerny155.Redirect
