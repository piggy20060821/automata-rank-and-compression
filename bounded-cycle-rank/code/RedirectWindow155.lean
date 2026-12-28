/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectCore155

/-!
# A fixed time gap for every protected endpoint

The original colours and endpoints are unchanged. Only a small set of vertices
is discarded when fresh edges occur, before optimizing the score again.
-/

@[expose] public section

noncomputable section

namespace Cerny155.Redirect

open Finset Cerny104
open scoped Classical

variable {p q H k h b L E i M : ℕ}

private theorem rise (f : ℕ → ℕ) (c : f k < k * (b+1)) :
    ∃ i < k, f (i+1) ≤ f i + b := by
  by_contra! t
  have d (j : ℕ) (r : j ≤ k) : j*(b+1) ≤ f j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul]
      have z := ih (by omega)
      have m := t j (by omega)
      omega
  exact c.not_ge (d k le_rfl)

variable {Q : Type*} [DecidableEq Q] {X U : Finset Q} {G F : Q → Finset Q}

/-- Each endpoint whose neighbours change consumes at least one incidence. -/
theorem stable (e : ∀ x, G x ⊆ F x)
    (bnd : (∑ x ∈ X, (F x).card) ≤ (∑ x ∈ X, (G x).card) + b) :
    ∃ U ⊆ X, X.card ≤ U.card + b ∧ ∀ x ∈ U, G x = F x := by
  have per (x : Q) (_ : x ∈ X) :
      (G x).card + (if ¬G x = F x then 1 else 0) ≤ (F x).card := by
    split
    · exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨e x,‹_›⟩)
    exact (Nat.add_zero _).le.trans (card_le_card (e x))
  have t := sum_le_sum per
  rw [sum_add_distrib,sum_boole] at t
  simp only [Nat.cast_id] at t
  have r := card_filter_add_card_filter_not (s:=X) (fun x ↦ G x = F x)
  exact ⟨_,filter_subset (fun x ↦ G x = F x) X,by omega,fun x m ↦ (mem_filter.mp m).2⟩

variable {A : Type*} [Fintype Q] {δ : A → Q → Q} {x y : Q} {S D : Finset Q}

/-- Distinct states coalescing at the specified price. -/
def near (δ : A → Q → Q) (L : ℕ) (x : Q) : Finset Q :=
  univ.filter (fun y ↦ x ≠ y ∧ ∃ v : List A, v.length ≤ L ∧ run δ v x = run δ v y)

theorem mem_near : y ∈ near δ L x ↔
    x ≠ y ∧ ∃ v : List A, v.length ≤ L ∧ run δ v x = run δ v y := by
  simp [near]

theorem near_mono (δ : A → Q → Q) (z : L ≤ H) (x : Q) : near δ L x ⊆ near δ H x := by
  intro y m
  obtain ⟨n,v,b,c⟩ := mem_near.mp m
  exact mem_near.mpr ⟨n,v,b.trans z,c⟩

/-- The number of changed incidences is bounded by the maximum opposite degree. -/
theorem incidence (degree : ∀ y, (slotsOf (near δ H) X y).card ≤ E) :
    (∑ x ∈ X, (near δ H x).card) ≤ Fintype.card Q * E := by
  calc
    _ = ∑ x ∈ X, ∑ y : Q, if y ∈ near δ H x then 1 else (0 : ℕ) := by
      apply sum_congr rfl
      intro x _
      rw [sum_boole]
      simp
    _ = ∑ y : Q, (slotsOf (near δ H) X y).card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [sum_boole]
      rfl
    _ ≤ ∑ _y : Q, E := sum_le_sum (fun y _ ↦ degree y)
    _ = _ := by simp

/-- A single protected set uses affordable slots at the left end of the interval. -/
structure Window (δ : A → Q → Q) (S : Finset Q) (L h : ℕ) : Prop where
  guard : Shield δ S (S.biUnion (near δ L)) (L+h)
  equal : ∀ x ∈ S, near δ L x = near δ (L+h) x
  strict : ∀ Y ⊆ S.biUnion (near δ L), Y.Nonempty →
    Y.card < (Y.biUnion (slotsOf (near δ L) S)).card

/-- Select a payment window, preserving the true price of the first use of each edge. -/
theorem extract (lt : p < q) (order : k*h ≤ H)
    (indep : Disjoint X (X.biUnion (near δ H)))
    (degree : ∀ y, (slotsOf (near δ H) X y).card ≤ E)
    (price : Fintype.card Q * E < k * (b+1))
    (size : M + p*b + q*(X.biUnion (near δ H)).card ≤ p*X.card) :
    ∃ L S, L+h ≤ H ∧ S ⊆ X ∧ M ≤ p*S.card ∧ Window δ S L h := by
  have c : (∑ x ∈ X, (near δ (k*h) x).card) < k * (b+1) :=
    lt_of_le_of_lt ((sum_le_sum (fun x _ ↦ card_le_card (near_mono δ order x))).trans
      (incidence degree)) price
  obtain ⟨i,early,z⟩ := rise (fun i ↦ ∑ x ∈ X, (near δ (i*h) x).card) c
  let L := i*h
  have limit : L+h ≤ H := by
    unfold L
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right h early).trans order
  rw [Nat.succ_mul] at z
  obtain ⟨U,u,r,f⟩ := stable (near_mono δ (Nat.le_add_right L h)) z
  obtain ⟨S,g⟩ := best_exists (near δ L) U p q
  have s := g.sub.trans u
  have e (x : Q) (m : x ∈ S) := f x (g.sub m)
  refine ⟨L,S,limit,s,?_,⟨⟨?_,?_⟩,e,g.strict lt⟩⟩
  · have m := g.wins U (Subset.refl _)
    have t : U.biUnion (near δ L) ⊆ X.biUnion (near δ H) :=
      (biUnion_subset_biUnion_of_subset_left _ u).trans
        (biUnion_mono (fun x _ ↦ near_mono δ (by omega : L ≤ H) x))
    have y := Nat.mul_le_mul_left q (card_le_card t)
    have a := Nat.mul_le_mul_left p r
    rw [Nat.mul_add] at a
    omega
  · intro x m d
    obtain ⟨y,j,a⟩ := mem_biUnion.mp d
    exact disjoint_left.mp indep (s m) (mem_biUnion.mpr
      ⟨y,s j,near_mono δ (by omega : L ≤ H) y a⟩)
  intro x m y o ne v t eq
  apply o
  exact mem_biUnion.mpr ⟨x,m,(e x m).symm ▸ mem_near.mpr ⟨ne,v,t,eq⟩⟩

/-- Turn the extracted right slots into actual choices on the original alphabet. -/
theorem Window.branch_at (r : Window δ S L h) (a : A) (m : x ∈ S) (j : y ∈ near δ L x) :
    ∃ c : Choice δ S (S.biUnion (near δ L)) L,
      c.key = a ∧ x ∈ c.slots y ∧ (c.slots y).card = 2 ∧
      ∀ z ∈ S.biUnion (near δ L), z ≠ y → (c.slots z).card = 1 := by
  refine branch (N:=slotsOf (near δ L) S) a ?_ r.strict
    (mem_biUnion.mpr ⟨x,m,j⟩) (mem_filter.mpr ⟨m,j⟩)
  intro d _ z g
  obtain ⟨a',b'⟩ := mem_filter.mp g
  obtain ⟨_,v,t,c⟩ := mem_near.mp b'
  exact ⟨a',v,t,c.symm⟩

#print axioms extract
#print axioms Window.branch_at

end Cerny155.Redirect
