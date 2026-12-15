/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Groups117

/-!
# A geometric sum with no loss for the number of degree ranges
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny114

variable {Q : Type*} [DecidableEq Q] [Fintype Q] {Y F S U V T X : Finset Q}
    {I J : Finset ℕ} {x y : Q} {i j t s h z p a k d m n D : ℕ}
    {E : ℕ → Finset Q} {N : ℕ → Q → Finset Q}
    {K : ℕ → ℕ} {C : ℕ → Finset Q}
    {L R : ℕ → Q}

omit [Fintype Q] in
theorem Run.restrict (H : Run E N K C I Y z h a) (sub : J ⊆ I) :
    Run E N K C J Y z h a :=
  ⟨fun i m ↦ H.pair i (sub m),fun i m ↦ H.ground i (sub m),
    fun i u j v ↦ H.simple i (sub u) j (sub v),H.nested,
    fun i m ↦ H.stays i (sub m),fun i u j v ↦ H.prior i (sub u) j (sub v),
    fun i m ↦ H.cap i (sub m),fun i m ↦ H.bound i (sub m),
    fun i m ↦ H.pivot i (sub m),fun i m ↦ H.outside i (sub m),
    fun i m ↦ H.budget i (sub m)⟩

/-- The extra condition applies to the positive side alone. -/
structure Sparse (E : ℕ → Finset Q) (N : ℕ → Q → Finset Q) (K : ℕ → ℕ)
    (C : ℕ → Finset Q) (I : Finset ℕ) (Y : Finset Q) (h : ℕ) : Prop where
  chain : Run E N K C I Y h h h
  few : ∀ i ∈ I, (positive E (earlier I i) (C i)).card ≤ 2*(h*h)

theorem Sparse.interval (H : Sparse E N K C I Y h)
    (hp : 0<h) (hd : d=256*h) (pk : k=d*(p*p)) (pp : 0<p)
    (sub : J ⊆ I) (band : ∀ i ∈ J, 2*k ≤ K i ∧ K i < 8*k) :
    p*J.card ≤ 6144*d*Y.card := by
  by_cases non : Nonempty Q
  case neg =>
    have nil : J = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i m
      obtain ⟨x,_,_,_⟩ := card_eq_two.mp (H.chain.pair _ (sub m))
      exact non ⟨x⟩
    simp [nil]
  have ends (i : ℕ) : ∃ x y, E i = {x,y} ∨ i ∉ J := by
    by_cases a : i ∈ J
    · obtain ⟨x,y,_,e⟩ := card_eq_two.mp (H.chain.pair i (sub a))
      exact ⟨x,y,.inl e⟩
    exact ⟨Classical.arbitrary Q,Classical.arbitrary Q,.inr a⟩
  choose L R t using ends
  have c : Slice E N K C J Y L R k h := by
    refine ⟨H.chain.restrict sub,fun i m ↦ (t i).resolve_right (not_not.mpr m),band,?_⟩
    intro i mi
    apply le_trans _ (H.few _ (sub mi))
    exact card_le_card (filter_subset_filter _ (filter_subset_filter _ sub))
  exact c.scale hp hd pk pp

def high (K : ℕ → ℕ) (I : Finset ℕ) (d p : ℕ) :=
  I.filter (fun i ↦ 2*(d*(p*p)) ≤ K i)

theorem Sparse.upper (H : Sparse E N K C I Y h)
    (hp : 0<h) (hd : d=256*h) (pp : 0<p) (q : ℕ) (budget : Y.card ≤ p+q) :
    p*(high K I d p).card ≤ 12288*d*Y.card := by
  have pd : 0<d := by omega
  induction q generalizing p with
  | zero =>
    have nil : high K I d p = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i m
      obtain ⟨mi,c⟩ := mem_filter.mp m
      have a := H.chain.bound _ mi
      have b := Nat.le_mul_of_pos_left (p*p) pd
      have u := Nat.le_mul_of_pos_right p pp
      omega
    simp [nil]
  | succ q ih =>
    let J := high K I d p \ high K I d (2*p)
    have s : J ⊆ I := sdiff_subset.trans (filter_subset ..)
    have lo : p*J.card ≤ 6144*d*Y.card := by
      apply H.interval hp hd (k:=d*(p*p)) rfl pp s
      intro i mi
      obtain ⟨a,b⟩ := mem_sdiff.mp mi
      refine ⟨(mem_filter.mp a).2,?_⟩
      have w : K i < 2*(d*(2*p*(2*p))) :=
        lt_of_not_ge (fun v ↦ b (mem_filter.mpr ⟨s mi,v⟩))
      linarith only [w]
    have hi := ih (p:=2*p) (by omega) (by omega)
    have cost := Nat.mul_le_mul_left p (show (high K I d p).card ≤
        J.card+(high K I d (2*p)).card from
      (card_le_card (show high K I d p ⊆ J ∪ high K I d (2*p) from
        fun i m ↦ by
          by_cases b : i ∈ high K I d (2*p)
          · exact mem_union_right _ b
          exact mem_union_left _ (mem_sdiff.mpr ⟨m,b⟩))).trans (card_union_le ..))
    linarith only [lo,hi,cost]

omit [Fintype Q] in
theorem Run.early (H : Run E N K C I Y z h a) (sub : J ⊆ I)
    (low : ∀ i ∈ J, K i < 2*d) : J.card ≤ d*Y.card := by
  by_cases nil : J = ∅
  · simp [nil]
  let i := J.max' (nonempty_iff_ne_empty.mpr nil)
  have mi : i ∈ J := J.max'_mem ..
  have a := H.mono_charge sub (sub mi) (fun j m ↦ le_max' J j m) Y
  have eq : inside E J Y = J :=
    filter_true_of_mem fun j m ↦ Or.inl (H.ground _ (sub m))
  rw [eq] at a
  have size : 2 ≤ Y.card :=
    (H.pair i (sub mi)).symm.le.trans (card_le_card (H.ground _ (sub mi)))
  have b : mono (N i) Y Y ≤ Y.card*K i := by
    apply le_trans (b:=∑ _ ∈ Y, K i)
    · exact sum_le_sum fun x m ↦ (card_le_card (filter_subset ..)).trans (H.cap i (sub mi) x m)
    simp
  have c := Nat.mul_le_mul_left Y.card (show K i+1≤2*d from low _ mi)
  linarith only [a,b,c,size]

/-- No logarithm of the ambient order occurs. -/
theorem Sparse.linear (H : Sparse E N K C I Y h) (hp : 0<h) :
    I.card ≤ 3145984*h*Y.card := by
  let d := 256*h
  have upper := H.upper hp (d:=d) rfl (p:=1) (by decide) Y.card (by omega)
  let J := I \ high K I d 1
  have low : J.card ≤ d*Y.card := by
    apply H.chain.early sdiff_subset
    intro i m
    obtain ⟨u,v⟩ := mem_sdiff.mp m
    exact lt_of_not_ge fun c ↦ v (mem_filter.mpr ⟨u,by simpa using c⟩)
  have tot : J.card + (high K I d 1).card = I.card :=
    card_sdiff_add_card_eq_card (filter_subset ..)
  unfold d at upper low
  change (I \ high K I (256*h) 1).card + (high K I (256*h) 1).card = I.card at tot
  unfold J d at low
  linarith only [tot,upper,low]

#print axioms Sparse.linear

end Cerny117
