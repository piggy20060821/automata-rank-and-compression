/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectEdge155

/-!
# Charging the stable interval to missing predecessors along actual paths

The price of a letter depends on which surviving states have no
predecessor for that letter. Every path may be chosen independently.
-/

@[expose] public section

noncomputable section

namespace Cerny155.Redirect

open Finset Cerny104

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V : Finset Q} {L h t i c k : ℕ} {x y : Q}

def deg (δ : A → Q → Q) (V : Finset Q) (t : ℕ) (x : Q) : ℕ :=
  ((near δ t x) ∩ V).card

private theorem fresh (hy : y ∈ V)
    (new : y ∈ near δ (t+1) x) (old : y ∉ near δ t x) :
    deg δ V t x < deg δ V (t+1) x := by
  apply card_lt_card
  refine Finset.ssubset_iff_of_subset
    (inter_subset_inter (near_mono δ (Nat.le_succ t) x) (Subset.refl V)) |>.mpr ?_
  exact ⟨y,mem_inter.mpr ⟨new,hy⟩,fun h ↦ old (mem_inter.mp h).1⟩

private theorem flip_near (m : y ∈ near δ t x) : x ∈ near δ t y := by
  obtain ⟨n,v,b,e⟩ := mem_near.mp m
  exact mem_near.mpr ⟨n.symm,v,b,e.symm⟩

/-- Every step of the interval gains at least two ordered incidences in V. -/
theorem Window.incidence (w : Window δ S L h)
    (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ v : List A, ∀ x y, run δ v x = run δ v y)
    (size : 2 ≤ Fintype.card Q) (pos : S.Nonempty)
    (r : Remnant δ S V L) (b : i ≤ h) :
    (∑ x ∈ V, deg δ V L x) + 2*i ≤ ∑ x ∈ V, deg δ V (L+i) x := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨x,hx,y,hy,n,d⟩ := w.newEdge sc reset size pos r
      (Nat.le_add_right L i) (by omega)
    have ne := (mem_near.mp n).1
    have per (z : Q) (_ : z ∈ V) :
        deg δ V (L+i) z + (if z = x then 1 else 0) + (if z = y then 1 else 0) ≤
        deg δ V (L+i+1) z := by
      by_cases a : z = x
      · subst z
        rw [ite_eq_left rfl,ite_eq_right ne,Nat.add_zero]
        exact fresh hy n d
      rw [ite_eq_right a,Nat.add_zero]
      by_cases e : z = y
      · subst z
        rw [ite_eq_left rfl]
        exact fresh hx (flip_near n) (fun z ↦ d (flip_near z))
      rw [ite_eq_right e,Nat.add_zero]
      exact card_le_card (inter_subset_inter (near_mono δ (Nat.le_succ _) z) (Subset.refl V))
    have z := sum_le_sum per
    rw [sum_add_distrib,sum_add_distrib] at z
    simp only [sum_ite_eq',hx,hy,ite_true] at z
    have prev := ih (by omega)
    rw [← Nat.add_assoc L i 1]
    omega

def holes (δ : A → Q → Q) (S V : Finset Q) (a : A) : Finset Q :=
  (V \ S) \ V.image (δ a)

/-- A path from the protected set, with separate length and missing-preimage charges. -/
inductive Paid (δ : A → Q → Q) (S V : Finset Q) : Q → ℕ → ℕ → Prop
  | start {x : Q} (m : x ∈ S) : Paid δ S V x 0 0
  | step {x : Q} {i c : ℕ} (p : Paid δ S V x i c) (a : A) (m : δ a x ∈ V) :
      Paid δ S V (δ a x) (i+1) (c+(holes δ S V a).card)

/-- Reversing a path one step can only lose the vertices with a missing predecessor. -/
theorem Window.charge (w : Window δ S L h)
    (r : Remnant δ S V L) (a : A) (m : δ a x ∈ V) (hi : t ≤ L+h) :
    deg δ V t (δ a x) ≤ deg δ V (t+1) x + (holes δ S V a).card := by
  apply le_trans _ (Nat.add_le_add_right
    (card_image_le (s:=near δ (t+1) x ∩ V) (f:=δ a)) _)
  apply le_trans _ (card_union_le _ (holes δ S V a))
  apply card_le_card
  intro y hy
  obtain ⟨e,yv⟩ := mem_inter.mp hy
  obtain ⟨n,v,hv,f⟩ := mem_near.mp e
  by_cases ok : y ∈ V.image (δ a)
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp ok
    exact mem_union_left _ (mem_image.mpr ⟨z,mem_inter.mpr
      ⟨mem_near.mpr ⟨fun eq ↦ n (congrArg (δ a) eq),a :: v,by simpa using hv,f⟩,hz⟩,rfl⟩)
  have ys : y ∉ S := fun b ↦
    w.guard.separated y b _ (r.ok _ m) n.symm v (hv.trans hi) f.symm
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨yv,ys⟩,ok⟩)

theorem Window.paid (w : Window δ S L h)
    (r : Remnant δ S V L) (p : Paid δ S V x i c)
    (hi : t+i ≤ L+h) : deg δ V t x ≤ c := by
  induction p generalizing t with
  | @start x m =>
    have a : (near δ t x ∩ V) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨e,b⟩ := mem_inter.mp hy
      obtain ⟨n,v,hv,f⟩ := mem_near.mp e
      exact w.guard.separated _ m _ (r.ok _ b) n v (hv.trans (by omega)) f
    simp [deg,a]
  | step p a m ih =>
    exact (w.charge r a m (by omega : t ≤ L+h)).trans
      (Nat.add_le_add_right (ih (t:=t+1) (by omega)) _)

/-- Each term on the right comes from a real, independently chosen path.
The estimate charges the total number of missing-preimage occurrences.
No minimization or canonical ordering of those paths is required. -/
theorem Window.bill (w : Window δ S L h)
    (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ v : List A, ∀ x y, run δ v x = run δ v y)
    (size : 2 ≤ Fintype.card Q) (pos : S.Nonempty)
    (r : Remnant δ S V L) (f : Q → ℕ) (small : k ≤ h)
    (routes : ∀ x ∈ V, ∃ i ≤ k, ∃ c ≤ f x, Paid δ S V x i c) :
    (∑ x ∈ V, deg δ V L x) + 2*(h-k) ≤ ∑ x ∈ V, f x := by
  apply (w.incidence sc reset size pos r (Nat.sub_le h k)).trans
  apply sum_le_sum
  intro x hx
  obtain ⟨i,hi,c,hc,p⟩ := routes x hx
  exact (w.paid r p (by omega : L + (h-k) + i ≤ L+h)).trans hc

#print axioms Window.bill

end Cerny155.Redirect
