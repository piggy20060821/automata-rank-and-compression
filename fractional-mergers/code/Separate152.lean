/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Layers152

/-!
# A quantitative separator bound for locally enforceable homogeneous equations
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151

universe uQ
variable {Q : Type uQ} {G : ℕ → Finset Q → Prop} {H : Finset Q → Prop}
    {X Y Z R C : Finset Q} {x : Q} {I : Finset (Finset Q)}
    {E : ℕ → Finset Q → Q → ℝ} {T U V : Finset ℕ} {n m k s t W : ℕ}

variable {D : Finset ℤ} {q : ℕ}

def Spacing (H : Finset Q → Prop) (R : Finset Q) (I : Finset (Finset Q))
    (E : ℕ → Finset Q → Q → ℝ) (T : Finset ℕ) (D : Finset ℤ) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, ∀ x ∈ R, Occurs I E i x → Occurs I E j x →
    ¬ Fixed H R x → (j:ℤ)-i ∈ D

theorem Spacing.down (h : Spacing H R I E T D) (s : Y ⊆ R) (u : U ⊆ T) (w : Hits H Y) :
    Spacing H Y I E U D :=
  fun i l j r x m a b f ↦ h i (u l) j (u r) x (s m) a b (fun c ↦ f (c.down s w))

theorem layer_cost (pq : 0 < q) (L : Finset ℕ) (l : L.card*q ≤ U.card)
    (s : U ⊆ V) (t : V ⊆ T) :
    (chunk q k + (T \ V).card/q)*W + L.card*W ≤ (chunk q k + T.card/q)*W := by
  have a := card_sdiff_add_card_eq_card t
  have b := card_le_card s
  have e : (T \ V).card/q + L.card ≤ T.card/q := by
    apply (Nat.le_div_iff_mul_le pq).mpr
    rw [Nat.add_mul]
    have := Nat.div_mul_le_self (T \ V).card q
    omega
  rw [← Nat.add_mul, Nat.add_assoc]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left e _)

theorem separate (g : Game H G) (pq : 0 < q) (dk : D.card ≤ k)
    (a : CanCharge H G I E T W) (h : G ((chunk q k + T.card/q)*W) R)
    (e : Spacing H R I E T D) : ∃ Z, Fits H R Z ∧ Solves I E T Z := by
  induction T using Finset.strongInductionOn generalizing R with
  | _ T ih =>
    by_cases ne : T.Nonempty
    · obtain ⟨i,ci⟩ := ne
      obtain ⟨r,b,l⟩ := thin_layer pq ci dk
      let U := box T i D r
      let V := box T i D (r+1)
      let L := V \ U
      have vu : U ⊆ V := box_mono (Nat.le_succ _)
      have tv : V ⊆ T := box_sub
      have lt : L ⊆ T := sdiff_subset.trans tv
      have rem : T \ V ⊂ T := ⟨sdiff_subset,fun s ↦ (mem_sdiff.mp (s ci)).2 (box_center ci)⟩
      have price := layer_cost (k:=k) (W:=W) pq L l vu tv
      obtain ⟨Y,c,y,f⟩ := a.all g lt (g.down price h)
      have lo : CanCharge H G I E (T \ V) W :=
        fun _ z ↦ a (mem_sdiff.mp z).1
      obtain ⟨Z,z,r₁⟩ := ih _ rem lo c (e.down y sdiff_subset (g.hits c))
      have size : U.card ≤ chunk q k :=
        ((box_size ..).trans (Nat.pow_le_pow_left (Nat.succ_le_succ b.le) D.card)).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) dk)
      have pay : 0+U.card*W ≤ (chunk q k + (T \ V).card/q)*W := by
        rw [zero_add]
        exact Nat.mul_le_mul_right _ (size.trans (Nat.le_add_right ..))
      obtain ⟨X,u,v,m⟩ := a.all g (vu.trans tv) (g.down pay c)
      have joint : ∀ s ∈ U, ∀ t ∈ T \ V, ∀ x ∈ Y,
          Occurs I E s x → Occurs I E t x → Fixed H Y x := by
        intro s ms t mt x w l₁ l₂
        by_contra no
        obtain ⟨tt,notv⟩ := mem_sdiff.mp mt
        exact notv (box_step ms tt
          ((e.down y (Subset.rfl) (g.hits c)) s (tv (vu ms)) t tt x w l₁ l₂ no))
      obtain ⟨B,b',j⟩ := paste ((Fits.self _ X).up v (g.hits u)) z
        (m (Fits.self _ _)) r₁ joint
      refine ⟨B,b'.up y (g.hits c),?_⟩
      intro t mt
      by_cases p : t ∈ V
      · by_cases w : t ∈ U
        · exact j t (mem_union_left _ w)
        exact f b' t (mem_sdiff.mpr ⟨p,w⟩)
      exact j t (mem_union_right _ (mem_sdiff.mpr ⟨mt,p⟩))
    exact ⟨R,Fits.self _ _,fun t w ↦ (ne ⟨t,w⟩).elim⟩

#print axioms separate

end Cerny152
