/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Propagate154

/-!
# A local coverage condition for one pair and an arbitrary alphabet
-/

@[expose] public section

noncomputable section

namespace Cerny154

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny114 Cerny116

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z I : Finset Q} {x y z u v : Q} {a : A} {w : List A}
    {c e d D l L B J K k n t s : ℕ} {G H : Q → Finset Q} {𝒞 : Finset Q → Prop}
    {P : Q → Q → Prop}

/-- Local comparison of neighbours after pulling the centre back.
The controlling set W can be a proper image. -/
def LocalCover (H : Q → Finset Q) (d D e : ℕ) : Prop :=
  ∀ x, ∃ (W : Finset Q) (q : ℕ), d ≤ q ∧ W.card ≤ q ∧ Disjoint W (H x) ∧
    ∀ y ∈ H x, (H y \ W).card + q ≤ D + e

omit [Fintype Q] in
theorem LocalCover.overlap (p : LocalCover H d D e) (low : ∀ x, d ≤ (H x).card)
    (sym : ∀ ⦃x y⦄, y ∈ H x → x ∈ H y) (m : Across H y z) :
    3*d ≤ (H y ∩ H z).card + 2*D + 2*e := by
  obtain ⟨x,i,j⟩ := m
  -- Symmetry is used to view the two endpoints from the common centre.
  obtain ⟨W,q,a,b,_,f⟩ := p x
  have u := f y (sym i)
  have v := f z (sym j)
  have Y := card_sdiff_add_card_inter (H y) W
  have Z := card_sdiff_add_card_inter (H z) W
  have k := card_union_add_card_inter (H y ∩ W) (H z ∩ W)
  have l : ((H y ∩ W) ∪ (H z ∩ W)).card ≤ q :=
    (card_le_card (union_subset inter_subset_right inter_subset_right)).trans b
  have r : ((H y ∩ W) ∩ (H z ∩ W)).card ≤ (H y ∩ H z).card := by
    apply card_le_card
    intro t n
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp n).1).1,(mem_inter.mp (mem_inter.mp n).2).1⟩
  have ly := low y
  have := low z
  omega

omit [Fintype Q] in
theorem LocalCover.band (p : LocalCover H d D e)
    (low : ∀ x, d ≤ (G x).card) (high : ∀ x, (H x).card ≤ D)
    (symG : ∀ ⦃x y⦄, y ∈ G x → x ∈ G y)
    (sym : ∀ ⦃x y⦄, y ∈ H x → x ∈ H y) (mono : ∀ x, G x ⊆ H x)
    (pos : 0 < d) (small : 16*D ≤ 17*d) (loss : 16*e ≤ d) :
    Band G H d D ((3*d+3)/4) := by
  have bot (x : Q) := (low x).trans (card_le_card (mono x))
  refine ⟨low,high,?_,by omega,fun _ _ i ↦ symG i,fun _ _ i ↦ sym i,fun _ ↦ mono _,?_,?_⟩
  · have k := Nat.mul_le_mul small small
    have j := Nat.mul_le_mul_left d (show 3*d ≤ 4*((3*d+3)/4) by omega)
    nlinarith
  · intro x y xy z xz yz
    obtain ⟨W,q,a,_,dis,f⟩ := p x
    have u := f y xy
    have r : (H x ∩ H y).card ≤ (H y \ W).card := by
      apply card_le_card
      intro t m
      exact mem_sdiff.mpr ⟨(mem_inter.mp m).2,
        fun i ↦ disjoint_left.mp dis i (mem_inter.mp m).1⟩
    have i := p.overlap bot (fun _ _ h ↦ sym h) (y:=x) (z:=y) ⟨z,xz,yz⟩
    omega
  · intro x y h
    have i := p.overlap bot (fun _ _ h ↦ sym h) h
    exact ⟨H x ∩ H y, by omega, inter_subset_left, inter_subset_right⟩

#print axioms LocalCover.band

omit [DecidableEq Q] in
theorem net_lift (m : run δ w y ∈ net δ 𝒞 t (run δ w x))
    (len : t + w.length ≤ L) : y ∈ net δ 𝒞 L x := by
  induction w generalizing x y L with
  | nil => exact net_mono (by simpa using len : t ≤ L) _ m
  | cons a w ih =>
    have p := ih (x:=δ a x) (y:=δ a y) (L:=t+w.length) m le_rfl
    have e := (net_pulls δ 𝒞 (t+w.length)).pre a p
    exact net_mono (by simpa only [List.length_cons, ← Nat.add_assoc] using len :
      t+w.length+1 ≤ L) x e

theorem net_onto (δ : A → Q → Q) (𝒞 : Finset Q → Prop) (x : Q)
    (len : t + w.length ≤ L) :
    net δ 𝒞 t (run δ w x) ∩ out δ w ⊆ go δ (net δ 𝒞 L x) w := by
  intro y m
  obtain ⟨h,p⟩ := mem_inter.mp m
  obtain ⟨z,rfl⟩ := in_range.mp p
  exact mem_go.mpr ⟨z,net_lift h len,rfl⟩

def Routes (δ : A → Q → Q) (H : Q → Finset Q) (x : Q) (L e : ℕ) :=
  ∀ y, ∃ w : List A, w.length ≤ L ∧ run δ w x = y ∧ H y ⊆ out δ w ∧
    ∀ z ∈ H y, (H z \ out δ w).card ≤ e

omit [Fintype Q] in
theorem image_loss (f : Q → Q) (sub : Z ⊆ Y)
    (cov : X ∩ I ⊆ Y.image f) :
    (X \ Z.image f).card + Z.card ≤ Y.card + (X \ I).card := by
  have aux : X \ Z.image f ⊆ (Y \ Z).image f ∪ (X \ I) := by
    intro z m
    obtain ⟨u,n⟩ := mem_sdiff.mp m
    by_cases g : z ∈ I
    · obtain ⟨a,i,rfl⟩ := mem_image.mp (cov (mem_inter.mpr ⟨u,g⟩))
      exact mem_union_left _ (mem_image.mpr ⟨a,mem_sdiff.mpr
        ⟨i,fun q ↦ n (mem_image_of_mem _ q)⟩,rfl⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨u,g⟩)
  have h := (card_le_card aux).trans ((card_union_le ..).trans
    (Nat.add_le_add_right card_image_le _))
  rw [card_sdiff_of_subset sub] at h
  have := card_le_card sub
  omega

theorem one_cover (pair : 𝒞 {x,y}) (r : Routes δ (net δ 𝒞 t) x L e)
    (no : ∀ z, ¬ Clash δ 𝒞 (t+L) z z)
    (bot : d ≤ (net δ 𝒞 (t+L) y).card)
    (top : ∀ z, (net δ 𝒞 (t+L) z).card ≤ D) :
    LocalCover (net δ 𝒞 t) d D e := by
  intro a
  obtain ⟨w,l,rfl,p,tiny⟩ := r a
  have len : t + w.length ≤ t + L := Nat.add_le_add_left l t
  let V := net δ 𝒞 (t+L) y
  refine ⟨go δ V w,V.card,bot,go_le ..,?_,?_⟩
  · apply disjoint_left.mpr
    intro z m i
    obtain ⟨u,j,rfl⟩ := mem_go.mp m
    exact no u (edge.mp (across_pair pair (net_lift i len) j)).1
  · intro z m
    have b := tiny z m
    obtain ⟨u,rfl⟩ := in_range.mp (p m)
    have lift := net_lift m len
    have sub : V ⊆ net δ 𝒞 (t+L) u := fun _ j ↦ across_pair pair lift j
    exact (image_loss (run δ w) sub (net_onto δ 𝒞 u len)).trans (Nat.add_le_add (top u) b)

theorem local_rank (pair : 𝒞 {x,y}) (r : Routes δ (net δ 𝒞 (t+1)) x L e)
    (no : ∀ z, ¬ Clash δ 𝒞 (t+1+L) z z)
    (bot : ∀ z, d ≤ (net δ 𝒞 t z).card)
    (top : ∀ z, (net δ 𝒞 (t+1+L) z).card ≤ D)
    (pos : 0 < d) (small : 16*D ≤ 17*d) (loss : 16*e ≤ d) (w : List A) :
    Fintype.card Q ≤ 2*(out δ w).card := by
  have h := one_cover pair r no ((bot y).trans (card_le_card
    (net_mono (by omega : t ≤ t+1+L) y))) top
  have hi (z : Q) := (card_le_card (net_mono (by omega : t+1 ≤ t+1+L) z)).trans (top z)
  have b := h.band bot hi (fun _ _ i ↦ flip_edge i) (fun _ _ i ↦ flip_edge i)
    (net_mono (Nat.le_succ _)) pos small loss
  exact b.rank (net_pulls ..) w

#print axioms local_rank

end Cerny154
