/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Probe153

/-!
# Uniform coverage of regular observations in arbitrary image positions
-/

@[expose] public section

noncomputable section

namespace Cerny153

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny152

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}
    {p : ℕ → ℕ} {i : ℕ}
    {Z : Q → Finset Q} {ℋ : Finset Q → Prop} {Dct : Finset (Finset Q)}
    {g : Q → Q} {w₀ : List A} {a₀ b₀ e l c : ℕ}


def SoundAt (δ : A → Q → Q) (S R : Finset Q) (Z : Q → Finset Q)
    (g : Q → Q) (h : ℕ) :=
  ∀ ⦃C⦄, Seen δ S h C → Ok R Z (traceSet R g C)

theorem SoundAt.lower (a : SoundAt δ S R Z g H) (c : h ≤ H) :
    SoundAt δ S R Z g h := by
  rintro _ ⟨w,b,rfl⟩
  exact a ⟨w,b.trans c,rfl⟩

def Fringe (R F : Finset Q) (Z : Q → Finset Q) (g : Q → Q) :=
  (R.filter fun y ↦ g y ∉ F).biUnion (block R Z)

omit [Fintype Q] in
theorem regular_sub (o : Ok R Z C) (p : x ∈ C) (r : x ∉ Fringe R F Z g) :
    C.image g ⊆ F := by
  apply image_subset_iff.mpr
  intro y l
  by_contra e
  exact r (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨o.sub l,e⟩,o.localize l p⟩)

variable {L₀ : Finset Q → Finset Q → Finset Q}

theorem enters (a : Probes δ S F H d L₀) (b : h ≤ H)
    (small : ∀ x ∈ R, (block R Z x).card ≤ K)
    (ok : SoundAt δ S R Z g h) (col : Seen δ S h C)
    (p : x ∈ traceSet R g C) (r : x ∉ Fringe R F Z g) :
    (traceSet R g C).image g ∈ library L₀ K := by
  let T := traceSet R g C
  let D := T.image g
  have o := ok col
  have i : g x ∈ D := mem_image_of_mem _ p
  apply mem_insert_of_mem
  apply mem_biUnion.mpr
  refine ⟨g x,mem_univ _,?_⟩
  have l := (card_le_card (sdiff_subset :
    (block R Z x).image g \ {g x} ⊆ _)).trans (card_image_le.trans (small x (o.sub p)))
  have j : D ∩ {g x} = {g x} := inter_eq_right.mpr (singleton_subset_iff.mpr i)
  change D ∈ branch L₀ K {g x} {g x}
  rw [show branch L₀ K {g x} {g x} = branch L₀ K {g x} (D ∩ {g x}) by rw [j]]
  have loc : block R Z x ⊆ R := insert_subset (o.sub p) sdiff_subset
  apply branch_mem l (singleton_subset_iff.mpr (mem_image_of_mem g (o.sub p)))
    (image_subset_image loc)
  intro E e miss v
  -- Every queried label comes from this same image.
  have exists_word : ∃ C₀, Seen δ S h C₀ ∧ C₀ ∩ E = D ∩ E := by
    refine ⟨C,col,?_⟩
    ext y
    rw [mem_inter,mem_inter]
    refine ⟨fun t ↦ ⟨?_,t.2⟩,fun t ↦ ⟨?_,t.2⟩⟩
    · obtain ⟨z,m,rfl⟩ := mem_image.mp (miss t.2)
      exact mem_image_of_mem g (mem_traceSet.mpr ⟨m,t.1⟩)
    exact ((lift_image (g:=g) o.sub).mpr Subset.rfl) t.1
  obtain ⟨C₀,c₀,j₀⟩ := exists_word
  obtain ⟨C',u,uE,uF⟩ := a.get b c₀ E
  rw [j₀] at uE uF
  have px : x ∈ traceSet R g C' :=
    mem_traceSet.mpr ⟨o.sub p,(mem_inter.mp (uE.symm ▸ mem_inter.mpr
      ⟨i,e (mem_singleton_self _)⟩)).1⟩
  have z : ¬(traceSet R g C').image g ⊆ E := by
    intro t
    have inc : traceSet R g C' ⊆ T := by
      intro y m
      have m' := mem_traceSet.mp m
      have a' : g y ∈ D :=
        (mem_inter.mp (uE ▸ mem_inter.mpr ⟨m'.2,t (mem_image_of_mem _ m)⟩)).1
      exact mem_traceSet.mpr ⟨m'.1,((lift_image (g:=g) o.sub).mpr Subset.rfl) a'⟩
    have e' := (ok u).anti o inc
    rw [e'] at t
    exact v t
  obtain ⟨y,m,h⟩ := not_subset.mp z
  have r' := regular_sub (ok u) px r m
  obtain ⟨z,l,rfl⟩ := mem_image.mp m
  exact ⟨_,uF ▸ mem_inter.mpr ⟨(mem_traceSet.mp l).2,r'⟩,
    mem_image_of_mem _ ((ok u).localize px l),h⟩

#print axioms enters


theorem image_count (b : ∀ x ∈ R, (block R Z x).card ≤ K)
    (ok : SoundAt δ S R Z g h) (c : Seen δ S h C) :
    (C ∩ R.image g).card ≤ K := by
  let T := traceSet R g C
  have sub : C ∩ R.image g ⊆ T.image g := by
    intro y m
    obtain ⟨u,v⟩ := mem_inter.mp m
    obtain ⟨x,l,rfl⟩ := mem_image.mp v
    exact mem_image_of_mem g (mem_traceSet.mpr ⟨l,u⟩)
  apply (card_le_card sub).trans
  apply card_image_le.trans
  by_cases p : T.Nonempty
  · obtain ⟨x,t⟩ := p
    exact (card_le_card ((ok c).localize t)).trans (b _ (traceSet_sub t))
  simp [not_nonempty_iff_eq_empty.mp p]

def Covered (δ : A → Q → Q) (S : Finset Q) (l : ℕ) :=
  ∀ y, ∃ C, Seen δ S l C ∧ y ∈ C

theorem covers_later (m : Covered δ S l) (a : l ≤ h) : Covered δ S h := by
  intro y
  obtain ⟨C,⟨v,d,rfl⟩,i⟩ := m y
  exact ⟨_,⟨v,d.trans a,rfl⟩,i⟩

theorem fringe_size (b : ∀ x ∈ R, (block R Z x).card ≤ K)
    (ok : SoundAt δ S R Z g h) (c : Covered δ S h)
    (close : (R.image g \ F).card ≤ e) :
    (Fringe R F Z g).card ≤ e*K*K := by
  let U := R.filter fun x ↦ g x ∉ F
  let f := fun y ↦ R.filter fun x ↦ g x = y
  have sub : U ⊆ (R.image g \ F).biUnion f := by
    intro x m
    obtain ⟨p,t⟩ := mem_filter.mp m
    exact mem_biUnion.mpr ⟨g x,mem_sdiff.mpr ⟨mem_image_of_mem _ p,t⟩,mem_filter.mpr ⟨p,rfl⟩⟩
  have size : U.card ≤ e*K := by
    refine (card_le_card sub).trans
      ((card_biUnion_le_card_mul _ _ K ?_).trans (Nat.mul_le_mul_right _ close))
    intro y m
    obtain ⟨x,j,a⟩ := mem_image.mp (mem_sdiff.mp m).1
    obtain ⟨C,d,p⟩ := c y
    have i : x ∈ traceSet R g C := mem_traceSet.mpr ⟨j,a.symm ▸ p⟩
    apply le_trans _ (b x j)
    apply card_le_card
    apply Subset.trans _ ((ok d).localize i)
    intro z l
    obtain ⟨v,u⟩ := mem_filter.mp l
    exact mem_traceSet.mpr ⟨v,u.symm ▸ p⟩
  exact (card_biUnion_le_card_mul U _ K (fun _ m ↦ b _ (mem_filter.mp m).1)).trans
    (Nat.mul_le_mul_right _ size)

theorem peak (p : ℕ → Prop) {H : ℕ} (a : ∃ j ≤ H, p j) :
    ∃ j ≤ H, p j ∧ ∀ i ≤ H, p i → i ≤ j := by
  let I := (range (H+1)).filter p
  have b : I.Nonempty := by
    obtain ⟨j,e,f⟩ := a
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),f⟩⟩
  obtain ⟨m,k⟩ := mem_filter.mp (max'_mem I b)
  exact ⟨I.max' b,Nat.le_of_lt_succ (mem_range.mp m),k,
    fun i e f ↦ le_max' I i (mem_filter.mpr ⟨mem_range.mpr (by omega),f⟩)⟩

#print axioms fringe_size


theorem union_build (b : ∀ x ∈ R, (block R Z x).card ≤ K)
    (ok : SoundAt δ S R Z g h)
    (occ : ∀ ⦃C⦄, Seen δ S h C → (C ∩ F).card + (t+1)*K ≤ d)
    (many : Fintype.card Q ≤ F.card + (t+1)*e)
    (new : e < (R.image g \ F).card) :
    Fintype.card Q ≤ (F ∪ R.image g).card + t*e ∧
      ∀ ⦃C⦄, Seen δ S h C → (C ∩ (F ∪ R.image g)).card + t*K ≤ d := by
  constructor
  · have sub : F ∪ (R.image g \ F) ⊆ F ∪ R.image g :=
      union_subset_union Subset.rfl sdiff_subset
    have a := card_le_card sub
    rw [card_union_of_disjoint (disjoint_sdiff_self_right)] at a
    rw [Nat.succ_mul] at many
    omega
  intro C m
  have i := occ m
  have j := image_count b ok m
  rw [inter_union_distrib_left]
  rw [Nat.succ_mul] at i
  have a := card_union_le (C ∩ F) (C ∩ R.image g)
  omega

#print axioms union_build

end Cerny153
