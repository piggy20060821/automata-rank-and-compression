/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Permanent157
public import Third154

/-!
# A positive density of compulsory pairs rules out an expensive rank drop
-/

@[expose] public section

noncomputable section

namespace Cerny157

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny149 Cerny151 Cerny154
open scoped Classical
variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {𝒞 : Finset Q → Prop} {W B Y X S : Finset Q} {a b x y z : Q} {u p v q w : List A}
    {h j k L H M U t s c d n r m i T l g J K : ℕ}
open Cerny156.Rigid Cerny156.Reserve Cerny156.Book Cerny156.Crossing
open Cerny157.Block
variable {F : Finset Q} {e b₀ m₀ a₀ t₀ r₀ ρ κ N P D V : ℕ}
open Cerny114
variable {π : ℕ → ℕ}

/-- All endpoints of sets of size one or two meeting every image
through cost J. The two entries may coincide. -/
def support (δ : A → Q → Q) (J : ℕ) : Finset Q :=
  univ.filter fun x ↦ ∃ y, Required δ {x,y} J

theorem support_iff : x ∈ support δ J ↔ ∃ y, Required δ {x,y} J := by
  simp [support]

theorem force_pair (hit : Required δ {x,y} J) (time : H + v.length ≤ J)
    (miss : x ∉ out δ v) : Held δ H v y := by
  intro u c
  obtain ⟨z,m⟩ := hit (u++v) (by rw [List.length_append];omega)
  have h : run δ (u++v) z ∈ out δ (u++v) := in_range.mpr ⟨z,rfl⟩
  rcases mem_insert.mp m with e|e
  · exact (miss (e ▸ left_sub δ u v h)).elim
  exact (mem_singleton.mp e) ▸ h

/-- Presence of the entire support during the short marking step.
This uses round 153 only at linear activation cost. -/
theorem holds_support (sc : TransitiveAction δ) (ps : 1 ≤ t)
    (big : Cerny153.limitN t ≤ Fintype.card Q) (size : Fintype.card Q ≤ t*(out δ w).card)
    (hard : Hard δ (out δ w) ((Fintype.card Q)^2/t))
    (more : (out δ u).card < (out δ w).card)
    (time : (Fintype.card Q)^2/t + U ≤ J)
    (len : Fintype.card Q+U ≤ boost t t * Fintype.card Q)
    (dur : Fintype.card Q+U ≤ (Fintype.card Q)^2/t) :
    holds δ (support δ J) U := by
  intro v cost x e
  obtain ⟨y,r⟩ := support_iff.mp e
  by_contra miss
  have q := force_pair (H:=(Fintype.card Q)^2/t) r (by omega) miss
  obtain ⟨a,b⟩ := q.fibre [] (Nat.zero_le _)
  exact Cerny153.contradict_price (v:=v) (z:=y) sc ps big size hard q.fibre
    ⟨_,b⟩ (fun _ i ↦ in_pull.mp i) (by omega) (by omega) more

structure Scale (n s t J ρ U P : ℕ) where
  table : Ledger n (n^2/boost s s) ρ U P
  ready : P ≤ table.M
  ps : 1 ≤ s
  big : boost s s ≤ n
  pt : s ≤ t
  late : Cerny153.limitN t ≤ n
  mark : n+U ≤ boost t t * n
  early : n+U ≤ n^2/t
  activate : n^2/t ≤ P
  hit : n^2/s + 2*(n^2/boost s s) + P ≤ J
  total : P+3*n ≤ n^2/s

theorem Scale.sparse (b : Scale (Fintype.card Q) s t J ρ U P)
    (sc : TransitiveAction δ) (size : Fintype.card Q ≤ s*(out δ w).card)
    (hard : Hard δ (out δ w) ((Fintype.card Q)^2/s))
    (more : (out δ u).card < (out δ w).card) :
    ρ * (support δ J).card < Fintype.card Q := by
  have st := b.ps.trans b.pt
  have fast := hard.down (Nat.div_le_div_left b.pt b.ps)
  have big := size.trans (Nat.mul_le_mul_right _ b.pt)
  have d := b.early
  have budget := b.hit
  have act := b.activate
  have must := holds_support sc st b.late big fast more (J:=J)
    (by have := Nat.div_le_div_left (a:=Fintype.card Q^2) b.pt b.ps; omega) b.mark b.early
  by_contra! dense
  have npos : 0 < Fintype.card Q := by
    have := b.ps.trans ((boost_up b.ps b.ps).trans b.big)
    omega
  have ne : (support δ J).Nonempty := by
    apply card_pos.mp
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,Nat.mul_zero] at dense
    omega
  obtain ⟨x,e⟩ := ne
  obtain ⟨y,xy⟩ := support_iff.mp e
  obtain ⟨p,l,m⟩ := may_omit sc st b.late big fast more x
  let h := Fintype.card Q^2/s
  let L := Fintype.card Q^2/boost s s
  have win : Window δ (fun I ↦ Required δ I J) h L := by
    refine ⟨fun _ a p l ↦ a p (by unfold h L at *; omega),?_⟩
    intro S m
    have a := Cerny152.max_scaled sc b.ps size hard m b.big
    rwa [← sq] at a
  have pin := force_pair (H:=h+2*L) xy (by unfold h L; omega) m
  obtain ⟨v,c,j⟩ := b.table.drop b.ready sc must dense win
    (fun _ a p l ↦ a p (by unfold h L at *; omega)) xy pin (by omega) more
  rw [out_append,hard_iff.mp hard v (c.trans b.total)] at j
  exact j.false

#print axioms holds_support
#print axioms Scale.sparse

end Cerny157
