/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Clash154

/-!
# Short loops forbid both isolated fibres and small compulsory sets
-/

@[expose] public section

noncomputable section

namespace Cerny154

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny114 Cerny116

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E R : Finset Q} {x y z a b c : Q} {u v w p : List A} {l : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ}
    {P : Q → Q → Prop} {π : ℕ → ℕ} {i : ℕ}
    {𝒞 : Finset Q → Prop}

theorem may_omit (sc : TransitiveAction δ)
    (ps : 1 ≤ s) (big : Cerny153.limitN s ≤ Fintype.card Q)
    (size : Fintype.card Q ≤ s*(out δ w).card)
    (hard : Hard δ (out δ w) ((Fintype.card Q)^2/s))
    (more : (out δ u).card < (out δ w).card) (x : Q) :
    ∃ p : List A, p.length ≤ (Fintype.card Q)^2/s ∧ x ∉ out δ p := by
  by_contra! all
  have req : Required δ {x} ((Fintype.card Q)^2/s) := by
    intro p b
    obtain ⟨y,e⟩ := in_range.mp (all p b)
    exact ⟨y,mem_singleton.mpr e⟩
  have col : collapse δ [] {x} x := fun y m ↦ mem_singleton.mp m
  apply Cerny153.contradict_price sc ps big size hard req (singleton_nonempty _) col _ _ more
  · exact (Nat.sub_le ..).trans (Nat.le_mul_of_pos_left _ (ps.trans (boost_up ps ps)))
  · exact (Nat.sub_le ..).trans (Cerny153.duration ps big)

theorem Window.double (g : Window δ 𝒞 h L) (sc : TransitiveAction δ)
    (use : 𝒞 S) (e : Clash δ 𝒞 d x x)
    (time : p.length + (Fintype.card Q - 1) + d ≤ L) :
    2 ≤ (out δ p ∩ S).card := by
  obtain ⟨z,i⟩ := g.hit use p (by omega)
  have m := mem_inter.mpr (And.intro (show run δ p z ∈ out δ p from in_range.mpr ⟨z,rfl⟩) i)
  by_contra! small
  apply e.loop g sc (p:=p) time (z:=run δ p z)
  apply g.last_pin use (by omega)
  intro b l ne a
  exact ne (card_le_one.mp (by omega : (out δ p ∩ S).card ≤ 1) _ (mem_inter.mpr ⟨a,l⟩) _ m)

theorem Window.triple (g : Window δ 𝒞 h L) (sc : TransitiveAction δ)
    (use : 𝒞 S) (e : Clash δ 𝒞 d x x)
    (time : B + (Fintype.card Q - 1) + d ≤ L)
    (single : ∀ y ∈ S, ∃ p : List A, p.length ≤ B ∧ y ∉ out δ p) :
    3 ≤ S.card := by
  obtain ⟨q,i⟩ := g.hit use [] (Nat.zero_le _)
  obtain ⟨p,b,m⟩ := single _ i
  have c : out δ p ∩ S ⊂ S := by
    refine ⟨inter_subset_right, fun h ↦ m ?_⟩
    exact (mem_inter.mp (h i)).1
  have lo := g.double (p:=p) sc use e (by omega)
  have hi := card_lt_card c
  omega

theorem gap_window (sc : TransitiveAction δ)
    (ps : 1 ≤ s) (big : boost s s ≤ Fintype.card Q)
    (pr : Prices δ u π) (gap : π i + J < π (i+1))
    (paid : w.length = π i) (e : (out δ w).card + i = Fintype.card Q)
    (size : Fintype.card Q ≤ s*(out δ w).card)
    (time : (Fintype.card Q)^2/s + (Fintype.card Q)^2/boost s s ≤ J) :
    Window δ (fun S ↦ Required δ S J) ((Fintype.card Q)^2/s)
      ((Fintype.card Q)^2/boost s s) := by
  refine ⟨fun _ r v b ↦ r v (b.trans time),?_⟩
  intro S req
  have a := (Cerny152.gap_hard pr gap paid e).down
    (show (Fintype.card Q)^2/s ≤ J from (Nat.le_add_right ..).trans time)
  have m := Cerny152.max_scaled sc ps size a req big
  rwa [← sq] at m

#print axioms may_omit
#print axioms Window.triple
#print axioms gap_window

/-- Only a diagonal certificate for some label is needed. It may depend on S. -/
theorem gap_triple (sc : TransitiveAction δ)
    (ps : 1 ≤ s) (big : boost s s ≤ Fintype.card Q)
    (pt : s ≤ t) (late : Cerny153.limitN t ≤ Fintype.card Q)
    (pr : Prices δ u π) (gap : π i + J < π (i+1))
    (paid : w.length = π i) (e : (out δ w).card + i = Fintype.card Q)
    (more : (out δ u).card < (out δ w).card)
    (size : Fintype.card Q ≤ s*(out δ w).card)
    (time : (Fintype.card Q)^2/s + (Fintype.card Q)^2/boost s s ≤ J)
    (cost : (Fintype.card Q)^2/t + (Fintype.card Q - 1) + d ≤
      (Fintype.card Q)^2/boost s s)
    (req : Required δ S J)
    (loop : Clash δ (fun S ↦ Required δ S J) d x x) :
    3 ≤ S.card := by
  have g := gap_window sc ps big pr gap paid e size time
  apply g.triple sc req loop cost
  intro y _
  have a : (Fintype.card Q)^2/t ≤ J := (Nat.div_le_div_left pt ps).trans
    ((Nat.le_add_right ..).trans time)
  exact may_omit sc (ps.trans pt) late (size.trans (Nat.mul_le_mul_right _ pt))
    ((Cerny152.gap_hard pr gap paid e).down a) more y

#print axioms gap_triple

end Cerny154
