/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import All153

/-!
# Resolving conflicts through compulsory sets with no extra word cost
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

/-- A label is present after the suffix even for an unknown prefix in this window. -/
def Held (δ : A → Q → Q) (h : ℕ) (p : List A) (x : Q) : Prop :=
  ∀ w : List A, w.length ≤ h → x ∈ out δ (w ++ p)

theorem Held.mem (m : Held δ h p x) : x ∈ out δ p := m [] (Nat.zero_le _)

theorem Held.fibre (m : Held δ h p x) : Required δ (pull δ p x) h := by
  intro w b
  obtain ⟨y,t⟩ := in_range.mp (m w b)
  rw [run_cat,Function.comp_apply] at t
  exact ⟨y,in_pull.mpr t⟩

theorem after (h₀ : x ∈ out δ p) (v : List A) : run δ v x ∈ out δ (p ++ v) := by
  rw [out_append]
  exact mem_go.mpr ⟨_,h₀,rfl⟩

theorem Held.append (m : Held δ h p x) (v : List A) :
    Held δ h (p ++ v) (run δ v x) := by
  intro w b
  rw [← List.append_assoc]
  exact after (m w b) v

theorem Held.route (sc : TransitiveAction δ) (m : Held δ h p x) (z : Q) :
    ∃ v : List A, v.length ≤ p.length + (Fintype.card Q - 1) ∧ Held δ h v z := by
  obtain ⟨u,c,e⟩ := sc.short x z
  exact ⟨p ++ u, by rw [List.length_append]; omega, e ▸ m.append u⟩

/-- The family of required sets and the non-enlargement bound can use different clocks. -/
structure Window (δ : A → Q → Q) (𝒞 : Finset Q → Prop) (h L : ℕ) : Prop where
  hit : ∀ ⦃S⦄, 𝒞 S → Required δ S (h + L)
  rigid : ∀ ⦃S⦄, Required δ S h → Cerny152.MaximalWithin δ S L

/-- A letter costs one. Resolving an entire compulsory set charges the maximum
of the input budgets. Only its first endpoint needs to be held. -/
inductive Clash (δ : A → Q → Q) (𝒞 : Finset Q → Prop) : ℕ → Q → Q → Prop
  | merge {x y : Q} (a : A) (ne : x ≠ y) (same : δ a x = δ a y) :
      Clash δ 𝒞 1 x y
  | pre {d : ℕ} {x y : Q} (a : A) (edge : Clash δ 𝒞 d (δ a x) (δ a y)) :
      Clash δ 𝒞 (d+1) x y
  | add {d k : ℕ} {x y : Q} (le : d ≤ k) (edge : Clash δ 𝒞 d x y) :
      Clash δ 𝒞 k x y
  | resolve {d : ℕ} {x y z : Q} {S : Finset Q} (use : 𝒞 S) (m : z ∈ S)
      (left : ∀ b ∈ S, b ≠ z → Clash δ 𝒞 d x b)
      (right : Clash δ 𝒞 d z y) : Clash δ 𝒞 d x y

theorem Window.last_pin (g : Window δ 𝒞 h L) (use : 𝒞 S)
    (len : p.length ≤ L) (last : ∀ b ∈ S, b ≠ z → b ∉ out δ p) :
    Held δ h p z := by
  intro w hw
  obtain ⟨q,m⟩ := g.hit use (w ++ p) (by rw [List.length_append]; omega)
  have i : run δ (w ++ p) q ∈ out δ (w ++ p) := in_range.mpr ⟨q,rfl⟩
  have e : run δ (w ++ p) q = z := by
    by_contra no
    exact last _ m no (left_sub δ w p i)
  exact e ▸ i

theorem Window.separate (g : Window δ 𝒞 h L) (m : Held δ h p x)
    (i : y ∈ out δ p) (b : p.length + v.length ≤ L)
    (e : run δ v x = run δ v y) : x = y := by
  obtain ⟨q,k⟩ := in_range.mp i
  have a : q ∈ pull δ p x := by
    apply g.rigid m.fibre (w := p ++ v) (by rw [List.length_append]; exact b)
    intro u hu
    simpa only [run_cat, Function.comp_apply, in_pull.mp hu, k] using e
  exact (in_pull.mp a).symm.trans k

theorem Clash.exclude (g : Window δ 𝒞 h L) (c : Clash δ 𝒞 d x y)
    (time : p.length + d ≤ L) (m : Held δ h p x) : y ∉ out δ p := by
  induction c generalizing p with
  | merge a ne same =>
    exact fun i ↦ ne (g.separate m i (v := [a]) (by simpa using time) same)
  | pre a _ ih =>
    exact fun i ↦ ih (p := p ++ [a]) (by
      rw [List.length_append, List.length_singleton]
      omega) (m.append [a]) (after i [a])
  | add le _ ih =>
    exact ih (by omega) m
  | resolve use _ _ _ left right =>
    exact right time (g.last_pin use (by omega) (fun b hb ne ↦ left b hb ne time m))

theorem Clash.loop (g : Window δ 𝒞 h L) (sc : TransitiveAction δ)
    (c : Clash δ 𝒞 d x x) (time : p.length + (Fintype.card Q - 1) + d ≤ L)
    (m : Held δ h p z) : False := by
  obtain ⟨v,b,e⟩ := m.route sc x
  exact c.exclude g (by omega) e e.mem

#print axioms Clash.exclude
#print axioms Clash.loop

end Cerny154
