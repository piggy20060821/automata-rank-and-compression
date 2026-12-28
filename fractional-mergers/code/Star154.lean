/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cover154
public import Degrees150

/-!
# Small directed diameter on individual points suffices for fast resolution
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

def Routing (δ : A → Q → Q) (L : ℕ) : Prop :=
  ∀ x y, ∃ w : List A, w.length ≤ L ∧ Function.Surjective (run δ w) ∧ run δ w x = y

abbrev UnitLetter (δ : A → Q → Q) := {a // Function.Injective (δ a)}

def onlyUnits (δ : A → Q → Q) : UnitLetter δ → Q → Q := fun a ↦ δ a.val

omit [DecidableEq Q] in
theorem restrict_units (h : Function.Injective (run δ w)) :
    ∃ p : List (UnitLetter δ), run (onlyUnits δ) p = run δ w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons a w ih =>
    change Function.Injective (run δ w ∘ δ a) at h
    obtain ⟨p,m⟩ := ih (Finite.injective_iff_surjective.mpr
      (Finite.surjective_of_injective h).of_comp)
    refine ⟨⟨a,h.of_comp⟩ :: p,?_⟩
    funext x
    rw [run_cons,run_cons,m]
    rfl

omit [Fintype Q] [DecidableEq Q] in
theorem units_back (p : List (UnitLetter δ)) :
    run δ (p.map Subtype.val) = run (onlyUnits δ) p ∧ Function.Injective (run (onlyUnits δ) p) := by
  induction p with
  | nil => exact ⟨rfl,Function.injective_id⟩
  | cons a p ih =>
    refine ⟨?_,ih.2.comp a.property⟩
    funext x
    rw [List.map_cons,run_cons,run_cons,ih.1]
    rfl

theorem route_of_ST (s : Cerny150.ST δ) : Routing δ (Fintype.card Q - 1) := by
  have c : TransitiveAction (onlyUnits δ) := by
    intro x y
    obtain ⟨w,i,e⟩ := s x y
    obtain ⟨p,m⟩ := restrict_units i
    exact ⟨p,by rw [m,e]⟩
  intro x y
  obtain ⟨p,l,e⟩ := c.short x y
  obtain ⟨b,i⟩ := units_back p
  exact ⟨p.map Subtype.val,by simpa using l,by rw [b]; exact Finite.surjective_of_injective i,
    by rw [b,e]⟩

theorem Routing.routes (r : Routing δ L) (H : Q → Finset Q) (x : Q) :
    Routes δ H x L 0 := by
  intro y
  obtain ⟨w,len,u,p⟩ := r x y
  have eq : out δ w = univ := eq_univ_of_forall (fun z ↦ in_range.mpr (u z))
  exact ⟨w,len,p,by rw [eq];exact subset_univ _,by simp [eq]⟩

theorem Routing.transfer (r : Routing δ L) (𝒞 : Finset Q → Prop) (t : ℕ) (x y : Q) :
    (net δ 𝒞 t y).card ≤ (net δ 𝒞 (t+L) x).card := by
  obtain ⟨w,len,u,rfl⟩ := r x y
  have eq : out δ w = univ := eq_univ_of_forall (fun z ↦ in_range.mpr (u z))
  have b := net_onto δ 𝒞 x (Nat.add_le_add_left len t)
  rw [eq,inter_univ] at b
  exact (card_le_card b).trans (go_le ..)

/-- Growth of the largest degree, without choosing a canonical centre. -/
theorem Routing.gain (r : Routing δ L) (pair : 𝒞 {x,y})
    (tiny : 2*(out δ w).card < Fintype.card Q) (u : Q)
    (pos : 0 < (net δ 𝒞 t u).card)
    (no : ∀ z, ¬ Clash δ 𝒞 (t + (2*L+1)) z z) :
    ∃ v, 17*(net δ 𝒞 t u).card < 16*(net δ 𝒞 (t+(2*L+1)) v).card := by
  rw [show t+(2*L+1) = t+L+1+L by omega] at no ⊢
  obtain ⟨v,_,top⟩ := univ.exists_max_image (fun z ↦ (net δ 𝒞 (t+L+1+L) z).card)
    ⟨x,mem_univ _⟩
  use v
  by_contra! le
  exact tiny.not_ge (local_rank pair (r.routes _ x) no (fun z ↦ r.transfer 𝒞 t z u)
    (fun z ↦ top z (mem_univ _)) pos le (Nat.zero_le _) w)

#print axioms route_of_ST
#print axioms Routing.gain

theorem Routing.iterate (r : Routing δ L) (pair : 𝒞 {x,y})
    (tiny : 2*(out δ w).card < Fintype.card Q) (u : Q)
    (pos : 0 < (net δ 𝒞 t u).card) (k : ℕ)
    (no : ∀ z, ¬ Clash δ 𝒞 (t + k*(2*L+1)) z z) :
    ∃ v, 17^k*(net δ 𝒞 t u).card ≤ 16^k*(net δ 𝒞 (t+k*(2*L+1)) v).card := by
  induction k with
  | zero => exact ⟨u,by simp⟩
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at no ⊢
    obtain ⟨a,h⟩ := ih (fun z c ↦ no z (.add (Nat.le_add_right ..) c))
    have p : 0 < (net δ 𝒞 (t+k*(2*L+1)) a).card :=
      Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h)
    obtain ⟨v,g⟩ := r.gain pair tiny a p no
    use v
    calc
      _ = 17*(17^k * (net δ 𝒞 t u).card) := by ring
      _ ≤ 17*(16^k * (net δ 𝒞 (t+k*(2*L+1)) a).card) := Nat.mul_le_mul_left _ h
      _ = 16^k * (17*(net δ 𝒞 (t+k*(2*L+1)) a).card) := by ring
      _ ≤ 16^k * (16*(net δ 𝒞 (t+k*(2*L+1)+(2*L+1)) v).card) := Nat.mul_le_mul_left _ g.le
      _ = _ := by ring

omit [Fintype Q] [DecidableEq Q] in
theorem all_bij (p : ∀ a, Function.Injective (δ a)) (w : List A) :
    Function.Injective (run δ w) := by
  induction w with
  | nil => exact Function.injective_id
  | cons a _ ih => exact ih.comp (p a)

theorem seed (tiny : 2*(out δ w).card < Fintype.card Q) (𝒞 : Finset Q → Prop) :
    ∃ u, 0 < (net δ 𝒞 1 u).card := by
  by_cases inj : ∀ a, Function.Injective (δ a)
  · have e : (out δ w).card = Fintype.card Q :=
      (card_image_of_injective univ (all_bij inj w)).trans card_univ
    omega
  · unfold Function.Injective at inj
    push Not at inj
    obtain ⟨a,u,v,same,ne⟩ := inj
    exact ⟨u,card_pos.mpr ⟨v,edge.mpr
      ⟨.merge a ne same,.merge a ne.symm same.symm⟩⟩⟩

def timeToLoop (n L : ℕ) := 1 + 12*(Nat.log 2 n + 1)*(2*L+1)

theorem Routing.loop (r : Routing δ L) (pair : 𝒞 {x,y})
    (tiny : 2*(out δ w).card < Fintype.card Q) :
    ∃ z, Clash δ 𝒞 (timeToLoop (Fintype.card Q) L) z z := by
  by_contra! no
  obtain ⟨u,p⟩ := seed tiny 𝒞
  let m := Nat.log 2 (Fintype.card Q) + 1
  obtain ⟨v,g⟩ := r.iterate pair tiny u p (12*m) no
  have h : 2^m ≤ Fintype.card Q := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16^(12*m) by positivity)
    calc
      16^(12*m) * 2^m = (16^12 * 2)^m := by rw [mul_pow, ← pow_mul]
      _ ≤ (17^12)^m := Nat.pow_le_pow_left (by decide) m
      _ = 17^(12*m) := (pow_mul ..).symm
      _ ≤ 17^(12*m) * (net δ 𝒞 1 u).card := Nat.le_mul_of_pos_right _ p
      _ ≤ _ := g.trans (Nat.mul_le_mul_left _ (card_le_univ _))
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Fintype.card Q)).not_ge h

theorem short_loop (st : Cerny150.ST δ) (pair : 𝒞 {x,y})
    (tiny : 2*(out δ w).card < Fintype.card Q) :
    ∃ z, Clash δ 𝒞 (timeToLoop (Fintype.card Q) (Fintype.card Q - 1)) z z :=
  (route_of_ST st).loop pair tiny

#print axioms short_loop

end Cerny154
