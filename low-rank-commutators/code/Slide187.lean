/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Swap187

/-!
# Move an input across a prefix, allowing the input itself to change
-/

@[expose] public section

noncomputable section

namespace Cerny187

open Finset Cerny104 Cerny105 Cerny110
open scoped Classical

open Exchange

namespace Slide

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p r z : List A} {y : Q} {m n : ℕ}
variable {c : A} {t : List A}

/-- Each local move can depend on the preceding word, on the test, and even on
the continuation. Prefixes of length at most n-2 suffice when n≥2. -/
def Blind (δ : A → Q → Q) (v : List A) (y : Q) : Prop :=
  ∀ (r : List A), r.length + 2 ≤ Fintype.card Q → ∀ (c a : A) (t : List A),
    ∃ b : A, (Lands δ v y (r ++ c :: a :: t) ↔ Lands δ v y (r ++ b :: c :: t))

theorem move (h : Blind δ v y) (p r : List A) (len : r.length + p.length < Fintype.card Q)
    (a : A) (t : List A) :
    ∃ b : A, (Lands δ v y (r ++ p ++ a :: t) ↔ Lands δ v y (r ++ b :: (p ++ t))) := by
  induction p generalizing r with
  | nil => exact ⟨a,by simp⟩
  | cons c p ih =>
    rw [List.length_cons] at len
    obtain ⟨b,e⟩ := ih (r++[c]) (by simp; omega)
    obtain ⟨d,f⟩ := h r (by omega) c b (p++t)
    exact ⟨d,by simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      (Iff.trans (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using e :
        Lands δ v y (r ++ c :: (p ++ a :: t)) ↔ Lands δ v y (r ++ c :: b :: (p++t))) f)⟩

theorem turn (h : Blind δ v y) (len : p.length < Fintype.card Q) (a : A) (t : List A) :
    ∃ b : A, (Lands δ v y (p ++ a :: t) ↔ Lands δ v y ((b :: p) ++ t)) := by
  simpa using move h p [] (by simpa using len) a t

theorem erase (h : Blind δ v y) (len : p.length < Fintype.card Q) (t : List A) :
    Lands δ v y (p++t) → Lands δ v y p := by
  induction t with
  | nil => simp
  | cons a t ih =>
    obtain ⟨b,e⟩ := turn h len a t
    intro hit
    apply ih
    have ok := e.mp hit
    unfold Lands at ok ⊢
    change y ∈ out δ ((([b]++p)++t)++v) at ok
    rw [List.append_assoc,List.append_assoc,out_append] at ok
    rw [List.append_assoc]
    exact go_mono δ (subset_univ _) _ ok

theorem short (h : Blind δ v y) (sc : TransitiveAction δ)
    (vis : y ∈ out δ v) (len : p.length < Fintype.card Q) : Lands δ v y p := by
  obtain ⟨x,_,endx⟩ := mem_go.mp vis
  obtain ⟨t,link⟩ := sc (run δ p x) x
  apply erase h len t
  apply mem_go.mpr
  refine ⟨x,mem_univ _,?_⟩
  simp only [run_cat,Function.comp_apply,link,endx]

theorem retain (h : Blind δ v y) (sc : TransitiveAction δ) (vis : y ∈ out δ v)
    (t p : List A) (small : p.length + (out δ p).card ≤ Fintype.card Q) :
    Lands δ v y (p++t) := by
  induction t generalizing p with
  | nil =>
    have pos : 0 < (out δ p).card := card_pos.mpr
      ⟨_, mem_go.mpr ⟨y,mem_univ _,rfl⟩⟩
    simpa using short h sc vis (p:=p) (by omega)
  | cons a t ih =>
    have pos : 0 < (out δ p).card := card_pos.mpr
      ⟨_, mem_go.mpr ⟨y,mem_univ _,rfl⟩⟩
    obtain ⟨b,e⟩ := turn h (p:=p) (by omega) a t
    apply e.mpr
    have sub : out δ (b::p) ⊆ out δ p := by
      change out δ ([b]++p) ⊆ _
      rw [out_append]
      exact go_mono δ (subset_univ _) _
    by_cases eq : out δ (b::p) = out δ p
    · have k := ih p small
      unfold Lands at k ⊢
      rw [List.append_assoc,out_append,eq]
      rwa [List.append_assoc,out_append] at k
    have strict := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
    exact ih _ (by rw [List.length_cons]; omega)

theorem must_see (sc : TransitiveAction δ) (vis : y ∈ out δ v)
    (gone : y ∉ out δ (z++v)) : ¬Blind δ v y := by
  intro h
  have ok := retain h sc vis z [] (by simp [card_le_univ])
  exact gone (by simpa [Lands] using ok)

#print axioms must_see

end Slide

end Cerny187
