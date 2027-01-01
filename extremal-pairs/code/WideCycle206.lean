/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideClassify206

/-!
# Literal physical words for the classified alphabet
-/

@[expose] public section

namespace Cerny206.Wide

open Cerny104 Finset

variable {Q : Type*} {δ : Bool → Q → Q} {s : Bool}

/-- A chosen labeling of the literal two physical letters. -/
structure Polygon (δ : Bool → Q → Q) (s : Bool) where
  t : ℕ
  p : ℕ → Q
  cov : ∀ x, ∃ i ≤ t, x = p i
  inj : ∀ i j, i ≤ t → j ≤ t → p i = p j → i = j
  rot : ∀ i < t, δ s (p i) = p (i+1)
  wrap : δ s (p t) = p 0
  keep : ∀ i < t, δ (!s) (p i) = p i
  fold : δ (!s) (p t) = p 0

theorem CernyTable.polygon (h : CernyTable (δ s) (δ (!s))) : Nonempty (Polygon δ s) := by
  obtain ⟨t,p,c,i,r,w,k,f⟩ := h
  exact ⟨⟨t,p,c,i,r,w,k,f⟩⟩

namespace Polygon

variable (P : Polygon δ s)

theorem card [Fintype Q] : Fintype.card Q = P.t+1 := by
  classical
  have eq : (range (P.t+1)).image P.p = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,h,rfl⟩ := P.cov x
    exact mem_image_of_mem _ (mem_range.mpr (by omega))
  have inj : Set.InjOn P.p ↑(range (P.t+1)) :=
    fun i hi j hj e ↦ P.inj _ _ (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj)) e
  rw [← card_univ,←eq,card_image_iff.mpr inj,card_range]

omit P in
theorem commute (δ : Bool → Q → Q) (k : ℕ) (s : Bool) (x : Q) :
    run δ (List.replicate k s) (δ s x) = δ s (run δ (List.replicate k s) x) := by
  have l : s :: List.replicate k s = List.replicate k s ++ [s] := by
    rw [← List.replicate_succ,List.replicate_succ']
  exact (congrArg (fun v ↦ run δ v x) l).trans (by rw [run_cat]; rfl)

theorem toIndex {i : ℕ} (it : i ≤ P.t) : run δ (List.replicate i s) (P.p 0) = P.p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ,run_cons,commute,ih (by omega),P.rot i it]

theorem prev {i : ℕ} (it : i < P.t) :
    run δ (List.replicate P.t s) (P.p (i+1)) = P.p i := by
  induction i with
  | zero =>
    rw [←P.rot _ it,commute,P.toIndex le_rfl,P.wrap]
  | succ i ih =>
    rw [←P.rot _ it,commute,ih (by omega),P.rot _ (by omega)]

/-- This word uses t rotations and one actual fold. -/
def block : List Bool := List.replicate P.t s ++ [!s]

theorem block_len : P.block.length = P.t+1 := by simp [block]

theorem block_run {i : ℕ} (it : i ≤ P.t) :
    run δ P.block (P.p i) = P.p (i-1) := by
  rw [block,run_cat,Function.comp_apply,run_cons,run_nil]
  cases i with
  | zero => rw [P.toIndex le_rfl,P.fold]
  | succ i => rw [P.prev it,P.keep _ it]; rfl

/-- The physical candidate, with a freely chosen number of blocks. -/
def word (P : Polygon δ s) : ℕ → List Bool
  | 0 => [!s]
  | k+1 => P.word k ++ P.block

theorem word_len (k : ℕ) : (P.word k).length = 1+(P.t+1)*k := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    rw [word,List.length_append,ih,P.block_len,Nat.mul_succ]
    omega

theorem endpoint (k : ℕ) (x : Q) :
    ∃ j ≤ P.t-1-k, run δ (P.word k) x = P.p j := by
  induction k with
  | zero =>
    obtain ⟨i,g,rfl⟩ := P.cov x
    rcases g.eq_or_lt with rfl|lt
    · exact ⟨0,Nat.zero_le _,P.fold⟩
    exact ⟨i,by omega,P.keep _ lt⟩
  | succ k ih =>
    obtain ⟨j,hi,e⟩ := ih
    refine ⟨j-1,by omega,?_⟩
    rw [word,run_cat,Function.comp_apply,e,P.block_run (by omega : j ≤ P.t)]

theorem reset (x : Q) : run δ (P.word (P.t-1)) x = P.p 0 := by
  obtain ⟨j,hi,e⟩ := P.endpoint (P.t-1) x
  rwa [show j = 0 by omega] at e

theorem reset_len (pos : 0 < P.t) : (P.word (P.t-1)).length = P.t^2 := by
  rw [P.word_len,pow_two]
  have id := Nat.mul_succ (P.t+1) (P.t-1)
  rw [Nat.succ_eq_add_one,Nat.sub_add_cancel pos,Nat.add_mul,Nat.one_mul] at id
  omega

end Polygon

#print axioms Polygon.reset
#print axioms Polygon.reset_len

end Cerny206.Wide
