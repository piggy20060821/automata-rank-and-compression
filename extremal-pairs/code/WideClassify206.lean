/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideRadial206

/-!
# Binary automata attaining the full pair distance are the Černý machines
-/

@[expose] public section

namespace Cerny206.Wide

open Finset Cerny202.Pressure

variable {Q : Type*} [Fintype Q] {B : Dial Q} {T : B.Tail} {x y r : Q}

namespace Dial.Tail

theorem Swap.card (h : T.Swap) : Fintype.card Q = T.t+2 := by
  classical
  let W := (range (T.t+1)).image T.p
  have outside : T.a ∉ W := by
    intro m
    obtain ⟨i,hi,e⟩ := mem_image.mp m
    have l := mem_range.mp hi
    by_cases zero : i = 0
    · subst i
      exact h.ab e.symm
    exact T.a_ne (by omega : 0 < i) (by omega) e.symm
  have eq : insert T.a W = univ := by
    apply eq_univ_of_forall
    intro z
    rcases h.all z with rfl|⟨i,hi,rfl⟩
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr (by omega)))
  have inj : Set.InjOn T.p ↑(range (T.t+1)) :=
    fun i hi j hj e ↦ T.inj (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj)) e
  have w : W.card = T.t+1 := by
    unfold W
    rw [card_image_iff.mpr inj,card_range]
  rw [← card_univ, ← eq,card_insert_of_notMem outside,w]

theorem Duo.six (S : T.Stars) (U : T.Duo r) : Fintype.card Q = 6 := by
  classical
  obtain ⟨a,b,ab,ra,rb,rcov⟩ := S.two U.root
  obtain ⟨c,d,cd,hc,hd,hcov⟩ := S.two S.top
  have rh := U.distinct S
  have la := (S.across ra.flip).mpr U.root
  have lb := (S.across rb.flip).mpr U.root
  have lc := (S.across hc.flip).mpr S.top
  have ld := (S.across hd.flip).mpr S.top
  have ar := ra.ne T.ac
  have br := rb.ne T.ac
  have ch := hc.ne T.ac
  have dh := hd.ne T.ac
  have ah : T.h ≠ a := fun e ↦ S.top (e.symm ▸ la)
  have bh : T.h ≠ b := fun e ↦ S.top (e.symm ▸ lb)
  have cr : r ≠ c := fun e ↦ U.root (e.symm ▸ lc)
  have dr : r ≠ d := fun e ↦ U.root (e.symm ▸ ld)
  have apart (x y : Q) (l : T.Leaf x) (p : T.K r x) (q : T.K T.h y) : x ≠ y := by
    rintro rfl
    exact rh (l p.flip q.flip)
  have ac := apart _ _ la ra hc
  have ad := apart _ _ la ra hd
  have bc := apart _ _ lb rb hc
  have bd := apart _ _ lb rb hd
  have eq : ({r,T.h,a,b,c,d} : Finset Q) = univ := by
    apply eq_univ_of_forall
    intro z
    simp only [mem_insert,mem_singleton]
    by_cases leaf : T.Leaf z
    · obtain ⟨w,e⟩ := U.allIn S z
      rcases U.two w ((S.across e).mp leaf) with l|l
      · subst w
        exact .inr (.inr ((rcov z e.flip).imp id Or.inl))
      subst w
      exact .inr (.inr (.inr (.inr (hcov z e.flip))))
    exact (U.two z leaf).imp id Or.inl
  rw [←card_univ,←eq]
  simp [rh,ar,br,cr,dr,ah,bh,ch,dh,ab,ac,ad,bc,bd,cd]

theorem Duo.impossible (S : T.Stars) (U : T.Duo r) : False := by
  have k := U.six S
  rw [S.swap.card] at k
  have t : T.t = 4 := by omega
  have step : B.F T.h = T.e := by
    have eq := T.step (show 3 < T.t by omega)
    rwa [show 3+1 = T.t by omega] at eq
  have pr : B.F r = T.b := U.base.elim
    (fun e ↦ (congrArg B.F e).trans T.prev) (fun e ↦ (congrArg B.F e).trans T.coll)
  have be := T.unequal (S.swap.three S.size) (by decide : 0 < 3)
  have second := (U.initial S).next (by rw [pr,step]; exact be)
  rw [pr,step] at second
  exact S.swap.noOdd S.size (.inl rfl) second

theorem noSwap (T : B.Tail) (n : 5 ≤ Fintype.card Q) : T.Still := by
  by_contra bad
  have S : T.Stars := ⟨bad,n⟩
  exact S.duo.elim (fun U ↦ U.impossible S) (fun U ↦ U.impossible S)

theorem table (T : B.Tail) (n : 5 ≤ Fintype.card Q) : CernyTable B.u (B.F ∘ B.u) :=
  (T.noSwap n).table n

end Dial.Tail

/-- A two-key machine with a physical pair of maximal merging distance is the
Černý machine, with the two original letters possibly interchanged. -/
theorem binary_classification {δ : Bool → Q → Q} (n : 5 ≤ Fintype.card Q)
    (h : ExactPair δ x y ((Fintype.card Q).choose 2)) :
    ∃ s : Bool, CernyTable (δ s) (δ (!s)) := by
  obtain ⟨A,s,l,r,_⟩ := dial_of_pair (by omega) h
  obtain ⟨T⟩ := A.tail_exists (h.ne (Nat.choose_pos (by omega)))
  exact ⟨s,by rw [l,r]; exact T.table n⟩

#print axioms Dial.Tail.noSwap
#print axioms binary_classification

end Cerny206.Wide
