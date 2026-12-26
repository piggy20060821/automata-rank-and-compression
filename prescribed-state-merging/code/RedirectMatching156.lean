/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectDescent156
public import RedirectStep156

/-!
# From a forced drop of independence to simultaneous price descents
-/

@[expose] public section

noncomputable section

namespace Cerny156.Crossing

open Finset

open Cerny104 Cerny155.Redirect Cerny156.Redirect

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q} {X : Finset Q}
    {w : List A} {K U r j q g d t l : ℕ}

/-- A greedy induced submatching. Each chosen pair spends only the two
exceptional neighbourhoods of its endpoints. -/
theorem extract (hk : 0 < K)
    (low : ∀ x ∈ X, ∃ Bad : Finset Q, Bad.card ≤ K ∧ ∀ y ∈ X, y ∉ Bad → Apart δ U x y)
    (loss : ∀ Y ⊆ X, Free δ l (Y.image (run δ w)) → Y.card + j ≤ X.card)
    (pack : 2*K*r ≤ j) :
    ∃ P : Finset (Q × Q), P.card = r ∧
      (∀ p ∈ P, p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 ≠ p.2 ∧ ¬ Apart δ l (run δ w p.1) (run δ w p.2)) ∧
      ∀ p ∈ P, ∀ z ∈ P, p ≠ z → Apart δ U p.1 z.2 := by
  induction r generalizing X j with
  | zero => exact ⟨∅,by simp⟩
  | succ r ih =>
    rw [Nat.mul_succ] at pack
    have fail : ¬ Free δ l (X.image (run δ w)) := by
      intro a
      have := loss X Subset.rfl a
      omega
    unfold Free at fail
    push Not at fail
    obtain ⟨a,ma,b,mb,ne,c⟩ := fail
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ma
    obtain ⟨y,hy,rfl⟩ := mem_image.mp mb
    obtain ⟨B,s,p⟩ := low _ hx
    obtain ⟨D,u,q⟩ := low _ hy
    let Z := X \ (B ∪ D)
    have sub : Z ⊆ X := sdiff_subset
    have fst : ∀ z ∈ Z, Apart δ U x z := by
      intro z hz
      exact p z (sub hz) (fun m ↦ (mem_sdiff.mp hz).2 (mem_union_left _ m))
    have snd : ∀ z ∈ Z, Apart δ U y z := by
      intro z hz
      exact q z (sub hz) (fun m ↦ (mem_sdiff.mp hz).2 (mem_union_right _ m))
    have small : X.card ≤ Z.card + 2*K := by
      have bd := card_union_le B D
      have b := card_le_card_sdiff_add_card (s:=X) (t:=B ∪ D)
      change X.card ≤ Z.card + (B ∪ D).card at b
      omega
    have low' : ∀ x ∈ Z, ∃ Bad : Finset Q, Bad.card ≤ K ∧
        ∀ y ∈ Z, y ∉ Bad → Apart δ U x y := by
      intro z hz
      obtain ⟨A,b,h⟩ := low z (sub hz)
      exact ⟨A,b,fun y m ↦ h y (sub m)⟩
    have loss' : ∀ Y ⊆ Z, Free δ l (Y.image (run δ w)) → Y.card + (j-2*K) ≤ Z.card := by
      intro Y s f
      have := loss _ (s.trans sub) f
      omega
    obtain ⟨P,e,h,z⟩ := ih low' loss' (by omega)
    have fresh : (x,y) ∉ P := fun m ↦ (fst _ (h _ m).1).ne rfl
    refine ⟨insert (x,y) P, by rw [card_insert_of_notMem fresh,e],?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|m
      · exact ⟨hx,hy,fun g ↦ ne (congrArg (run δ w) g),c⟩
      · exact ⟨sub (h _ m).1,sub (h _ m).2.1,(h _ m).2.2⟩
    · intro a ha b hb n
      rcases mem_insert.mp ha with rfl|m <;> rcases mem_insert.mp hb with rfl|k
      · exact (n rfl).elim
      · exact fst _ (h _ k).2.1
      · exact (snd _ (h _ m).1).symm
      · exact z _ m _ k n

/-- A finite obstruction. Both the induced graph and its degree bound
are imposed only at the initial set X. -/
theorem no_many [Fintype Q] (hd : 0 < d) (hk : 0 < K)
    (big : cutoff d ≤ Fintype.card Q) (many : Fintype.card Q ≤ q*d)
    (old : Free δ t X)
    (low : ∀ x ∈ X, ∃ Bad : Finset Q, Bad.card ≤ K ∧ ∀ y ∈ X, y ∉ Bad → Apart δ U x y)
    (limit : t+w.length ≤ U)
    (loss : ∀ Y ⊆ X, Free δ l (Y.image (run δ w)) → Y.card + j ≤ X.card)
    (pack : 2*K*r ≤ j) (cost : Fintype.card Q*q + g + l ≤ t)
    (bill : (w.length+1)*q ≤ r*g) : False := by
  obtain ⟨P,e,h,c⟩ := extract hk low loss pack
  exact no_descent (X:=P) hd big many
    (fun _ m ↦ old _ (h _ m).1 _ (h _ m).2.1 (h _ m).2.2.1)
    (fun _ m ↦ (h _ m).2.2.2) c limit cost (by rwa [e])

#print axioms extract
#print axioms no_many

end Cerny156.Crossing
