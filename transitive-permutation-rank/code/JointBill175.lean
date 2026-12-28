/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Watch175

/-!
# Only the smaller side of a split pays a proportional error
-/

@[expose] public section

noncomputable section

namespace Cerny175.Requests

open Finset Cerny104 Cerny105 Cerny110 Cerny171 Cerny173
open scoped Classical

universe uQ uI
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S P B Z : Finset Q} {u v w : List A} {q x y : Q}
    {s t a b c d p h σ θ ε : ℝ} {k j n J D r : ℕ}
    {I : Type uI} [Fintype I] {L : I → List A → Prop} {F G C : Finset I}

omit [Fintype I] in
theorem Quote.split_bill (hf : Quote L s c F) (hL : Local L D)
    (up : ∀ B, fee L B ≤ (1+ε)*c*(t + #B)) (B : Finset I) :
    ∃ w, Solves L B w ∧ (w.length : ℝ) = fee L B ∧
      ∀ (u : List A) G, Suffices L F (u ++ w) G →
        c * ((#F : ℝ) - #B - #G) ≤
          u.length + ε*c*min (#B : ℝ) #G + (1+ε)*c*t := by
  obtain ⟨w,hw,he⟩ := hL.find B
  refine ⟨w,hw,he,fun u G test ↦ ?_⟩
  have spent := test.charge hL
  rw [List.length_append,Nat.cast_add,he] at spent
  rcases le_total (#B : ℝ) (#G : ℝ) with le|le
  · rw [min_eq_left le]
    linarith only [spent,hf.tight,hf.bound G,up B]
  · rw [min_eq_right le]
    linarith only [spent,hf.tight,hf.bound B,up G]

/-- Drop finished requests, then identify repeated residual requests. -/
def rest (δ : A → Q → Q) (r : ℕ) (F : Finset (Finset Q)) (u : List A) :
    Finset (Finset Q) :=
  (F.filter fun X ↦ ¬ Watch δ r X u).image fun X ↦ go δ X u

omit [Fintype Q] in
theorem rest_suffices (δ : A → Q → Q) (r : ℕ) (F : Finset (Finset Q)) (u : List A) :
    Suffices (Watch δ r) F u (rest δ r F u) := by
  intro v h X hx sm
  rw [go_append]
  by_cases done : Watch δ r X u
  · exact (go_le ..).trans (done sm)
  have mem : go δ X u ∈ rest δ r F u :=
    mem_image.mpr ⟨X,mem_filter.mpr ⟨hx,done⟩,rfl⟩
  exact h _ mem ((go_le ..).trans sm)

omit [Fintype Q] in
theorem rest_after {H M : Finset (Finset Q)} (sub : M ⊆ H)
    (done : Solves (Watch δ r) M w) :
    #(rest δ r H w) ≤ #H - #M := by
  have h : (H.filter fun X ↦ ¬ Watch δ r X w) ⊆ H \ M := by
    intro X hx
    obtain ⟨inH,out⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨inH,fun hm ↦ out (done X hm)⟩
  exact card_image_le.trans ((card_le_card h).trans (card_sdiff_of_subset sub).le)

omit [Fintype Q] in
theorem exact_size {H : Finset (Finset Q)} (hard : Hard (Watch δ r) H c)
    (pc : 0 < c) (hx : X ∈ H) : #X = r+1 := by
  by_contra bad
  have done : Solves (Watch δ r) {X} [] := by
    intro B hb hB
    obtain rfl := mem_singleton.mp hb
    rw [go_nil]
    omega
  have sub : ({X} : Finset (Finset Q)) ⊆ H := singleton_subset_iff.mpr hx
  have low := hard.no_free pc (rest_suffices δ r H [])
  have neg := low.trans (rest_after sub done)
  rw [card_singleton] at neg
  have pos := card_pos.mpr ⟨X,hx⟩
  omega

theorem rank_split {H : Finset (Finset Q)}
    (possible : ∃ w, #(out δ w) ≤ r) (hH : Quote (Watch δ r) s c H)
    (up : ∀ B, fee (Watch δ r) B ≤ (1+ε)*c*(t+#B)) (M : Finset (Finset Q))
    (sub : M ⊆ H) :
    ∃ w, Solves (Watch δ r) M w ∧ (w.length : ℝ) = fee (Watch δ r) M ∧
      #(rest δ r H w) ≤ #H - #M ∧
      ∀ (u : List A) G, Suffices (Watch δ r) H (u ++ w) G →
        c * ((#H : ℝ) - #M - #G) ≤
          u.length + ε*c*min (#M : ℝ) #G + (1+ε)*c*t := by
  obtain ⟨w,hw,he,h⟩ := hH.split_bill (watch_local possible) up M
  exact ⟨w,hw,he,rest_after sub hw,h⟩

#print axioms Quote.split_bill
#print axioms exact_size
#print axioms rank_split

end Cerny175.Requests
