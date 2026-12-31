/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import QuietSet177

/-!
# Detection of every occupied fibre missed by a given prefix
-/

@[expose] public section

noncomputable section

namespace Cerny177

open Finset Cerny104 Cerny105 Cerny123 Cerny149 Cerny174.Events Cerny175.Grid Cerny176.Design
open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D : ℝ} {f g : Q → ℝ}

namespace Quiet

open Cerny177.Waves Cerny110 Cerny124

/-- An inequality for every nonempty reading made empty by the given prefix.
The arbitrary vector f need not be integral or concentrated on an image. -/
def Detect (H : ℕ) (T : ℝ) (δ : A → Q → Q) (z : List A) :=
  ∀ {v : List A} {y : Q} {f : Q → ℝ} {β ε x : ℝ},
    0 ≤ f → 0 ≤ β → β*Fintype.card Q ≤ mass f → 0 < ε →
    y ∈ out δ v → y ∉ out δ (z++v) →
    Silent δ v y f x (1-1/(2*H*Fintype.card Q:ℝ)) ε →
    β^2 ≤ T*(Fintype.card Q:ℝ)*ε^2

variable {l H : ℕ} {T : ℝ}

theorem Sample.conflict (h : Sample l H B δ z) (np : 0 < Fintype.card Q)
    (dt : Detect H T δ z) (pos : 0 < T) (low : T*B ≤ (1/(2*l:ℝ))^2) : False := by
  obtain ⟨f,v,e,Y,nn,mf,ep,pr,cy,sy⟩ := h
  obtain ⟨y,my⟩ := card_pos.mp (show 0 < Y.card from
    Nat.pos_of_mul_pos_left (np.trans_le cy))
  obtain ⟨on,off,s⟩ := sy y my
  have h1 := dt nn (by positivity) mf ep on off s
  rw [mul_assoc] at h1
  exact (h1.trans_lt (mul_lt_mul_of_pos_left pr pos)).not_ge low

/-- Separation need only hold for fibres a prefix truly deletes. The word,
exposed pair, letter, periods and separating tail may depend on the fibre. -/
def Observable (H : ℕ) (δ : A → Q → Q) (z : List A) :=
  ∀ (v : List A) (y : Q), y ∈ out δ v → y ∉ out δ (z++v) →
    ∃ (w : List A) (b : A) (P : Finset ℕ) (i j : Q),
      Cerny125.Gate δ w b P i j ∧
      2*(∑ d ∈ P,d) + 2*Fintype.card Q + w.length ≤ H*Fintype.card Q ∧
      ∃ t, ¬ (run δ (t++v) i = y ↔ run δ (t++v) j = y)

theorem Observable.lower (h : Observable H δ z) (hp : 1 ≤ H)
    (sc : TransitiveAction δ) (np : 0 < Fintype.card Q) :
    Detect H (32*H) δ z := by
  intro v y f β ε x nn bp mb _ on off quiet
  obtain ⟨w,b,P,i,j,g,limit,split⟩ := h v y on off
  obtain ⟨l,u⟩ := good_discount np hp
  obtain ⟨x,_,hx⟩ := mem_go.mp on
  exact rational_price np hp limit
    (gate_dist g sc nn bp mb quiet l u ⟨x,hx⟩ split)

theorem connected {b : A} {P : Finset ℕ} {i j : Q} (g : Cerny125.Gate δ w b P i j)
    (edge : Links δ i j)
    (limit : 2*(∑ d ∈ P,d) + 2*Fintype.card Q + w.length ≤ H*Fintype.card Q)
    (z : List A) : Observable H δ z := by
  intro v y on off
  refine ⟨w,b,P,i,j,g,limit,?_⟩
  obtain ⟨x,_,hx⟩ := mem_go.mp on
  have e : run δ v (run δ z x) ≠ y := by
    intro m
    apply off
    exact mem_go.mpr ⟨x,mem_univ _,by rwa [run_cat]⟩
  obtain ⟨t,ht⟩ := edge (fun a ↦ run δ v a = y) ⟨x,hx⟩ ⟨_,e⟩
  exact ⟨t,by rwa [run_cat]⟩

#print axioms Observable.lower
#print axioms connected

end Quiet

end Cerny177
