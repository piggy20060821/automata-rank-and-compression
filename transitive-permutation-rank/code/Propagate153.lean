/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Moving153

/-!
# Extending a committed assignment up to and including the first bad cut
-/

@[expose] public section

noncomputable section

namespace Cerny153

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny152

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}
    {p : ℕ → ℕ} {i : ℕ}
    {Z : Q → Finset Q} {ℋ : Finset Q → Prop} {Dct : Finset (Finset Q)}
    {g : Q → Q} {w₀ : List A} {a₀ b₀ e l c : ℕ}
    {Exc : (Q → Q) → Finset Q} {A₀ : Finset ℕ}


theorem advance (guide : Guide δ S R Z l H G Dct Exc)
    (p : l ≤ h) (u : h+1 ≤ H) (f : Flat δ S Dct h)
    (game : Game (Seen δ S H) 𝒢) (r : 𝒢 (1+G) Y) (sub : Y ⊆ R)
    (ok : SoundAt δ S R Z g h)
    (old : ∀ ⦃T⦄, Old δ S R g h T → Live (Seen δ S H) Y T)
    (fund : ∀ ⦃T⦄, Old δ S R g h T → ¬Original δ S R H T →
      ∀ x ∈ T, Fixed (Seen δ S H) Y x)
    (c : Seen δ S (h+1) C) :
    Live (Seen δ S H) Y (traceSet R g C) := by
  apply live_iff.mpr
  intro bad
  have cost := Nat.add_le_add_left (guide.few g) 1
  obtain ⟨Y',a,t,m⟩ := game.fix_all (game.down cost r)
  have prev : ∀ ⦃V⦄, Seen δ S h V → Live (Seen δ S H) Y' (traceSet R g V) := by
    intro V d
    have s : Old δ S R g h (traceSet R g V) := ⟨V,d,rfl⟩
    by_cases o : Original δ S R H (traceSet R g V)
    · obtain ⟨B,j,e⟩ := o
      rw [e]
      exact original_live game (k:=0) a (t.trans sub) j
    exact (old s).down (fund s o) t (game.hits a)
  have z := interpolate guide p (by omega) f ok (t.trans sub) m prev c
  exact live_iff.mp z (bad.down t (game.hits a))

theorem propagate (guide : Guide δ S R Z l H G Dct Exc)
    (p : l ≤ h) (u : h+1 ≤ H) (f : Flat δ S Dct h)
    (prev : Before δ S R Z w q (h+1)) (wq : q ≤ w.length)
    (game : Game (Seen δ S H) 𝒢) (r : 𝒢 (1+G) Y) (sub : Y ⊆ R)
    (pay : ∀ x ∈ billAt δ S R H w Exc h, Fixed (Seen δ S H) Y x)
    (iq : i ≤ q) (c : Old δ S R (along δ w i) (h+1) X) :
    Live (Seen δ S H) Y X := by
  induction i generalizing X with
  | zero =>
    obtain ⟨C,d,rfl⟩ := c.zero u
    exact original_live game (k:=0) (game.down (by omega) r) sub d
  | succ i ih =>
    obtain ⟨C,d,rfl⟩ := c
    have iw : i < w.length := by omega
    have b : i < q := by omega
    refine advance guide p u f game r sub (shorter_position (prev _ b) iw) ?_ ?_ d
    · exact fun _ a ↦ ih (by omega) (a.left iw)
    exact fun _ a ↦ funded guide p u f prev wq pay b (a.left iw)

theorem at_cut (guide : Guide δ S R Z l H G Dct Exc)
    (p : l ≤ h) (u : h+1 ≤ H) (f : Flat δ S Dct h)
    (prev : Before δ S R Z w q (h+1)) (wq : q ≤ w.length)
    (start : Starts (Seen δ S H) 𝒢 R Z k K)
    (budget : 1+G+(billAt δ S R H w Exc h).card ≤ k) :
    SoundAt δ S R Z (along δ w q) (h+1) := by
  intro C c
  by_contra no
  obtain ⟨X,j,a,m⟩ := start.fail traceSet_sub no
  have g := start.game
  obtain ⟨Y,d,t,b⟩ := g.fix_all (g.down budget j)
  have u' := propagate guide p u f prev wq g d (t.trans a) b le_rfl ⟨C,c,rfl⟩
  exact live_iff.mp u' (m.down t (g.hits d))

#print axioms at_cut


theorem along_all (guide : Guide δ S R Z l H G Dct Exc)
    (p : l ≤ h) (u : h+1 ≤ H) (f : Flat δ S Dct h)
    (start : Starts (Seen δ S H) 𝒢 R Z k K)
    (budget : 1+G+(billAt δ S R H w Exc h).card ≤ k)
    (iw : i ≤ w.length) :
    SoundAt δ S R Z (along δ w i) (h+1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    exact at_cut guide p u f (fun j e ↦ ih j e (by omega)) iw start budget

/-- Arbitrary transformations, arbitrary alphabet. All costs are finite. -/
theorem transfer (start : Starts (Seen δ S H) 𝒢 R Z k K)
    (cover : Covered δ S l) (many : Fintype.card Q ≤ m*e)
    (time : l + expense (Fintype.card Q) m K + (t+1) ≤ H)
    (count : w.length * (e*K*K) ≤ (t+1)*j)
    (budget : 1 + e*K*K + j ≤ k) :
    Ok R Z (R ∩ inv δ S w) := by
  obtain ⟨Dct,c,Exc,g⟩ := guide_exists start.small cover many H
  obtain ⟨h,b,y,f,r⟩ := good_depth g (m:=t) (by omega) count
  have a := along_all g b y f start (w:=w) (by omega) (Nat.le_refl w.length)
  have s : Seen δ S (h+1) S := ⟨[],Nat.zero_le _,(inv_nil ..).symm⟩
  have z := a s
  have eq : traceSet R (along δ w w.length) S = R ∩ inv δ S w := by
    ext x
    simp only [mem_traceSet,along,List.take_length,mem_inter,Cerny149.mem_inv]
  rwa [eq] at z

#print axioms transfer

end Cerny153
