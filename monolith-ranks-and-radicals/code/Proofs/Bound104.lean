/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Payment104

/-!
# A triangular bound for every physical target rank under the set-family hypothesis
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset

variable {Q A : Type*} [DecidableEq Q] [Fintype Q] {δ : A → Q → Q}

theorem rk_pos [Nonempty Q] (δ : A → Q → Q) (w : List A) :
    0 < rk δ w := (univ_nonempty.image _).card_pos

theorem rk_one (δ : A → Q → Q) (w : List A) (h : rk δ w ≤ 1) :
    ∀ x y, run δ w x = run δ w y := by
  intro x y
  exact card_le_one.mp h _ (mem_image_of_mem _ (mem_univ x)) _ (mem_image_of_mem _ (mem_univ y))

/-- The first parameter is the number of physical states, the second is the minimum
size above one allowed by the family, and the third is the requested defect. -/
def allowance (n h k : ℕ) := min ((n-1)/(h-1)) ((k + (h-2))/(h-1))

theorem enough (k : ℕ) {h : ℕ} (hh : 3 ≤ h) :
    k ≤ ((k + (h-2))/(h-1)) * (h-1) := by
  have lh : 0 < h-1 := by omega
  have e := (Nat.div_le_iff_le_mul lh).mp (le_refl ((k + (h-2))/(h-1)))
  omega

theorem allowance_le (n k : ℕ) {h : ℕ} (hh : 3 ≤ h) : allowance n h k ≤ k := by
  apply (min_le_right _ _).trans
  rw [Nat.div_le_iff_le_mul (by omega : 0 < h-1)]
  have t := Nat.mul_le_mul_left k (show 1 ≤ h-1 by omega)
  rw [Nat.mul_one] at t
  omega

theorem tri_square (k : ℕ) : tri k ≤ k * k := by
  have q := tri_twice k
  rw [Nat.mul_succ] at q
  have b : k ≤ k*k := by
    cases k with
    | zero => exact Nat.zero_le _
    | succ k => rw [Nat.mul_succ]; omega
  omega

namespace Family

variable {F : Family Q} {h : ℕ}

theorem stages (cl : F.Stable δ) (sync : Sync δ) (gap : F.Gap h)
    (hh : 3 ≤ h) (t s : ℕ) :
    ∃ (w : List A) (j : ℕ), j ≤ t ∧ w.length ≤ tri j ∧
      ((F.Paid δ s w ∧ F.level s + j*(h-1) ≤ Fintype.card Q) ∨
       (j = t ∧ rk δ w + t*(h-1) ≤ Fintype.card Q)) := by
  induction s with
  | zero => exact ⟨[],0,Nat.zero_le _,le_rfl,Or.inl ⟨Paid.base _ _,by simp⟩⟩
  | succ s ih =>
    obtain ⟨u,j,price,len,case⟩ := ih
    rcases case with ⟨paid,resources⟩|done
    · by_cases room : j+(F.sites h s).card ≤ t
      · obtain ⟨w,hw,q⟩ := step paid cl sync gap hh
        have prev := F.level_cost s hh
        refine ⟨w,_,room,?_,Or.inl ⟨q,?_⟩⟩
        · exact (hw.trans (Nat.add_le_add_right len _)).trans (tri_add _ _)
        rw [Nat.add_mul]
        omega
      obtain ⟨v,hv,liveV⟩ := purchase cl sync hh (s := s) (t-j) (by omega)
      have stop := paid.partial cl gap hh liveV
      have b := tri_add (t-j) j
      rw [Nat.sub_add_cancel price] at b
      have e : t*(h-1) = (t-j)*(h-1) + j*(h-1) := by
        rw [← Nat.add_mul,Nat.sub_add_cancel price]
      exact ⟨v++u,t,le_rfl,by rw [List.length_append]; omega,
        Or.inr ⟨rfl,by rw [e]; omega⟩⟩
    exact ⟨u,j,price,len,Or.inr done⟩

/-- Each bound counts letters on the original state set. The intermediate goal is
rank AT MOST n-k. Skipping a requested rank is allowed. -/
theorem rank_triangle [Nonempty Q] (cl : F.Stable δ) (sync : Sync δ)
    (gap : F.Gap h) (hh : 3 ≤ h) (k : ℕ) (hk : k < Fintype.card Q) :
    ∃ w : List A, w.length ≤ tri (allowance (Fintype.card Q) h k) ∧
      rk δ w + k ≤ Fintype.card Q := by
  let t := (k + (h-2))/(h-1)
  obtain ⟨w,j,hj,hw,z⟩ := stages cl sync gap hh t (Fintype.card Q + 1)
  have a : rk δ w + j*(h-1) ≤ Fintype.card Q ∧ rk δ w + k ≤ Fintype.card Q := by
    rcases z with ⟨p,b⟩|⟨e,early⟩
    · have v := p.size
      have top := F.level_one
      omega
    have lim : k ≤ t*(h-1) := enough k hh
    rw [e]
    omega
  have fin : j ≤ (Fintype.card Q - 1)/(h-1) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < h-1)]
    have pos := rk_pos δ w
    omega
  exact ⟨w,hw.trans (tri_mono (le_min fin hj)),a.2⟩

theorem reset_triangle [Nonempty Q] (cl : F.Stable δ) (sync : Sync δ)
    (gap : F.Gap h) (hh : 3 ≤ h) :
    ∃ w : List A, w.length ≤ tri ((Fintype.card Q - 1)/(h-1)) ∧
      ∀ x y, run δ w x = run δ w y := by
  have n : 0 < Fintype.card Q := Fintype.card_pos
  obtain ⟨w,p,b⟩ := rank_triangle cl sync gap hh (Fintype.card Q - 1) (by omega)
  exact ⟨w,p.trans (tri_mono (min_le_left _ _)),rk_one _ _ (by omega)⟩

theorem rank_square [Nonempty Q] (cl : F.Stable δ) (sync : Sync δ)
    (gap : F.Gap h) (hh : 3 ≤ h) (k : ℕ) (hk : k < Fintype.card Q) :
    ∃ w : List A, w.length ≤ k^2 ∧ rk δ w ≤ Fintype.card Q - k := by
  obtain ⟨w,p,b⟩ := rank_triangle cl sync gap hh k hk
  rw [sq]
  exact ⟨w,p.trans ((tri_mono (allowance_le _ _ hh)).trans (tri_square k)),by omega⟩

end Family

#print axioms Family.rank_triangle
#print axioms Family.reset_triangle
#print axioms Family.rank_square

end Cerny104

