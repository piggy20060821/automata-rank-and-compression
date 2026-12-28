/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Distinct189

/-!
# Distinct images or zero for all smallest signed relations in a menu
-/

@[expose] public section

noncomputable section

namespace Cerny189.Small

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Cerny189.Follow Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}
    {G S P E X : Finset Q} {x y b : Q} {m s j q a c : ℕ} {p : List A}
    {I : Type*} [DecidableEq I] {J : Finset I} {g : I → Q → ℝ} {f : Q → ℝ}


def fee (q e h k c m lost : ℕ) := (q+1)^(m-1) * rate q e h k c lost

/-- All smallest witnesses through the retained point obey this alternative for every
return in U. For non-returns, silence is still preserved. -/
theorem alternatives (lib : Library δ z B h k e L) (mv : menu B h U)
    (sz : Cap δ R z ((k+1)*B) q c) (sub : G ⊆ R) (ok : thin δ z L G q) (m : ℕ) :
    ∃ X ⊆ G, X.card ≤ fee q e h k c m (R \ (G \ live δ z L G (m-1))).card ∧
      ∀ x ∈ live δ z L G m \ live δ z L G (m-1), x ∉ X →
      ∀ f, silent δ z L [] f → x ∈ bearing f → bearing f ⊆ G →
      (bearing f).card ≤ m →
      ∀ u ∈ U, silent δ z L [] (act δ u f) ∧
      (go δ R u ⊆ R →
        act δ u f = 0 ∨
          (Set.InjOn (run δ u) (bearing f) ∧
           bearing (act δ u f) = go δ (bearing f) u ∧
           (bearing (act δ u f)).card = m ∧
           bearing (act δ u f) ⊆ live δ z L G m \ live δ z L G (m-1))) := by
  let P := G \ live δ z L G (m-1)
  obtain ⟨E,cost,b⟩ := route lib mv sz sub P
  obtain ⟨X,_,xg,size,protect⟩ := ok.shell b.domain m
  refine ⟨X,xg,size.trans (Nat.mul_le_mul_left _ cost),?_⟩
  intro x hx xe f quiet fx small width u hu
  obtain ⟨t,to',xt,d⟩ := protect f small quiet width x fx xe
  have ts := d.trans sdiff_subset
  have num := full to' (ts.trans small) ((card_le_card ts).trans width) xt (mem_sdiff.mp hx).2
  have eq : bearing t = bearing f := eq_of_subset_of_card_le ts (width.trans num.ge)
  rw [eq] at d
  have supp : bearing f ⊆ G \ E :=
    fun _ m ↦ mem_sdiff.mpr ⟨small m,(mem_sdiff.mp (d m)).2⟩
  have a := b.send f supp quiet _ hu
  exact ⟨a,fun back ↦ full_push a (b.push supp hu back) width⟩

theorem escape (lib : Library δ z B h k e L) (ph : 1 ≤ h)
    (sz : Cap δ R z ((k+1)*B) q c) (sub : G ⊆ R) (ok : thin δ z L G q)
    (cost : u.length ≤ B) (back : go δ R u ⊆ R)
    (loss : R.card ≤ (go δ R u).card + s) (m : ℕ) :
    (sources δ (live δ z L G m) u (R \ live δ z L G m)).card ≤
      fee q e h k c m (R \ G).card + 2*s := by
  have mv : menu B h {u} := ⟨by simpa,by simpa⟩
  obtain ⟨E,pay,b⟩ := route lib mv sz sub G
  obtain ⟨X,_,_,size,protect⟩ := ok.shell b.domain m
  let Y := R.filter fun x ↦ ¬single δ R u x
  have bound : X.card ≤ fee q e h k c m (R \ G).card := size.trans (Nat.mul_le_mul_left _ pay)
  refine le_trans (card_le_card (show _ ⊆ X ∪ Y from ?_))
    ((card_union_le ..).trans (Nat.add_le_add bound (crowded loss)))
  intro x hx
  obtain ⟨xm,h⟩ := mem_sources.mp hx
  by_cases exc : x ∈ X
  · exact mem_union_left _ exc
  obtain ⟨xg,f,quiet,fx,small,num⟩ := mem_filter.mp xm
  refine mem_union_right _ (mem_filter.mpr ⟨sub xg,?_⟩)
  intro one
  obtain ⟨t,to',xt,d⟩ := protect f small quiet num x fx exc
  have st : bearing t ⊆ G \ E :=
    fun _ m ↦ mem_sdiff.mpr ⟨small (mem_sdiff.mp (d m)).1,(mem_sdiff.mp (d m)).2⟩
  have tsub := d.trans sdiff_subset
  have mem := single_push one ((tsub.trans small).trans sub) xt
  have img := b.push st (mem_singleton_self _) back
  have count := (card_le_card (act_sub δ u t)).trans ((go_le ..).trans
    ((card_le_card tsub).trans num))
  exact (mem_sdiff.mp h).2 (mem_filter.mpr
    ⟨img mem,_,b.send t st to' _ (mem_singleton_self _),mem,img,count⟩)

end Cerny189.Small
