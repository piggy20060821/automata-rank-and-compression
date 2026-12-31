/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkCalibration179

/-!
# A single finite paid menu covers every terminal and every test column
-/

@[expose] public section

noncomputable section

namespace Cerny179.Mark

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x d b r g₀ a k κ s B D E L M V γ ε τ ρ : ℝ} {j n l m H : ℕ}

variable {μ η G : Law A}

theorem certify (δ : A → Q → Q) (P : Finset Q) (h : Prob μ)
    (np : 0 < (Fintype.card Q:ℝ)) (rp : 0 < ρ) (lp : 0 ≤ L)
    (ne : S.Nonempty) (lim : ∀ a ∈ S, (a.length:ℝ) ≤ L) :
    ∃ η, Cert δ P μ η S L ρ := by
  obtain ⟨q,hq⟩ := scalar_plan δ S (raw δ P μ) (fun a ↦ raw δ P (post μ a))
    (Nat.cast_pos.mp np)
  obtain ⟨r,hr⟩ := scalar_plan δ S (held δ P μ) (fun a ↦ held δ P (post μ a))
    (Nat.cast_pos.mp np)
  obtain ⟨U,π,j⟩ := joint δ P h ne rp
  let W := fun i : S ↦ i.val
  let A₁ := batch q W
  let A₂ := batch r W
  let A₃ := reference U
  let A₄ := batch π firstWord
  let A₅ := batch π (fun i ↦ U (mark i))
  let η := A₁+A₂+A₃+A₄+A₅
  have b₁ : Bounded A₁ L 1 := bounded_batch hq.nn hq.tot (fun i ↦ lim _ i.property) lp
  have b₂ : Bounded A₂ L 1 := bounded_batch hr.nn hr.tot (fun i ↦ lim _ i.property) lp
  have b₃ : Bounded A₃ L 1 := ref_bounded np (fun x ↦ lim _ (j.mem x)) lp
  have b₄ : Bounded A₄ L 1 :=
    bounded_batch j.nn j.tot (fun i ↦ lim _ i.val.1.property) lp
  have b₅ : Bounded A₅ L 1 :=
    bounded_batch j.nn j.tot (fun i ↦ lim _ (j.mem (mark i))) lp
  have bd : Bounded η L 5 := by
    have p := (((b₁.add b₂).add b₃).add b₄).add b₅
    norm_num at p
    exact p
  refine ⟨η,bd,?_⟩
  intro v y G σ τ ε e k scale gen initial center cheap
  let B := fun a ↦ bill δ P G (post μ a) v y σ τ
  let c := bill δ P G μ v y σ τ
  have bn (a : List A) : 0 ≤ B a := bill_nn δ P gen (h.gen.post a) v y scale.sp scale.tp
  have cn : 0 ≤ c := bill_nn δ P gen h.gen v y scale.sp scale.tp
  obtain ⟨u₁,u₂,u₃,u₄⟩ := combined5 B b₁.gen b₂.gen b₃.gen b₄.gen b₅.gen bn
  have p₁ : c + A₁ B < k := (add_le_add_right u₁ _).trans_lt cheap
  have p₂ : c + A₂ B < k := (add_le_add_right u₂ _).trans_lt cheap
  have low : η B < k := (le_add_of_nonneg_left cn).trans_lt cheap
  have p₃ : A₃ B < k := u₃.trans_lt low
  have p₄ : marked U π B < k := u₄.trans_lt low
  have wc (a : List A) := bill_error δ P gen (h.gen.post a) v y scale.sp scale.tp
  have cc := bill_error δ P gen h.gen v y scale.sp scale.tp
  have ell : e ≤ σ := by linarith only [scale.sp,scale.small,scale.range]
  have raw_ok := hq.oscillates scale.sp scale.ep ell scale.scalar
    (center.raw.trans scale.range) cc.2.1 (fun a ↦ (wc a).2.1) p₁
  have held_ok := hr.oscillates scale.sp scale.ep ell scale.scalar
    (center.held.trans scale.range) cc.2.2 (fun a ↦ (wc a).2.2) p₂
  have el := (scale.ep.trans_le scale.small).le
  have wide : ε ≤ ρ^2/8 := by linarith only [scale.ready]
  have ref_all := ref_screen np h gen scale.sp scale.tp (center.miss.trans wide)
    (el.trans wide) scale.ref p₃
  have ref_ok (x : Q) : misses δ P (post μ (U x)) v y ≤ ρ^2/4 := by
    linarith only [ref_all x]
  have near {x b : ℝ} (u : |x-b| ≤ e) (w : |b| ≤ ε) : |x| ≤ 2*ε := by
    linarith only [abs_sub_abs_le_abs_sub x b,u,w,scale.small]
  have miss_ok := j.screen h gen scale.sp scale.tp scale.cap scale.dose scale.ready el
    scale.low scale.affine center.miss
    (fun a m ↦ near (raw_ok a m) initial.raw)
    (fun a m ↦ near (held_ok a m) initial.held) ref_ok p₄
  exact fun a m ↦ ⟨raw_ok a m,held_ok a m,miss_ok a m⟩

#print axioms certify

end Cerny179.Mark
