import Lex.CorporationsII
import Lex.Litigation
import Lex.Courts
import Lex.SharesGain

open Finset Filter

namespace Lex.CorporationsIII

open Contract (Waste Alloc gated Sorting)
open CorporationsII (Menu)

section CareClean

def mgrGain (α κ E Lx : ℝ) : ℝ := α * E - κ * Lx

theorem bjr_aligned {α : ℝ} (hα : 0 < α) (E Lx : ℝ) : 0 < mgrGain α 0 E Lx ↔ 0 < E := by
  unfold mgrGain
  rw [zero_mul, sub_zero]
  constructor
  · intro h
    by_contra hE
    rw [not_lt] at hE
    nlinarith
  · intro h
    positivity

theorem liability_overcautious {α κ Lx : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hL : 0 < Lx) :
    ∃ E, 0 < E ∧ mgrGain α κ E Lx < 0 := by
  refine ⟨κ * Lx / (2 * α), by positivity, ?_⟩
  have h : α * (κ * Lx / (2 * α)) = κ * Lx / 2 := by
    field_simp
  unfold mgrGain
  rw [h]
  nlinarith [mul_pos hκ hL]

theorem care_aligned_iff {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) :
    (∀ E Lx, 0 ≤ Lx → (0 < mgrGain α κ E Lx ↔ 0 < E)) ↔ κ = 0 := by
  constructor
  · intro h
    by_contra hne
    have hκp : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hne)
    obtain ⟨E, hE, hg⟩ := liability_overcautious hα hκp one_pos
    exact absurd ((h E 1 zero_le_one).2 hE) (not_lt.2 hg.le)
  · rintro rfl E Lx _
    exact bjr_aligned hα E Lx

def reviewGain (e r e' : ℝ) : ℝ := e * r - (1 - e) * e'

theorem reviewGain_eq_errAfter (e r e' : ℝ) : reviewGain e r e' = e - Courts.errAfter e r e' 1 := by
  simp only [reviewGain, Courts.errAfter]
  ring

theorem reviewGain_pos_iff {e r e' : ℝ} : 0 < reviewGain e r e' ↔ (1 - e) * e' < e * r := sub_pos

theorem process_review_gain {e r : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r) : 0 ≤ reviewGain e r 0 := by
  unfold reviewGain
  rw [mul_zero, sub_zero]
  exact mul_nonneg he hr

theorem hindsight_review_harms {e r e' : ℝ} (h : e * r < (1 - e) * e') : reviewGain e r e' < 0 := by
  unfold reviewGain
  linarith

def conflictGain (α b E : ℝ) : ℝ := α * E + b

theorem conflicted_approves_loss {α b : ℝ} (hα : 0 < α) (hb : 0 < b) : ∃ E, E < 0 ∧ 0 < conflictGain α b E := by
  have hpos : 0 < b / (2 * α) := by positivity
  refine ⟨-(b / (2 * α)), by linarith, ?_⟩
  have h : α * (-(b / (2 * α))) = -(b / 2) := by
    field_simp
  unfold conflictGain
  rw [h]
  linarith

theorem conflict_aligned_iff {α b : ℝ} (hα : 0 < α) (hb : 0 ≤ b) :
    (∀ E, 0 < conflictGain α b E ↔ 0 < E) ↔ b = 0 := by
  constructor
  · intro h
    by_contra hne
    have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hne)
    obtain ⟨E, hE, hg⟩ := conflicted_approves_loss hα hbp
    exact absurd ((h E).1 hg) (not_lt.2 hE.le)
  · rintro rfl E
    unfold conflictGain
    rw [add_zero]
    constructor
    · intro h
      by_contra hE
      rw [not_lt] at hE
      nlinarith
    · intro h
      positivity

theorem insured_diversion_iff {g q f ι D : ℝ} (hD : 0 < D) :
    (∀ d, 0 ≤ d → d ≤ D → Corporations.divert g (q * (1 - ι)) f d ≤ Corporations.divert g (q * (1 - ι)) f 0) ↔
      g ≤ q * (1 - ι) * (1 + f) :=
  Corporations.divert_deterred_iff hD

theorem fully_insured_undeterred {g q f D : ℝ} (hg : 0 < g) (hD : 0 < D) :
    ¬ ∀ d, 0 ≤ d → d ≤ D → Corporations.divert g (q * (1 - 1)) f d ≤ Corporations.divert g (q * (1 - 1)) f 0 := by
  rw [insured_diversion_iff hD]
  simp only [sub_self, mul_zero, zero_mul]
  linarith

end CareClean

section CareVeil

variable {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ} {go : C.State → ι → Prop}

theorem outcomeLiability_not_justified_of_sharesGain {G : Finset W.Being} {lX lE : C.Law} {ι : Type*}
    {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {go : C.State → ι → Prop}
    (hX : Contract.Alloc C G lX I base v go) (hE : Contract.Alloc C G lE I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ go s i ∧ 0 < v s i) (hS : Contract.SharesGain C G lX lE) : ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact Contract.Alloc.not_justified_of_sharesGain hX hE hout ⟨s, i, hi, Or.inr ⟨h1, h2⟩⟩ hS

theorem outcomeLiability_not_justified (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v fun s i => 0 < v s i) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ go s i ∧ 0 < v s i) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  refine outcomeLiability_not_justified_of_sharesGain hX hE hout herr (hT.sharesGain hf ?_)
  obtain ⟨s, i, hi, h⟩ := herr
  exact (Alloc.waste hX hE hout ⟨s, i, hi, Or.inr h⟩).le

theorem outcomeLiability_not_superior (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v fun s i => 0 < v s i) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hgo : ∀ s, ∀ i ∈ I, go s i → 0 < v s i) (herr : ∃ s, ∃ i ∈ I, ¬ go s i ∧ 0 < v s i) {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) : ¬ C.Superior lX lE := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact Alloc.not_superior_of hX hE hout (fun s i hi h1 h2 => absurd (hgo s i hi h1) h2)
    (fun s i _ h _ => h.le) ⟨s, i, hi, Or.inr ⟨h2, h1, h2⟩⟩ hch

theorem deferConflicted_not_justified_of_sharesGain (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v fun s i => 0 < v s i) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, go s i ∧ v s i < 0) (hS : Contract.SharesGain C G lX lE) : ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h⟩ := herr
  exact Contract.Alloc.not_justified_of_sharesGain hX hE hout ⟨s, i, hi, Or.inl h⟩ hS

theorem deferConflicted_not_justified (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v fun s i => 0 < v s i) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, go s i ∧ v s i < 0) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  refine deferConflicted_not_justified_of_sharesGain hX hE hout herr (hT.sharesGain hf ?_)
  obtain ⟨s, i, hi, h⟩ := herr
  exact (Alloc.waste hX hE hout ⟨s, i, hi, Or.inl h⟩).le

end CareVeil

section VotingClean

theorem empty_voter_supports {θ o Δ : ℝ} (hθ : θ = 0) (ho : 0 < o) : 0 < θ * Δ + o := by
  rw [hθ, zero_mul, zero_add]
  exact ho

theorem hedged_gains_from_loss {θ Δ : ℝ} (hθ : θ < 0) (hΔ : Δ < 0) : 0 < θ * Δ :=
  mul_pos_of_neg_of_neg hθ hΔ

theorem contest_run_iff {θ Δ c : ℝ} : 0 < θ * Δ - c ↔ c < θ * Δ := sub_pos

theorem contest_underprovided {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 0 < c) :
    ∃ Δ, c < Δ ∧ θ * Δ - c ≤ 0 := by
  refine ⟨c / θ, ?_, ?_⟩
  · rw [lt_div_iff₀ hθ0]
    nlinarith
  · rw [mul_div_cancel₀ c hθ0.ne', sub_self]

open Classical in

noncomputable def reimbursedPay (θ Δ c : ℝ) : ℝ := if 0 < Δ then θ * Δ else -c

theorem reimbursed_run_iff {θ Δ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) : 0 < reimbursedPay θ Δ c ↔ 0 < Δ := by
  unfold reimbursedPay
  by_cases h : 0 < Δ
  · simp only [h, ite_true, iff_true]
    exact mul_pos hθ h
  · simp only [h, ite_false, iff_false, not_lt]
    linarith

theorem holder_sues_iff {θ q R c : ℝ} : 0 < θ * (q * R) - c ↔ c < θ * (q * R) := sub_pos

theorem derivative_underprovided {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 0 < c) :
    ∃ qR, c < qR ∧ θ * qR - c ≤ 0 :=
  contest_underprovided hθ0 hθ1 hc

theorem fee_restores_suit {θ q R c F : ℝ} (hθ : 0 < θ) (hF : q * F = c) :
    0 < θ * (q * R) + q * F - c ↔ 0 < q * R := by
  rw [hF, add_sub_cancel_right]
  constructor
  · intro h
    by_contra h'
    rw [not_lt] at h'
    nlinarith
  · intro h
    positivity

end VotingClean

section VotingVeil

variable {W : World} {C : Contract W}

theorem selfish_board_drops {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {sue drop : C.Action} {x L : ℝ} (hsue : C.payoffIf l s b sue = x - L) (hdrop : C.payoffIf l s b drop = x)
    (hL : 0 < L) : C.act l s b ≠ sue :=
  Contract.act_ne_of_lt hb hs (a := sue) (a' := drop) (by rw [hsue, hdrop]; linarith)

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {go ok : C.State → ι → Prop}

theorem boardAlways_not_justified_of_sharesGain (hSo : Contract.Sorting v ok)
    (hX : Contract.Alloc C G lX I base v go) (hE : Contract.Alloc C G lE I base v ok)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ok s i ∧ ¬ go s i ∧ 0 < v s i) (hS : Contract.SharesGain C G lX lE) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h⟩ := herr
  exact hSo.not_justified_of_sharesGain hX hE hout ⟨s, i, hi, Or.inr h⟩ hS

theorem boardAlways_not_justified (hS : Sorting v ok) (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ok s i ∧ ¬ go s i ∧ 0 < v s i) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  refine boardAlways_not_justified_of_sharesGain hS hX hE hout herr (hT.sharesGain hf ?_)
  obtain ⟨s, i, hi, h⟩ := herr
  exact (hS.waste hX hE hout ⟨s, i, hi, Or.inr h⟩).le

theorem anyHolder_not_justified_of_sharesGain (hSo : Contract.Sorting v ok)
    (hX : Contract.Alloc C G lX I base v go) (hE : Contract.Alloc C G lE I base v ok)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, go s i ∧ ¬ ok s i ∧ v s i < 0) (hS : Contract.SharesGain C G lX lE) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h⟩ := herr
  exact hSo.not_justified_of_sharesGain hX hE hout ⟨s, i, hi, Or.inl h⟩ hS

theorem anyHolder_not_justified (hS : Sorting v ok) (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, go s i ∧ ¬ ok s i ∧ v s i < 0) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  refine anyHolder_not_justified_of_sharesGain hS hX hE hout herr (hT.sharesGain hf ?_)
  obtain ⟨s, i, hi, h⟩ := herr
  exact (hS.waste hX hE hout ⟨s, i, hi, Or.inl h⟩).le

end VotingVeil

section ControlClean

def controllerGain (c lam d : ℝ) : ℝ := (1 - lam) * d - c * d

theorem controller_diverts_iff {c lam : ℝ} : (∃ d, 0 < d ∧ 0 < controllerGain c lam d) ↔ c < 1 - lam := by
  unfold controllerGain
  constructor
  · rintro ⟨d, hd, h⟩
    by_contra h'
    rw [not_lt] at h'
    nlinarith
  · intro h
    exact ⟨1, one_pos, by linarith⟩

theorem controller_deterred_iff {c lam q f D : ℝ} (hD : 0 < D) :
    (∀ d, 0 ≤ d → d ≤ D → Corporations.divert (1 - lam - c) q f d ≤ Corporations.divert (1 - lam - c) q f 0) ↔
      1 - lam - c ≤ q * (1 + f) :=
  Corporations.divert_deterred_iff hD

theorem wedge_needs_more {c c' lam q f : ℝ} (hc : c ≤ c') (h : 1 - lam - c ≤ q * (1 + f)) :
    1 - lam - c' ≤ q * (1 + f) := by
  linarith

theorem fairPrice_only_efficient {θ V V' P : ℝ} (hP : (1 - θ) * V ≤ P) (h : θ * V < V' - P) : V < V' := by
  linarith

theorem fairPrice_allows_efficient {θ V V' : ℝ} (h : V < V') : θ * V < V' - (1 - θ) * V := by
  linarith

theorem unfair_price_waste {θ V P : ℝ} (hP : P < (1 - θ) * V) : ∃ V', V' < V ∧ θ * V < V' - P :=
  ⟨(θ * V + P + V) / 2, by linarith, by linarith⟩

theorem minority_freezeout_iff {κ : Type*} {J : Finset κ} (hJ : J.Nonempty) {x σ : κ → ℝ}
    (hx : ∀ i ∈ J, 0 < x i) (hσ : ∀ i ∈ J, 0 < σ i) {q P m : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    q * ∑ i ∈ J, x i < ∑ i ∈ J.filter (fun i => 0 < σ i * (P - m)), x i ↔ m < P := by
  rw [Corporations.disinterested_adopts_iff hJ hx hσ hq0 hq1, sub_pos]

theorem court_under_values {θ V ε : ℝ} (hε : ε < 0) :
    ∃ P, (1 - θ) * V + ε ≤ P ∧ P < (1 - θ) * V :=
  ⟨(1 - θ) * V + ε, le_rfl, by linarith⟩

theorem court_over_values {θ V V' ε : ℝ} (h2 : V' - V < ε) : ¬ θ * V < V' - ((1 - θ) * V + ε) := by
  intro h
  linarith

theorem bonus_ic_iff {p0 p1 B k : ℝ} : p0 * B ≤ p1 * B - k ↔ k ≤ (p1 - p0) * B := by
  constructor <;> intro h <;> nlinarith

theorem min_bonus {p0 p1 k : ℝ} (hp : p0 < p1) :
    k ≤ (p1 - p0) * (k / (p1 - p0)) ∧ ∀ B, k ≤ (p1 - p0) * B → k / (p1 - p0) ≤ B := by
  have hd : 0 < p1 - p0 := sub_pos.2 hp
  refine ⟨by rw [mul_div_cancel₀ k hd.ne'], fun B hB => ?_⟩
  rw [div_le_iff₀ hd]
  linarith

theorem cap_blocks_effort {p0 p1 k cap : ℝ} (hp : p0 < p1) (hcap : cap < k / (p1 - p0)) : (p1 - p0) * cap < k := by
  have hd : 0 < p1 - p0 := sub_pos.2 hp
  rw [lt_div_iff₀ hd] at hcap
  linarith

theorem owners_approve_iff {p0 p1 Y B : ℝ} : p0 * Y ≤ p1 * (Y - B) ↔ p1 * B ≤ (p1 - p0) * Y := by
  constructor <;> intro h <;> nlinarith

end ControlClean

section ControlVeil

variable {W : World} {C : Contract W}

abbrev Tunneling (C : Contract W) (G : Finset W.Being) (lA lB : C.Law) (m : ℝ) : Prop :=
  Contract.RegressiveTransfer C G lA lB m

theorem Tunneling.superior {G : Finset W.Being} {lA lB : C.Law} {m : ℝ} (h : Tunneling C G lA lB m) :
    C.Superior lB lA :=
  Contract.RegressiveTransfer.superior h

theorem unfairFreezeout_not_justified {G : Finset W.Being} {lA lB : C.Law} {m : ℝ} (h : Tunneling C G lA lB m)
    (hB : lB ∈ C.feasible) : ¬ C.Justified lA :=
  Contract.RegressiveTransfer.not_justified h hB

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {ok : C.State → ι → Prop}

theorem freezeoutBan_not_justified_of_sharesGain (hSo : Contract.Sorting v ok)
    (hX : Contract.Alloc C G lX I base v fun _ _ => False) (hE : Contract.Alloc C G lE I base v ok)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) (herr : ∃ s, ∃ i ∈ I, ok s i ∧ 0 < v s i)
    (hS : Contract.SharesGain C G lX lE) : ¬ C.Justified lX :=
  hSo.none_not_justified_of_sharesGain hX hE hout herr hS

theorem freezeoutBan_not_justified (hS : Sorting v ok) (hX : Alloc C G lX I base v fun _ _ => False)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ok s i ∧ 0 < v s i) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  refine freezeoutBan_not_justified_of_sharesGain hS hX hE hout herr (hT.sharesGain hf ?_)
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact (hS.waste hX hE hout ⟨s, i, hi, Or.inr ⟨h1, not_false, h2⟩⟩).le

theorem payCap_not_justified_of_sharesGain (hSo : Contract.Sorting v ok) (hX : Contract.Alloc C G lX I base v go)
    (hE : Contract.Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ok s i ∧ ¬ go s i ∧ 0 < v s i) (hS : Contract.SharesGain C G lX lE) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h⟩ := herr
  exact hSo.not_justified_of_sharesGain hX hE hout ⟨s, i, hi, Or.inr h⟩ hS

theorem payCap_not_justified {go : C.State → ι → Prop} (hS : Sorting v ok) (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ok s i ∧ ¬ go s i ∧ 0 < v s i) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  refine payCap_not_justified_of_sharesGain hS hX hE hout herr (hT.sharesGain hf ?_)
  obtain ⟨s, i, hi, h⟩ := herr
  exact (hS.waste hX hE hout ⟨s, i, hi, Or.inr h⟩).le

theorem sayOnPay_superior {O : Finset W.Being} {M : W.Being} {lN lG : C.Law} {base : W.Being → ℝ}
    {u0 V lam D κ sN sG : ℝ} (hA : Corporations.Agency C O M lN lG base u0 V lam D κ sN sG) (hκ : κ < lam * D)
    (hO : O.Nonempty) (hst : Nonempty C.State) : C.Superior lG lN :=
  hA.superior hκ hO hst

end ControlVeil

section CharterVeil

variable {W : World} {C : Contract W}

theorem realSeat_not_justified {lA lB lM : C.Law} (h : Menu C lA lB lM)
    (hlt : ∃ s b, C.welfare lA s b < C.welfare lM s b) (hf : lM ∈ C.feasible) : ¬ C.Justified lA :=
  h.not_justified_left hlt hf

theorem outsiderShift_not_justified {G : Finset W.Being} {lA lB : C.Law} {m : ℝ} (h : Tunneling C G lA lB m)
    (hB : lB ∈ C.feasible) : ¬ C.Justified lA :=
  unfairFreezeout_not_justified h hB

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {go : C.State → ι → Prop}

theorem managerReincorporation_not_justified_of_sharesGain (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v fun s i => 0 < v s i) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, go s i ∧ v s i < 0) (hS : Contract.SharesGain C G lX lE) : ¬ C.Justified lX :=
  deferConflicted_not_justified_of_sharesGain hX hE hout herr hS

theorem managerReincorporation_not_justified (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v fun s i => 0 < v s i) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, go s i ∧ v s i < 0) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  refine managerReincorporation_not_justified_of_sharesGain hX hE hout herr (hT.sharesGain hf ?_)
  obtain ⟨s, i, hi, h⟩ := herr
  exact (Alloc.waste hX hE hout ⟨s, i, hi, Or.inl h⟩).le

end CharterVeil

theorem manager_picks_bottom {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) : ∃ Δ, Δ < 0 ∧ 0 < θ * Δ + b :=
  conflicted_approves_loss hθ hb

namespace Models

open Insolvency.Models (B mk3u mk3u_badMinority)

noncomputable def wFO : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 0 then 7 else if b = 1 then 4 else 5
  | false, s, b => if s = 0 then (if b = 0 then 9 else if b = 1 then 1 else 5)
      else (if b = 0 then 7 else if b = 1 then 4 else 5)

noncomputable abbrev cFO : Contract Finance.Models.world := mk3u Bool Set.univ wFO

theorem tunnel_consistent : Tunneling cFO Finset.univ false true 5 ∧ ¬ cFO.Justified false ∧
    cFO.Justified true ∧ BadMinority cFO := by
  have hT : Tunneling cFO Finset.univ false true 5 := by
    refine ⟨fun s b => ?_, fun _ b hb => absurd (Finset.mem_univ b) hb, fun s => ?_, ⟨0, 1, ?_⟩⟩
    · show Contract.Sorted 5 (wFO false s b) (wFO true s b)
      unfold Contract.Sorted
      fin_cases s <;> fin_cases b <;> norm_num [wFO]
    · show ∑ b, (1 : ℝ) * (wFO false s b - wFO true s b) ≤ 0
      fin_cases s <;> norm_num [wFO, Fin.sum_univ_three]
    · show wFO false 0 1 < wFO true 0 1
      norm_num [wFO]
  refine ⟨hT, unfairFreezeout_not_justified hT (Set.mem_univ _), ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mk3u_badMinority⟩
  cases l'
  · exact Contract.superior_asymm hT.superior
  · exact Contract.superior_irrefl _

noncomputable def wFO0 : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 0 then 7 else if b = 1 then 4 else 5
  | false, s, b => if s = 0 then (if b = 0 then 10 else if b = 1 then 2 else 5)
      else (if b = 0 then 7 else if b = 1 then 4 else 5)

noncomputable abbrev cFO0 : Contract Finance.Models.world := mk3u Bool Set.univ wFO0

theorem tunnel_needed : Contract.Regressive cFO0 false true 5 ∧ cFO0.Justified false ∧ cFO0.Justified true ∧
    BadMinority cFO0 := by
  have hW : Waste cFO0 Finset.univ true false := by
    refine ⟨fun _ b hb => absurd (Finset.mem_univ b) hb, fun s => ?_, ⟨0, ?_⟩⟩
    · show ∑ b, wFO0 true s b ≤ ∑ b, wFO0 false s b
      fin_cases s <;> norm_num [wFO0, Fin.sum_univ_three]
    · show ∑ b, wFO0 true 0 b < ∑ b, wFO0 false 0 b
      simp [wFO0, Fin.sum_univ_three]
      norm_num
  refine ⟨fun s b => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk3u_badMinority⟩
  · show Contract.Sorted 5 (wFO0 false s b) (wFO0 true s b)
    unfold Contract.Sorted
    fin_cases s <;> fin_cases b <;> norm_num [wFO0]
  · cases l'
    · exact Contract.superior_irrefl _
    · exact hW.not_superior (w0 := 1) fun _ _ => rfl
  · cases l'
    · refine Contract.not_superior_of_floor (t := 4) (fun s b => ?_) ⟨0, 1, ?_⟩
      · show (4 : ℝ) ≤ wFO0 true s b
        fin_cases b <;> norm_num [wFO0]
      · show wFO0 false 0 1 < 4
        norm_num [wFO0]
    · exact Contract.superior_irrefl _

theorem care_example : mgrGain (1 / 10) (1 / 5) 1 1 < 0 ∧ 0 < mgrGain (1 / 10) 0 1 1 := by
  unfold mgrGain
  constructor <;> norm_num

theorem freezeout_example : (1 / 2 : ℝ) * 10 < 9 - 3 ∧ ¬ (1 / 2 : ℝ) * 10 < 9 - 5 ∧ (1 / 2 : ℝ) * 10 < 11 - 5 := by
  norm_num

end Models

@[deprecated (since := "2026-12-11")] alias disinterested_adopts_iff := Corporations.disinterested_adopts_iff

end Lex.CorporationsIII
