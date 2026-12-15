import Lex.MarketFailures
import Lex.TradeII
import Lex.Corporations
import Lex.IP
import Lex.GeneralTheorems
import Lex.SharesGain

open Finset Filter

namespace Lex.QuickWins

open Contract

variable {W : World} {C : Contract W}

section NoTU

theorem both_justified_of_split {l l' : C.Law} (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (hmenu : ∀ x ∈ C.feasible, x = l ∨ x = l') {φ ψ : ℝ → ℝ} (hφ : Chooser φ) (hψ : Chooser ψ)
    (h1 : ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l)
    (h2 : ∀ᶠ T in atTop, C.value T ψ l < C.value T ψ l') :
    C.Justified l ∧ C.Justified l' := by
  refine ⟨⟨hl, fun x hx => ?_⟩, ⟨hl', fun x hx => ?_⟩⟩
  · rcases hmenu x hx with rfl | rfl
    · exact superior_irrefl _
    · exact not_superior_of_lt hφ h1
  · rcases hmenu x hx with rfl | rfl
    · exact not_superior_of_lt hψ h2
    · exact superior_irrefl _

theorem correction_not_defeated {lM lR : C.Law} (h : ∀ᶠ T in atTop, C.value T id lM < C.value T id lR) :
    ¬ C.Superior lM lR :=
  not_superior_of_lt chooser_id h

open MarketFailures.Models in

theorem modelB3_correction_admitted :
    (extC3 FB (-3) 1).Justified lfB ∧ (extC3 FB (-3) 1).Justified lpB ∧
      ¬ Contract.TU (extC3 FB (-3) 1) {0, 1} := by
  refine ⟨modelB3_justified.1, ⟨Or.inr rfl, fun p' hp' => ?_⟩, modelB3_not_TU⟩
  simp only [FB, Set.mem_insert_iff, Set.mem_singleton_iff] at hp'
  rcases hp' with rfl | rfl
  · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    rw [extC3_value _ _ _ hT, extC3_value _ _ _ hT]
    simp only [lfB, lpB, id]
    norm_num
  · exact superior_irrefl _

end NoTU

section Prudence

def Prudent (φ : ℝ → ℝ) : Prop :=
  ∀ x k e : ℝ, 0 ≤ k → 0 ≤ e →
    φ x + (φ (x - k + e) + φ (x - k - e)) / 2 ≤ φ (x - k) + (φ (x + e) + φ (x - e)) / 2

theorem id_prudent : Prudent id := fun x k e _ _ => by
  simp only [id]
  linarith

theorem min_not_prudent (c : ℝ) : ¬ Prudent fun z => min z c := by
  intro h
  have h0 := h c 1 1 zero_le_one zero_le_one
  have h1 : min (c - 1 + 1) c = c := by rw [sub_add_cancel, min_self]
  have h2 : min (c - 1 - 1) c = c - 1 - 1 := min_eq_left (by linarith)
  have h3 : min (c - 1) c = c - 1 := min_eq_left (by linarith)
  have h4 : min (c + 1) c = c := min_eq_right (by linarith)
  simp only [min_self] at h0
  rw [h1, h2, h3, h4] at h0
  linarith

theorem choosers_split_on_prudence :
    (∃ φ, Chooser φ ∧ Prudent φ) ∧ ∃ φ, Chooser φ ∧ ¬ Prudent φ :=
  ⟨⟨id, chooser_id, id_prudent⟩, ⟨fun z => min z 0, chooser_min 0, min_not_prudent 0⟩⟩

end Prudence

section Restrictive

def NoMoreRestrictive (C : Contract W) (l l' : C.Law) : Prop :=
  ∀ b y, C.free l' b y → C.free l b y

theorem noMoreRestrictive_refl (l : C.Law) : NoMoreRestrictive C l l := fun _ _ h => h

theorem noMoreRestrictive_trans {l₁ l₂ l₃ : C.Law} (h₁₂ : NoMoreRestrictive C l₁ l₂)
    (h₂₃ : NoMoreRestrictive C l₂ l₃) : NoMoreRestrictive C l₁ l₃ :=
  fun b y h => h₁₂ b y (h₂₃ b y h)

theorem incomparable_of_cross {l l' : C.Law} {b b' : W.Being} {y y' : W.Liberty}
    (h1 : C.free l b y) (h1' : ¬ C.free l' b y) (h2 : C.free l' b' y') (h2' : ¬ C.free l b' y') :
    ¬ NoMoreRestrictive C l l' ∧ ¬ NoMoreRestrictive C l' l :=
  ⟨fun h => h2' (h b' y' h2), fun h => h1' (h b y h1)⟩

def NoMoreBurdensome (C : Contract W) (R : Set W.Being) (l l' : C.Law) : Prop :=
  ∀ s b, b ∈ R → C.welfare l' s b ≤ C.welfare l s b

theorem burden_incomparable_of_cross {R : Set W.Being} {l l' : C.Law} {s s' : C.State} {b b' : W.Being}
    (hb : b ∈ R) (hb' : b' ∈ R) (h1 : C.welfare l s b < C.welfare l' s b)
    (h2 : C.welfare l' s' b' < C.welfare l s' b') :
    ¬ NoMoreBurdensome C R l l' ∧ ¬ NoMoreBurdensome C R l' l :=
  ⟨fun h => absurd (h s b hb) (not_le.2 h1), fun h => absurd (h s' b' hb') (not_le.2 h2)⟩

end Restrictive

section NetSchedule

def netTaxed (G w t y : ℝ) : ℝ := (1 - t) * (G + y) - w * y

def netFree (G r y : ℝ) : ℝ := G + y - r * y

theorem netTaxed_eq (G w t y : ℝ) : netTaxed G w t y = netFree ((1 - t) * G) (t + w) y := by
  unfold netTaxed netFree
  ring

theorem netEarnings_eq (G w t y : ℝ) : (G - w * y) + (1 - t) * y = netFree G (t + w) y := by
  unfold netFree
  ring

theorem netFree_eq_taxed {t : ℝ} (ht : t < 1) (G' r y : ℝ) :
    netFree G' r y = netTaxed (G' / (1 - t)) (r - t) t y := by
  unfold netFree netTaxed
  have h : (1 - t) ≠ 0 := sub_ne_zero.2 (ne_of_gt ht)
  field_simp
  ring

theorem justified_iff_of_same_welfare {l l' : C.Law} (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l' s b = C.welfare l s b) : C.Justified l ↔ C.Justified l' :=
  General.justified_iff_congr hf hf' h

theorem justified_iff_of_same_net {l l' : C.Law} (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible)
    {u : C.State → W.Being → ℝ → ℝ → ℝ} {y : C.State → W.Being → ℝ} {G w t : ℝ}
    (hl : ∀ s b, C.welfare l s b = u s b (netTaxed G w t (y s b)) (y s b))
    (hl' : ∀ s b, C.welfare l' s b = u s b (netFree ((1 - t) * G) (t + w) (y s b)) (y s b)) :
    C.Justified l ↔ C.Justified l' :=
  justified_iff_of_same_welfare hf hf' fun s b => by rw [hl, hl', netTaxed_eq]

end NetSchedule

section Rebate

open TradeII

theorem keep_minus_rebate (c h f : ℝ) : mWorld c h h f - mWorld c h 0 f = h * f / 3 := by
  rw [mWorld_eq, mWorld_eq]
  ring

theorem keep_better_iff {c h f : ℝ} (hh : 0 < h) : mWorld c h 0 f < mWorld c h h f ↔ 0 < f := by
  have e := keep_minus_rebate c h f
  constructor
  · intro hlt
    by_contra hf
    have : h * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le (not_lt.1 hf)
    linarith
  · intro hf
    have := mul_pos hh hf
    linarith

theorem export_charge_best (c h f g : ℝ) : mWorld c h g f ≤ mWorld c h ((h + f) / 2) f := by
  rw [mWorld_eq, mWorld_eq]
  nlinarith [sq_nonneg (g - (h + f) / 2)]

theorem rebate_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lR lK : C.Law}
    {κ : C.State → ℝ} {c h f : ℝ} (hS : Contract.SharesGain C G lR lK)
    (hout : ∀ s x, x ∉ G → C.welfare lR s x ≤ C.welfare lK s x)
    (hR : ∀ s, Contract.total C G lR s = κ s + mWorld c h 0 f)
    (hK : ∀ s, Contract.total C G lK s = κ s + mWorld c h h f) (hh : 0 < h) (hf : 0 < f) : ¬ C.Justified lR :=
  hS.not_justified_of_total hout hR hK ((keep_better_iff hh).2 hf)

theorem rebate_not_justified [Nonempty C.State] {G : Finset W.Being} {lR lK : C.Law} {κ : C.State → ℝ}
    {c h f : ℝ} (hT : Contract.Transfers C G) (hlK : lK ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lR s x ≤ C.welfare lK s x)
    (hR : ∀ s, total C G lR s = κ s + mWorld c h 0 f) (hK : ∀ s, total C G lK s = κ s + mWorld c h h f)
    (hh : 0 < h) (hf : 0 < f) : ¬ C.Justified lR :=
  rebate_not_justified_of_sharesGain
    (hT.sharesGain hlK fun s => by rw [hR s, hK s]; linarith [(keep_better_iff (c := c) hh).2 hf]) hout hR hK hh hf

end Rebate

section Verifiers

def missChance (p e : ℝ) : ℝ := p + (1 - p) * e

theorem second_verifier_gain (p e j : ℝ) : missChance p e - missChance p j = (1 - p) * (e - j) := by
  unfold missChance
  ring

theorem independent_errors (p e : ℝ) : missChance p e - missChance p (e * e) = (1 - p) * e * (1 - e) := by
  unfold missChance
  ring

theorem independent_gain_pos {p e : ℝ} (hp : p < 1) (he0 : 0 < e) (he1 : e < 1) : 0 < (1 - p) * e * (1 - e) :=
  mul_pos (mul_pos (sub_pos.2 hp) he0) (sub_pos.2 he1)

theorem one_verifier_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l1 l2 : C.Law}
    {κ : C.State → ℝ} {π H c p e j : ℝ} (hS : Contract.SharesGain C G l1 l2)
    (hout : ∀ s x, x ∉ G → C.welfare l1 s x ≤ C.welfare l2 s x)
    (h1 : ∀ s, Contract.total C G l1 s = κ s + -(π * missChance p e * H))
    (h2 : ∀ s, Contract.total C G l2 s = κ s + (-c - π * missChance p j * H))
    (hc : c < π * ((1 - p) * (e - j)) * H) : ¬ C.Justified l1 := by
  refine hS.not_justified_of_total hout h1 h2 ?_
  have key : π * missChance p e * H - π * missChance p j * H = π * ((1 - p) * (e - j)) * H := by
    unfold missChance
    ring
  linarith

theorem one_verifier_not_justified [Nonempty C.State] {G : Finset W.Being} {l1 l2 : C.Law} {κ : C.State → ℝ}
    {π H c p e j : ℝ} (hT : Contract.Transfers C G) (hl2 : l2 ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare l1 s x ≤ C.welfare l2 s x)
    (h1 : ∀ s, total C G l1 s = κ s + -(π * missChance p e * H))
    (h2 : ∀ s, total C G l2 s = κ s + (-c - π * missChance p j * H))
    (hc : c < π * ((1 - p) * (e - j)) * H) : ¬ C.Justified l1 := by
  have key : π * missChance p e * H - π * missChance p j * H = π * ((1 - p) * (e - j)) * H := by
    unfold missChance
    ring
  exact one_verifier_not_justified_of_sharesGain (hT.sharesGain hl2 fun s => by rw [h1 s, h2 s]; linarith) hout
    h1 h2 hc

theorem two_verifiers_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l1 l2 : C.Law}
    {κ : C.State → ℝ} {π H c p e j : ℝ} (hS : Contract.SharesGain C G l2 l1)
    (hout : ∀ s x, x ∉ G → C.welfare l2 s x ≤ C.welfare l1 s x)
    (h1 : ∀ s, Contract.total C G l1 s = κ s + -(π * missChance p e * H))
    (h2 : ∀ s, Contract.total C G l2 s = κ s + (-c - π * missChance p j * H))
    (hc : π * ((1 - p) * (e - j)) * H < c) : ¬ C.Justified l2 := by
  refine hS.not_justified_of_total hout h2 h1 ?_
  have key : π * missChance p e * H - π * missChance p j * H = π * ((1 - p) * (e - j)) * H := by
    unfold missChance
    ring
  linarith

theorem two_verifiers_not_justified [Nonempty C.State] {G : Finset W.Being} {l1 l2 : C.Law} {κ : C.State → ℝ}
    {π H c p e j : ℝ} (hT : Contract.Transfers C G) (hl1 : l1 ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare l2 s x ≤ C.welfare l1 s x)
    (h1 : ∀ s, total C G l1 s = κ s + -(π * missChance p e * H))
    (h2 : ∀ s, total C G l2 s = κ s + (-c - π * missChance p j * H))
    (hc : π * ((1 - p) * (e - j)) * H < c) : ¬ C.Justified l2 := by
  have key : π * missChance p e * H - π * missChance p j * H = π * ((1 - p) * (e - j)) * H := by
    unfold missChance
    ring
  exact two_verifiers_not_justified_of_sharesGain (hT.sharesGain hl1 fun s => by rw [h1 s, h2 s]; linarith) hout
    h1 h2 hc

end Verifiers

section IntentionalCover

def keeps (g μ D ι : ℝ) : ℝ := g + μ - (1 - ι) * D

theorem deterred_iff (g μ D ι : ℝ) : keeps g μ D ι ≤ 0 ↔ g + μ ≤ (1 - ι) * D := by
  unfold keeps
  constructor <;> intro h <;> linarith

theorem insured_acts {g μ : ℝ} (D : ℝ) (h : 0 < g + μ) : 0 < keeps g μ D 1 := by
  unfold keeps
  simpa using h

theorem cover_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lI lX : C.Law}
    {κ : C.State → ℝ} {g μ h : ℝ} (hS : Contract.SharesGain C G lI lX)
    (hout : ∀ s x, x ∉ G → C.welfare lI s x ≤ C.welfare lX s x)
    (hI : ∀ s, Contract.total C G lI s = κ s + (if 0 < keeps g μ h 1 then g - h else 0))
    (hX : ∀ s, Contract.total C G lX s = κ s + (if 0 < keeps g μ h 0 then g - h else 0))
    (hdet : g + μ ≤ h) (hpos : 0 < g + μ) (hlt : g < h) : ¬ C.Justified lI := by
  have e1 : (if 0 < keeps g μ h 1 then g - h else 0) = g - h := ite_eq_left (insured_acts h hpos)
  have e0 : (if 0 < keeps g μ h 0 then g - h else 0) = 0 :=
    ite_eq_right (not_lt.2 ((deterred_iff g μ h 0).2 (by linarith)))
  refine hS.not_justified_of_total hout (κ := κ) (x := g - h) (y := 0) (fun s => ?_) (fun s => ?_) (by linarith)
  · rw [hI, e1]
  · rw [hX, e0]

theorem cover_not_justified [Nonempty C.State] {G : Finset W.Being} {lI lX : C.Law} {κ : C.State → ℝ}
    {g μ h : ℝ} (hT : Contract.Transfers C G) (hlX : lX ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lI s x ≤ C.welfare lX s x)
    (hI : ∀ s, total C G lI s = κ s + (if 0 < keeps g μ h 1 then g - h else 0))
    (hX : ∀ s, total C G lX s = κ s + (if 0 < keeps g μ h 0 then g - h else 0))
    (hdet : g + μ ≤ h) (hpos : 0 < g + μ) (hlt : g < h) : ¬ C.Justified lI := by
  have e1 : (if 0 < keeps g μ h 1 then g - h else 0) = g - h := ite_eq_left (insured_acts h hpos)
  have e0 : (if 0 < keeps g μ h 0 then g - h else 0) = 0 :=
    ite_eq_right (not_lt.2 ((deterred_iff g μ h 0).2 (by linarith)))
  exact cover_not_justified_of_sharesGain (hT.sharesGain hlX fun s => by rw [hI s, hX s, e1, e0]; linarith) hout
    hI hX hdet hpos hlt

end IntentionalCover

section DutyToFile

open Corporations (divert)

theorem delay_deterred_iff {g q f D : ℝ} (hD : 0 < D) :
    (∀ d, 0 ≤ d → d ≤ D → divert g q f d ≤ divert g q f 0) ↔ g ≤ q * (1 + f) :=
  Corporations.divert_deterred_iff hD

theorem no_liability_delays {g f D d : ℝ} (hg : 0 < g) (hd : d < D) : divert g 0 f d < divert g 0 f D :=
  Corporations.no_governance_diverts hg hd

theorem noLiability_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lN lL : C.Law}
    {κ : C.State → ℝ} {g D : ℝ} (hS : Contract.SharesGain C G lN lL)
    (hout : ∀ s x, x ∉ G → C.welfare lN s x ≤ C.welfare lL s x)
    (hN : ∀ s, Contract.total C G lN s = κ s + (g * D - D)) (hL : ∀ s, Contract.total C G lL s = κ s + 0)
    (hg : g < 1) (hD : 0 < D) : ¬ C.Justified lN :=
  hS.not_justified_of_total hout hN hL (by nlinarith)

theorem noLiability_not_justified [Nonempty C.State] {G : Finset W.Being} {lN lL : C.Law} {κ : C.State → ℝ}
    {g D : ℝ} (hT : Contract.Transfers C G) (hlL : lL ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lN s x ≤ C.welfare lL s x)
    (hN : ∀ s, total C G lN s = κ s + (g * D - D)) (hL : ∀ s, total C G lL s = κ s + 0)
    (hg : g < 1) (hD : 0 < D) : ¬ C.Justified lN :=
  noLiability_not_justified_of_sharesGain (hT.sharesGain hlL fun s => by rw [hN s, hL s]; nlinarith) hout
    hN hL hg hD

end DutyToFile

section Undiversified

theorem undiversified_protection_superior {lN lP : C.Law} {o : W.Being} {v : ℝ} {sf : C.State → ℝ}
    (hN : ∀ s, C.welfare lN s o = v - sf s)
    (hP : ∀ s, C.welfare lP s o = v - (∑ t ∈ C.states, C.prob t * sf t) / mass C)
    (hrest : ∀ s b, b ≠ o → C.welfare lN s b ≤ C.welfare lP s b) {s0 : C.State}
    (h0 : (∑ t ∈ C.states, C.prob t * sf t) / mass C < sf s0) : C.Superior lP lN := by
  have hm : 0 < mass C := Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s0, C.mem_states s0⟩
  refine superior_of_certain_risk (o := o) (fun s => ?_) hrest (s0 := s0) ?_
  · rw [hP s]
    have e : ∑ t ∈ C.states, C.prob t * C.welfare lN t o =
        v * mass C - ∑ t ∈ C.states, C.prob t * sf t := by
      unfold mass
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by rw [hN]; ring
    rw [e, sub_div, mul_div_assoc, div_self hm.ne', mul_one]
  · rw [hN, hP]
    linarith

end Undiversified

section Prizes

open IP

theorem prize_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lP lR : C.Law}
    {κ : C.State → ℝ} {w : Work} {ex q : ℝ} (hS : Contract.SharesGain C G lP lR)
    (hout : ∀ s x, x ∉ G → C.welfare lP s x ≤ C.welfare lR s x)
    (hP : ∀ s, Contract.total C G lP s = κ s + w.prizeSurplus ex q (w.leastPrize q))
    (hR : ∀ s, Contract.total C G lR s = κ s + w.surplus w.least)
    (hπ : 0 < w.prof) (hq : q < 1) (hu : w.own < w.cost) (hcond : w.dwl * (1 - q) < ex * w.prof) :
    ¬ C.Justified lP :=
  hS.not_justified_of_total hout hP hR ((Work.right_better_iff (w := w) hπ hq hu).2 hcond)

theorem prize_not_justified [Nonempty C.State] {G : Finset W.Being} {lP lR : C.Law} {κ : C.State → ℝ}
    {w : Work} {ex q : ℝ} (hT : Contract.Transfers C G) (hlR : lR ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lP s x ≤ C.welfare lR s x)
    (hP : ∀ s, total C G lP s = κ s + w.prizeSurplus ex q (w.leastPrize q))
    (hR : ∀ s, total C G lR s = κ s + w.surplus w.least)
    (hπ : 0 < w.prof) (hq : q < 1) (hu : w.own < w.cost) (hcond : w.dwl * (1 - q) < ex * w.prof) :
    ¬ C.Justified lP :=
  prize_not_justified_of_sharesGain (hT.sharesGain hlR fun s => by
      rw [hP s, hR s]; linarith [(Work.right_better_iff (w := w) hπ hq hu).2 hcond])
    hout hP hR hπ hq hu hcond

theorem right_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lP lR : C.Law}
    {κ : C.State → ℝ} {w : Work} {ex q : ℝ} (hS : Contract.SharesGain C G lR lP)
    (hout : ∀ s x, x ∉ G → C.welfare lR s x ≤ C.welfare lP s x)
    (hP : ∀ s, Contract.total C G lP s = κ s + w.prizeSurplus ex q (w.leastPrize q))
    (hR : ∀ s, Contract.total C G lR s = κ s + w.surplus w.least)
    (hπ : 0 < w.prof) (hq : q < 1) (hu : w.own < w.cost) (hcond : ex * w.prof < w.dwl * (1 - q)) :
    ¬ C.Justified lR :=
  hS.not_justified_of_total hout hR hP ((Work.prize_better_iff (w := w) hπ hq hu).2 hcond)

theorem right_not_justified [Nonempty C.State] {G : Finset W.Being} {lP lR : C.Law} {κ : C.State → ℝ}
    {w : Work} {ex q : ℝ} (hT : Contract.Transfers C G) (hlP : lP ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lR s x ≤ C.welfare lP s x)
    (hP : ∀ s, total C G lP s = κ s + w.prizeSurplus ex q (w.leastPrize q))
    (hR : ∀ s, total C G lR s = κ s + w.surplus w.least)
    (hπ : 0 < w.prof) (hq : q < 1) (hu : w.own < w.cost) (hcond : ex * w.prof < w.dwl * (1 - q)) :
    ¬ C.Justified lR :=
  right_not_justified_of_sharesGain (hT.sharesGain hlP fun s => by
      rw [hR s, hP s]; linarith [(Work.prize_better_iff (w := w) hπ hq hu).2 hcond])
    hout hP hR hπ hq hu hcond

end Prizes

end Lex.QuickWins
