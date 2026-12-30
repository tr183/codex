import Lex.CostlyTransfers
import Lex.BoundedRedistributable
import Lex.General.CostlyCover
import Lex.ReadingsDerived
import Lex.UnequalShifts
import Lex.Worlds
import Lex.BareAnyTwo

namespace Lex.BareTransfers

open Finset Contract Filter

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}

noncomputable def paybackScheme (C : Contract W) (G : Finset W.Being) (lam : ℝ) (l l' : C.Law) :
    C.State → W.Being → ℝ := fun s b =>
  max (C.welfare l s b - C.welfare l' s b) 0 -
    lam * lossOf C G l l' s / gainOf C G l l' s * max (C.welfare l' s b - C.welfare l s b) 0

def Payback (C : Contract W) (G : Finset W.Being) (lam : ℝ) (l l' : C.Law) : Prop :=
  ∃ l'' ∈ C.feasible, WithTransfers C G l'' l' (paybackScheme C G lam l l')

theorem add_paybackScheme (s : C.State) (b : W.Being) :
    C.welfare l' s b + paybackScheme C G lam l l' s b = C.welfare l s b +
      (1 - lam * lossOf C G l l' s / gainOf C G l l' s) * max (C.welfare l' s b - C.welfare l s b) 0 := by
  unfold paybackScheme
  rcases le_total (C.welfare l s b) (C.welfare l' s b) with h | h
  · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
  · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]; ring

theorem Payback.compensated (h : Payback C G lam l l') (hlam : 0 ≤ lam)
    (hcover : ∀ s, lam * lossOf C G l l' s ≤ gainOf C G l l' s) :
    ∃ l'' ∈ C.feasible, (∀ s b, b ∉ G → C.welfare l'' s b = C.welfare l' s b) ∧
      (∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l'' s b) ∧
      ∀ s, lam * lossOf C G l l' s < gainOf C G l l' s → ∃ b ∈ G, C.welfare l s b < C.welfare l'' s b := by
  classical
  obtain ⟨l'', hl'', hw⟩ := h
  refine ⟨l'', hl'', fun s b hb => ?_, fun s b hb => ?_, fun s hs => ?_⟩
  · rw [hw s b, ite_eq_right hb, add_zero]
  · rw [hw s b, ite_eq_left hb, add_paybackScheme]
    have h1 := div_le_one_of_le₀ (hcover s) (gainOf_nonneg s)
    have := mul_nonneg (sub_nonneg.2 h1) (le_max_right (C.welfare l' s b - C.welfare l s b) 0)
    linarith
  · have hpos : 0 < gainOf C G l l' s := lt_of_le_of_lt (mul_nonneg hlam (lossOf_nonneg s)) hs
    obtain ⟨b, hb, hb'⟩ := Finset.exists_lt_of_sum_lt
      (show ∑ b ∈ G, (0 : ℝ) < ∑ b ∈ G, max (C.welfare l' s b - C.welfare l s b) 0 by
        rw [Finset.sum_const_zero]; exact hpos)
    refine ⟨b, hb, ?_⟩
    rw [hw s b, ite_eq_left hb, add_paybackScheme]
    have := mul_pos (sub_pos.2 ((div_lt_one hpos).2 hs)) hb'
    linarith

theorem payback_of_costly (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (hcover : ∀ s, lam * lossOf C G l l' s ≤ gainOf C G l l' s) : Payback C G lam l l' := by
  classical
  have hθ0 : ∀ s, 0 ≤ lam * lossOf C G l l' s / gainOf C G l l' s := fun s =>
    div_nonneg (mul_nonneg hlam (lossOf_nonneg s)) (gainOf_nonneg s)
  have hθ1 : ∀ s, lam * lossOf C G l l' s / gainOf C G l l' s ≤ 1 := fun s =>
    div_le_one_of_le₀ (hcover s) (gainOf_nonneg s)
  have hθg : ∀ s, lam * lossOf C G l l' s / gainOf C G l l' s * gainOf C G l l' s = lam * lossOf C G l l' s := by
    intro s
    rcases (gainOf_nonneg (C := C) (G := G) (l := l) (l' := l') s).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact (le_antisymm (h0 ▸ hcover s) (mul_nonneg hlam (lossOf_nonneg s))).symm
    · exact div_mul_cancel₀ _ hpos.ne'
  have hparts : ∀ s b, max (paybackScheme C G lam l l' s b) 0 = max (C.welfare l s b - C.welfare l' s b) 0 ∧
      max (-paybackScheme C G lam l l' s b) 0 =
        lam * lossOf C G l l' s / gainOf C G l l' s * max (C.welfare l' s b - C.welfare l s b) 0 := by
    intro s b
    unfold paybackScheme
    rcases le_total (C.welfare l s b) (C.welfare l' s b) with h | h
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
      have hp := mul_nonneg (hθ0 s) (sub_nonneg.2 h)
      exact ⟨max_eq_right (by linarith), by rw [max_eq_left (by linarith)]; ring⟩
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]
      simp only [mul_zero, sub_zero]
      exact ⟨max_eq_left (sub_nonneg.2 h), max_eq_right (by linarith)⟩
  have hrec : ∀ s, received C G (paybackScheme C G lam l l') s = lossOf C G l l' s := fun s =>
    Finset.sum_congr rfl fun b _ => (hparts s b).1
  have hpaid : ∀ s, paid C G (paybackScheme C G lam l l') s = lam * received C G (paybackScheme C G lam l l') s := by
    intro s
    rw [hrec s, ← hθg s]
    unfold paid
    rw [Finset.sum_congr rfl fun b _ => (hparts s b).2, ← Finset.mul_sum]
    rfl
  refine hT l' hl' _ hpaid fun s b _ => ?_
  have h2 := mul_nonneg (sub_nonneg.2 (hθ1 s)) (le_max_right (C.welfare l' s b - C.welfare l s b) 0)
  rcases le_total (C.welfare l s b) (C.welfare l' s b) with h | h
  · refine withinReach_of_between hl hl' (by rw [add_paybackScheme]; linarith) ?_
    rw [add_paybackScheme, max_eq_left (sub_nonneg.2 h)]
    have := mul_nonneg (hθ0 s) (sub_nonneg.2 h)
    nlinarith
  · refine withinReach_of_between hl hl (by rw [add_paybackScheme]; linarith) ?_
    rw [add_paybackScheme, max_eq_right (sub_nonpos.2 h), mul_zero, add_zero]

def MadeWhole (C : Contract W) (l l' : C.Law) : Prop :=
  ∃ l'' ∈ C.feasible,
    (∀ s b, C.welfare l' s b < C.welfare l s b → C.welfare l s b ≤ C.welfare l'' s b) ∧
    (∀ s b, C.welfare l s b ≤ C.welfare l' s b →
      C.welfare l' s b - C.welfare l'' s b ≤ C.welfare l' s b - C.welfare l s b) ∧
    ∃ s b, C.welfare l s b < C.welfare l'' s b

theorem madeWhole_iff : MadeWhole C l l' ↔ ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l := by
  refine exists_congr fun l'' => and_congr_right fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨fun s b => ?_, h3⟩,
    fun ⟨h, h3⟩ => ⟨fun s b _ => h s b, fun s b _ => by linarith [h s b], h3⟩⟩
  rcases lt_or_ge (C.welfare l' s b) (C.welfare l s b) with h | h
  · exact h1 s b h
  · linarith [h2 s b h]

theorem madeWhole_iff_not_efficient : MadeWhole C l l' ↔ ¬ C.Efficient l := by
  rw [madeWhole_iff, Contract.Efficient, not_not]

theorem Payback.madeWhole (h : Payback C G lam l l') (hlam : 0 ≤ lam)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hcover : ∀ s, lam * lossOf C G l l' s ≤ gainOf C G l l' s)
    (hgt : ∃ s, lam * lossOf C G l l' s < gainOf C G l l' s) : MadeWhole C l l' := by
  obtain ⟨l'', hl'', hext, hin, hstr⟩ := h.compensated hlam hcover
  refine madeWhole_iff.2 ⟨l'', hl'', fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ G
    · exact hin s b hb
    · rw [hext s b hb]; exact hout s b hb
  · obtain ⟨s, hs⟩ := hgt
    obtain ⟨b, -, hb⟩ := hstr s hs
    exact ⟨s, b, hb⟩

theorem madeWhole_of_costly (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hcover : ∀ s, lam * lossOf C G l l' s ≤ gainOf C G l l' s)
    (hgt : ∃ s, lam * lossOf C G l l' s < gainOf C G l l' s) : MadeWhole C l l' :=
  (payback_of_costly hT hlam hl hl' hcover).madeWhole hlam hout hcover hgt

theorem madeWhole_of_wasteful (hT : WastefulTransfers C G lam) (hlam : 0 ≤ lam) (hl : l ∈ C.feasible)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hcover : ∀ s, lam * lossOf C G l l' s ≤ gainOf C G l l' s)
    (hgt : ∃ s, lam * lossOf C G l l' s < gainOf C G l l' s) : MadeWhole C l l' :=
  madeWhole_of_costly hT.costly hlam hl hl' hout hcover hgt

theorem madeWhole_of_sharesGain (h : SharesGain C G l l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hgt : ∃ s, total C G l s < total C G l' s) : MadeWhole C l l' :=
  madeWhole_iff.2 (h.paretoBetter hout hgt)

theorem madeWhole_of_boundedRedistributable (hR : BoundedRedistributable C G l') (hl : l ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hge : ∀ s, total C G l s ≤ total C G l' s)
    (hgt : ∃ s, total C G l s < total C G l' s) : MadeWhole C l l' :=
  madeWhole_of_sharesGain (hR.sharesGain hl hge) hout hgt

theorem madeWhole_of_bounded (hB : BoundedTransfers C G) (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hge : ∀ s, total C G l s ≤ total C G l' s)
    (hgt : ∃ s, total C G l s < total C G l' s) : MadeWhole C l l' :=
  madeWhole_of_boundedRedistributable (hB.boundedRedistributable hl') hl hout hge hgt

theorem madeWhole_of_redistributable (hR : Redistributable C G l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hge : ∀ s, total C G l s ≤ total C G l' s)
    (hgt : ∃ s, total C G l s < total C G l' s) : MadeWhole C l l' :=
  madeWhole_of_sharesGain (hR.sharesGain hge) hout hgt

theorem madeWhole_of_transfers (hT : Transfers C G) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hge : ∀ s, total C G l s ≤ total C G l' s)
    (hgt : ∃ s, total C G l s < total C G l' s) : MadeWhole C l l' :=
  madeWhole_of_redistributable (hT l' hl') hout hge hgt

theorem madeWhole_of_tu (hT : TU C G) (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hge : ∀ s, total C G l s ≤ total C G l' s)
    (hgt : ∃ s, total C G l s < total C G l' s) : MadeWhole C l l' :=
  madeWhole_of_sharesGain (hT.sharesGains l hl l' hl' hge) hout hgt

theorem MadeWhole.exists_superior (h : MadeWhole C l l') : ∃ l'' ∈ C.feasible, C.Superior l'' l :=
  let ⟨l'', hl'', hp⟩ := madeWhole_iff.1 h
  ⟨l'', hl'', superior_of_paretoBetter (C := C) hp⟩

theorem not_justified_of_madeWhole (h : MadeWhole C l l') : ¬ C.Justified l := fun hj =>
  hj.efficient (madeWhole_iff.1 h)

theorem not_justified_of_madeWhole_apg (cap : W.Being → Prop) (h : MadeWhole C l l') : ¬ C.JustifiedAPG cap l :=
  fun hj =>
    let ⟨l'', hl'', hp⟩ := madeWhole_iff.1 h
    hj.2 l'' hl'' (ReadingsDerived.superiorAPG_of_paretoBetter cap hp)

theorem MadeWhole.rescaled (h : MadeWhole C l l') (f : W.Being → ℝ → ℝ) (hf : ∀ b, StrictMono (f b)) :
    ∃ l'' ∈ C.feasible, (∀ s b, f b (C.welfare l s b) ≤ f b (C.welfare l'' s b)) ∧
      ∃ s b, f b (C.welfare l s b) < f b (C.welfare l'' s b) :=
  let ⟨l'', hl'', hp, s, b, hlt⟩ := madeWhole_iff.1 h
  ⟨l'', hl'', fun s b => (hf b).monotone (hp s b), s, b, hf b hlt⟩

theorem not_justifiedWithin_of_madeWhole {S : Set C.Law}
    (h : ∃ l'' ∈ C.feasible, l'' ∈ S ∧ C.ParetoBetter l'' l) : ¬ C.JustifiedWithin S l := fun hj =>
  let ⟨l'', hl'', hS, hp⟩ := h
  hj.2.2 l'' hl'' hS (superior_of_paretoBetter (C := C) hp)

theorem not_mem_orderOfDecision_of_madeWhole (h : MadeWhole C l l')
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) {S : Set C.Law} (hS : ∀ k ∈ S, C.Justified k)
    (compt : C.State → W.Being → Prop) (t : ℝ) : l ∉ C.OrderOfDecision A S compt t := fun hm =>
  not_justified_of_madeWhole h (hS l hm.1)

theorem not_mem_orderOfDecision_of_madeWhole_apg (cap : W.Being → Prop) (h : MadeWhole C l l')
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) {S : Set C.Law} (hS : ∀ k ∈ S, C.JustifiedAPG cap k)
    (compt : C.State → W.Being → Prop) (t : ℝ) : l ∉ C.OrderOfDecision A S compt t := fun hm =>
  not_justified_of_madeWhole_apg cap h (hS l hm.1)

theorem not_justified_of_payback (h : Payback C G lam l l') (hlam : 0 ≤ lam)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hcover : ∀ s, lam * lossOf C G l l' s ≤ gainOf C G l l' s)
    (hgt : ∃ s, lam * lossOf C G l l' s < gainOf C G l l' s) : ¬ C.Justified l :=
  not_justified_of_madeWhole (h.madeWhole hlam hout hcover hgt)

def ProspectsWhole (C : Contract W) (l : C.Law) : Prop :=
  ∃ l'' ∈ C.feasible, (∀ φ, Chooser φ → ∀ b, C.expect φ l b ≤ C.expect φ l'' b) ∧
    ∃ φ, Chooser φ ∧ ∃ b, C.expect φ l b < C.expect φ l'' b

theorem not_justified_of_prospectsWhole (h : ProspectsWhole C l) : ¬ C.Justified l :=
  let ⟨_, hl'', hle, _, hφ, _, hlt⟩ := h
  not_justified_of_superior hl'' (superior_of_expect' hle hφ hlt)

theorem MadeWhole.prospectsWhole (h : MadeWhole C l l') : ProspectsWhole C l := by
  obtain ⟨l'', hl'', hp, s, b, hlt⟩ := madeWhole_iff.1 h
  refine ⟨l'', hl'', fun φ hφ b => Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (hφ.1 (hp s b)) (C.prob_pos s).le, id, chooser_id, b, ?_⟩
  exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hp s b) (C.prob_pos s).le)
    ⟨s, C.mem_states s, mul_lt_mul_of_pos_left hlt (C.prob_pos s)⟩

theorem prospectsWhole_of_sure {l'' : C.Law} (hl'' : l'' ∈ C.feasible)
    (h : ∀ b, (∀ s, C.welfare l s b ≤ C.welfare l'' s b) ∨
      ∃ c, (∀ s, c ≤ C.welfare l'' s b) ∧ ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c)
    (hlt : ∃ b, C.expWelfare l b < C.expWelfare l'' b) : ProspectsWhole C l := by
  refine ⟨l'', hl'', fun φ hφ b => ?_, id, chooser_id, hlt⟩
  rcases h b with h | ⟨c, h1, h2⟩
  · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h s)) (C.prob_pos s).le
  · exact expect_le_of_floor (x := c) h1 h2 hφ

open Classical in

def PaidSure (C : Contract W) (G : Finset W.Being) (l' : C.Law) (c : W.Being → ℝ) : Prop :=
  ∃ l'' ∈ C.feasible, ∀ s b, C.welfare l'' s b = if b ∈ G then c b else C.welfare l' s b

theorem PaidSure.floor {lE : C.Law} {c : W.Being → ℝ} (h : PaidSure C G lE c) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lE s b)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c b) :
    ∃ l'' ∈ C.feasible, (∀ s, ∀ b ∈ G, C.welfare l'' s b = c b) ∧
      ∀ φ, Chooser φ → ∀ b, C.expect φ l b ≤ C.expect φ l'' b := by
  obtain ⟨l'', hl'', hw⟩ := h
  have hin : ∀ s, ∀ b ∈ G, C.welfare l'' s b = c b := fun s b hb => by rw [hw s b, ite_eq_left hb]
  refine ⟨l'', hl'', hin, fun φ hφ b => ?_⟩
  by_cases hb : b ∈ G
  · exact expect_le_of_floor (x := c b) (fun s => (hin s b hb).ge) (hmean b hb) hφ
  · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (hφ.1 (by rw [hw s b, ite_eq_right hb]; exact hout s b hb)) (C.prob_pos s).le

theorem PaidSure.not_justified {lE : C.Law} {c : W.Being → ℝ} (h : PaidSure C G lE c)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lE s b)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hlt : ∑ s ∈ C.states, C.prob s * C.welfare l s b₀ < mass C * c b₀) : ¬ C.Justified l := by
  obtain ⟨l'', hl'', hin, hle⟩ := h.floor hout hmean
  refine not_justified_of_prospectsWhole ⟨l'', hl'', hle, id, chooser_id, b₀, ?_⟩
  have e1 : C.expect id l'' b₀ = mass C * c b₀ := by
    show ∑ s ∈ C.states, C.prob s * id (C.welfare l'' s b₀) = mass C * c b₀
    rw [mass, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by simp only [id, hin s b₀ hb₀]
  rw [e1]; exact hlt

theorem PaidSure.not_justified_of_risk {lE : C.Law} {c : W.Being → ℝ} (h : PaidSure C G lE c)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lE s b)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    {s₁ s₂ : C.State} (hrisk : C.welfare l s₁ b₀ ≠ C.welfare l s₂ b₀) : ¬ C.Justified l := by
  obtain ⟨l'', hl'', hin, hle⟩ := h.floor hout hmean
  obtain ⟨s₀, hs₀⟩ := General.CostlyCover.exists_below_of_risk (hmean b₀ hb₀) hrisk
  refine not_justified_of_prospectsWhole ⟨l'', hl'', hle, fun z => min z (c b₀), chooser_min _, b₀, ?_⟩
  unfold Contract.expect
  refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
    ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
  · rw [hin s b₀ hb₀]; simp only [min_self]; exact min_le_right _ _
  · rw [hin s₀ b₀ hb₀]; simp only [min_self, min_eq_left hs₀.le]; exact hs₀

theorem prospectsWhole_of_sharesSure {τ0 : ℝ} (h : SharesSure C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hsure : ∀ s, total C G l' s = τ0)
    (hmean : ∑ s ∈ C.states, C.prob s * total C G l s < mass C * τ0) : ProspectsWhole C l := by
  obtain ⟨l'', hl'', τ, hτ, hw, c, hc⟩ := h
  have hin : ∀ b ∈ G, C.expWelfare l'' b = mass C * c b := fun b hb => by
    unfold Contract.expWelfare mass
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by rw [(hc b hb).1 s]
  refine prospectsWhole_of_sure hl'' (fun b => ?_) ?_
  · by_cases hb : b ∈ G
    · exact Or.inr ⟨c b, fun s => ((hc b hb).1 s).ge, (hc b hb).2⟩
    · exact Or.inl fun s => by rw [hw s b, ite_eq_right hb, add_zero]; exact hout s b hb
  · have hne : C.states.Nonempty := by
      rcases C.states.eq_empty_or_nonempty with he | hne
      · exfalso; simp [he, mass] at hmean
      · exact hne
    obtain ⟨s0, -⟩ := hne
    have htot : τ0 = ∑ b ∈ G, c b := by
      rw [← hsure s0, ← add_zero (total C G l' s0), ← hτ s0, ← total_withTransfers hw s0]
      exact Finset.sum_congr rfl fun b hb => (hc b hb).1 s0
    have hswap : ∑ s ∈ C.states, C.prob s * total C G l s = ∑ b ∈ G, C.expWelfare l b := by
      unfold Contract.expWelfare
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => by rw [total, Finset.mul_sum]
    rw [hswap, htot, Finset.mul_sum] at hmean
    obtain ⟨b, hb, hlt⟩ := Finset.exists_lt_of_sum_lt hmean
    exact ⟨b, by rw [hin b hb]; exact hlt⟩

def Repaid (C : Contract W) (G : Finset W.Being) (lam : ℝ) (l l' : C.Law) : Prop :=
  ∃ l'' ∈ C.feasible, (∀ s, ∀ b ∉ G, C.welfare l' s b ≤ C.welfare l'' s b) ∧
    (∀ b ∈ G, (∀ s, C.welfare l s b ≤ C.welfare l'' s b) ∨
      ∃ c, (∀ s, c ≤ C.welfare l'' s b) ∧ ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c) ∧
    ∑ s ∈ C.states, C.prob s * (total C G l' s - (lam - 1) * lossOf C G l l' s) ≤
      ∑ s ∈ C.states, C.prob s * total C G l'' s

theorem sum_prob_total (l : C.Law) : ∑ s ∈ C.states, C.prob s * total C G l s = ∑ b ∈ G, C.expWelfare l b := by
  unfold Contract.expWelfare
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => by rw [total, Finset.mul_sum]

theorem repaid_of_check {l'' : C.Law} (hl'' : l'' ∈ C.feasible) (ho : ∀ s, ∀ b ∉ G, C.welfare l' s b ≤ C.welfare l'' s b)
    (h : ∀ b ∈ G, (∀ s, C.welfare l s b ≤ C.welfare l'' s b) ∨
      ∃ c, (∀ s, c ≤ C.welfare l'' s b) ∧ ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c)
    (hc : ∀ s, total C G l' s - (lam - 1) * lossOf C G l l' s ≤ total C G l'' s) : Repaid C G lam l l' :=
  ⟨l'', hl'', ho, h, Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hc s) (C.prob_pos s).le⟩

theorem repaid_of_sharesGain (h : SharesGain C G l l') : Repaid C G 1 l l' := by
  obtain ⟨l'', hl'', τ, h0, hw, hge⟩ := h
  refine repaid_of_check hl'' (fun s b hb => by rw [hw s b, ite_eq_right hb, add_zero])
    (fun b hb => Or.inl fun s => hge s b hb) fun s => ?_
  rw [total_withTransfers hw s, h0 s]; linarith

theorem Payback.repaid (h : Payback C G lam l l') (hlam : 0 ≤ lam)
    (hcover : ∀ s, lam * lossOf C G l l' s ≤ gainOf C G l l' s) : Repaid C G lam l l' := by
  classical
  have key : ∀ s, ∑ b ∈ G, paybackScheme C G lam l l' s b = lossOf C G l l' s - lam * lossOf C G l l' s := fun s => by
    unfold paybackScheme
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    show lossOf C G l l' s - lam * lossOf C G l l' s / gainOf C G l l' s * gainOf C G l l' s = _
    rcases (gainOf_nonneg (C := C) (G := G) (l := l) (l' := l') s).eq_or_lt with h0 | hpos
    · have h1 := hcover s
      have h2 := mul_nonneg hlam (lossOf_nonneg (C := C) (G := G) (l := l) (l' := l') s)
      rw [← h0] at h1 ⊢
      rw [mul_zero, le_antisymm h1 h2]
    · rw [div_mul_cancel₀ _ hpos.ne']
  obtain ⟨l'', hl'', hw⟩ := h
  refine repaid_of_check hl'' (fun s b hb => by rw [hw s b, ite_eq_right hb, add_zero]) (fun b hb => Or.inl fun s => ?_)
    fun s => ?_
  · rw [hw s b, ite_eq_left hb, add_paybackScheme]
    have h1 := div_le_one_of_le₀ (hcover s) (gainOf_nonneg s)
    have := mul_nonneg (sub_nonneg.2 h1) (le_max_right (C.welfare l' s b - C.welfare l s b) 0)
    linarith
  · have h1 : total C G l'' s = total C G l' s + ∑ b ∈ G, paybackScheme C G lam l l' s b := by
      unfold total
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b hb => by rw [hw s b, ite_eq_left hb]
    rw [h1, key s]; linarith

theorem Repaid.prospectsWhole (h : Repaid C G lam l l') (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hgt : ∑ s ∈ C.states, C.prob s * (lam * lossOf C G l l' s) < ∑ s ∈ C.states, C.prob s * gainOf C G l l' s) :
    ProspectsWhole C l := by
  obtain ⟨l'', hl'', ho, hin, hsum⟩ := h
  refine ⟨l'', hl'', fun φ hφ b => ?_, id, chooser_id, ?_⟩
  · by_cases hb : b ∈ G
    · rcases hin b hb with h | ⟨c, h1, h2⟩
      · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h s)) (C.prob_pos s).le
      · exact expect_le_of_floor (x := c) h1 h2 hφ
    · exact Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (hφ.1 ((hout s b hb).trans (ho s b hb))) (C.prob_pos s).le
  · have h1 : ∑ s ∈ C.states, C.prob s * total C G l s < ∑ s ∈ C.states, C.prob s * total C G l'' s := by
      refine lt_of_lt_of_le ?_ hsum
      have h2 : ∑ s ∈ C.states, C.prob s * (total C G l' s - (lam - 1) * lossOf C G l l' s) =
          ∑ s ∈ C.states, C.prob s * total C G l s + (∑ s ∈ C.states, C.prob s * gainOf C G l l' s -
            ∑ s ∈ C.states, C.prob s * (lam * lossOf C G l l' s)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        have := gainOf_sub_lossOf (C := C) (G := G) (l := l) (l' := l') s
        have e : total C G l' s = total C G l s + (gainOf C G l l' s - lossOf C G l l' s) := by linarith
        rw [e]; ring
      rw [h2]; linarith
    rw [sum_prob_total, sum_prob_total] at h1
    obtain ⟨b, -, hb⟩ := Finset.exists_lt_of_sum_lt h1
    exact ⟨b, hb⟩

theorem not_justified_of_repaid_mean (h : Repaid C G lam l l') (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hgt : ∑ s ∈ C.states, C.prob s * (lam * lossOf C G l l' s) < ∑ s ∈ C.states, C.prob s * gainOf C G l l' s) :
    ¬ C.Justified l := not_justified_of_prospectsWhole (h.prospectsWhole hout hgt)

theorem not_justified_of_repaid (h : Repaid C G lam l l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hcover : ∀ s, lam * lossOf C G l l' s ≤ gainOf C G l l' s)
    (hgt : ∃ s, lam * lossOf C G l l' s < gainOf C G l l' s) : ¬ C.Justified l :=
  let ⟨s, hs⟩ := hgt
  not_justified_of_repaid_mean h hout (Finset.sum_lt_sum
    (fun s _ => mul_le_mul_of_nonneg_left (hcover s) (C.prob_pos s).le)
    ⟨s, C.mem_states s, mul_lt_mul_of_pos_left hs (C.prob_pos s)⟩)

theorem not_justified_of_repaid_one (h : Repaid C G 1 l l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) : ¬ C.Justified l := by
  have k := fun s => gainOf_sub_lossOf (C := C) (G := G) (l := l) (l' := l') s
  exact not_justified_of_repaid h hout (fun s => by linarith [k s, hge s]) (hgt.imp fun s hs => by linarith [k s])

def Lifted (C : Contract W) (G : Finset W.Being) (l k : C.Law) : Prop :=
  (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare k s b) ∧ ∃ m,
    (∀ s, ∀ b ∈ G, C.welfare k s b < C.welfare l s b → m ≤ C.welfare k s b) ∧
    ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 * max (C.welfare l i.1 i.2 - C.welfare k i.1 i.2) 0 ≤
      ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 *
        max (min (C.welfare k i.1 i.2) m - min (C.welfare l i.1 i.2) m) 0 ∧
    ∃ s b, C.welfare l s b < m ∧ C.welfare l s b < C.welfare k s b

theorem superior_of_lifted {k : C.Law} (h : Lifted C G l k) : C.Superior k l := by
  classical
  obtain ⟨hout, m, hlow, hsum, s₀, b₀, hs1, hs2⟩ := h
  have hlow' : ∀ s b, C.welfare k s b < C.welfare l s b → b ∈ G ∧ m ≤ C.welfare k s b := fun s b h => by
    by_cases hb : b ∈ G
    · exact ⟨hb, hlow s b hb h⟩
    · exact absurd (hout s b hb) (not_le.2 h)
  constructor
  · refine Prefers.of_ge (G.sup W.gen) fun T hT φ hφ => ?_
    have hG : C.states ×ˢ G ⊆ C.states ×ˢ W.upto T :=
      Finset.product_subset_product_right fun b hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT)
    rw [Contract.value_eq_sum_prod, Contract.value_eq_sum_prod]
    refine ExchangeMoves.capped_weak (P := C.states ×ˢ W.upto T) (w := fun i => C.prob i.1 * C.chance i.2)
      (x := fun i => C.welfare k i.1 i.2) (y := fun i => C.welfare l i.1 i.2) (m := m)
      (fun i _ => (weight_pos i.1 i.2).le) (fun i _ hi => (hlow' i.1 i.2 hi).2) ?_ φ hφ
    refine le_trans (le_of_eq ?_) (hsum.trans (Finset.sum_le_sum_of_subset_of_nonneg hG fun i _ _ =>
      mul_nonneg (weight_pos i.1 i.2).le (le_max_right _ _)))
    refine (Finset.sum_subset hG fun i hi hn => ?_).symm
    have hb : i.2 ∉ G := fun hb => hn (Finset.mem_product.2 ⟨(Finset.mem_product.1 hi).1, hb⟩)
    rw [max_eq_right (sub_nonpos.2 (hout i.1 i.2 hb)), mul_zero]
  · have hle : ∀ s b, min (C.welfare l s b) m ≤ min (C.welfare k s b) m := fun s b => by
      rcases lt_or_ge (C.welfare k s b) (C.welfare l s b) with h | h
      · rw [min_eq_right (hlow' s b h).2]; exact min_le_right _ _
      · exact min_le_min_right m h
    refine ⟨fun z => min z m, chooser_min m, Filter.eventually_atTop.2 ⟨W.gen b₀, fun T hT => ?_⟩⟩
    refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hle s b) (weight_pos s b).le) ⟨s₀, C.mem_states s₀, ?_⟩
    refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle s₀ b) (weight_pos s₀ b).le)
      ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (weight_pos s₀ b₀)⟩
    show min (C.welfare l s₀ b₀) m < min (C.welfare k s₀ b₀) m
    rw [min_eq_left hs1.le]
    exact lt_min hs2 hs1

theorem not_justified_of_lifted {k : C.Law} (hk : k ∈ C.feasible) (h : Lifted C G l k) : ¬ C.Justified l :=
  not_justified_of_superior hk (superior_of_lifted h)

theorem MadeWhole.lifted (h : MadeWhole C l l') : ∃ k ∈ C.feasible, Lifted C ∅ l k := by
  obtain ⟨k, hk, hp, s, b, hlt⟩ := madeWhole_iff.1 h
  exact ⟨k, hk, fun s b _ => hp s b, C.welfare l s b + 1, fun s b hb => absurd hb (Finset.notMem_empty b),
    by simp, s, b, by linarith, hlt⟩

theorem rejected_or_split (hl' : l' ∈ C.feasible) (ho : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hnet : 0 < BareAnyTwo.net C G (C.welfare l') (C.welfare l)) :
    ¬ C.Justified l ∨ (¬ MadeWhole C l l' ∧ ¬ BareAnyTwo.Borne (C := C) (C.welfare l') (C.welfare l) ∧
      (∃ k, ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 * min (C.welfare l' i.1 i.2) k <
        ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 * min (C.welfare l i.1 i.2) k) ∧
      ¬ C.Superior l' l ∧ ¬ C.Superior l l') := by
  by_cases hj : C.Justified l
  · refine Or.inr ⟨fun h => not_justified_of_madeWhole h hj, fun h => BareAnyTwo.not_justified_of_net ho h hnet hl' hj,
      ?_, fun h => not_justified_of_superior hl' h hj, ?_⟩
    · by_contra hno
      have hp := (BareAnyTwo.prefers_iff_caps ho).2 fun k => not_lt.1 fun h => hno ⟨k, h⟩
      refine not_justified_of_superior hl' ⟨hp, id, chooser_id, ?_⟩ hj
      filter_upwards [BareAnyTwo.value_id_sub ho] with T hT
      linarith
    · refine BareAnyTwo.not_superior_of_net_neg (fun s b hb => (ho s b hb).symm) ?_
      have : BareAnyTwo.net C G (C.welfare l) (C.welfare l') = -BareAnyTwo.net C G (C.welfare l') (C.welfare l) := by
        unfold BareAnyTwo.net
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      linarith
  · exact Or.inl hj

theorem justified_iff_of_two (hf : C.feasible = {l', l}) (ho : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hnet : 0 < BareAnyTwo.net C G (C.welfare l') (C.welfare l)) :
    C.Justified l ↔ ∃ k, ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 * min (C.welfare l' i.1 i.2) k <
        ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 * min (C.welfare l i.1 i.2) k := by
  have hl' : l' ∈ C.feasible := by rw [hf]; exact Or.inl rfl
  constructor
  · intro hj
    rcases rejected_or_split hl' ho hnet with h | h
    · exact absurd hj h
    · exact h.2.2.1
  · rintro ⟨k, hk⟩
    refine ⟨by rw [hf]; exact Or.inr rfl, fun m hm hs => ?_⟩
    rw [hf] at hm
    rcases hm with rfl | rfl
    · exact absurd ((BareAnyTwo.prefers_iff_caps ho).1 hs.1 k) (not_le.2 hk)
    · exact superior_irrefl _ hs

theorem net_pos_of_cover {c₀ : ℝ} (hc : ∀ b ∈ G, C.chance b = c₀) (hc₀ : 0 < c₀) (hlam : 1 ≤ lam)
    (hcover : ∀ s, lam * lossOf C G l l' s ≤ gainOf C G l l' s)
    (hgt : ∃ s, lam * lossOf C G l l' s < gainOf C G l l' s) :
    0 < BareAnyTwo.net C G (C.welfare l') (C.welfare l) := by
  have e : BareAnyTwo.net C G (C.welfare l') (C.welfare l) =
      ∑ s ∈ C.states, C.prob s * c₀ * (gainOf C G l l' s - lossOf C G l l' s) := by
    unfold BareAnyTwo.net
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [gainOf_sub_lossOf]
    unfold total
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [hc b hb]
  have hl : ∀ s, lossOf C G l l' s ≤ lam * lossOf C G l l' s := fun s => by
    nlinarith [lossOf_nonneg (C := C) (G := G) (l := l) (l' := l') s]
  rw [e]
  obtain ⟨s₀, hs₀⟩ := hgt
  refine Finset.sum_pos' (fun s _ => mul_nonneg (mul_pos (C.prob_pos s) hc₀).le ?_)
    ⟨s₀, C.mem_states s₀, mul_pos (mul_pos (C.prob_pos s₀) hc₀) ?_⟩
  · linarith [hl s, hcover s]
  · linarith [hl s₀]

namespace Models

open Worlds.Gen3 (world B3 econS econS_value)

noncomputable def wTwo (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then ![3, 1 / 2, 0] b else ![1, 1, 0] b

noncomputable abbrev cTwo : Contract world := econS Bool Set.univ wTwo

noncomputable def wThree (lam : ℝ) (l : Option Bool) (s : Fin 3) (b : B3) : ℝ :=
  l.elim (![3 - lam / 2, 1, 0] b) fun l => wTwo l s b

noncomputable abbrev cThree (lam : ℝ) : Contract world := econS (Option Bool) Set.univ (wThree lam)

theorem gain_two (s : cTwo.State) : gainOf cTwo {0, 1} false true s = 2 := by
  unfold gainOf; rw [Finset.sum_pair (by decide)]; norm_num [wTwo]

theorem loss_two (s : cTwo.State) : lossOf cTwo {0, 1} false true s = 1 / 2 := by
  unfold lossOf; rw [Finset.sum_pair (by decide)]; norm_num [wTwo]

theorem gain_three (lam : ℝ) (s : (cThree lam).State) : gainOf (cThree lam) {0, 1} (some false) (some true) s = 2 := by
  unfold gainOf; rw [Finset.sum_pair (by decide)]; norm_num [wThree, wTwo]

theorem loss_three (lam : ℝ) (s : (cThree lam).State) :
    lossOf (cThree lam) {0, 1} (some false) (some true) s = 1 / 2 := by
  unfold lossOf; rw [Finset.sum_pair (by decide)]; norm_num [wThree, wTwo]

theorem not_provable :
    (∀ s, 4 * lossOf cTwo {0, 1} false true s = gainOf cTwo {0, 1} false true s) ∧ ¬ MadeWhole cTwo false true ∧
      (∀ lam, lam < 4 → ¬ Payback cTwo {0, 1} lam false true) ∧ cTwo.Justified false ∧ cTwo.Justified true := by
  have hJ : cTwo.Justified false := by
    refine ⟨Set.mem_univ _, fun l' _ hs => ?_⟩
    cases l'
    · exact superior_irrefl _ hs
    · obtain ⟨T, hT, h1⟩ := ((hs.1.apply _ (chooser_min 1)).and (eventually_ge_atTop 1)).exists
      rw [econS_value h1, econS_value h1] at hT
      norm_num [wTwo, Fin.sum_univ_three] at hT
  have hJ' : cTwo.Justified true := by
    refine ⟨Set.mem_univ _, fun l' _ hs => ?_⟩
    cases l'
    · obtain ⟨T, hT, h1⟩ := ((hs.1.apply _ chooser_id).and (eventually_ge_atTop 1)).exists
      rw [econS_value h1, econS_value h1] at hT
      norm_num [wTwo, Fin.sum_univ_three] at hT
    · exact superior_irrefl _ hs
  refine ⟨fun s => by rw [gain_two, loss_two]; norm_num, fun h => not_justified_of_madeWhole h hJ, ?_, hJ, hJ'⟩
  rintro lam hlam ⟨k, -, hk⟩
  have h0 := hk 0 0
  have h1 := hk 0 1
  rw [ite_eq_left (by simp), add_paybackScheme, gain_two, loss_two] at h0 h1
  cases k <;> norm_num [wTwo] at h0 h1
  linarith

theorem pair_without_premise {lam : ℝ} (h1 : 1 ≤ lam) (h4 : lam < 4) :
    Payback (cThree lam) {0, 1} lam (some false) (some true) ∧ MadeWhole (cThree lam) (some false) (some true) ∧
      ¬ (cThree lam).Justified (some false) ∧ ¬ CostlyTransfers (cThree lam) {0, 1} lam := by
  classical
  have hP : Payback (cThree lam) {0, 1} lam (some false) (some true) := by
    refine ⟨none, Set.mem_univ _, fun s b => ?_⟩
    fin_cases b
    · rw [ite_eq_left (by simp), add_paybackScheme, gain_three, loss_three]
      norm_num [wThree, wTwo]; ring
    · rw [ite_eq_left (by simp), add_paybackScheme, gain_three, loss_three]
      norm_num [wThree, wTwo]
    · rw [ite_eq_right (by simp)]
      norm_num [wThree, wTwo]
  have hM : MadeWhole (cThree lam) (some false) (some true) := by
    refine hP.madeWhole (by linarith) (fun s b hb => ?_) (fun s => ?_) ⟨0, ?_⟩
    · fin_cases b
      · simp at hb
      · simp at hb
      · norm_num [wThree, wTwo]
    · rw [gain_three, loss_three]; linarith
    · rw [gain_three, loss_three]; linarith
  refine ⟨hP, hM, not_justified_of_madeWhole hM, fun hT => ?_⟩

  let τ : (cThree lam).State → world.Being → ℝ := fun _ b => ![-lam / 4, 1 / 4, 0] b
  obtain ⟨k, -, hk⟩ := hT (some true) (Set.mem_univ _) τ (fun s => by
      unfold paid received
      rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      simp only [τ, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ -(-lam / 4)), max_eq_right (by norm_num : -(1 / 4 : ℝ) ≤ 0),
        max_eq_right (by linarith : -lam / 4 ≤ (0 : ℝ)), max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      ring) (fun s b hb => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · refine withinReach_of_between (l₁ := some false) (l₂ := some true) (Set.mem_univ _) (Set.mem_univ _) ?_ ?_ <;>
          norm_num [wThree, wTwo, τ] <;> linarith
      · refine withinReach_of_between (l₁ := some true) (l₂ := some false) (Set.mem_univ _) (Set.mem_univ _) ?_ ?_ <;>
          norm_num [wThree, wTwo, τ])
  have hk1 := hk 0 1
  rw [ite_eq_left (by simp)] at hk1
  rcases k with _ | _ | _ <;> norm_num [wThree, wTwo, τ] at hk1

noncomputable def wPart (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then ![2, 1, 0] b else ![0, 2, 0] b

theorem part_payment : ¬ (econS Bool Set.univ wPart).Justified false ∧ ¬ MadeWhole (econS Bool Set.univ wPart) false true := by
  constructor
  · refine not_justified_of_lifted (G := {0, 1}) (k := true) (Set.mem_univ _) ⟨fun s b hb => ?_, 1, fun s b hb h => ?_, ?_,
      0, 0, by norm_num [wPart], by norm_num [wPart]⟩
    · fin_cases b
      · simp at hb
      · simp at hb
      · norm_num [wPart]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · norm_num [wPart] at h
      · norm_num [wPart]
    · rw [Finset.sum_product, Finset.sum_product]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      norm_num [wPart]
  · rw [madeWhole_iff]
    rintro ⟨k, -, hk, s, b, hlt⟩
    cases k
    · exact lt_irrefl _ hlt
    · have := hk 0 1
      norm_num [wPart] at this

noncomputable def wRisk (l : Bool) (s : Fin 3) (b : B3) : ℝ := if l then ![5 / 2, 1, 0] b else ![![0, 3, 3] s, 1, 0] b

theorem insurance : ¬ (econS Bool Set.univ wRisk).Justified false ∧ ¬ MadeWhole (econS Bool Set.univ wRisk) false true := by
  constructor
  · refine not_justified_of_prospectsWhole (prospectsWhole_of_sure (l'' := true) (Set.mem_univ _) (fun b => ?_) ⟨0, ?_⟩)
    · fin_cases b
      · refine Or.inr ⟨5 / 2, fun s => ?_, ?_⟩
        · norm_num [wRisk]
        · unfold Contract.mass
          show ∑ s : Fin 3, _ ≤ (∑ s : Fin 3, _) * _
          norm_num [wRisk, Fin.sum_univ_three]
      · exact Or.inl fun s => by norm_num [wRisk]
      · exact Or.inl fun s => by norm_num [wRisk]
    · unfold Contract.expWelfare
      show ∑ s : Fin 3, _ < ∑ s : Fin 3, _
      norm_num [wRisk, Fin.sum_univ_three]
  · rw [madeWhole_iff]
    rintro ⟨k, -, hk, s, b, hlt⟩
    cases k
    · exact lt_irrefl _ hlt
    · have := hk 1 0
      norm_num [wRisk] at this

noncomputable def wFlat (l : Option Bool) (s : Fin 3) (b : B3) : ℝ :=
  l.elim (![5 / 2, 5 / 2, 0] b) fun l => if l then ![0, 5, 0] b else ![![0, 3, 3] s, 1, 0] b

theorem nobody_whole : ¬ MadeWhole (econS (Option Bool) Set.univ wFlat) (some false) (some true) := by
  rw [madeWhole_iff]
  rintro ⟨k, -, hk, s, b, hlt⟩
  have h1 := hk (1 : Fin 3) 0
  rcases k with _ | _ | _
  · norm_num [wFlat] at h1
  · exact lt_irrefl _ hlt
  · norm_num [wFlat] at h1

theorem flat_payment : Repaid (econS (Option Bool) Set.univ wFlat) {0, 1} 1 (some false) (some true) ∧
    ¬ (econS (Option Bool) Set.univ wFlat).Justified (some false) ∧
    ¬ Payback (econS (Option Bool) Set.univ wFlat) {0, 1} 1 (some false) (some true) ∧
    ¬ MadeWhole (econS (Option Bool) Set.univ wFlat) (some false) (some true) := by
  have ht : ∀ (l : Option Bool) (s : Fin 3), total (econS (Option Bool) Set.univ wFlat) {0, 1} l s = wFlat l s 0 + wFlat l s 1 :=
    fun l s => Finset.sum_pair (by decide)
  have hR : Repaid (econS (Option Bool) Set.univ wFlat) {0, 1} 1 (some false) (some true) := by
    refine repaid_of_check (l'' := none) (Set.mem_univ _) (fun s b hb => ?_) (fun b hb => ?_) (fun s => ?_)
    · fin_cases b
      · simp at hb
      · simp at hb
      · norm_num [wFlat]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · refine Or.inr ⟨5 / 2, fun s => by norm_num [wFlat], ?_⟩
        unfold Contract.mass
        show ∑ s : Fin 3, _ ≤ (∑ s : Fin 3, _) * _
        norm_num [wFlat, Fin.sum_univ_three]
      · exact Or.inl fun s => by norm_num [wFlat]
    · rw [ht, ht]; norm_num [wFlat]
  refine ⟨hR, not_justified_of_repaid_one hR (fun s b hb => ?_) (fun s => ?_) ⟨(0 : Fin 3), ?_⟩, ?_, ?_⟩
  · fin_cases b
    · simp at hb
    · simp at hb
    · norm_num [wFlat]
  · rw [ht, ht]; fin_cases s <;> norm_num [wFlat]
  · rw [ht, ht]; norm_num [wFlat]
  · intro h
    refine absurd (h.madeWhole zero_le_one (fun s b hb => ?_) (fun s => ?_) ⟨(0 : Fin 3), ?_⟩) ?_
    · fin_cases b
      · simp at hb
      · simp at hb
      · norm_num [wFlat]
    · have := gainOf_sub_lossOf (C := econS (Option Bool) Set.univ wFlat) (G := {0, 1}) (l := some false) (l' := some true) s
      rw [ht, ht] at this
      have h2 : (0 : ℝ) ≤ wFlat (some true) s 0 + wFlat (some true) s 1 - (wFlat (some false) s 0 + wFlat (some false) s 1) := by
        fin_cases s <;> norm_num [wFlat]
      linarith
    · have := gainOf_sub_lossOf (C := econS (Option Bool) Set.univ wFlat) (G := {0, 1}) (l := some false) (l' := some true)
        (0 : Fin 3)
      rw [ht, ht] at this
      have h2 : (0 : ℝ) < wFlat (some true) (0 : Fin 3) 0 + wFlat (some true) (0 : Fin 3) 1 -
          (wFlat (some false) (0 : Fin 3) 0 + wFlat (some false) (0 : Fin 3) 1) := by norm_num [wFlat]
      linarith
    · exact nobody_whole
  · exact nobody_whole

example : ¬ (cThree 2).Justified (some false) := by
  refine not_justified_of_payback (G := {0, 1}) (l' := some true)
    (pair_without_premise (lam := 2) (by norm_num) (by norm_num)).1 (by norm_num) (fun s b hb => ?_) (fun s => ?_) ⟨0, ?_⟩
  · fin_cases b
    · simp at hb
    · simp at hb
    · norm_num [wThree, wTwo]
  · rw [gain_three, loss_three]; norm_num
  · rw [gain_three, loss_three]; norm_num

example : ∃ k, ∑ i ∈ cTwo.states ×ˢ ({0, 1} : Finset B3), cTwo.prob i.1 * cTwo.chance i.2 * min (cTwo.welfare true i.1 i.2) k <
    ∑ i ∈ cTwo.states ×ˢ ({0, 1} : Finset B3), cTwo.prob i.1 * cTwo.chance i.2 * min (cTwo.welfare false i.1 i.2) k :=
  (justified_iff_of_two (C := cTwo) (l := false) (l' := true) (by ext x; cases x <;> simp)
    (fun s b hb => by
      fin_cases b
      · simp at hb
      · simp at hb
      · norm_num [wTwo])
    (net_pos_of_cover (lam := 2) (c₀ := 1) (fun _ _ => rfl) one_pos (by norm_num)
      (fun s => by rw [gain_two, loss_two]; norm_num) ⟨0, by rw [gain_two, loss_two]; norm_num⟩)).1 not_provable.2.2.2.1

end Models

end Lex.BareTransfers
