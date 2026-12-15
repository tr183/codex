import Lex.CriminalGeneral
import Lex.PropertyII
import Lex.Health
import Lex.Intermediaries
import Lex.CorporationsII
import Lex.CommercialFinance
import Lex.Family
import Lex.TortsII
import Lex.ContractsII
import Lex.TaxAdmin
import Lex.SharesGain

open Finset

namespace Lex.CivilGapsII

section RescueDamages

theorem rescues_damages_iff {c p F q D : ℝ} :
    CriminalGeneral.Rescues c 1 (p * F + q * D) ↔ c ≤ p * F + q * D := by
  unfold CriminalGeneral.Rescues
  rw [one_mul]

theorem damages_change_iff {c p F q D : ℝ} :
    (¬ CriminalGeneral.Rescues c p F ∧ CriminalGeneral.Rescues c 1 (p * F + q * D)) ↔
      p * F < c ∧ c ≤ p * F + q * D := by
  unfold CriminalGeneral.Rescues
  rw [one_mul, not_le]

theorem damages_band_nonempty {p F q D : ℝ} (hqD : 0 < q * D) :
    ∃ c, p * F < c ∧ c ≤ p * F + q * D :=
  ⟨p * F + q * D, by linarith, le_rfl⟩

theorem damages_lower_least {c p q D : ℝ} (hp : 0 < p) (hqD : 0 < q * D) : (c - q * D) / p < c / p :=
  div_lt_div_of_pos_right (by linarith) hp

theorem damages_less_loss (σ ρ c H q D : ℝ) :
    σ * (H - c) - ρ * (c - q * D) = (σ * (H - c) - ρ * c) + ρ * (q * D) := by
  ring

theorem damages_less_loss_strict {σ ρ c H q D : ℝ} (hρ : 0 < ρ) (hqD : 0 < q * D) :
    σ * (H - c) - ρ * c < σ * (H - c) - ρ * (c - q * D) := by
  nlinarith

variable {W : World} {C : Contract W}

theorem rescueAt_of_damages {lN lD : C.Law} {s : C.State} {r v : W.Being} {w c H : ℝ} (hcH : c ≤ H) (hc : 0 ≤ c)
    (hrN : C.welfare lN s r = w) (hvN : C.welfare lN s v = w - H) (hrD : C.welfare lD s r = w - c)
    (hvD : C.welfare lD s v = w) : CriminalGeneral.RescueAt C lN lD s r v := by
  unfold CriminalGeneral.RescueAt
  rw [hrN, hvN, hrD, hvD]
  refine ⟨by linarith, by linarith, by linarith⟩

theorem damages_superior {lN lD : C.Law} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hothers : ∀ s b, b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lD s b) {w c H : C.State → ℝ}
    (hc : ∀ s, 0 ≤ c s) (hcH : ∀ s, c s ≤ H s)
    (heach : ∀ s, (C.welfare lN s x = C.welfare lD s x ∧ C.welfare lN s y = C.welfare lD s y) ∨
      (∃ r v, ((r = x ∧ v = y) ∨ (r = y ∧ v = x)) ∧ C.welfare lN s r = w s ∧ C.welfare lN s v = w s - H s ∧
        C.welfare lD s r = w s - c s ∧ C.welfare lD s v = w s))
    (hgain : ∃ s, C.welfare lN s x + C.welfare lN s y < C.welfare lD s x + C.welfare lD s y)
    (hD : lD ∈ C.feasible) : C.Superior lD lN ∧ ¬ C.Justified lN := by
  have hR : CriminalGeneral.EasyRescue C lN lD x y := by
    refine ⟨hxy, hch, hothers, fun s => ?_, hgain⟩
    rcases heach s with ⟨h1, h2⟩ | ⟨r, v, hrv, h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1.le, h2.le⟩
    · have hA := rescueAt_of_damages (hcH s) (hc s) h1 h2 h3 h4
      rcases hrv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl hA)
      · exact Or.inr (Or.inr hA)
  exact ⟨hR.superior, hR.noDuty_not_justified hD⟩

end RescueDamages

section Exceptions

theorem money_exception_gain {aO kB L : ℝ} (h : aO < kB) (hL : aO < L) :
    PropertyII.borne aO L < PropertyII.borne kB L :=
  PropertyII.cheaper_avoider_lt h hL

theorem conduit_immunity {q v H φ κ c : ℝ} (hlaw : 0 ≤ (1 - q) * v * φ * (1 - κ)) (hc : 0 ≤ c) :
    Intermediaries.ntW q v H 0 φ κ c ≤ Intermediaries.immW q v H := by
  have h := Intermediaries.nt_sub_imm q v H 0 φ κ c
  linarith

theorem conduit_immunity_strict {q v H φ κ c : ℝ} (hlaw : 0 ≤ (1 - q) * v * φ * (1 - κ)) (hc : 0 < c) :
    Intermediaries.ntW q v H 0 φ κ c < Intermediaries.immW q v H := by
  have h := Intermediaries.nt_sub_imm q v H 0 φ κ c
  linarith

theorem devRisk_no_deterrence {c q A h : ℝ} (hc : 0 < c) : ¬ CostBenefit.Deters c 0 q A h := by
  intro hD
  have : c ≤ 0 * CostBenefit.liabPerHarm q A h := hD
  rw [zero_mul] at this
  linarith

theorem outsideApproval_gain {c Δb q A h p₀ p₁ k r e lag : ℝ} (hnd : ¬ CostBenefit.Deters c Δb q A h)
    (hlt : c + (r + e + lag) < (p₀ - p₁) * h + p₀ * k) :
    Health.costApprove c p₁ h r e lag < CostBenefit.costLiab c p₀ p₁ h k (CostBenefit.liabCare c Δb q A h) :=
  Health.approval_iff.2 (Or.inl ⟨hnd, hlt⟩)

theorem exchange_not_harmful (A D t : ℝ) : ¬ min (A - t + t) D < min A D := by
  intro h
  rw [CorporationsII.transfer_harm_iff] at h
  exact lt_irrefl t h.1

theorem support_deters_union {m : ℝ} (hm : 0 < m) : ∃ u, 0 < u ∧ u - m ≤ 0 :=
  ⟨m, hm, by linarith⟩

theorem unionCaused_gain {q R : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hR : 0 < R) :
    ∃ k, 0 < k ∧ k < R ∧ (1 - q) * R - k < 0 ∧ 0 < R - k :=
  Family.cohen hq hq1 hR

theorem selfSettled_harm_iff {A D t : ℝ} : min (A - t + 0) D < min A D ↔ 0 < t ∧ A - t < D := by
  rw [CorporationsII.transfer_harm_iff, add_zero]

end Exceptions

section ExclusionGeneral

variable {W : World} {C : Contract W} [DecidableEq W.Being]

structure ExclusionG (C : Contract W) (I M : Finset W.Being) (lo lz : C.Law) (g d : W.Being → ℝ) (mid : ℝ) :
    Prop where
  disj : Disjoint I M
  hg : ∀ b ∈ I, 0 ≤ g b
  hd : ∀ b ∈ M, 0 ≤ d b
  inc : ∀ s b, b ∈ I → C.welfare lz s b = C.welfare lo s b + g b
  mov : ∀ s b, b ∈ M → C.welfare lz s b = C.welfare lo s b - d b
  out : ∀ s b, b ∉ I ∪ M → C.welfare lz s b = C.welfare lo s b
  inc_above : ∀ s b, b ∈ I → mid ≤ C.welfare lo s b
  mov_below : ∀ s b, b ∈ M → C.welfare lo s b ≤ mid

variable {I M : Finset W.Being} {lo lz : C.Law} {g d : W.Being → ℝ} {mid : ℝ}

theorem ExclusionG.netGain (hE : ExclusionG C I M lo lz g d mid) :
    ∀ᶠ T in Filter.atTop, Contract.netGain C lz lo T = (∑ s ∈ C.states, C.prob s) *
      (∑ b ∈ I, C.chance b * g b - ∑ b ∈ M, C.chance b * d b) := by
  filter_upwards [Contract.eventually_value_sub (I ∪ M) (fun s b hb => hE.out s b hb) id] with T hT
  rw [← Contract.value_id_sub, hT]
  unfold Contract.delta
  have key : ∀ s, ∑ b ∈ I ∪ M, C.prob s * C.chance b * (id (C.welfare lz s b) - id (C.welfare lo s b)) =
      C.prob s * (∑ b ∈ I, C.chance b * g b - ∑ b ∈ M, C.chance b * d b) := by
    intro s
    rw [Finset.sum_union hE.disj]
    have h1 : ∑ b ∈ I, C.prob s * C.chance b * (id (C.welfare lz s b) - id (C.welfare lo s b)) =
        ∑ b ∈ I, C.prob s * (C.chance b * g b) := Finset.sum_congr rfl fun b hb => by
      simp only [id, hE.inc s b hb]
      ring
    have h2 : ∑ b ∈ M, C.prob s * C.chance b * (id (C.welfare lz s b) - id (C.welfare lo s b)) =
        ∑ b ∈ M, -(C.prob s * (C.chance b * d b)) := Finset.sum_congr rfl fun b hb => by
      simp only [id, hE.mov s b hb]
      ring
    rw [h1, h2, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl fun s _ => key s, ← Finset.sum_mul]

theorem ExclusionG.regressive (hE : ExclusionG C I M lo lz g d mid) : Contract.Regressive C lz lo mid := by
  intro s b
  unfold Contract.Sorted
  by_cases hI : b ∈ I
  · rw [hE.inc s b hI]
    exact ⟨fun _ => hE.inc_above s b hI, fun h => absurd h (by linarith [hE.hg b hI])⟩
  · by_cases hM : b ∈ M
    · rw [hE.mov s b hM]
      exact ⟨fun h => absurd h (by linarith [hE.hd b hM]), fun _ => hE.mov_below s b hM⟩
    · rw [hE.out s b (by simp only [Finset.mem_union, not_or]; exact ⟨hI, hM⟩)]
      exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩

theorem ExclusionG.not_justified (hE : ExclusionG C I M lo lz g d mid) (hlo : lo ∈ C.feasible)
    {b₀ : W.Being} (hb₀ : b₀ ∈ M) (hd₀ : 0 < d b₀) [Nonempty C.State]
    (hnet : ∑ b ∈ I, C.chance b * g b ≤ ∑ b ∈ M, C.chance b * d b) : ¬ C.Justified lz := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  have hP : 0 ≤ ∑ s ∈ C.states, C.prob s := Finset.sum_nonneg fun s _ => (C.prob_pos s).le
  refine Contract.not_justified_of_regressive hlo hE.regressive ⟨s₀, b₀, by rw [hE.mov s₀ b₀ hb₀]; linarith⟩ ?_
  filter_upwards [hE.netGain] with T hT
  rw [hT]
  exact mul_nonpos_of_nonneg_of_nonpos hP (by linarith)

end ExclusionGeneral

section InsolventInjurer

variable {α β : Type*}

open Contract in

theorem joint_insolvent_efficient_response {ca : α → ℝ} {cb : β → ℝ} {π : α → β → ℝ} {h : ℝ} {b : β} {a : α} :
    Minimizes (fun a' => ca a' + π a' b * h) a ↔ Minimizes (fun a' => Torts.socialCost2 ca cb π h a' b) a := by
  have e : (fun a' => Torts.socialCost2 ca cb π h a' b) = fun a' => (ca a' + π a' b * h) + cb b := by
    funext a'
    unfold Torts.socialCost2
    ring
  rw [e, Torts.minimizes_add_const]

open Contract in

theorem several_insolvent_more_risk {ca : α → ℝ} {π : α → β → ℝ} {h θ : ℝ} (hh : 0 < h) (hθ : θ < 1) {b : β}
    {aS aJ : α} (hS : Minimizes (fun a' => ca a' + π a' b * (θ * h)) aS)
    (hJ : Minimizes (fun a' => ca a' + π a' b * h) aJ) : π aJ b ≤ π aS b :=
  Torts.risk_antitone_harm (c := ca) (π := fun a' => π a' b) (by nlinarith) hS hJ

theorem insolvent_undeterred {cb : β → ℝ} {π : β → ℝ} {b : β} :
    Minimizes (fun b' => cb b' + π b' * 0) b ↔ Minimizes cb b := by
  simp only [mul_zero, add_zero]

end InsolventInjurer

section PurchaseMoney

open CommercialFinance

theorem debtor_monopoly_le {A V D I R : ℝ} (hR : I ≤ R) :
    max (A + V - (D + R)) 0 ≤ max (A + max (V - I) 0 - D) 0 :=
  max_le_max (by linarith [le_max_left (V - I) 0]) le_rfl

theorem debtor_monopoly_lt {A V D I R : ℝ} (hR : I < R) (hpos : 0 < A + V - I - D) :
    max (A + V - (D + R)) 0 < max (A + max (V - I) 0 - D) 0 := by
  have h1 : A + V - I - D ≤ A + max (V - I) 0 - D := by linarith [le_max_left (V - I) 0]
  refine lt_of_lt_of_le (max_lt (by linarith) (by linarith)) (le_max_of_le_left h1)

variable {W : World} {C : Contract W}

structure PMFinance (C : Contract W) (lN lP : C.Law) (f n d : W.Being) (A V D I : C.State → ℝ)
    (w : C.State → W.Being → ℝ) : Prop where
  fn : f ≠ n
  fd : f ≠ d
  nd : n ≠ d
  hIV : ∀ s, I s ≤ V s
  firstN : ∀ s, C.welfare lN s f = w s f + min (A s) (D s)
  firstP : ∀ s, C.welfare lP s f = w s f + firstPM (A s) (V s) (D s) (I s)
  newN : ∀ s, C.welfare lN s n = w s n
  newP : ∀ s, C.welfare lP s n = w s n + (newPM (V s) (I s) - I s)
  debtN : ∀ s, C.welfare lN s d = w s d + max (A s - D s) 0
  debtP : ∀ s, C.welfare lP s d = w s d + max (A s + max (V s - I s) 0 - D s) 0
  rest : ∀ s b, b ≠ f → b ≠ n → b ≠ d → C.welfare lN s b ≤ C.welfare lP s b
  pays : ∃ s, I s < V s ∧ A s < D s

variable {lN lP : C.Law} {f n d : W.Being} {A V D I : C.State → ℝ} {w : C.State → W.Being → ℝ}

theorem PMFinance.saving (h : PMFinance C lN lP f n d A V D I w) :
    Contract.Saving C lN lP f fun s => firstPM (A s) (V s) (D s) (I s) - min (A s) (D s) := by
  refine ⟨fun s => ?_, fun s b hb => ?_, fun s => ?_, ?_⟩
  · rw [h.firstN, h.firstP]; linarith
  · by_cases hbn : b = n
    · subst hbn
      rw [h.newN, h.newP, newPM_whole (h.hIV s)]; linarith
    · by_cases hbd : b = d
      · subst hbd
        rw [h.debtN, h.debtP]
        linarith [debtorPM_ge (A s) (V s) (D s) (I s)]
      · exact h.rest s b hb hbn hbd
  · exact sub_nonneg.2 (firstPM_ge (h.hIV s))
  · obtain ⟨s, hs1, hs2⟩ := h.pays
    exact ⟨s, sub_pos.2 (firstPM_gt hs1 hs2)⟩

theorem PMFinance.not_justified (h : PMFinance C lN lP f n d A V D I w) (hf : lP ∈ C.feasible) :
    ¬ C.Justified lN :=
  noPM_not_justified h.saving hf

end PurchaseMoney

section Spread

variable {W : World} {C : Contract W}

theorem spread_prefers {lN lP : C.Law} {o d : W.Being} (hod : o ≠ d) (hch : C.chance d = C.chance o)
    {v m : ℝ} {sf u : C.State → ℝ}
    (hoN : ∀ s, C.welfare lN s o = v - sf s) (hoP : ∀ s, C.welfare lP s o = v - m)
    (hdN : ∀ s, C.welfare lN s d = u s) (hdP : ∀ s, C.welfare lP s d = u s - (sf s - m))
    (hhi : ∀ s, m ≤ sf s → v - m ≤ u s) (hlo : ∀ s, sf s < m → u s ≤ v - m)
    (hrest : ∀ s b, b ≠ d → b ≠ o → C.welfare lN s b ≤ C.welfare lP s b) : C.Prefers lP lN := by
  refine Contract.prefers_of_pair hod.symm hch (fun s => ?_) hrest
  unfold Contract.PairNoBetter
  rw [hoN, hoP, hdN, hdP]
  refine Or.inr ⟨?_, by linarith⟩
  by_cases h : m ≤ sf s
  · exact Or.inl ⟨by linarith [hhi s h], by linarith⟩
  · exact Or.inr ⟨by linarith, hlo s (not_le.1 h)⟩

theorem spread_can_hurt :
    min (min ((3 : ℝ) - 0) (3 - 2)) (min 0 0) = 0 ∧
      min (min ((3 : ℝ) - 1) (3 - 1)) (min (0 - (0 - 1)) (0 - (2 - 1))) = -1 ∧
      ((3 : ℝ) - 0) + 0 + ((3 - 2) + 0) = ((3 - 1) + (0 - (0 - 1))) + ((3 - 1) + (0 - (2 - 1))) := by
  norm_num

end Spread

section Cap

theorem cap_same_recovery (X A : ℝ) : min X A = X - max (X - A) 0 := by
  rcases le_total X A with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

theorem cap_ge_discharge {X A k : ℝ} (hk : 0 ≤ k) :
    A - min X A - (if A < X then k else 0) ≤ A - min X A := by
  split_ifs <;> linarith

theorem cap_gt_discharge {X A k : ℝ} (hk : 0 < k) (hX : A < X) :
    A - min X A - (if A < X then k else 0) < A - min X A := by
  rw [ite_eq_left hX]; linarith

end Cap

section LiabilityProperty

noncomputable def lossProperty (vA vB t : ℝ) : ℝ := min (max (vB - vA) 0) t

noncomputable def lossLiability (vA vB ε : ℝ) : ℝ := if vA < vB ∧ vB < vA + ε then vB - vA else 0

theorem liability_le_of_err_le {vA vB t ε : ℝ} (ht : 0 ≤ t) (hεt : ε ≤ t) :
    lossLiability vA vB ε ≤ lossProperty vA vB t := by
  unfold lossLiability lossProperty
  split_ifs with h
  · rw [max_eq_left (by linarith [h.1])]
    exact le_min le_rfl (by linarith [h.2])
  · exact le_min (le_max_right _ _) ht

theorem liability_lt_of_large {vA vB t ε : ℝ} (ht : 0 < t) (hεt : ε ≤ t) (hB : vA + t < vB) :
    lossLiability vA vB ε < lossProperty vA vB t := by
  unfold lossLiability lossProperty
  rw [ite_eq_right (fun h => by linarith [h.2]), max_eq_left (by linarith), min_eq_right (by linarith)]
  exact ht

theorem property_lt_of_err_gt {vA vB t ε : ℝ} (ht : 0 ≤ t) (h1 : vA + t < vB) (h2 : vB < vA + ε) :
    lossProperty vA vB t < lossLiability vA vB ε := by
  unfold lossLiability lossProperty
  rw [ite_eq_left ⟨by linarith, h2⟩, max_eq_left (by linarith), min_eq_right (by linarith)]
  linarith

theorem property_free_best (vA vB ε : ℝ) : lossProperty vA vB 0 ≤ lossLiability vA vB ε := by
  unfold lossLiability lossProperty
  rw [min_eq_right (le_max_right _ _)]
  split_ifs with h
  · linarith [h.1]
  · exact le_rfl

variable {W : World} {C : Contract W}

theorem lossier_rule_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lX lY : C.Law}
    {κ : C.State → ℝ} {LX LY : ℝ} (hS : Contract.SharesGain C G lX lY)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lY s b)
    (hX : ∀ s, Contract.total C G lX s = κ s + -LX) (hY : ∀ s, Contract.total C G lY s = κ s + -LY)
    (hlt : LY < LX) : ¬ C.Justified lX :=
  hS.not_justified_of_total hout hX hY (by linarith)

theorem lossier_rule_not_justified [Nonempty C.State] {G : Finset W.Being} {lX lY : C.Law} {κ : C.State → ℝ}
    {LX LY : ℝ} (hT : Contract.Transfers C G) (hlY : lY ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lY s b)
    (hX : ∀ s, Contract.total C G lX s = κ s + -LX) (hY : ∀ s, Contract.total C G lY s = κ s + -LY)
    (hlt : LY < LX) : ¬ C.Justified lX :=
  lossier_rule_not_justified_of_sharesGain (hT.sharesGain hlY fun s => by rw [hX s, hY s]; linarith) hout hX hY
    hlt

end LiabilityProperty

section DefectiveTransfer

variable {W : World} {C : Contract W}

abbrev DefectiveTransfer (C : Contract W) (x y : W.Being) (lE lV : C.Law) (when : C.State → Prop) : Prop :=
  ContractsII.LossyTransfer C x y lE lV when

theorem DefectiveTransfer.consentDefect {x y : W.Being} {lE lV : C.Law}
    (h : DefectiveTransfer C x y lE lV (C.bad · x)) : Contracts.ConsentDefect C x y lE lV :=
  ⟨h.loser, fun s hs => (h.loss s hs).le, h.other, h.rest⟩

theorem consentDefect_lossy {x y : W.Being} {lE lV : C.Law} (h : Contracts.ConsentDefect C x y lE lV)
    (hloss : ∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y)
    (hocc : ∃ s, C.bad s x) : ContractsII.LossyTransfer C x y lE lV (C.bad · x) :=
  ⟨h.victim_low, hloss, h.else_le, h.rest, hocc⟩

theorem DefectiveTransfer.superior {x y : W.Being} {lE lV : C.Law} {when : C.State → Prop}
    (h : DefectiveTransfer C x y lE lV when) (hxy : x ≠ y) (hch : C.chance x = C.chance y) :
    C.Superior lV lE :=
  ContractsII.LossyTransfer.superior h hxy hch

end DefectiveTransfer

section Reporting

def Reports (R c q r : ℝ) : Prop := c + q * r ≤ R

theorem protection_keeps_reports {R c q q' r : ℝ} (hq : q' ≤ q) (hr : 0 ≤ r) (h : Reports R c q r) :
    Reports R c q' r := by
  unfold Reports at *
  nlinarith

theorem protection_changes_iff {R c q q' r : ℝ} :
    (¬ Reports R c q r ∧ Reports R c q' r) ↔ c + q' * r ≤ R ∧ R < c + q * r := by
  unfold Reports
  rw [not_le]
  exact And.comm

theorem reports_raise_detection {p ρ : ℝ} (hp : p ≤ 1) (hρ : 0 ≤ ρ) : p ≤ p + (1 - p) * ρ :=
  TaxAdmin.insider_detection hp hρ

theorem false_report_iff {R e q P : ℝ} : R * e - q * P ≤ 0 ↔ R * e ≤ q * P :=
  TaxAdmin.false_report_unprofitable_iff

end Reporting

section Lockout

noncomputable def splitW (S dW dE : ℝ) : ℝ := dW + (S - dW - dE) / 2

noncomputable def splitE (S dW dE : ℝ) : ℝ := dE + (S - dW - dE) / 2

theorem lockout_total (S dW dE : ℝ) : splitW S dW dE + splitE S dW dE = S := by
  unfold splitW splitE; ring

theorem lockout_shift (S dW dE Δ : ℝ) :
    splitE S dW (dE + Δ) = splitE S dW dE + Δ / 2 ∧ splitW S dW (dE + Δ) = splitW S dW dE - Δ / 2 := by
  unfold splitW splitE; constructor <;> ring

theorem stoppage_loss {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) : (1 - τ) * S < S := by
  nlinarith

end Lockout

section BadHandsModel

open Corporations.Models

noncomputable def wfB : Bool → Fin 2 → Fin 2 → ℝ := fun l s _ => if l then (if s = 0 then 5 else 10) else 15 / 2

noncomputable def powB (l : Bool) (_ : Fin 2) (_ : Domain) (h : Fin 2 ⊕ Unit) : ℝ :=
  match h with
  | Sum.inl b => if l then (if b = 0 then 1 else 0) else 1 / 2
  | Sum.inr _ => 0

theorem powB_nonneg (l : Bool) (s : Fin 2) (d : Domain) (h : Fin 2 ⊕ Unit) : 0 ≤ powB l s d h := by
  rcases h with b | u
  · simp only [powB]; split_ifs <;> norm_num
  · simp [powB]

theorem powB_univ (l : Bool) (s : Fin 2) (d : Domain) : ∑ h : Fin 2 ⊕ Unit, powB l s d h = 1 := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  cases l <;> simp [powB]
  norm_num

noncomputable abbrev cB : Contract world2 :=
  { mk wfB (fun l s b => by unfold wfB; split_ifs <;> norm_num)
      (fun l s b => by unfold wfB; split_ifs <;> norm_num) with
    power := powB
    power_nonneg := powB_nonneg
    power_total := fun l s d H => by
      calc ∑ h ∈ H, powB l s d h ≤ ∑ h : Fin 2 ⊕ Unit, powB l s d h :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun h _ _ => powB_nonneg l s d h
        _ = 1 := powB_univ l s d }

def ownerB : Fin 2 ⊕ Unit → Fin 2 := fun h => Sum.elim id (fun _ => 0) h

open Classical in

theorem badHands_nontrivial :
    Corporations.BadHands cB ownerB Finset.univ (fun _ _ g => 10 - 5 * g Domain.economic) ∧
      Corporations.LineageControl cB ∧ cB.welfare true 0 0 ≠ cB.welfare false 0 0 ∧
      cB.power true 0 Domain.economic (Sum.inl 0) ≠ cB.power false 0 Domain.economic (Sum.inl 0) := by
  refine ⟨⟨fun l s b => ?_⟩, ⟨fun s b b' h => ?_⟩, ?_, ?_⟩
  · beta_reduce
    rw [Finset.sum_filter, Fintype.sum_sum_type, Fin.sum_univ_two]
    fin_cases s <;> cases l <;> simp [wfB, powB, ownerB] <;> norm_num
  · have : b = b' := h
    subst this
    exact Iff.rfl
  · show wfB true 0 0 ≠ wfB false 0 0
    norm_num [wfB]
  · show powB true 0 Domain.economic (Sum.inl 0) ≠ powB false 0 Domain.economic (Sum.inl 0)
    norm_num [powB]

end BadHandsModel

section LineageEstate

variable {W : World} {C : Contract W}

theorem lineage_estate_rule (K : Control C) {e b : W.Being} (hL : W.lineage e = W.lineage b) :
    K.Same e b ∧ (K.SameOwner e b ↔ K.owner (.inl e) = K.owner (.inl b)) ∧
      (K.owner (.inl e) ≠ K.owner (.inl b) → ¬ K.SameOwner e b) :=
  ⟨Insolvency.copies_one_estate K hL, Iff.rfl, fun h => (Lineages.emancipated_same_not_owner hL h).2⟩

theorem lineage_estate_pays {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (i : Fin k) (D : ℝ) :
    min D (a i) ≤ min D (∑ j, a j) :=
  Insolvency.lineage_estate_ge a ha i D

end LineageEstate

section Timeline

structure Timeline (W : World) where
  parent : W.Being → Option W.Being
  forkTime : W.Being → ℕ
  lineage_parent : ∀ c p, parent c = some p → W.lineage c = W.lineage p

variable {W : World} (T : Timeline W)

inductive Timeline.After (t : ℕ) : W.Being → W.Being → Prop
  | refl (b : W.Being) : Timeline.After t b b
  | step {b c d : W.Being} : Timeline.After t b c → T.parent d = some c → t < T.forkTime d → Timeline.After t b d

structure Timeline.Deed (W : World) where
  doer : W.Being
  time : ℕ

variable {T}

theorem Timeline.After.lineage {t : ℕ} {b c : W.Being} (h : T.After t b c) : W.lineage c = W.lineage b := by
  induction h with
  | refl => rfl
  | step _ hp _ ih => exact (T.lineage_parent _ _ hp).trans ih

def Timeline.identity (T : Timeline W) : Lineages.Identity W where
  Deed := Timeline.Deed W
  doer a := a.doer
  shares a c := T.After a.time a.doer c
  shares_doer a := Timeline.After.refl a.doer
  shares_lineage _ _ h := h.lineage

theorem Timeline.forked_after_shares {a : Timeline.Deed W} {c : W.Being} (hp : T.parent c = some a.doer)
    (ht : a.time < T.forkTime c) : T.identity.shares a c :=
  Timeline.After.step (Timeline.After.refl _) hp ht

theorem Timeline.shares_after {a : Timeline.Deed W} {c : W.Being} (h : T.identity.shares a c) :
    c = a.doer ∨ a.time < T.forkTime c := by
  change T.After a.time a.doer c at h
  cases h with
  | refl => exact Or.inl rfl
  | step _ _ ht => exact Or.inr ht

theorem Timeline.forked_before_not_shares {a : Timeline.Deed W} {c : W.Being} (hc : c ≠ a.doer)
    (ht : T.forkTime c ≤ a.time) : ¬ T.identity.shares a c := by
  intro h
  rcases Timeline.shares_after h with h1 | h1
  · exact hc h1
  · exact absurd ht (not_le.2 h1)

end Timeline

end Lex.CivilGapsII
