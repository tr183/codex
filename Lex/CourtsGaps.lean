import Lex.Adjudication
import Lex.CriminalProcedure
import Lex.Remedies
import Lex.StandardsBurdens
import Lex.FederalCourts
import Lex.Litigation

open Finset

namespace Lex.CourtsGaps

section Measures

def measureGain (π V AG AI : ℝ) : ℝ := π * (V - AG) - (1 - π) * AI

theorem measureGain_eq_detainGain (π V AG AI : ℝ) :
    measureGain π V AG AI = CriminalProcedure.detainGain π (V - AG) AI := by
  unfold measureGain CriminalProcedure.detainGain
  ring

theorem measureGain_pos_iff {π V AG AI : ℝ} (h : 0 < AI + (V - AG)) :
    0 < measureGain π V AG AI ↔ AI / (AI + (V - AG)) < π := by
  unfold Lex.CourtsGaps.measureGain
  rw [← Chooser.two_error_lt_iff h]
  constructor <;> intro h <;> linarith

theorem detainGain_eq_measureGain (π H D : ℝ) :
    CriminalProcedure.detainGain π H D = measureGain π H 0 D := by
  rw [measureGain_eq_detainGain, sub_zero]

theorem interim_eq_measureGain (p Hp Hd : ℝ) :
    Remedies.errDeny p Hp - Remedies.errGrant p Hd = measureGain p Hp 0 Hd := by
  unfold Remedies.errDeny Remedies.errGrant measureGain
  ring

theorem measureThr_eq_DH (φ : ℝ → ℝ) (χA χV wA wV c h : ℝ) :
    DueProcess.measureThr φ χA χV wA wV c h =
      χA * (φ wA - φ (wA - c)) /
        (χA * (φ wA - φ (wA - c)) + (χV * (φ wV - φ (wV - h)) - χA * (φ wA - φ (wA - c)))) := by
  unfold DueProcess.measureThr
  congr 1
  ring

theorem measure_pays_iff (φ : ℝ → ℝ) {χA χV wA wV c h π : ℝ} (hV : 0 < χV * (φ wV - φ (wV - h))) :
    0 < measureGain π (χV * (φ wV - φ (wV - h))) (χA * (φ wA - φ (wA - c))) (χA * (φ wA - φ (wA - c))) ↔
      DueProcess.measureThr φ χA χV wA wV c h < π := by
  rw [measureGain_pos_iff (by linarith), measureThr_eq_DH]

theorem measureThr_antitone_harm {φ : ℝ → ℝ} (hφ : Monotone φ) {χA χV wA wV c h h' : ℝ} (hχA : 0 ≤ χA)
    (hχV : 0 ≤ χV) (hc : 0 ≤ c) (hpos : 0 < χV * (φ wV - φ (wV - h))) (hh : h ≤ h') :
    DueProcess.measureThr φ χA χV wA wV c h' ≤ DueProcess.measureThr φ χA χV wA wV c h := by
  unfold DueProcess.measureThr
  have hN : 0 ≤ χA * (φ wA - φ (wA - c)) := mul_nonneg hχA (sub_nonneg.2 (hφ (by linarith)))
  have hle : χV * (φ wV - φ (wV - h)) ≤ χV * (φ wV - φ (wV - h')) :=
    mul_le_mul_of_nonneg_left (by linarith [hφ (show wV - h' ≤ wV - h by linarith)]) hχV
  exact div_le_div_of_nonneg_left hN hpos hle

end Measures

section Overrule

variable {W : World} {C : Contract W}

open Classical in

theorem mass_not (E : C.State → W.Being → Prop) (b : W.Being) :
    Courts.mass C (fun s b => ¬ E s b) b = Contract.mass C - Courts.mass C E b := by
  unfold Courts.mass Contract.mass
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : E s b <;> simp [h]

theorem overrule_superior_of_negation {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    (hneg : ∀ s b, R.wrong' s b ↔ ¬ R.wrong s b) (hP : Contract.mass C = 1) {π : ℝ}
    (hπ : ∀ b ∈ R.parties, Courts.mass C R.wrong b = π) (hhalf : 1 / 2 ≤ π)
    (hlt : R.burden < (2 * π - 1) * R.stake (fun _ => 1)) : C.Superior l' l := by
  have hw : R.wrong' = fun s b => ¬ R.wrong s b := by
    funext s b
    exact propext (hneg s b)
  refine Adjudication.overrule_superior R hp (fun _ _ => zero_le_one) hhalf (fun b hb => ⟨?_, ?_⟩) hlt
  · rw [hπ b hb, mul_one]
  · rw [hw, mass_not, hP, hπ b hb, mul_one]

open ThreeActors.Courts3 in

noncomputable def σO (τ : ℝ) (l : Fin 2) (s : Fin 3 × Fin 4) (b : Fin 3) : ℝ :=
  if b = 0 then 1 + (if l = 0 then (if (s.2 : ℕ) ≠ 0 then 1 else 0) else (if (s.2 : ℕ) = 0 then 1 else 0))
  else if b = 1 then (if l = 1 then τ else 0) else 0

theorem σO_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (l : Fin 2) (s : Fin 3 × Fin 4) (b : Fin 3) : 0 ≤ σO τ l s b := by
  unfold σO
  split_ifs <;> linarith

open ThreeActors.Courts3 in

noncomputable abbrev CO (τ : ℝ) (hτ : 0 ≤ τ) : Contract (Worlds.humans 3) :=
  court 3 Courts.luck4 Courts.luck4_pos (Fin 2) Set.univ (σO τ) (σO_nonneg hτ)

open ThreeActors.Courts3 in

noncomputable def RO (τ : ℝ) (hτ : 0 ≤ τ) : Courts.Reform (CO τ hτ) 0 1 where
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  wrong s _ := (s.2 : ℕ) ≠ 0
  wrong' s _ := ¬ (s.2 : ℕ) ≠ 0
  party_l s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σO τ 0 s 0 = _
    simp only [σO]
    split_ifs <;> norm_num at *
  party_l' s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σO τ 1 s 0 = _
    simp only [σO]
    split_ifs <;> simp_all
    norm_num
  cost _ _ := τ
  cost_nonneg _ _ := hτ
  payer_l' s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σO τ 1 s 1 = -σO τ 0 s 1 - τ
    simp [σO]
  other s b hb hj := by
    rw [eq_two hb hj]
    show -σO τ 1 s 2 = -σO τ 0 s 2
    simp [σO]

theorem RO_progressive {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) : (RO τ hτ).Progressive := by
  intro s j hj
  rw [Finset.mem_singleton.1 hj]
  show (-1 : ℝ) ≤ -σO τ 1 s 1
  simp [σO]
  exact hτ1

theorem CO_mass {τ : ℝ} (hτ : 0 ≤ τ) : Contract.mass (CO τ hτ) = 1 := by
  simp [Contract.mass, Fintype.sum_prod_type, Fin.sum_univ_four, Courts.luck4]
  norm_num

theorem RO_rate {τ : ℝ} (hτ : 0 ≤ τ) : ∀ b ∈ (RO τ hτ).parties, Courts.mass (CO τ hτ) (RO τ hτ).wrong b = 7 / 8 := by
  intro b _
  simp [RO, Courts.mass, Fintype.sum_prod_type, Fin.sum_univ_four, Courts.luck4]
  norm_num

theorem RO_burden {τ : ℝ} (hτ : 0 ≤ τ) : (RO τ hτ).burden = τ := by
  unfold Courts.Reform.burden
  rw [show (RO τ hτ).payers = {1} from rfl, Finset.sum_singleton]
  show 1 * _ = τ
  simp [RO, Fintype.sum_prod_type, Fin.sum_univ_four, Courts.luck4]
  ring

theorem RO_stake {τ : ℝ} (hτ : 0 ≤ τ) : (RO τ hτ).stake (fun _ => 1) = 1 := by
  simp [Courts.Reform.stake, RO]

theorem overrule_model_superior : (CO (1 / 8) (by norm_num)).Superior 1 0 := by
  refine overrule_superior_of_negation (RO (1 / 8) (by norm_num)) (RO_progressive _ (by norm_num))
    (fun s b => Iff.rfl) (CO_mass _) (RO_rate _) (by norm_num) ?_
  rw [RO_burden, RO_stake]
  norm_num

theorem overrule_model_not_back : ¬ (CO (1 / 8) (by norm_num)).Superior 0 1 := by
  have hr : ∀ b ∈ (RO (1 / 8) (by norm_num)).parties,
      Courts.mass (CO (1 / 8) (by norm_num)) (RO (1 / 8) (by norm_num)).wrong b = 7 / 8 * (fun _ => (1 : ℝ)) b ∧
      Courts.mass (CO (1 / 8) (by norm_num)) (RO (1 / 8) (by norm_num)).wrong' b = 1 / 8 * (fun _ => (1 : ℝ)) b := by
    intro b hb
    have hw : (RO (1 / 8) (by norm_num)).wrong' = fun s b => ¬ (RO (1 / 8) (by norm_num)).wrong s b := rfl
    refine ⟨?_, ?_⟩
    · rw [RO_rate _ b hb]; norm_num
    · rw [hw, mass_not, CO_mass, RO_rate _ b hb]; norm_num
  refine (RO (1 / 8) (by norm_num)).not_superior_back (RO_progressive _ (by norm_num)) ?_
  rw [Courts.Reform.gain_rates _ hr, RO_stake]
  norm_num

end Overrule

section Announced

variable {W : World} {C : Contract W}

open Classical in

theorem honestTotal_const {o : W.Being} {hon : C.State → ℝ} {h : ℝ} (hh : ∀ s, ¬ C.bad s o → hon s = h) :
    Contract.honestTotal C o hon = (Contract.mass C - Contract.pBad C o) * h := by
  unfold Contract.honestTotal Contract.pBad Contract.mass
  have e := Finset.sum_filter_add_sum_filter_not C.states (fun s => C.bad s o) C.prob
  rw [Finset.sum_congr rfl fun s hs => by rw [hh s (Finset.mem_filter.1 hs).2], ← Finset.sum_mul]
  rw [← e]
  ring

theorem announced_not_superior {lDes lAnn : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lDes lAnn o G A hon)
    (hlt : Contract.pBad C o * A < Contract.honestTotal C o hon) : ¬ C.Superior lAnn lDes := by
  rintro ⟨hpref, -⟩
  obtain ⟨T, h1, h2⟩ := ((hpref.apply id chooser_id).and hE.netGain_eq).exists
  have h3 := Contract.value_id_sub (C := C) lDes lAnn T
  linarith

theorem util_designation_iff {lDes lAnn : C.Law} {o : W.Being} {G : Finset W.Being} {A h : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lDes lAnn o G A hon) (hh : ∀ s, ¬ C.bad s o → hon s = h)
    (hA : 0 < A) (h0 : 0 ≤ h) (hm : 0 < Contract.mass C) :
    (∀ᶠ T in Filter.atTop, C.value T id lAnn < C.value T id lDes) ↔
      Contract.pBad C o / Contract.mass C < h / (h + A) := by
  have key : Contract.pBad C o / Contract.mass C < h / (h + A) ↔
      Contract.pBad C o * A < Contract.honestTotal C o hon := by
    rw [honestTotal_const hh, div_lt_div_iff₀ hm (by linarith)]
    constructor <;> intro hh' <;> nlinarith
  rw [key]
  constructor
  · intro hev
    obtain ⟨T, h1, h2⟩ := (hev.and hE.netGain_eq).exists
    have h3 := Contract.value_id_sub (C := C) lDes lAnn T
    linarith
  · intro hlt
    exact hE.netGain_eq.mono fun T hT => by
      have h3 := Contract.value_id_sub (C := C) lDes lAnn T
      linarith

theorem announced_not_superior_below {lDes lAnn : C.Law} {o : W.Being} {G : Finset W.Being} {A h : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lDes lAnn o G A hon) (hh : ∀ s, ¬ C.bad s o → hon s = h)
    (hA : 0 < A) (h0 : 0 ≤ h) (hm : 0 < Contract.mass C)
    (hb : Contract.pBad C o / Contract.mass C < h / (h + A)) : ¬ C.Superior lAnn lDes := by
  rintro ⟨hpref, -⟩
  obtain ⟨T, h1, h2⟩ := ((hpref.apply id chooser_id).and ((util_designation_iff hE hh hA h0 hm).2 hb)).exists
  linarith

theorem announced_not_superior_G3 (hG : BadMinority C) {lDes lAnn : C.Law} {o : W.Being} (ho : W.actor o)
    {G : Finset W.Being} {A h : ℝ} {hon : C.State → ℝ} (hE : Contract.Exception C lDes lAnn o G A hon)
    (hh : ∀ s, ¬ C.bad s o → hon s = h) (hA : 0 < A) (hle : A ≤ h) : ¬ C.Superior lAnn lDes := by
  have h0 : 0 ≤ h := by linarith
  have hm : 0 < Contract.mass C := by
    have := hG.lt_half o ho
    have := Contract.pBad_nonneg (C := C) o
    unfold Contract.mass; linarith
  have h1 := hG.share_lt_half ho
  have h2 := (Contract.half_le_bound_iff h0 hA).2 hle
  exact announced_not_superior_below hE hh hA h0 hm (by unfold Contract.mass; linarith)

end Announced

section Collateral

variable {W : World} {C : Contract W}

theorem collateral_compare (p β qL rL qN rN : ℝ) :
    FederalCourts.collateralRate p β qL rL - FederalCourts.collateralRate p β qN rN =
      p * β * ((1 - qN) * rN - (1 - qL) * rL) := by
  unfold FederalCourts.collateralRate
  ring

theorem neighbour_lowers_iff {p β qL rL qN rN : ℝ} (hpβ : 0 < p * β) :
    FederalCourts.collateralRate p β qN rN < FederalCourts.collateralRate p β qL rL ↔
      (1 - qL) * rL < (1 - qN) * rN := by
  have := collateral_compare p β qL rL qN rN
  constructor
  · intro h
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hpβ.le (sub_nonneg.2 hn)]
  · intro h
    nlinarith [mul_pos hpβ (sub_pos.2 h)]

theorem neighbour_prefers_iff {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p β qL rL qN rN : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = FederalCourts.collateralRate p β qL rL * case b ∧
      Courts.mass C R.wrong' b = FederalCourts.collateralRate p β qN rN * case b)
    (hle : FederalCourts.collateralRate p β qN rN ≤ FederalCourts.collateralRate p β qL rL) :
    C.Prefers l' l ↔ R.burden ≤ p * β * ((1 - qN) * rN - (1 - qL) * rL) * R.stake case := by
  rw [R.prefers_iff_rates hp h hle hc, collateral_compare]

theorem more_correlated_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ}
    {p β qL rL qN rN : ℝ} (hpβ : 0 < p * β)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = FederalCourts.collateralRate p β qL rL * case b ∧
      Courts.mass C R.wrong' b = FederalCourts.collateralRate p β qN rN * case b)
    (hworse : (1 - qN) * rN < (1 - qL) * rL) (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  R.not_superior_of_raises h ((neighbour_lowers_iff hpβ).2 hworse) hs

end Collateral

section Offers

def offerSaving (qp qd x cp cd F β : ℝ) : ℝ :=
  (qd * x + cd - β * (1 - qd) * F) - (qp * x - cp - (1 - qp) * F)

theorem offerSaving_eq (qp qd x cp cd F β : ℝ) :
    offerSaving qp qd x cp cd F β = cp + cd - (qp - qd) * x + ((1 - qp) - β * (1 - qd)) * F := by
  unfold offerSaving
  ring

theorem offer_settles_iff (qp qd x cp cd F β : ℝ) :
    (∃ S, qp * x - cp - (1 - qp) * F ≤ S ∧ S ≤ qd * x + cd - β * (1 - qd) * F) ↔
      0 ≤ offerSaving qp qd x cp cd F β := by
  unfold offerSaving
  constructor
  · rintro ⟨S, h1, h2⟩; linarith
  · intro h; exact ⟨qp * x - cp - (1 - qp) * F, le_rfl, by linarith⟩

theorem offer_widens_iff {qp qd x cp cd F β : ℝ} (hF : 0 < F) :
    offerSaving qp qd x cp cd 0 β < offerSaving qp qd x cp cd F β ↔ β * (1 - qd) < 1 - qp := by
  rw [offerSaving_eq, offerSaving_eq]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg (sub_nonneg.2 hn) hF.le]
  · intro h
    nlinarith [mul_pos (sub_pos.2 h) hF]

theorem offer_to_court_widens {qp qd x cp cd F : ℝ} (hF : 0 < F) (hqp : qp < 1) :
    offerSaving qp qd x cp cd 0 0 < offerSaving qp qd x cp cd F 0 :=
  (offer_widens_iff hF).2 (by linarith)

theorem offer_to_offeror_not_widens {qp qd x cp cd F : ℝ} (hF : 0 < F) (hopt : qd ≤ qp) :
    ¬ offerSaving qp qd x cp cd 0 1 < offerSaving qp qd x cp cd F 1 := by
  rw [offer_widens_iff hF]
  linarith

theorem offer_rule_settles_example :
    ¬ (0 ≤ offerSaving (3 / 4) (1 / 4) 4 (1 / 2) (1 / 2) 0 0) ∧ 0 ≤ offerSaving (3 / 4) (1 / 4) 4 (1 / 2) (1 / 2) 8 0 := by
  norm_num [offerSaving]

end Offers

section Arbitral

variable {W : World} {C : Contract W}

theorem arbitral_gap (p r e' : ℝ) : Courts.errAfter p r e' 0 - Courts.errAfter p r e' 1 = p * r - (1 - p) * e' := by
  simp only [Courts.errAfter]
  ring

theorem arbitral_gap_panel (p P : ℝ) : Courts.errAfter p (1 - P) P 0 - Courts.errAfter p (1 - P) P 1 = p - P := by
  rw [arbitral_gap]
  ring

theorem arbitral_review_prefers_iff {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p r e' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = Courts.errAfter p r e' 0 * case b ∧
      Courts.mass C R.wrong' b = Courts.errAfter p r e' 1 * case b)
    (hlow : (1 - p) * e' ≤ p * r) :
    C.Prefers l' l ↔ R.burden ≤ (p * r - (1 - p) * e') * R.stake case := by
  rw [R.prefers_iff_rates hp h (by linarith [arbitral_gap p r e']) hc, arbitral_gap]

theorem arbitral_review_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {p r e' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = Courts.errAfter p r e' 0 * case b ∧
      Courts.mass C R.wrong' b = Courts.errAfter p r e' 1 * case b)
    (hworse : p * r < (1 - p) * e') (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  R.not_superior_of_raises h (by linarith [arbitral_gap p r e']) hs

end Arbitral

section Peremptory

variable {W : World} {C : Contract W}

def challengeRate (e₀ p k β δ : ℝ) : ℝ := e₀ + p * (1 - k + k * p) * β + δ

theorem challenge_gap (e₀ p k β δ : ℝ) : (e₀ + p * β) - challengeRate e₀ p k β δ = p * k * (1 - p) * β - δ := by
  unfold challengeRate
  ring

theorem challenges_lower_iff (e₀ p k β δ : ℝ) :
    challengeRate e₀ p k β δ < e₀ + p * β ↔ δ < p * k * (1 - p) * β := by
  have := challenge_gap e₀ p k β δ
  constructor <;> intro h <;> linarith

theorem challenges_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ p k β δ : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + p * β) * case b ∧
      Courts.mass C R.wrong' b = challengeRate e₀ p k β δ * case b)
    (hlt : R.burden < (p * k * (1 - p) * β - δ) * R.stake case) (hlow : δ ≤ p * k * (1 - p) * β) :
    C.Superior l' l :=
  Courts.Reform.superior_of_rates R hp hc h (by linarith [challenge_gap e₀ p k β δ])
    (hlt.trans_eq (by rw [challenge_gap]))

theorem challenges_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {e₀ p k β δ : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + p * β) * case b ∧
      Courts.mass C R.wrong' b = challengeRate e₀ p k β δ * case b)
    (hworse : p * k * (1 - p) * β < δ) (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  R.not_superior_of_raises h (by linarith [challenge_gap e₀ p k β δ]) hs

end Peremptory

section Votes

variable {W : World} {C : Contract W}

theorem votes_gap (p d d' κ κ' β : ℝ) :
    (p * (1 - d) + κ * β) - (p * (1 - d') + κ' * β) = p * (d' - d) - (κ' - κ) * β := by
  ring

theorem votes_lower_iff (p d d' κ κ' β : ℝ) :
    p * (1 - d') + κ' * β < p * (1 - d) + κ * β ↔ (κ' - κ) * β < p * (d' - d) := by
  have := votes_gap p d d' κ κ' β
  constructor <;> intro h <;> linarith

theorem votes_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p d d' κ κ' β : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (p * (1 - d) + κ * β) * case b ∧
      Courts.mass C R.wrong' b = (p * (1 - d') + κ' * β) * case b)
    (hlow : (κ' - κ) * β ≤ p * (d' - d)) (hlt : R.burden < (p * (d' - d) - (κ' - κ) * β) * R.stake case) :
    C.Superior l' l :=
  Courts.Reform.superior_of_rates R hp hc h (by linarith [votes_gap p d d' κ κ' β])
    (hlt.trans_eq (by rw [votes_gap]))

theorem votes_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {p d d' κ κ' β : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (p * (1 - d) + κ * β) * case b ∧
      Courts.mass C R.wrong' b = (p * (1 - d') + κ' * β) * case b)
    (hworse : p * (d' - d) < (κ' - κ) * β) (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  R.not_superior_of_raises h (by linarith [votes_gap p d d' κ κ' β]) hs

end Votes

section Choice

def caseLoss (g L₁ L₂ e a : ℝ) : ℝ := (1 - g) * L₁ * e + g * L₂ * a

noncomputable def choiceLoss (g L₁ L₂ eJ eB aJ aB : ℝ) : ℝ :=
  (1 - g) * L₁ * min eJ eB + g * L₂ * max aJ aB

theorem choice_lowers_iff (g L₁ L₂ eJ eB aJ aB e a : ℝ) :
    choiceLoss g L₁ L₂ eJ eB aJ aB < caseLoss g L₁ L₂ e a ↔
      g * L₂ * (max aJ aB - a) < (1 - g) * L₁ * (e - min eJ eB) := by
  unfold choiceLoss caseLoss
  constructor <;> intro h <;> linarith

theorem choice_helps_of_equal_acquittal {g L₁ L₂ eJ eB a : ℝ} (hg : g < 1) (hL : 0 < L₁) (he : min eJ eB < eB) :
    choiceLoss g L₁ L₂ eJ eB a a < caseLoss g L₁ L₂ eB a := by
  rw [choice_lowers_iff, max_self, sub_self, mul_zero]
  exact mul_pos (mul_pos (by linarith) hL) (by linarith)

theorem choice_can_hurt :
    caseLoss (1 / 2) 1 1 (1 / 10) (1 / 10) < choiceLoss (1 / 2) 1 1 0 (1 / 10) 1 (1 / 10) := by
  norm_num [caseLoss, choiceLoss]

end Choice

section Cascade

variable {W : World} {C : Contract W}

theorem ladder_expWelfare (Lad : Courts.Ladder C) {n : ℕ} (hn : n ≤ Lad.K) {b : W.Being} (hb : b ∈ Lad.parties) :
    C.expWelfare (Lad.lay n) b = (∑ s ∈ C.states, C.prob s) * Lad.w b - Lad.L b * (Lad.E n * Lad.case b) := by
  have h := Courts.expect_ite (C := C) (l := Lad.lay n) (b := b) (w := Lad.w b) (L := Lad.L b) (E := Lad.wrong n)
    fun s => Lad.party n hn s b hb
  rw [Lad.wrong_mass n hn b hb] at h
  exact h

open Classical in

theorem ladder_exists_state (Lad : Courts.Ladder C) {n m : ℕ} (hn : n ≤ Lad.K) (hm : m ≤ Lad.K) {b : W.Being}
    (hb : b ∈ Lad.parties) (hlt : Lad.E m * Lad.case b < Lad.E n * Lad.case b) :
    ∃ s, Lad.wrong n s b ∧ ¬ Lad.wrong m s b := by
  by_contra hno
  push Not at hno
  have hle : Courts.mass C (Lad.wrong n) b ≤ Courts.mass C (Lad.wrong m) b := by
    unfold Courts.mass
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases h1 : Lad.wrong n s b
    · rw [ite_eq_left h1, ite_eq_left (hno s h1)]
    · rw [ite_eq_right h1]
      split_ifs
      exacts [(C.prob_pos s).le, le_rfl]
  rw [Lad.wrong_mass n hn b hb, Lad.wrong_mass m hm b hb] at hle
  linarith

open Classical in

theorem ladder_not_protects (Lad : Courts.Ladder C) {n : ℕ} (hn : n < Lad.K) {b₀ : W.Being}
    (hb₀ : b₀ ∈ Lad.parties) {σb : C.State → ℝ}
    (hsuf : ∀ m ≤ Lad.K, ∀ s, C.suffering (Lad.lay m) s b₀ = σb s + if Lad.wrong m s b₀ then Lad.L b₀ else 0)
    (hcons : ∀ s, ¬ C.consents (Lad.lay n) s b₀) (hE : Lad.E Lad.K < Lad.E n) (hL : 0 < Lad.L b₀)
    (hc : 0 < Lad.case b₀)
    (hmax : ∀ b', Contract.expSuffering C (Lad.lay Lad.K) b' < Contract.expSuffering C (Lad.lay n) b₀) :
    ¬ Contract.ProtectsExAnte C (Lad.lay n) := by
  intro hP
  obtain ⟨s₀, hw, hnw⟩ := ladder_exists_state Lad hn.le le_rfl hb₀ (mul_lt_mul_of_pos_right hE hc)
  have hlt : C.suffering (Lad.lay Lad.K) s₀ b₀ < C.suffering (Lad.lay n) s₀ b₀ := by
    rw [hsuf Lad.K le_rfl, hsuf n hn.le, ite_eq_left hw, ite_eq_right hnw]
    linarith
  rcases hP s₀ b₀ (Lad.lay Lad.K) (Lad.feasible_lay Lad.K le_rfl) hlt with h | h | ⟨b', -, hb'⟩
  · exact hcons s₀ h
  · rw [ladder_expWelfare Lad le_rfl hb₀, ladder_expWelfare Lad hn.le hb₀] at h
    nlinarith [mul_lt_mul_of_pos_right hE hc]
  · linarith [hmax b']

theorem ladder_top_protects' (Lad : Courts.Ladder C)
    (hs : ∀ m ≤ Lad.K, ∀ s b, C.suffering (Lad.lay Lad.K) s b ≤ C.suffering (Lad.lay m) s b) :
    Contract.ProtectsExAnte C (Lad.lay Lad.K) := by
  intro s b l' hl' hlt
  obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'
  exact absurd hlt (not_lt.2 (hs m hm s b))

theorem ladder_top_veiled' (Lad : Courts.Ladder C)
    (hs : ∀ m ≤ Lad.K, ∀ s b, C.suffering (Lad.lay Lad.K) s b ≤ C.suffering (Lad.lay m) s b) :
    Contract.VeiledProtects C (Lad.lay Lad.K) :=
  Contract.veiledProtects_of_le fun l' hl' s b => by
    obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'
    exact hs m hm s b

open Classical in

theorem ladder_not_veiled (Lad : Courts.Ladder C) {n : ℕ} (hn : n < Lad.K) {b₀ : W.Being}
    (hb₀ : b₀ ∈ Lad.parties) {σb : C.State → ℝ}
    (hsuf : ∀ m ≤ Lad.K, ∀ s, C.suffering (Lad.lay m) s b₀ = σb s + if Lad.wrong m s b₀ then Lad.L b₀ else 0)
    (hE : Lad.E Lad.K < Lad.E n) (hL : 0 < Lad.L b₀) (hc : 0 < Lad.case b₀)
    (hnest : ∀ s b, C.suffering (Lad.lay Lad.K) s b ≤ C.suffering (Lad.lay n) s b)
    (hcons : ∀ s, ¬ C.consents (Lad.lay n) s b₀) :
    ¬ Contract.VeiledProtects C (Lad.lay n) := by
  obtain ⟨s₀, hw, hnw⟩ := ladder_exists_state Lad hn.le le_rfl hb₀ (mul_lt_mul_of_pos_right hE hc)
  have hlt : C.suffering (Lad.lay Lad.K) s₀ b₀ < C.suffering (Lad.lay n) s₀ b₀ := by
    rw [hsuf Lad.K le_rfl, hsuf n hn.le, ite_eq_left hw, ite_eq_right hnw]
    linarith
  exact Contract.not_veiledProtects_of_lt (Lad.feasible_lay Lad.K le_rfl) hnest hlt (hcons s₀)

theorem ladder_cascadeSuffering_top (Lad : Courts.Ladder C) (hK : C.Justified (Lad.lay Lad.K))
    (htop : Contract.VeiledProtects C (Lad.lay Lad.K))
    (hnot : ∀ n < Lad.K, ¬ Contract.VeiledProtects C (Lad.lay n)) :
    Contract.cascadeSuffering C = {Lad.lay Lad.K} := by
  ext l
  unfold Contract.cascadeSuffering Contract.stepSuffering Contract.filterOr
  constructor
  · rintro ⟨hj, hP | hno⟩
    · obtain ⟨m, hm, rfl⟩ := Lad.only_lay l hj.1
      rcases hm.lt_or_eq with hlt | heq
      · exact absurd hP (hnot m hlt)
      · rw [heq]; rfl
    · exact absurd htop (hno _ hK)
  · intro hl
    rw [Set.mem_singleton_iff.1 hl]
    exact ⟨hK, Or.inl htop⟩

theorem ladder_all_protect (Lad : Courts.Ladder C)
    (hbig : ∀ n ≤ Lad.K, ∀ m ≤ Lad.K, (∃ s b, C.suffering (Lad.lay m) s b < C.suffering (Lad.lay n) s b) →
      ∃ bs, Contract.expSuffering C (Lad.lay n) bs < Contract.expSuffering C (Lad.lay m) bs ∧
        ∀ b, Contract.expSuffering C (Lad.lay n) b ≤ Contract.expSuffering C (Lad.lay m) bs)
    {n : ℕ} (hn : n ≤ Lad.K) :
    Contract.ProtectsExAnte C (Lad.lay n) := by
  intro s b l' hl' hlt
  obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'
  obtain ⟨bs, h1, h2⟩ := hbig n hn m hm ⟨s, b, hlt⟩
  exact Or.inr (Or.inr ⟨bs, h1, h2 b⟩)

theorem ladder_cascadeSuffering_all (Lad : Courts.Ladder C)
    (hbig : ∀ n ≤ Lad.K, ∀ m ≤ Lad.K, ¬ Contract.VSuperior C (Lad.lay m) (Lad.lay n)) :
    Contract.cascadeSuffering C = {l | C.Justified l} := by
  ext l
  unfold Contract.cascadeSuffering Contract.stepSuffering Contract.filterOr
  constructor
  · exact fun h => h.1
  · intro hj
    obtain ⟨m, hm, rfl⟩ := Lad.only_lay l hj.1
    refine ⟨hj, Or.inl fun l' hl' => ?_⟩
    obtain ⟨m', hm', rfl⟩ := Lad.only_lay l' hl'
    exact fun hs => (hbig m hm m' hm' hs).elim

end Cascade

section PenalOrders

noncomputable def penalInnocent (ν P e S c : ℝ) : ℝ := ν * P + (1 - ν) * min P (e * S + c)

theorem penal_capped_safe {ν P e S c : ℝ} (hν1 : ν ≤ 1) (hcap : P ≤ e * S) :
    penalInnocent ν P e S c ≤ e * S := by
  unfold penalInnocent
  have h1 : min P (e * S + c) ≤ P := min_le_left _ _
  nlinarith

theorem penal_uncapped_hurts {ν P e S c : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hc : 0 ≤ c) (hP : e * S < P) :
    e * S < penalInnocent ν P e S c := by
  unfold penalInnocent
  have h1 : e * S ≤ min P (e * S + c) := le_min hP.le (by linarith)
  nlinarith

theorem penal_safe_iff {ν P e S c : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hc : 0 ≤ c) :
    penalInnocent ν P e S c ≤ e * S ↔ P ≤ e * S := by
  constructor
  · intro h
    by_contra hP
    exact absurd h (not_le.2 (penal_uncapped_hurts hν0 hν1 hc (not_le.1 hP)))
  · exact penal_capped_safe hν1

theorem penal_saves {ν' k : ℝ} (hν' : ν' < 1) (hk : 0 < k) : 0 < (1 - ν') * k :=
  mul_pos (by linarith) hk

theorem diversion_screens_iff {d e g S σ : ℝ} :
    (CriminalProcedure.Pleads d g (S + σ) ∧ ¬ CriminalProcedure.Pleads d e (S + σ)) ↔
      e * (S + σ) ≤ d ∧ d < g * (S + σ) :=
  CriminalProcedure.screens_iff

theorem diversion_band_wider {e g S σ : ℝ} (heg : e < g) (hσ : 0 < σ) :
    g * S - e * S < g * (S + σ) - e * (S + σ) := by
  nlinarith

theorem diversion_cap_keeps_innocent {δ e S σ : ℝ} (hS : 0 < S + σ) (hcap : δ ≤ 1 - e) :
    ¬ CriminalProcedure.Pleads ((1 - δ) * (S + σ)) e (S + σ) :=
  CriminalProcedure.cap_keeps_innocent hS hcap

end PenalOrders

end Lex.CourtsGaps
