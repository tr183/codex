import Lex.Administration
import Lex.HumanRights

open Finset Filter

namespace Lex.Regulation

section Comment

noncomputable def commentErr (e δ : ℝ) (n : ℕ) : ℝ := e * (1 - δ) ^ n

theorem commentErr_zero (e δ : ℝ) : commentErr e δ 0 = e := by
  simp [commentErr]

theorem comment_drop (e δ : ℝ) (n : ℕ) : e - commentErr e δ n = e * (1 - (1 - δ) ^ n) := by
  unfold commentErr; ring

theorem commentErr_antitone {e δ : ℝ} (he : 0 ≤ e) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : Antitone (commentErr e δ) :=
  fun _ _ hmn => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by linarith) (by linarith) hmn) he

theorem commentErr_strictAnti {e δ : ℝ} (he : 0 < e) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    StrictAnti (commentErr e δ) :=
  fun _ _ hmn => mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ (by linarith) (by linarith) hmn) he

theorem commentErr_tendsto {e δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Tendsto (commentErr e δ) atTop (nhds 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - δ) (by linarith) (by linarith)
  have h2 := h.const_mul e
  rw [mul_zero] at h2
  exact h2

theorem commentErr_le {e δ : ℝ} (he : 0 ≤ e) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (n : ℕ) : commentErr e δ n ≤ e := by
  have := commentErr_antitone he hδ0 hδ1 (Nat.zero_le n)
  rwa [commentErr_zero] at this

variable {W : World} {C : Contract W}

theorem comment_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e δ : ℝ} {n : ℕ} (he : 0 ≤ e) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = e * case b ∧
      Courts.mass C R.wrong' b = commentErr e δ n * case b)
    (hlt : R.burden < e * (1 - (1 - δ) ^ n) * R.stake case) : C.Superior l' l :=
  R.superior_rates hp h (commentErr_le he hδ0 hδ1 n) hc (by rw [comment_drop]; exact hlt)

theorem comment_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {e δ : ℝ} {n : ℕ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = e * case b ∧
      Courts.mass C R.wrong' b = commentErr e δ n * case b)
    (hlt : e * (1 - (1 - δ) ^ n) * R.stake case < R.burden) : ¬ C.Superior l' l :=
  R.not_superior_rates h (by rw [comment_drop]; exact hlt)

end Comment

section Record

theorem record_raises_review {e r e' : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) (hr : 0 < r) :
    Courts.drop (Courts.errAfter e 0 e') 0 < Courts.drop (Courts.errAfter e r e') 0 :=
  Administration.reasons_raise_review_strict he0 he1 hr le_rfl

end Record

section Interim

def interimLoss (θ g : ℝ) : ℝ := (1 - θ) * g

theorem interim_better_iff (θ g D : ℝ) : interimLoss θ g < D ↔ g - D < θ * g := by
  unfold interimLoss
  constructor <;> intro h <;> linarith

theorem prior_comment_of_no_delay {θ g : ℝ} (hθ : θ < 1) (hg : 0 < g) : 0 < interimLoss θ g :=
  mul_pos (by linarith) hg

theorem interim_comment_after {θ g : ℝ} (hθ : 0 < θ) (hg : 0 < g) : interimLoss θ g < interimLoss 0 g := by
  unfold interimLoss
  nlinarith

end Interim

section Guidance

variable {W : World} {C : Contract W}

theorem label_escape {l : C.Law} {s : C.State} {o : W.Being} (ho : W.actor o) (hs : C.selfish s o)
    {asRule asGuidance : C.Action} {κ : ℝ} (hκ : 0 < κ)
    (h : C.payoffIf l s o asGuidance = C.payoffIf l s o asRule + κ) : C.act l s o ≠ asRule :=
  Contract.act_ne_of_lt ho hs (a' := asGuidance) (by linarith)

end Guidance

section RulesStandards

def ruleCost (K cr er H n : ℝ) : ℝ := K + n * (cr + er * H)

def standardCost (cs es H n : ℝ) : ℝ := n * (cs + es * H)

theorem rule_better_iff {K cr er cs es H n : ℝ} (hgap : 0 < (cs + es * H) - (cr + er * H)) :
    ruleCost K cr er H n < standardCost cs es H n ↔ K / ((cs + es * H) - (cr + er * H)) < n := by
  unfold ruleCost standardCost
  rw [div_lt_iff₀ hgap]
  constructor <;> intro h <;> nlinarith

theorem rule_better_eventually {K cr er cs es H : ℝ} (hgap : 0 < (cs + es * H) - (cr + er * H)) :
    ∃ N : ℝ, ∀ n, N < n → ruleCost K cr er H n < standardCost cs es H n :=
  ⟨K / ((cs + es * H) - (cr + er * H)), fun _ hn => (rule_better_iff hgap).2 hn⟩

theorem standard_better_of_no_saving {K cr er cs es H n : ℝ} (hK : 0 < K) (hn : 0 ≤ n)
    (hno : cs + es * H ≤ cr + er * H) : standardCost cs es H n < ruleCost K cr er H n := by
  unfold ruleCost standardCost
  nlinarith [mul_le_mul_of_nonneg_left hno hn]

end RulesStandards

section CentralReview

def indepRate (p ε r : ℝ) : ℝ := (p + (1 - p) * ε) * (p + (1 - p) * (1 - r))

def sameRate (p ε r : ℝ) : ℝ := p + (1 - p) * ε * (1 - r)

theorem same_review_gain (p ε r : ℝ) : (p + (1 - p) * ε) - sameRate p ε r = (1 - p) * ε * r := by
  unfold sameRate; ring

theorem same_sub_indep (p ε r : ℝ) : sameRate p ε r - indepRate p ε r = p * (1 - p) * r * (1 - ε) := by
  unfold sameRate indepRate; ring

theorem indep_lt_same {p ε r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hε : ε < 1) :
    indepRate p ε r < sameRate p ε r := by
  have h := same_sub_indep p ε r
  have : 0 < p * (1 - p) * r * (1 - ε) := mul_pos (mul_pos (mul_pos hp0 (by linarith)) hr) (by linarith)
  linarith

variable {W : World} {C : Contract W}

alias central_review_superior := Courts.Reform.superior_of_rates

theorem publish_changes_superior {l l' : C.Law} (R : Courts.Reform C l l') {det : C.State → Prop}
    (hdet : ∀ s b, R.wrong' s b ↔ R.wrong s b ∧ ¬ det s) (hp : R.Progressive)
    (hlt : R.burden < ∑ b ∈ R.parties, C.chance b * R.L b * Courts.mass C (fun s b => R.wrong s b ∧ det s) b) :
    C.Superior l' l :=
  Administration.disclosure_superior R hdet hp hlt

end CentralReview

section Petitions

theorem petition_worth_iff (π G a : ℝ) : 0 < π * G - a ↔ a < π * G := sub_pos

theorem office_omits {α V κ : ℝ} (hlo : α * V < κ) (hhi : κ < V) : α * V - κ < 0 ∧ 0 < V - κ :=
  ⟨by linarith, by linarith⟩

theorem omission_band {α V : ℝ} (hα : α < 1) (hV : 0 < V) : ∃ κ, α * V < κ ∧ κ < V :=
  ⟨(α * V + V) / 2, by nlinarith, by nlinarith⟩

variable {W : World} {C : Contract W}

alias inaction_review_superior := Courts.Reform.superior_of_rates

theorem discretionary_inaction_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ}
    (hc : 0 ≤ R.stake case) {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b)
    (hE : E ≤ E') (hcost : 0 < R.burden) : ¬ C.Superior l' l :=
  R.not_superior_rates h (by nlinarith [mul_le_mul_of_nonneg_right (sub_nonpos.2 hE) hc])

end Petitions

section Hearings

variable {W : World} {C : Contract W}

theorem hearing_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ e₁ : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = e₀ * case b ∧ Courts.mass C R.wrong' b = e₁ * case b)
    (he : e₁ ≤ e₀) (hlt : R.burden < (e₀ - e₁) * R.stake case) : C.Superior l' l :=
  R.superior_rates hp h he hc hlt

theorem hearing_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {e₀ e₁ : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = e₀ * case b ∧ Courts.mass C R.wrong' b = e₁ * case b)
    (hlt : (e₀ - e₁) * R.stake case < R.burden) : ¬ C.Superior l' l :=
  R.not_superior_rates h hlt

theorem hearing_cautious {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) (hg : 0 < R.gain) :
    ∀ᶠ T in atTop, C.value T (fun x => min x R.t) l < C.value T (fun x => min x R.t) l' :=
  (R.eventually_value_min_sub hp).mono fun _ hT => by linarith

theorem separation_lowers_error {p β e : ℝ} (hp1 : p < 1) (hβ : 0 < β) (he1 : e < 1) :
    Courts.finalErr p e < Courts.finalErr (p + (1 - p) * β) e :=
  Administration.own_power_de_novo hp1 hβ le_rfl he1

theorem separation_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p β e : ℝ} (hp1 : p < 1) (hβ : 0 < β) (he1 : e < 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = Courts.finalErr (p + (1 - p) * β) e * case b ∧
      Courts.mass C R.wrong' b = Courts.finalErr p e * case b)
    (hlt : R.burden < (Courts.finalErr (p + (1 - p) * β) e - Courts.finalErr p e) *
      R.stake case) : C.Superior l' l :=
  R.superior_rates hp h (separation_lowers_error hp1 hβ he1).le hc hlt

end Hearings

section Timing

def exhaustDelayLoss (qL pS H cL cS δ : ℝ) : ℝ := HumanRights.exhaustLoss qL pS H cL cS + δ

theorem exhaust_delay_iff (qL pS H cL cS δ : ℝ) :
    exhaustDelayLoss qL pS H cL cS δ ≤ HumanRights.directLoss pS H cS ↔ cL + δ ≤ (1 - qL) * (pS * H + cS) := by
  have e : exhaustDelayLoss qL pS H cL cS δ - HumanRights.directLoss pS H cS =
      cL + δ - (1 - qL) * (pS * H + cS) := by
    unfold exhaustDelayLoss HumanRights.exhaustLoss HumanRights.directLoss; ring
  constructor <;> intro h <;> linarith

theorem exhaust_futile {pS H cL cS δ : ℝ} (hc : 0 < cL + δ) :
    HumanRights.directLoss pS H cS < exhaustDelayLoss 1 pS H cL cS δ := by
  unfold exhaustDelayLoss HumanRights.exhaustLoss HumanRights.directLoss
  linarith

theorem exhaust_irreparable {qL pS H cL cS δ : ℝ} (hq0 : 0 ≤ qL) (hX : 0 ≤ pS * H + cS)
    (hδ : pS * H + cS ≤ δ) (hcL : 0 < cL) :
    HumanRights.directLoss pS H cS < exhaustDelayLoss qL pS H cL cS δ := by
  unfold exhaustDelayLoss HumanRights.exhaustLoss HumanRights.directLoss
  nlinarith [mul_nonneg hq0 hX]

theorem ripe_iff (eN eL H Wt : ℝ) : eL * H + Wt < eN * H ↔ Wt < (eN - eL) * H := by
  constructor <;> intro h <;> nlinarith

theorem preenforcement_iff (c e v S cB : ℝ) :
    c + e * v ≤ min v (e * S + cB) ↔ c + e * v ≤ v ∧ c + e * v ≤ e * S + cB := le_min_iff

theorem preenforcement_of_high_sanction {c e v S cB : ℝ} (hS : v ≤ e * S + cB) :
    c + e * v ≤ min v (e * S + cB) ↔ c ≤ (1 - e) * v := by
  rw [min_eq_left hS]
  constructor <;> intro h <;> nlinarith

theorem finality_iff (m c d : ℝ) : (1 - m) * c + d < c ↔ d < m * c := by
  constructor <;> intro h <;> nlinarith

end Timing

namespace Models

open ThreeActors.Courts3

theorem comment_model : BadMinority (CD (1 / 8) (by norm_num) Set.univ) ∧ (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hr := RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have e1 : commentErr (1 / 2) (1 / 2) 1 = 1 / 4 := by norm_num [commentErr]
  refine ⟨court_badMinority _ _ _ _ _ _ _, ?_⟩
  refine comment_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (e := 1 / 2) (δ := 1 / 2) (n := 1)
    (by norm_num) (by norm_num) (by norm_num) (fun b hb => by rw [e1]; exact hr b hb) ?_
  rw [RD_burden, RD_stake]
  norm_num

theorem hearing_model : (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  refine hearing_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (e₀ := 1 / 2) (e₁ := 1 / 4)
    (RD_rates (by norm_num) Set.univ) (by norm_num) ?_
  rw [RD_burden, RD_stake]
  norm_num

theorem separation_model : (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hr := RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have e1 : Courts.finalErr (0 + (1 - 0) * (1 / 3)) (1 / 4) = 1 / 2 := by
    norm_num [Courts.finalErr]
  have e2 : Courts.finalErr 0 (1 / 4) = 1 / 4 := by norm_num [Courts.finalErr]
  refine separation_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (p := 0) (β := 1 / 3) (e := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (fun b hb => by rw [e1, e2]; exact hr b hb) ?_
  rw [e1, e2, RD_burden, RD_stake]
  norm_num

theorem central_model : (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hr := RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have e1 : indepRate 0 (1 / 2) (1 / 2) = 1 / 4 := by norm_num [indepRate]
  refine central_review_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (E := 1 / 2)
    (E' := indepRate 0 (1 / 2) (1 / 2)) (fun b hb => by rw [e1]; exact hr b hb) (by rw [e1]; norm_num) ?_
  rw [e1, RD_burden, RD_stake]
  norm_num

theorem hearing_band_model : BadMinority (CD (1 / 2) (by norm_num) {0, 1}) ∧
    (CD (1 / 2) (by norm_num) {0, 1}).Justified 0 ∧ (CD (1 / 2) (by norm_num) {0, 1}).Justified 1 := by
  refine ⟨court_badMinority _ _ _ _ _ _ _, ?_⟩
  exact Courts.Reform.band_both_justified (RD (1 / 2) (by norm_num) {0, 1}) rfl
    (RD_progressive (by norm_num) (by norm_num) _) (by rw [RD_gain]; norm_num)
    (by rw [RD_gain, RD_burden]; norm_num)

theorem kaplow_example : ruleCost 10 1 0 1 6 < standardCost 3 0 1 6 ∧ ¬ ruleCost 10 1 0 1 5 < standardCost 3 0 1 5 := by
  norm_num [ruleCost, standardCost]

theorem mathews_example : Courts.mathewsLoss (1 / 4) 4 (9 / 10) < Courts.mathewsLoss (1 / 2) 4 0 ∧
    ¬ Courts.mathewsLoss (1 / 4) 4 (11 / 10) < Courts.mathewsLoss (1 / 2) 4 0 := by
  norm_num [Courts.mathewsLoss]

theorem exhaust_example : exhaustDelayLoss (1 / 2) 1 1 (1 / 4) 1 (1 / 4) ≤ HumanRights.directLoss 1 1 1 ∧
    ¬ exhaustDelayLoss (1 / 2) 1 1 (3 / 4) 1 (3 / 4) ≤ HumanRights.directLoss 1 1 1 := by
  norm_num [exhaustDelayLoss, HumanRights.exhaustLoss, HumanRights.directLoss]

theorem ripe_example : (1 / 4 : ℝ) * 4 + 1 / 2 < 1 / 2 * 4 ∧ ¬ (1 / 4 : ℝ) * 4 + 2 < 1 / 2 * 4 := by
  norm_num

end Models

@[deprecated (since := "2026-12-11")] alias mathewsLoss := Courts.mathewsLoss
@[deprecated (since := "2026-12-11")] alias mathews_iff := Courts.mathews_iff
@[deprecated (since := "2026-12-11")] alias mathews_mono_stake := Courts.mathews_mono_stake
@[deprecated (since := "2026-12-11")] alias mathews_mono_risk := Courts.mathews_mono_risk
@[deprecated (since := "2026-12-11")] alias preLoss := Courts.preLoss
@[deprecated (since := "2026-12-11")] alias postLoss := Courts.postLoss
@[deprecated (since := "2026-12-11")] alias pre_better_iff := Courts.pre_better_iff
@[deprecated (since := "2026-12-11")] alias post_of_emergency := Courts.post_of_emergency
@[deprecated (since := "2026-12-11")] alias pre_vs_none_iff := Courts.pre_vs_none_iff
@[deprecated (since := "2026-12-11")] alias hearing_band_both_justified := Courts.Reform.band_both_justified

end Lex.Regulation
