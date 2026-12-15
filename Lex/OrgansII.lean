import Lex.ThreeActors
import Lex.Transitions

open Finset

namespace Lex.OrgansII

variable {W : World} {C : Contract W}

section Clemency

def rate1 (e p c β : ℝ) : ℝ := e * (1 - (1 - p) * c) + p * β

def rate2 (e r p c β : ℝ) : ℝ := e * ((1 - r) * (1 - (1 - p) ^ 2 * c)) + p ^ 2 * β

def rate0 (e r : ℝ) : ℝ := e * (1 - r)

theorem uncorr_two_le {p c r : ℝ} (hc0 : 0 ≤ c) (hr : (1 - p) * c ≤ r)
    (hr1 : r ≤ 1) : (1 - r) * (1 - (1 - p) ^ 2 * c) ≤ 1 - (1 - p) * c := by
  have hq : 0 ≤ (1 - p) ^ 2 * c := mul_nonneg (sq_nonneg _) hc0
  have h1 : (1 - r) * (1 - (1 - p) ^ 2 * c) ≤ 1 - r := by
    nlinarith [mul_nonneg (sub_nonneg.2 hr1) hq]
  linarith

theorem rate_gap_ge {e r p c β : ℝ} (he : 0 ≤ e) (hc0 : 0 ≤ c)
    (hr : (1 - p) * c ≤ r) (hr1 : r ≤ 1) : p * (1 - p) * β ≤ rate1 e p c β - rate2 e r p c β := by
  have hu := uncorr_two_le hc0 hr hr1
  unfold rate1 rate2
  nlinarith [mul_nonneg he (sub_nonneg.2 hu)]

theorem board_alone_gap (e p c β : ℝ) : rate2 e 0 p c β - rate1 e p c β = p * (1 - p) * (e * c - β) := by
  unfold rate2 rate1; ring

theorem board_alone_worse {e p c β : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h : β < e * c) :
    rate1 e p c β < rate2 e 0 p c β := by
  have := board_alone_gap e p c β
  have : 0 < p * (1 - p) * (e * c - β) := mul_pos (mul_pos hp0 (by linarith)) (by linarith)
  linarith

theorem board_vs_none (e r p c β : ℝ) :
    rate0 e r - rate2 e r p c β = e * (1 - r) * (1 - p) ^ 2 * c - p ^ 2 * β := by
  unfold rate0 rate2; ring

theorem clemency_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e r p c β : ℝ} (he : 0 ≤ e) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : 0 ≤ c)
    (hβ : 0 ≤ β) (hr : (1 - p) * c ≤ r) (hr1 : r ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = rate1 e p c β * case b ∧
      Courts.mass C R.wrong' b = rate2 e r p c β * case b)
    (hlt : R.burden < p * (1 - p) * β * R.stake case) : C.Superior l' l :=
  Courts.Reform.superior_of_gap R hp hc h (mul_nonneg (mul_nonneg hp0 (by linarith)) hβ)
    (rate_gap_ge he hc0 hr hr1) hlt

theorem single_pardon_not_justified {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e r p c β : ℝ} (he : 0 ≤ e) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hc0 : 0 ≤ c) (hβ : 0 ≤ β) (hr : (1 - p) * c ≤ r) (hr1 : r ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = rate1 e p c β * case b ∧
      Courts.mass C R.wrong' b = rate2 e r p c β * case b)
    (hlt : R.burden < p * (1 - p) * β * R.stake case) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hf (clemency_superior R hp hc he hp0 hp1 hc0 hβ hr hr1 h hlt)

theorem board_alone_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ}
    {e p c β : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hβ : β < e * c)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = rate1 e p c β * case b ∧
      Courts.mass C R.wrong' b = rate2 e 0 p c β * case b)
    (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  Courts.Reform.not_superior_of_raises R h (board_alone_worse hp0 hp1 hβ) hs

theorem self_pardon {l : C.Law} {s : C.State} {h : W.Being} (hh : W.actor h) (hs : C.selfish s h)
    {refuse pardon : C.Action} (hlt : C.payoffIf l s h refuse < C.payoffIf l s h pardon) :
    C.act l s h ≠ refuse :=
  Contract.act_ne_of_lt hh hs hlt

def expSanction (q θ ρ S : ℝ) : ℝ := ρ * S * (1 - q * θ)

theorem amnesty_lowers {q θ ρ S : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hρS : 0 < ρ * S) :
    expSanction q θ ρ S < ρ * S := by
  unfold expSanction
  nlinarith [mul_pos hρS (mul_pos hq hθ)]

theorem amnesty_undeters {q θ ρ S g : ℝ} (h1 : expSanction q θ ρ S < g) (h2 : g < ρ * S) :
    expSanction q θ ρ S < g ∧ g < ρ * S := ⟨h1, h2⟩

theorem discretion_full (ρ S : ℝ) : expSanction 1 1 ρ S = 0 := by
  unfold expSanction; ring

theorem general_amnesty_unravels {θ ρ t f : ℝ} (hθ : 0 < θ) (ht : 0 < t) :
    Transitions.evadeCost 1 θ ρ t f < t :=
  Transitions.discretion_unravels hθ ht

theorem board_keeps_deterrence {p β ρ S : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (hρS : 0 ≤ ρ * S) :
    expSanction 1 (p * β) ρ S ≤ expSanction 1 (p ^ 2 * β) ρ S := by
  unfold expSanction
  have : p ^ 2 * β ≤ p * β := by nlinarith [mul_nonneg (mul_nonneg hp0 (sub_nonneg.2 hp1)) hβ]
  nlinarith [mul_nonneg hρS (sub_nonneg.2 this)]

theorem published_deters {g d d' P : ℝ} (hP : 0 ≤ P) (hd : d ≤ d') (h : g < d * P) : g < d' * P :=
  lt_of_lt_of_le h (mul_le_mul_of_nonneg_right hd hP)

end Clemency

section Inquiry

theorem no_voluntary_disclosure {l : C.Law} {s : C.State} {x : W.Being} (hx : W.actor x) (hs : C.selfish s x)
    {disclose withhold : C.Action} (hlt : C.payoffIf l s x disclose < C.payoffIf l s x withhold) :
    C.act l s x ≠ disclose :=
  Contract.act_ne_of_lt hx hs hlt

def caught (p δ : ℝ) (k : ℕ) : ℝ := p * (1 - p ^ k) * δ

theorem caught_zero (p δ : ℝ) : caught p δ 0 = 0 := by
  unfold caught; ring

theorem opener_gap (p δ : ℝ) (k : ℕ) : caught p δ (k + 1) - caught p δ k = p * p ^ k * (1 - p) * δ := by
  unfold caught; ring

theorem subpoena_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p q δ : ℝ} (hp0 : 0 ≤ p) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = p * case b ∧
      Courts.mass C R.wrong' b = (p - p * q * δ) * case b)
    (hlt : R.burden < p * q * δ * R.stake case) : C.Superior l' l :=
  Courts.Reform.superior_of_gap R hp hc h (mul_nonneg (mul_nonneg hp0 hq) hδ) (by linarith) hlt

theorem minority_right_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p δ : ℝ} (k : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ : 0 ≤ δ)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (p - caught p δ k) * case b ∧
      Courts.mass C R.wrong' b = (p - caught p δ (k + 1)) * case b)
    (hlt : R.burden < p * p ^ k * (1 - p) * δ * R.stake case) : C.Superior l' l := by
  have hg := opener_gap p δ k
  exact Courts.Reform.superior_of_gap R hp hc h
    (mul_nonneg (mul_nonneg (mul_nonneg hp0 (pow_nonneg hp0 k)) (by linarith)) hδ) (by linarith) hlt

theorem compelled_use_raises {ρ ρ' S : ℝ} (hS : 0 < S) (h : ρ < ρ') : ρ * S < ρ' * S :=
  mul_lt_mul_of_pos_right h hS

theorem contempt_gap (e₀ p β : ℝ) : (e₀ + p * β) - (e₀ + p ^ 2 * β) = p * (1 - p) * β := by ring

theorem court_contempt_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ p β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 ≤ β)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + p * β) * case b ∧
      Courts.mass C R.wrong' b = (e₀ + p ^ 2 * β) * case b)
    (hlt : R.burden < p * (1 - p) * β * R.stake case) : C.Superior l' l :=
  Courts.Reform.superior_of_gap R hp hc h (mul_nonneg (mul_nonneg hp0 (by linarith)) hβ)
    (le_of_eq (contempt_gap e₀ p β).symm) hlt

end Inquiry

section Models

open ThreeActors.Courts3

noncomputable abbrev CM : Contract (Worlds.humans 3) := CD (1 / 8) (by norm_num) Set.univ

noncomputable abbrev RM : Courts.Reform CM 0 1 := RD (1 / 8) (by norm_num) Set.univ

theorem model_badMinority : BadMinority CM :=
  court_badMinority 3 Courts.luck4 Courts.luck4_pos (Fin 3) Set.univ (σD (1 / 8)) (σD_nonneg (by norm_num))

theorem RM_progressive : RM.Progressive := RD_progressive (by norm_num) (by norm_num) Set.univ

theorem RM_case : ∀ b ∈ RM.parties, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) b := fun _ _ => zero_le_one

theorem RM_rates {E E' : ℝ} (hE : E = 1 / 2) (hE' : E' = 1 / 4) :
    ∀ b ∈ RM.parties, Courts.mass CM RM.wrong b = E * (fun _ => (1 : ℝ)) b ∧
      Courts.mass CM RM.wrong' b = E' * (fun _ => (1 : ℝ)) b := by
  intro b hb
  rw [((RD_rates (by norm_num) Set.univ) b hb).1, ((RD_rates (by norm_num) Set.univ) b hb).2, hE, hE']
  constructor <;> norm_num

theorem RM_worth {g : ℝ} (hg : 1 / 8 < g) : RM.burden < g * RM.stake (fun _ => 1) := by
  rw [RD_burden, RD_stake]
  linarith

theorem consistent :
    BadMinority CM ∧ CM.Superior 1 0 ∧ ¬ CM.Justified 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧
      CM.Superior 1 0 := by
  have hp := RM_progressive
  have hcl : ∀ b ∈ RM.parties,
      Courts.mass CM RM.wrong b = rate1 (1 / 3) (1 / 2) 1 (2 / 3) * (fun _ => (1 : ℝ)) b ∧
      Courts.mass CM RM.wrong' b = rate2 (1 / 3) (2 / 3) (1 / 2) 1 (2 / 3) * (fun _ => (1 : ℝ)) b :=
    RM_rates (by norm_num [rate1]) (by norm_num [rate2])
  refine ⟨model_badMinority, ?_, ?_, ?_, ?_, ?_⟩
  · exact clemency_superior RM hp RM_case (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hcl (RM_worth (by norm_num))
  · exact single_pardon_not_justified RM hp RM_case (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hcl (RM_worth (by norm_num)) trivial
  · exact subpoena_superior (p := 1 / 2) (q := 1) (δ := 1 / 2) RM hp RM_case (by norm_num) (by norm_num)
      (by norm_num) (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  · exact minority_right_superior (p := 1 / 2) (δ := 1) RM hp RM_case 0 (by norm_num) (by norm_num) (by norm_num)
      (RM_rates (by norm_num [caught]) (by norm_num [caught])) (RM_worth (by norm_num))
  · exact court_contempt_superior (e₀ := 0) (p := 1 / 2) (β := 1) RM hp RM_case (by norm_num) (by norm_num)
      (by norm_num) (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))

theorem reopening_needed : rate1 (1 / 2) (1 / 2) 1 (1 / 4) < rate2 (1 / 2) 0 (1 / 2) 1 (1 / 4) :=
  board_alone_worse (by norm_num) (by norm_num) (by norm_num)

theorem none_split :
    rate2 (1 / 3) (2 / 3) (1 / 2) 1 (1 / 18) < rate0 (1 / 3) (2 / 3) ∧
      rate0 0 (2 / 3) < rate2 0 (2 / 3) (1 / 2) 1 (1 / 18) := by
  constructor <;> norm_num [rate0, rate2]

theorem fusion_instance : caught (1 / 2) 1 0 = 0 ∧ caught (1 / 2) 1 1 = 1 / 4 := by
  constructor <;> norm_num [caught]

end Models

@[deprecated (since := "2026-12-11")] alias burden_nonneg := Courts.Reform.burden_nonneg
@[deprecated (since := "2026-12-11")] alias stake_nonneg := Courts.Reform.stake_nonneg
@[deprecated (since := "2026-12-11")] alias superior_of_gap := Courts.Reform.superior_of_gap
@[deprecated (since := "2026-12-11")] alias not_justified_of_gap := Courts.Reform.not_justified_of_gap
@[deprecated (since := "2026-12-11")] alias not_superior_of_raises := Courts.Reform.not_superior_of_raises
@[deprecated (since := "2026-12-11")] alias together_mass := Courts.together_mass

end Lex.OrgansII
