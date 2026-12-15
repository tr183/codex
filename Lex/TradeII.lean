import Lex.Treaties
import Lex.Antitrust
import Lex.Animals
import Lex.Finance
import Lex.Property
import Lex.CriminalGeneral
import Lex.Majority
import Lex.GeneralTheorems
import Lex.SharesGain

open Finset Filter

namespace Lex.TradeII

section LargeTariff

noncomputable def imports (a t : ℝ) : ℝ := (a - t) / 2

noncomputable def worldPrice (a t : ℝ) : ℝ := (a - t) / 2

noncomputable def homeSurplus (a t : ℝ) : ℝ := (a - t) ^ 2 / 8 + t * ((a - t) / 2)

noncomputable def foreignSurplus (a t : ℝ) : ℝ := (a - t) ^ 2 / 8

noncomputable def worldSurplus (a t : ℝ) : ℝ := homeSurplus a t + foreignSurplus a t

theorem market_clears (a t : ℝ) : a - (worldPrice a t + t) = imports a t ∧ worldPrice a t = imports a t := by
  unfold worldPrice imports
  constructor <;> ring

theorem homeSurplus_eq (a t : ℝ) : homeSurplus a t = imports a t ^ 2 / 2 + t * imports a t := by
  unfold homeSurplus imports
  ring

theorem world_loss (a t : ℝ) : worldSurplus a t = worldSurplus a 0 - t ^ 2 / 4 := by
  unfold worldSurplus homeSurplus foreignSurplus
  ring

theorem world_best (a t : ℝ) : worldSurplus a t ≤ worldSurplus a 0 ∧ (worldSurplus a t = worldSurplus a 0 ↔ t = 0) := by
  rw [world_loss]
  refine ⟨by nlinarith [sq_nonneg t], fun h => ?_, fun h => by rw [h]; ring⟩
  have : t ^ 2 = 0 := by linarith
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

theorem home_gain (a t : ℝ) : homeSurplus a t - homeSurplus a 0 = t * (2 * a - 3 * t) / 8 := by
  unfold homeSurplus
  ring

theorem optimal_tariff_gap (a t : ℝ) : homeSurplus a (a / 3) - homeSurplus a t = (a - 3 * t) ^ 2 / 24 := by
  unfold homeSurplus
  ring

theorem optimal_tariff (a t : ℝ) : homeSurplus a t ≤ homeSurplus a (a / 3) := by
  have := optimal_tariff_gap a t
  nlinarith [sq_nonneg (a - 3 * t)]

theorem optimal_tariff_unique {a t : ℝ} (h : homeSurplus a (a / 3) ≤ homeSurplus a t) : t = a / 3 := by
  have e := optimal_tariff_gap a t
  have h2 : (a - 3 * t) ^ 2 = 0 := by nlinarith [sq_nonneg (a - 3 * t)]
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  linarith

theorem large_polity_gains {a : ℝ} (ha : 0 < a) : homeSurplus a 0 < homeSurplus a (a / 3) := by
  have e : homeSurplus a (a / 3) - homeSurplus a 0 = a ^ 2 / 24 := by
    unfold homeSurplus
    ring
  nlinarith [pow_pos ha 2]

theorem foreign_loss (a t : ℝ) : foreignSurplus a 0 - foreignSurplus a t = t * (2 * a - t) / 8 := by
  unfold foreignSurplus
  ring

theorem loss_exceeds_gain (a t : ℝ) :
    (foreignSurplus a 0 - foreignSurplus a t) - (homeSurplus a t - homeSurplus a 0) = t ^ 2 / 4 := by
  unfold foreignSurplus homeSurplus
  ring

noncomputable def totGain (a t : ℝ) : ℝ := imports a t * (worldPrice a 0 - worldPrice a t)

theorem home_decomp (a t : ℝ) : homeSurplus a t - homeSurplus a 0 = totGain a t - t ^ 2 / 8 := by
  unfold homeSurplus totGain imports worldPrice
  ring

end LargeTariff

section Reciprocity

noncomputable def payoff (a ti tj : ℝ) : ℝ := (homeSurplus a ti - homeSurplus a 0) - (foreignSurplus a 0 - foreignSurplus a tj)

theorem nash_dominant (a ti tj : ℝ) : payoff a ti tj ≤ payoff a (a / 3) tj := by
  unfold payoff
  linarith [optimal_tariff a ti]

theorem payoff_sym (a t : ℝ) : payoff a t t = -(t ^ 2 / 4) := by
  unfold payoff homeSurplus foreignSurplus
  ring

theorem tariff_war {a : ℝ} (ha : 0 < a) : payoff a (a / 3) (a / 3) < payoff a 0 0 := by
  rw [payoff_sym, payoff_sym]
  nlinarith [pow_pos ha 2]

theorem reciprocal_gain {a t t' : ℝ} (h : t' ^ 2 < t ^ 2) : payoff a t t < payoff a t' t' := by
  rw [payoff_sym, payoff_sym]
  linarith

theorem unilateral_loses {a : ℝ} (ha : 0 < a) : payoff a 0 (a / 3) < payoff a (a / 3) (a / 3) := by
  have := large_polity_gains ha
  unfold payoff
  linarith

noncomputable def localPayoff (a t : ℝ) : ℝ := (homeSurplus a t - homeSurplus a 0) - totGain a t

theorem politically_optimal (a t : ℝ) :
    localPayoff a t = -(t ^ 2 / 8) ∧ localPayoff a t ≤ localPayoff a 0 ∧ (localPayoff a t = localPayoff a 0 ↔ t = 0) := by
  have e : ∀ u, localPayoff a u = -(u ^ 2 / 8) := fun u => by
    unfold localPayoff
    rw [home_decomp]
    ring
  refine ⟨e t, by rw [e, e]; nlinarith [sq_nonneg t], fun h => ?_, fun h => by rw [h]⟩
  rw [e, e] at h
  have : t ^ 2 = 0 := by linarith
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

noncomputable def supplyCost (x₁ x₂ : ℝ) : ℝ := x₁ ^ 2 / 2 + x₂ ^ 2 / 2

theorem discrimination_cost (x₁ x₂ : ℝ) : supplyCost x₁ x₂ = (x₁ + x₂) ^ 2 / 4 + (x₁ - x₂) ^ 2 / 4 := by
  unfold supplyCost
  ring

theorem mfn_cheapest (x₁ x₂ : ℝ) :
    supplyCost ((x₁ + x₂) / 2) ((x₁ + x₂) / 2) ≤ supplyCost x₁ x₂ ∧
      (supplyCost ((x₁ + x₂) / 2) ((x₁ + x₂) / 2) = supplyCost x₁ x₂ ↔ x₁ = x₂) := by
  rw [discrimination_cost, discrimination_cost]
  refine ⟨by nlinarith [sq_nonneg (x₁ - x₂)], fun h => ?_, fun h => by rw [h]; ring⟩
  have : (x₁ - x₂) ^ 2 = 0 := by nlinarith [sq_nonneg (x₁ - x₂)]
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

theorem discrimination_extra (p t₁ t₂ : ℝ) :
    (p - t₁) + (p - t₂) = (p - (t₁ + t₂) / 2) + (p - (t₁ + t₂) / 2) ∧
      supplyCost (p - t₁) (p - t₂) - supplyCost (p - (t₁ + t₂) / 2) (p - (t₁ + t₂) / 2) = (t₁ - t₂) ^ 2 / 4 := by
  unfold supplyCost
  constructor <;> ring

end Reciprocity

section Remedies

theorem lower_price_gain (α pw d : ℝ) :
    International.tariffSurplus α (pw - d) 0 - International.tariffSurplus α pw 0 = d * (α - 2 * pw) + d ^ 2 := by
  unfold International.tariffSurplus
  ring

theorem lower_price_gain_pos {α pw d : ℝ} (hm : 2 * pw ≤ α) (hd : 0 < d) :
    International.tariffSurplus α pw 0 < International.tariffSurplus α (pw - d) 0 := by
  have e := lower_price_gain α pw d
  nlinarith [mul_nonneg hd.le (by linarith : (0 : ℝ) ≤ α - 2 * pw), pow_pos hd 2]

theorem dumping_needs_recoupment {δ πP πD πM q : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hq : 0 ≤ q) (hP : πP < 0)
    (hD : 0 ≤ πD) (h : Antitrust.stream δ πD < Antitrust.predValue δ πP πD πM q) : 0 < q ∧ πD < πM :=
  Antitrust.predation_needs_recoupment h0 h1 hq hP hD h

theorem dumping_predatory_iff {δ πP πD πM q : ℝ} (h1 : δ < 1) :
    Antitrust.stream δ πD < Antitrust.predValue δ πP πD πM q ↔ (1 - δ) * (πD - πP) < δ * q * (πM - πD) :=
  Antitrust.predation_pays_iff h1

theorem safeguard_parts (α pw t : ℝ) :
    ((pw + t) ^ 2 / 2 - pw ^ 2 / 2) - ((α - pw) ^ 2 / 2 - (α - (pw + t)) ^ 2 / 2) +
        t * ((α - (pw + t)) - (pw + t)) = -t ^ 2 ∧
      (pw + t) ^ 2 / 2 - pw ^ 2 / 2 = t * pw + t ^ 2 / 2 := by
  constructor <;> ring

theorem safeguard_by_transfer (α pw t : ℝ) :
    International.tariffSurplus α pw 0 - International.tariffSurplus α pw t = t ^ 2 :=
  by rw [International.tariff_loss α pw t]; ring

end Remedies

section Veil

variable {W : World} {C : Contract W}

theorem sq_pos_of_ne {t : ℝ} (ht : t ≠ 0) : 0 < t ^ 2 :=
  sq_pos_of_ne_zero ht

theorem largeTariff_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lT lF : C.Law}
    {κ : C.State → ℝ} {a t : ℝ} (hS : Contract.SharesGain C G lT lF)
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lF s b)
    (hlT : ∀ s, Contract.total C G lT s = κ s + worldSurplus a t)
    (hlF' : ∀ s, Contract.total C G lF s = κ s + worldSurplus a 0) (ht : t ≠ 0) : ¬ C.Justified lT :=
  hS.not_justified_of_total hout hlT hlF' (by rw [world_loss]; linarith [sq_pos_of_ne_zero ht])

theorem largeTariff_not_justified [Nonempty C.State] {G : Finset W.Being} {lT lF : C.Law} {κ : C.State → ℝ}
    {a t : ℝ} (hT : Contract.Transfers C G) (hlF : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lF s b)
    (hlT : ∀ s, Contract.total C G lT s = κ s + worldSurplus a t)
    (hlF' : ∀ s, Contract.total C G lF s = κ s + worldSurplus a 0) (ht : t ≠ 0) : ¬ C.Justified lT := by
  have hlt : worldSurplus a t < worldSurplus a 0 := by rw [world_loss]; linarith [sq_pos_of_ne_zero ht]
  exact largeTariff_not_justified_of_sharesGain (hT.sharesGain hlF fun s => by rw [hlT s, hlF' s]; linarith) hout
    hlT hlF' ht

theorem nashTariffs_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lN lB : C.Law}
    {κ : C.State → ℝ} {a t : ℝ} (hS : Contract.SharesGain C G lN lB)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lB s b)
    (hlN : ∀ s, Contract.total C G lN s = κ s + (payoff a t t + payoff a t t))
    (hlB' : ∀ s, Contract.total C G lB s = κ s + (payoff a 0 0 + payoff a 0 0)) (ht : t ≠ 0) :
    ¬ C.Justified lN :=
  hS.not_justified_of_total hout hlN hlB' (by rw [payoff_sym, payoff_sym]; linarith [sq_pos_of_ne_zero ht])

theorem nashTariffs_not_justified [Nonempty C.State] {G : Finset W.Being} {lN lB : C.Law} {κ : C.State → ℝ}
    {a t : ℝ} (hT : Contract.Transfers C G) (hlB : lB ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lB s b)
    (hlN : ∀ s, Contract.total C G lN s = κ s + (payoff a t t + payoff a t t))
    (hlB' : ∀ s, Contract.total C G lB s = κ s + (payoff a 0 0 + payoff a 0 0)) (ht : t ≠ 0) : ¬ C.Justified lN := by
  have hlt : payoff a t t + payoff a t t < payoff a 0 0 + payoff a 0 0 := by
    rw [payoff_sym, payoff_sym]; linarith [sq_pos_of_ne_zero ht]
  exact nashTariffs_not_justified_of_sharesGain (hT.sharesGain hlB fun s => by rw [hlN s, hlB' s]; linarith) hout
    hlN hlB' ht

theorem discrimination_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lD lM : C.Law}
    {κ : C.State → ℝ} {p t₁ t₂ : ℝ} (hS : Contract.SharesGain C G lD lM)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lM s b)
    (hlD : ∀ s, Contract.total C G lD s = κ s + -supplyCost (p - t₁) (p - t₂))
    (hlM' : ∀ s, Contract.total C G lM s = κ s + -supplyCost (p - (t₁ + t₂) / 2) (p - (t₁ + t₂) / 2))
    (ht : t₁ ≠ t₂) : ¬ C.Justified lD :=
  hS.not_justified_of_total hout hlD hlM' (by
    have := (discrimination_extra p t₁ t₂).2
    linarith [sq_pos_of_ne_zero (sub_ne_zero.2 ht)])

theorem discrimination_not_justified [Nonempty C.State] {G : Finset W.Being} {lD lM : C.Law} {κ : C.State → ℝ}
    {p t₁ t₂ : ℝ} (hT : Contract.Transfers C G) (hlM : lM ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lM s b)
    (hlD : ∀ s, Contract.total C G lD s = κ s + -supplyCost (p - t₁) (p - t₂))
    (hlM' : ∀ s, Contract.total C G lM s = κ s + -supplyCost (p - (t₁ + t₂) / 2) (p - (t₁ + t₂) / 2))
    (ht : t₁ ≠ t₂) : ¬ C.Justified lD := by
  have hlt : -supplyCost (p - t₁) (p - t₂) < -supplyCost (p - (t₁ + t₂) / 2) (p - (t₁ + t₂) / 2) := by
    have := (discrimination_extra p t₁ t₂).2
    linarith [sq_pos_of_ne_zero (sub_ne_zero.2 ht)]
  exact discrimination_not_justified_of_sharesGain (hT.sharesGain hlM fun s => by rw [hlD s, hlM' s]; linarith)
    hout hlD hlM' ht

theorem duty_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lD lF : C.Law}
    {κ : C.State → ℝ} {α pw t : ℝ} (hS : Contract.SharesGain C G lD lF)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lF s b)
    (hlD : ∀ s, Contract.total C G lD s = κ s + International.tariffSurplus α pw t)
    (hlF' : ∀ s, Contract.total C G lF s = κ s + International.tariffSurplus α pw 0) (ht : t ≠ 0) :
    ¬ C.Justified lD :=
  hS.not_justified_of_total hout hlD hlF' (by
    rw [International.tariff_loss]; linarith [sq_pos_of_ne_zero ht])

theorem duty_not_justified [Nonempty C.State] {G : Finset W.Being} {lD lF : C.Law} {κ : C.State → ℝ}
    {α pw t : ℝ} (hT : Contract.Transfers C G) (hlF : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lF s b)
    (hlD : ∀ s, Contract.total C G lD s = κ s + International.tariffSurplus α pw t)
    (hlF' : ∀ s, Contract.total C G lF s = κ s + International.tariffSurplus α pw 0) (ht : t ≠ 0) :
    ¬ C.Justified lD := by
  have hlt : International.tariffSurplus α pw t < International.tariffSurplus α pw 0 := by
    rw [International.tariff_loss]; linarith [sq_pos_of_ne_zero ht]
  exact duty_not_justified_of_sharesGain (hT.sharesGain hlF fun s => by rw [hlD s, hlF' s]; linarith) hout hlD hlF'
    ht

theorem safeguard_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lS lC : C.Law}
    {κ : C.State → ℝ} {α pw t : ℝ} (hS : Contract.SharesGain C G lS lC)
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lC s b)
    (hlS : ∀ s, Contract.total C G lS s = κ s + International.tariffSurplus α pw t)
    (hlC' : ∀ s, Contract.total C G lC s = κ s + International.tariffSurplus α pw 0) (ht : t ≠ 0) :
    ¬ C.Justified lS :=
  duty_not_justified_of_sharesGain hS hout hlS hlC' ht

theorem safeguard_not_justified [Nonempty C.State] {G : Finset W.Being} {lS lC : C.Law} {κ : C.State → ℝ}
    {α pw t : ℝ} (hT : Contract.Transfers C G) (hlC : lC ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lC s b)
    (hlS : ∀ s, Contract.total C G lS s = κ s + International.tariffSurplus α pw t)
    (hlC' : ∀ s, Contract.total C G lC s = κ s + International.tariffSurplus α pw 0) (ht : t ≠ 0) :
    ¬ C.Justified lS := by
  have hlt : International.tariffSurplus α pw t < International.tariffSurplus α pw 0 := by
    rw [International.tariff_loss]; linarith [sq_pos_of_ne_zero ht]
  exact safeguard_not_justified_of_sharesGain (hT.sharesGain hlC fun s => by rw [hlS s, hlC' s]; linarith) hout hlS
    hlC' ht

theorem escape_clause_not_justified {lR lE : C.Law} {high : C.State → Prop} {n : W.Being → ℝ}
    (h : Treaties.Escape C lR lE high n) (hg : ∃ s, high s ∧ ∃ b, n b < C.welfare lE s b) (hlE : lE ∈ C.feasible) :
    ¬ C.Justified lR :=
  h.not_justified hg hlE

alias trade_retaliation_level := Treaties.proportionate_unique

alias trade_retaliation_targeted := Treaties.targeted_countermeasure

end Veil

section Standards

theorem national_treatment {h c qd qf : ℝ} (hd : 0 ≤ qd) (hf : 0 ≤ qf) :
    (h - c) * qf ≤ max ((h - c) * (qd + qf)) 0 := by
  rcases le_or_gt c h with hc | hc
  · exact le_max_of_le_left (by nlinarith)
  · exact le_max_of_le_right (by nlinarith)

variable {W : World} {C : Contract W}

structure Standards (C : Contract W) (lD lU lN : C.Law) (base : C.State → W.Being → ℝ) (use : W.Being → ℝ)
    (h c qd qf : ℝ) : Prop where
  use_nonneg : ∀ b, 0 ≤ use b
  disc : ∀ s b, C.welfare lD s b = base s b - use b * (h * qd + c * qf)
  unif : ∀ s b, C.welfare lU s b = base s b - use b * (c * (qd + qf))
  none : ∀ s b, C.welfare lN s b = base s b - use b * (h * (qd + qf))

theorem Standards.not_justified [Nonempty C.State] {lD lU lN : C.Law} {base : C.State → W.Being → ℝ}
    {use : W.Being → ℝ} {h c qd qf : ℝ} (H : Standards C lD lU lN base use h c qd qf)
    (hu : ∃ b, 0 < use b) (hd : 0 < qd) (hf : 0 < qf) (hhc : h ≠ c) (hlU : lU ∈ C.feasible)
    (hlN : lN ∈ C.feasible) : ¬ C.Justified lD := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  obtain ⟨b₀, hb₀⟩ := hu
  rcases lt_or_gt_of_ne hhc with hlt | hgt
  · refine Contract.not_justified_of_better hlN (fun s b => ?_) ⟨s₀, b₀, ?_⟩
    · rw [H.disc, H.none]
      have := mul_le_mul_of_nonneg_left (by nlinarith : h * (qd + qf) ≤ h * qd + c * qf) (H.use_nonneg b)
      linarith
    · rw [H.disc, H.none]
      have := mul_lt_mul_of_pos_left (by nlinarith : h * (qd + qf) < h * qd + c * qf) hb₀
      linarith
  · refine Contract.not_justified_of_better hlU (fun s b => ?_) ⟨s₀, b₀, ?_⟩
    · rw [H.disc, H.unif]
      have := mul_le_mul_of_nonneg_left (by nlinarith : c * (qd + qf) ≤ h * qd + c * qf) (H.use_nonneg b)
      linarith
    · rw [H.disc, H.unif]
      have := mul_lt_mul_of_pos_left (by nlinarith : c * (qd + qf) < h * qd + c * qf) hb₀
      linarith

structure DoubleCompliance (C : Contract W) (lX lR : C.Law) (use : W.Being → ℝ) (c₂ : ℝ) : Prop where
  use_nonneg : ∀ b, 0 ≤ use b
  double : ∀ s b, C.welfare lX s b = C.welfare lR s b - use b * c₂

theorem mutual_recognition [Nonempty C.State] {lX lR : C.Law} {use : W.Being → ℝ} {c₂ : ℝ}
    (H : DoubleCompliance C lX lR use c₂) (hc : 0 < c₂) (hu : ∃ b, 0 < use b) (hlR : lR ∈ C.feasible) :
    ¬ C.Justified lX := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  obtain ⟨b₀, hb₀⟩ := hu
  refine Contract.not_justified_of_better hlR (fun s b => ?_) ⟨s₀, b₀, ?_⟩
  · rw [H.double]
    nlinarith [mul_nonneg (H.use_nonneg b) hc.le]
  · rw [H.double]
    nlinarith [mul_pos hb₀ hc]

theorem harmonize_where_harm_crosses {l : C.Law} (hP4 : C.Subsidiary l) {t : C.Task} {G : Set W.Being}
    (ht : G ⊆ C.affected t) : G ⊆ C.scope (C.assigned l t) :=
  International.planetary_of_global hP4 ht

end Standards

theorem animal_measure (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (Animals.M.m1 α hα0 hα1).Justified false ∧ (Animals.M.m1 α hα0 hα1).Justified true ∧
      ∀ (I : Institutions (Animals.M.m1 α hα0 hα1)) t, Contract.Cascade (Animals.M.m1 α hα0 hα1) I t = {true} :=
  let h := Animals.M.thing_model α hα0 hα1
  ⟨h.1, h.2.1, h.2.2.2.2.2.2⟩

section Investment

def Invests (p κ R I : ℝ) : Prop := I ≤ (1 - p) * R + p * (κ * R)

theorem invests_full_iff {p R I : ℝ} : Invests p 1 R I ↔ I ≤ R := by
  unfold Invests
  constructor <;> intro h <;> linarith

theorem expropriation_deters {p κ R : ℝ} (hp : 0 < p) (hκ : κ < 1) (hR : 0 < R) :
    ∃ I, I < R ∧ ¬ Invests p κ R I := by
  have hl : 0 < p * (1 - κ) * R := mul_pos (mul_pos hp (by linarith)) hR
  refine ⟨R - p * (1 - κ) * R / 2, by linarith, fun h => ?_⟩
  unfold Invests at h
  nlinarith

variable {W : World} {C : Contract W}

theorem takings_humans_equal_chance {G : Finset W.Being} (hG : ∀ b ∈ G, W.kind b = .human ∧ W.Single b) :
    ∀ b ∈ G, ∀ b' ∈ G, C.chance b = C.chance b' :=
  fun b hb b' hb' => Contract.chance_eq_of_human (hG b hb).1 (hG b' hb').1 (hG b hb).2 (hG b' hb').2

theorem takings_across_borders {G : Finset W.Being} {lk lu : C.Law} {official : W.Being}
    {target : C.State → W.Being} {V : C.State → ℝ} {v : ℝ} {w : W.Being → ℝ}
    (hT : Property.Takings C G lk lu official target V v w) {w0 : ℝ} (hw : ∀ b ∈ G, w b = w0)
    (hk : lk ∈ C.feasible) : ¬ C.Justified lu :=
  Property.uncompensated_not_justified hT hw hk

end Investment

section Tribunal

theorem lot_beats_party {ρ q : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1 / 2) (hq : ρ ≤ q) : Majority.panelErr ρ < q :=
  (Majority.lot_panel_lt h0 h1).trans_le hq

variable {W : World} {C : Contract W}

theorem standing_tribunal_superior {holder : C.Office → W.Being} {l l' : C.Law} (R : Checks.Remedy C holder l l')
    (hp : R.Progressive) (hw : R.Worth) : C.Superior l' l :=
  Treaties.tribunal_superior R hp hw

theorem stabilization_not_justified {F : Finset W.Being} {lP lW : C.Law} {c v : C.State → ℝ}
    (h : Treaties.Breach C F lP lW c v) (hF : F.Nonempty) (hc : ∃ s, v s < c s) (hlW : lW ∈ C.feasible) :
    C.Superior lW lP ∧ ¬ C.Justified lP :=
  Treaties.perpetual_not_justified h hF hc hlW

end Tribunal

section Money

def commonGap (e₁ e₂ m : ℝ) : ℝ := (e₁ - m) ^ 2 + (e₂ - m) ^ 2

theorem common_policy_best (e₁ e₂ m : ℝ) : commonGap e₁ e₂ ((e₁ + e₂) / 2) ≤ commonGap e₁ e₂ m := by
  unfold commonGap
  nlinarith [sq_nonneg (m - (e₁ + e₂) / 2)]

theorem common_gap_value (e₁ e₂ : ℝ) : commonGap e₁ e₂ ((e₁ + e₂) / 2) = (e₁ - e₂) ^ 2 / 2 := by
  unfold commonGap
  ring

noncomputable def unionNet (T μ e₁ e₂ : ℝ) : ℝ := T - (1 - μ) * ((e₁ - e₂) ^ 2 / 2)

theorem union_pays_iff (T μ e₁ e₂ : ℝ) : 0 ≤ unionNet T μ e₁ e₂ ↔ (1 - μ) * ((e₁ - e₂) ^ 2 / 2) ≤ T := by
  unfold unionNet
  constructor <;> intro h <;> linarith

theorem mundell_symmetric (T μ e : ℝ) : unionNet T μ e e = T := by
  unfold unionNet
  ring

theorem mundell_mobile (T e₁ e₂ : ℝ) : unionNet T 1 e₁ e₂ = T := by
  unfold unionNet
  ring

theorem mobility_helps {T μ μ' e₁ e₂ : ℝ} (h : μ ≤ μ') : unionNet T μ e₁ e₂ ≤ unionNet T μ' e₁ e₂ := by
  unfold unionNet
  nlinarith [sq_nonneg (e₁ - e₂)]

variable {W : World} {C : Contract W}

structure Union (C : Contract W) (G : Finset W.Being) (lS lU : C.Law) (net : C.State → ℝ) : Prop where
  members : ∀ s b, b ∈ G → C.welfare lU s b = C.welfare lS s b + net s
  outside : ∀ s b, b ∉ G → C.welfare lU s b = C.welfare lS s b

theorem Union.paretoBetter {G : Finset W.Being} {lS lU : C.Law} {net : C.State → ℝ} (h : Union C G lS lU net)
    (hG : G.Nonempty) (hn : ∀ s, 0 ≤ net s) (hp : ∃ s, 0 < net s) : C.ParetoBetter lU lS := by
  obtain ⟨s₀, hs₀⟩ := hp
  obtain ⟨b₀, hb₀⟩ := hG
  exact General.paretoBetter_of_group (fun s b hb => by rw [h.members s b hb]; linarith [hn s])
    (fun s b hb => by rw [h.outside s b hb]) ⟨s₀, b₀, hb₀, by rw [h.members s₀ b₀ hb₀]; linarith⟩

theorem Union.separate_not_justified {G : Finset W.Being} {lS lU : C.Law} {net : C.State → ℝ}
    (h : Union C G lS lU net) (hG : G.Nonempty) (hn : ∀ s, 0 ≤ net s) (hp : ∃ s, 0 < net s)
    (hlU : lU ∈ C.feasible) : ¬ C.Justified lS :=
  fun hj => hj.2 lU hlU (Contract.superior_of_paretoBetter (h.paretoBetter hG hn hp))

theorem Union.union_not_justified {G : Finset W.Being} {lS lU : C.Law} {net : C.State → ℝ}
    (h : Union C G lS lU net) (hG : G.Nonempty) (hn : ∀ s, net s ≤ 0) (hp : ∃ s, net s < 0)
    (hlS : lS ∈ C.feasible) : ¬ C.Justified lU := by
  obtain ⟨s₀, hs₀⟩ := hp
  obtain ⟨b₀, hb₀⟩ := hG
  exact General.not_justified_of_group hlS (fun s b hb => by rw [h.members s b hb]; linarith [hn s])
    (fun s b hb => by rw [h.outside s b hb]) ⟨s₀, b₀, hb₀, by rw [h.members s₀ b₀ hb₀]; linarith⟩

theorem bagehot_repaid {L r hc V : ℝ} (h : L * (1 + r) ≤ (1 - hc) * V) :
    min (L * (1 + r)) ((1 - hc) * V) = L * (1 + r) :=
  min_eq_left h

theorem penalty_screens {L rm rp : ℝ} (hL : 0 < L) (h : rm < rp) : L * (1 + rm) < L * (1 + rp) := by
  nlinarith

theorem insolvent_loss {L r hc V : ℝ} (h : (1 - hc) * V < L * (1 + r)) :
    0 < L * (1 + r) - min (L * (1 + r)) ((1 - hc) * V) := by
  rw [min_eq_right h.le]
  linarith

theorem polity_run_not_justified {G : Finset W.Being} {imp : C.State → W.Being → Prop} {run : C.State → Prop}
    {lu lg : C.Law} {u : ℝ → ℝ} {c₁ c₂ : ℝ} (h : Finance.RunRisk C G imp run lu lg u c₁ c₂) (hu : StrictMono u)
    (h1 : 1 < c₁) (h12 : c₁ ≤ c₂) (hrun : ∃ s, run s) (hG : G.Nonempty) (hlg : lg ∈ C.feasible) :
    ¬ C.Justified lu :=
  Finance.RunRisk.uninsured_not_justified h hu h1 h12 hrun hG hlg

alias illr_needs_conditions := Finance.guarantee_alone_not_justified

noncomputable def exportWorld (b t : ℝ) : ℝ := (b + t) / 2 * (b - (b + t) / 2)

theorem export_subsidy_loss (b t : ℝ) : exportWorld b t = exportWorld b 0 - t ^ 2 / 4 := by
  unfold exportWorld
  ring

theorem manipulation_loss (a b t : ℝ) :
    worldSurplus a t + exportWorld b t = worldSurplus a 0 + exportWorld b 0 - t ^ 2 / 2 := by
  rw [world_loss, export_subsidy_loss]
  ring

theorem manipulation_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lM lF : C.Law}
    {κ : C.State → ℝ} {a b t : ℝ} (hS : Contract.SharesGain C G lM lF)
    (hout : ∀ s x, x ∉ G → C.welfare lM s x ≤ C.welfare lF s x)
    (hlM : ∀ s, Contract.total C G lM s = κ s + (worldSurplus a t + exportWorld b t))
    (hlF' : ∀ s, Contract.total C G lF s = κ s + (worldSurplus a 0 + exportWorld b 0)) (ht : t ≠ 0) :
    ¬ C.Justified lM :=
  hS.not_justified_of_total hout hlM hlF' (by rw [manipulation_loss]; linarith [sq_pos_of_ne_zero ht])

theorem manipulation_not_justified [Nonempty C.State] {G : Finset W.Being} {lM lF : C.Law} {κ : C.State → ℝ}
    {a b t : ℝ} (hT : Contract.Transfers C G) (hlF : lF ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lM s x ≤ C.welfare lF s x)
    (hlM : ∀ s, Contract.total C G lM s = κ s + (worldSurplus a t + exportWorld b t))
    (hlF' : ∀ s, Contract.total C G lF s = κ s + (worldSurplus a 0 + exportWorld b 0)) (ht : t ≠ 0) :
    ¬ C.Justified lM := by
  have hlt : worldSurplus a t + exportWorld b t < worldSurplus a 0 + exportWorld b 0 := by
    rw [manipulation_loss]; linarith [sq_pos_of_ne_zero ht]
  exact manipulation_not_justified_of_sharesGain (hT.sharesGain hlF fun s => by rw [hlM s, hlF' s]; linarith) hout
    hlM hlF' ht

end Money

section Border

noncomputable def mPrice (c g₁ g₂ : ℝ) : ℝ := (c + g₁ + g₂) / 3

noncomputable def supply1 (c g₁ g₂ : ℝ) : ℝ := mPrice c g₁ g₂ - g₁

noncomputable def supply2 (c g₁ g₂ : ℝ) : ℝ := mPrice c g₁ g₂ - g₂

noncomputable def mWorld (c h g₁ g₂ : ℝ) : ℝ :=
  (c - h) * (supply1 c g₁ g₂ + supply2 c g₁ g₂) - (supply1 c g₁ g₂ + supply2 c g₁ g₂) ^ 2 / 2 -
    supply1 c g₁ g₂ ^ 2 / 2 - supply2 c g₁ g₂ ^ 2 / 2

theorem market_clears2 (c g₁ g₂ : ℝ) : c - mPrice c g₁ g₂ = supply1 c g₁ g₂ + supply2 c g₁ g₂ := by
  unfold supply1 supply2 mPrice
  ring

theorem mWorld_eq (c h g₁ g₂ : ℝ) :
    mWorld c h g₁ g₂ = ((c - h) ^ 2 - ((g₁ - h) ^ 2 + (g₂ - h) ^ 2 - (g₁ - h) * (g₂ - h))) / 3 := by
  unfold mWorld supply1 supply2 mPrice
  ring

theorem harm_charge_best (c h g₁ g₂ : ℝ) :
    mWorld c h g₁ g₂ ≤ mWorld c h h h ∧ (mWorld c h g₁ g₂ = mWorld c h h h ↔ g₁ = h ∧ g₂ = h) := by
  rw [mWorld_eq, mWorld_eq]
  refine ⟨by nlinarith [sq_nonneg (g₁ - g₂), sq_nonneg (g₁ - h), sq_nonneg (g₂ - h)], fun hE => ?_,
    fun ⟨e1, e2⟩ => by rw [e1, e2]⟩
  have hQ : (g₁ - h) ^ 2 + (g₂ - h) ^ 2 - (g₁ - h) * (g₂ - h) = 0 := by linarith
  have h1 : (g₁ - h) ^ 2 = 0 := by nlinarith [sq_nonneg (g₁ - g₂), sq_nonneg (g₁ - h), sq_nonneg (g₂ - h)]
  have h2 : (g₂ - h) ^ 2 = 0 := by nlinarith [sq_nonneg (g₁ - g₂), sq_nonneg (g₁ - h), sq_nonneg (g₂ - h)]
  have e1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
  have e2 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  exact ⟨by linarith, by linarith⟩

theorem border_adjustment (c h b : ℝ) : mWorld c h h b = ((c - h) ^ 2 - (b - h) ^ 2) / 3 := by
  rw [mWorld_eq]
  ring

theorem leakage (c h : ℝ) : supply2 c h 0 - supply2 c h h = 2 * h / 3 := by
  unfold supply2 mPrice
  ring

theorem equal_treatment (c h : ℝ) : supply1 c h h = supply2 c h h := rfl

theorem rebate_neutral (c h : ℝ) : mWorld c h h 0 = mWorld c h 0 0 := by
  rw [mWorld_eq, mWorld_eq]
  ring

variable {W : World} {C : Contract W}

theorem border_charge_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lB lH : C.Law}
    {κ : C.State → ℝ} {c h b : ℝ} (hS : Contract.SharesGain C G lB lH)
    (hout : ∀ s x, x ∉ G → C.welfare lB s x ≤ C.welfare lH s x)
    (hlB : ∀ s, Contract.total C G lB s = κ s + mWorld c h h b)
    (hlH' : ∀ s, Contract.total C G lH s = κ s + mWorld c h h h) (hb : b ≠ h) : ¬ C.Justified lB :=
  hS.not_justified_of_total hout hlB hlH' (by
    rw [border_adjustment, border_adjustment]
    have := sq_pos_of_ne_zero (sub_ne_zero.2 hb)
    nlinarith)

theorem border_charge_not_justified [Nonempty C.State] {G : Finset W.Being} {lB lH : C.Law} {κ : C.State → ℝ}
    {c h b : ℝ} (hT : Contract.Transfers C G) (hlH : lH ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lB s x ≤ C.welfare lH s x)
    (hlB : ∀ s, Contract.total C G lB s = κ s + mWorld c h h b)
    (hlH' : ∀ s, Contract.total C G lH s = κ s + mWorld c h h h) (hb : b ≠ h) : ¬ C.Justified lB := by
  have hlt : mWorld c h h b < mWorld c h h h := by
    rw [border_adjustment, border_adjustment]
    have := sq_pos_of_ne_zero (sub_ne_zero.2 hb)
    nlinarith
  exact border_charge_not_justified_of_sharesGain (hT.sharesGain hlH fun s => by rw [hlB s, hlH' s]; linarith) hout
    hlB hlH' hb

end Border

namespace Models

open Worlds.Trans3 (kdH hnaH TLaw tw mkT mkT_transfers)

noncomputable def baseT (l : Bool) : Fin 3 → ℝ := if l then ![2, 9 / 4, 9 / 4] else ![1, 3, 3]

theorem tariff_model :
    Contract.Transfers (mkT baseT) Finset.univ ∧ BadMinority (mkT baseT) ∧ ¬ (mkT baseT).Justified (true, 0) := by
  have : Nonempty (mkT baseT).State := ⟨((0 : Fin 3), ())⟩
  refine ⟨mkT_transfers baseT, Worlds.mk3_badMinority _ _ _, ?_⟩
  refine Contract.Transfers.not_justified_of_total (G := Finset.univ) (l' := ((false, 0) : TLaw)) (κ := fun _ => 0) (x := 13 / 2) (y := 7)
    (mkT_transfers baseT) (Set.mem_univ _) (fun s b hb => absurd (Finset.mem_univ b) hb) (fun s => ?_) (fun s => ?_)
    (by norm_num)
  · show ∑ b ∈ Finset.univ, tw baseT (true, 0) s b = 0 + 13 / 2
    simp [tw, baseT, Fin.sum_univ_three]
    norm_num
  · show ∑ b ∈ Finset.univ, tw baseT (false, 0) s b = 0 + 7
    simp [tw, baseT, Fin.sum_univ_three]
    norm_num

noncomputable def wNT (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := baseT l

theorem tariff_needs_transfers :
    (Worlds.mk3 (kd := kdH) (hna := hnaH) Unit Bool Unit wNT (fun _ _ _ => ()) (fun _ _ => True)).Justified
        true ∧
      ∀ T, (Worlds.mk3 (kd := kdH) (hna := hnaH) Unit Bool Unit wNT (fun _ _ _ => ())
          (fun _ _ => True)).value T id true <
        (Worlds.mk3 (kd := kdH) (hna := hnaH) Unit Bool Unit wNT (fun _ _ _ => ())
          (fun _ _ => True)).value T id false := by
  refine ⟨(Worlds.mk3_justified_iff _ _ _ true).2 (Contract.not_superior_of_lt (chooser_min 2)
      (Filter.Eventually.of_forall fun T => ?_)), fun T => ?_⟩
  · rw [Worlds.mk3_value, Worlds.mk3_value]
    norm_num [wNT, baseT, min_def]
  · rw [Worlds.mk3_value, Worlds.mk3_value]
    norm_num [wNT, baseT]

noncomputable def wS (h c : ℝ) (l : Fin 3) (_ : Fin 3 × Unit) (_ : Fin 3) : ℝ :=
  10 - 1 * (if l = 0 then h * 1 + c * 1 else if l = 1 then c * (1 + 1) else h * (1 + 1))

noncomputable abbrev mkS (h c : ℝ) : Contract (Worlds.pers 3 kdH hnaH) :=
  Worlds.mk3 (kd := kdH) (hna := hnaH) Unit (Fin 3) Unit (wS h c) (fun _ _ _ => ()) (fun _ _ => True)

theorem standards_premise (h c : ℝ) :
    Standards (mkS h c) 0 1 2 (fun _ _ => 10) (fun _ => 1) h c 1 1 :=
  ⟨fun _ => zero_le_one, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem standards_model : Standards (mkS 2 1) 0 1 2 (fun _ _ => 10) (fun _ => 1) 2 1 1 1 ∧ BadMinority (mkS 2 1) ∧
    ¬ (mkS 2 1).Justified 0 := by
  have : Nonempty (mkS 2 1).State := ⟨((0 : Fin 3), ())⟩
  exact ⟨standards_premise 2 1, Worlds.mk3_badMinority _ _ _,
    (standards_premise 2 1).not_justified ⟨0, one_pos⟩ one_pos one_pos (by norm_num) (Set.mem_univ _)
      (Set.mem_univ _)⟩

theorem standards_needs_gap : Standards (mkS 1 1) 0 1 2 (fun _ _ => 10) (fun _ => 1) 1 1 1 1 ∧
    (mkS 1 1).Justified 0 := by
  refine ⟨standards_premise 1 1, Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩
  show wS 1 1 l' s b ≤ wS 1 1 0 s b
  unfold wS
  fin_cases l' <;> norm_num

noncomputable def wDC (l : Bool) (_ : Fin 3 × Unit) (_ : Fin 3) : ℝ := if l then 1 else 1 - 1 * (1 / 2)

theorem double_model :
    DoubleCompliance (Worlds.mk3 (kd := kdH) (hna := hnaH) Unit Bool Unit wDC (fun _ _ _ => ())
        (fun _ _ => True)) false true (fun _ => 1) (1 / 2) ∧
      ¬ (Worlds.mk3 (kd := kdH) (hna := hnaH) Unit Bool Unit wDC (fun _ _ _ => ())
        (fun _ _ => True)).Justified false := by
  have hD : DoubleCompliance (Worlds.mk3 (kd := kdH) (hna := hnaH) Unit Bool Unit wDC (fun _ _ _ => ())
      (fun _ _ => True)) false true (fun _ => 1) (1 / 2) := ⟨fun _ => zero_le_one, fun _ _ => rfl⟩
  have : Nonempty (Worlds.mk3 (kd := kdH) (hna := hnaH) Unit Bool Unit wDC (fun _ _ _ => ())
      (fun _ _ => True)).State := ⟨((0 : Fin 3), ())⟩
  exact ⟨hD, mutual_recognition hD (by norm_num) ⟨0, one_pos⟩ (Set.mem_univ _)⟩

noncomputable def wU (n : Fin 3 → ℝ) (l : Bool) (s : Fin 3 × Unit) (_ : Fin 3) : ℝ := if l then n s.1 else 0

noncomputable abbrev mkU (n : Fin 3 → ℝ) : Contract (Worlds.pers 3 kdH hnaH) :=
  Worlds.mk3 (kd := kdH) (hna := hnaH) Unit Bool Unit (wU n) (fun _ _ _ => ()) (fun _ _ => True)

theorem union_premise (n : Fin 3 → ℝ) : Union (mkU n) Finset.univ false true (fun s => n s.1) :=
  ⟨fun s b _ => by show (if true = true then n s.1 else 0) = (if false = true then n s.1 else 0) + n s.1; simp,
    fun s b hb => absurd (Finset.mem_univ b) hb⟩

theorem union_model : Union (mkU ![1, 0, 0]) Finset.univ false true (fun s => ![1, 0, 0] s.1) ∧
    BadMinority (mkU ![1, 0, 0]) ∧ ¬ (mkU ![1, 0, 0]).Justified false := by
  refine ⟨union_premise _, Worlds.mk3_badMinority _ _ _, (union_premise _).separate_not_justified
    ⟨0, Finset.mem_univ _⟩ (fun s => ?_) ⟨((0 : Fin 3), ()), by simp⟩ (Set.mem_univ _)⟩
  obtain ⟨i, u⟩ := s
  fin_cases i <;> simp

theorem union_choosers_split :
    (mkU ![2, 2, -1]).Justified true ∧ (mkU ![2, 2, -1]).Justified false := by
  constructor
  · refine (Worlds.mk3_justified_iff _ _ _ true).2 (Contract.not_superior_of_lt chooser_id
      (Filter.Eventually.of_forall fun T => ?_))
    rw [Worlds.mk3_value, Worlds.mk3_value]
    simp [wU, Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num
  · refine (Worlds.mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt (chooser_min 0)
      (Filter.Eventually.of_forall fun T => ?_))
    rw [Worlds.mk3_value, Worlds.mk3_value]
    simp [wU, Fintype.sum_prod_type, Fin.sum_univ_three, min_def]
    norm_num

@[deprecated (since := "2026-12-11")] alias kdH := Worlds.Trans3.kdH
@[deprecated (since := "2026-12-11")] alias hnaH := Worlds.Trans3.hnaH
@[deprecated (since := "2026-12-11")] alias TLaw := Worlds.Trans3.TLaw
@[deprecated (since := "2026-12-11")] alias tw := Worlds.Trans3.tw
@[deprecated (since := "2026-12-11")] alias mkT := Worlds.Trans3.mkT
@[deprecated (since := "2026-12-11")] alias mkT_transfers := Worlds.Trans3.mkT_transfers

end Models

@[deprecated (since := "2026-12-11")] alias rejected_of_surplus := Contract.Transfers.not_justified_of_total
@[deprecated (since := "2026-12-11")] alias panelErr := Majority.panelErr
@[deprecated (since := "2026-12-11")] alias panelErr_eq := Majority.panelErr_eq
@[deprecated (since := "2026-12-11")] alias lot_panel_lt := Majority.lot_panel_lt
@[deprecated (since := "2026-12-11")] alias lot_panel_of_badMinority := Majority.lot_panel_of_badMinority

end Lex.TradeII
