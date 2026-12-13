/-
Lex.Antitrust: competition law beyond the core's monopoly, caps and mergers, derived from the veil.
Moved (deprecated aliases at the end): `rule_required` and `ban_not_justified_of_harmless` to `Lex.MarketFailures`; `Employment.Surplus` is the
core's `Contract.Surplus`, `Employment.not_justified_of_lower_surplus` the core's
`Contract.Transfers.not_justified_of_surplus`.
Articles 004.64, 006.10, 006.11, 006.12, 006.13, 006.14, 006.16, 006.19 and 006.20.

IMPORTS. `Lex.Sanctions` (it brings `Lex.CriminalGeneral`, `Lex.Criminal`, `Lex.Lineages`, `Lex.Worlds` and the
core), `Lex.Employment` (it brings `Lex.Insurance` and `Lex.Insolvency`), `Lex.CostBenefit` (it brings
`Lex.ThreeActors`, `Lex.Tax`, `Lex.MarketFailures`, `Lex.Speech`) and `Lex.Concentration`.

THE VEIL'S TOOL. Most verdicts compare a market's surplus under two laws, through the core's
`Contract.not_justified_of_surplus` as `Contract.Transfers.not_justified_of_surplus`: every chooser, given the transfers
premise `Contract.Transfers` (the gain is shared out by Const. Art. 129's transfers). Section 0 states the two forms
every conduct rule below takes: `MarketFailures.rule_required` (leaving a harmful conduct free is rejected where a rule costs less
than the harm) and `MarketFailures.ban_not_justified_of_harmless` (a ban that reaches a harmless case is rejected). Where a conduct
harms is shown in clean models (statements about real numbers, with I1 where an actor chooses), section by section.

DERIVED.
1. Cartels (006.10). `cartel_gain`: a cartel gains the monopoly profit `(a - c)²/(4b)`; buyers lose that and the
   deadweight loss. The least deterring fine is the gain over the detection chance (`Sanctions.money_deters_iff`).
   Leniency: `silence_breaks` (if `rL < p F`, `rL < F`, `rB ≤ F`, no profile with a silent member is an equilibrium),
   `report_eq`, `leniency_cost`, `leniency_deters_more_iff` (iff `p < (n - 1)/n`), `leniency_deters_any_p` (immunity
   for the first reporter and the full fine for the others deter every gain up to `F/2`, whatever `p > 0`); needed:
   `silence_stable`. Veil: `cartel_fine_required`. Sanctions on managers where the entity fine cannot deter:
   `Criminal.individual_needed`, `Criminal.unaligned_fine_exceeds_gain` (cited).
2. Tacit and algorithmic collusion (006.11). `Sustains`, `sustains_iff` (grim-trigger collusion is stable iff
   `d (1 - δ^k) ≤ s`; `stream_eq_tsum`, `devStream_eq_sum`), `bertrand_iff` (`δ ≥ 1 - 1/n`), `fewer_sellers`,
   `enough_sellers`, `shared_pricer` (copies of one pricing AI under one controller are one seller, M9),
   `sustains_of_faster` (faster reaction, easier collusion), `horizon_breaks` (a minimum horizon before a price may
   answer a rival's breaks collusion). The learning of pricing algorithms (Calvano et al. 2020) is not modelled.
3. Predation (006.12(a)). `predation_pays_iff` (the loss now below the discounted expected recoupment),
   `no_recoupment`, `predation_needs_recoupment`, `below_cost_loses`, `predation_example`.
4. Exclusive dealing (006.12(b)). `rrw` (where entry needs two or more buyers, all signing is an equilibrium at any
   payment), `chicago_iff`, `chicago` (with pivotal buyers exclusion does not pay where entry raises the joint
   surplus), `signing_dominant`, `segal_whinston`, `segal_whinston_example`.
5. Tying (006.12(c)). `single_monopoly_profit` (the Chicago case), `whinston` (where the rival needs the tied buyers
   the tie forecloses, pays, and lowers total surplus), `rival_stays`, `whinston_example`.
6. Essential facilities and margin squeeze (006.12(d)). `access_least_cost`, `access_price_keeps_investment`,
   `margin_squeeze`; the bottleneck as a natural monopoly (`Concentration.Exposure.natural_monopoly`, cited); a duty to
   supply what can be duplicated is regulation without a failure (`Contract.Regulation.needs_failure`, cited).
7. Price discrimination (006.13). `varian_upper`, `varian_lower`, `schmalensee`, `schmalensee_strict`,
   `schmalensee_of_deriv` (discrimination raises total surplus only if it raises total output), `opening_markets`;
   `traitPrice_not_justified` (prices by kind, substrate or lineage without cost information are rejected).
8. Vertical restraints (006.14). `retail_best`, `wholesale_best`, `spengler` (integration or a maximum resale price
   lowers the price and raises joint profit and buyers' surplus), `max_rpm`, `separation_not_justified`;
   `rpm_harmless_of_many` (minimum resale prices cannot facilitate collusion among many sellers),
   `rpm_facilitates_example`.
9. Mergers (006.16). `williamson_identity`, `williamson`, `williamson_iff` (exact, linear demand),
   `consumer_loss`, `standards_diverge`; `blocking_not_justified` (total surplus); `merger_not_superior_of_regressive`
   (without transfers the cautious chooser protects the buyers); `cap_backstop` (a merger whose risk from a bad holder
   exceeds its efficiency gain is rejected, whatever the efficiencies).
10. Platforms (006.19, 004.64). `StaysOnA`, `staysOnA_iff` (lock-in), `lockin_large`, `split_unstable` (tipping),
   `staysOnA_interop_iff`, `portability_iff` (interoperability and portability end lock-in), `no_network_no_lockin`,
   `split_loss` (a split loses `2 β k (N - k)` of network value that interoperability keeps), `two_sided_iff`,
   `efficient_side_below_cost` (a side's efficient price is its cost less the benefit it brings the other side).
11. State aid (006.20). `race_dissipates`, `race_loss`, `race_pure_transfer`, `aid_pigou` (aid that corrects a
   failure: the Pigouvian subsidy), `subsidy_race_not_justified`; the discipline belongs at the level that reaches
   every polity (`Tax.race_not_justified`, cited).

PREMISES. Transfers with `Contract.Surplus`: consistent with every axiom and G3 (`Models.standard_consistent`,
`Models.scoped_consistent`), needed (`Models.standard_needs_transfers`: without them blocking and merging are both
justified). Premise X (`Concentration.Exposure`): consistent with G3 (`Models.expo`, `Models.backstop_consistent`);
its risk clause needed (`Models.backstop_needed`). Each clean premise is shown needed by a counter-case and
consistent by an instance.

CHOOSERS. Surplus verdicts: every chooser, given transfers; without them the choosers split. `cap_backstop`: every
chooser weakly, the utilitarian strictly. `traitPrice_not_justified`: every chooser weakly, the cautious strictly.

NOT DERIVABLE, AND RANKS. (1) The numbers (the fine's scale, leniency discounts, the horizon, the dominance screen,
access prices within their band): DEFAULT. (2) The merger standard without transfers: the choosers split; suggested
TIE-BREAK through the cascade's freedom step (blocking is a curtailment that stands only if the buyers' expected
protection strictly exceeds the merger's value to its owners), not formalized here. (3) Tacit collusion as such: the
law sees conduct, not intent (G), so structural and design rules instead of a ban. (4) Discrimination where total
output rises but some market's output falls: the Varian bounds leave it open; DEFAULT allowed. No rule is added above
the veil.

CHOICES MADE. Total surplus is the merger standard, with the caps of Market-failures M8 as the backstop
(`blocking_not_justified`, `cap_backstop`).
-/
import Lex.Sanctions
import Lex.Employment
import Lex.CostBenefit
import Lex.Concentration

open Finset

namespace Lex.Antitrust

open Contract

/-! ## 0. The veil's test of a conduct rule -/

section Scoped

/- `rule_required` and `ban_not_justified_of_harmless`, the two forms every conduct rule below takes, moved to `Lex.MarketFailures` (`MarketFailures.rule_required`, `MarketFailures.ban_not_justified_of_harmless`),
as the pairwise form of Article M4's least restrictive correction. -/

end Scoped

/-! ## 1. Cartels: the sanction and leniency (006.10) -/

section Cartels

/-- The sellers' joint profit at the output `Q`, with inverse demand `a - b Q` and unit cost `c`. -/
def profit (a b c Q : ℝ) : ℝ := (a - b * Q - c) * Q

/-- The buyers' surplus at the output `Q` with inverse demand `a - b Q`: the triangle `b Q²/2`. -/
noncomputable def consumerSurplus (b Q : ℝ) : ℝ := b * Q ^ 2 / 2

/-- **(a) What a cartel gains, and what it takes.** With linear inverse demand `a - b Q` (`b > 0`, `c < a`), sellers
that compete on price sell the efficient output `QE` (`b QE = a - c`) at cost and earn nothing. A cartel that restricts
output to `QM` (`2 b QM = a - c`) earns the most any output can, `(a - c)²/(4 b)`: that is its gain. The buyers lose
`3 (a - c)²/(8 b)`: the cartel's gain plus the deadweight loss `(a - c)²/(8 b)`. -/
theorem cartel_gain {a b c QM QE : ℝ} (hb : 0 < b) (hac : c < a) (hQM : 2 * b * QM = a - c)
    (hQE : b * QE = a - c) :
    profit a b c QE = 0 ∧ (∀ Q, profit a b c Q ≤ profit a b c QM) ∧ profit a b c QM = (a - c) ^ 2 / (4 * b) ∧
      consumerSurplus b QE - consumerSurplus b QM = profit a b c QM + (a - c) ^ 2 / (8 * b) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hE2 : QE = 2 * QM := by
    have : b * QE = b * (2 * QM) := by linarith
    exact mul_left_cancel₀ hb0 this
  have ha : a = 2 * b * QM + c := by linarith
  subst hE2 ha
  refine ⟨?_, fun Q => ?_, ?_, ?_⟩
  · unfold profit; ring
  · unfold profit; nlinarith [mul_nonneg hb.le (sq_nonneg (Q - QM))]
  · unfold profit; field_simp; ring
  · unfold consumerSurplus profit; field_simp; ring

/-- **The expected sanction of one of `k` reporters** (`k ≥ 1`). After a cartel has acted, any member may report
it. The first reporter, drawn at random among those who report, pays the leniency sanction `rL`; the other reporters
pay the reduced sanction `rB`. Each reporter pays `(rL + (k - 1) rB)/k` in expectation. -/
noncomputable def reportCost (rL rB : ℝ) (k : ℕ) : ℝ := (rL + ((k : ℝ) - 1) * rB) / k

/-- **The expected sanction of a member that stays silent** while `k` others report. When nobody reports, nothing
proves the cartel but detection, so it pays the fine `F` with the detection chance `p`; once someone reports, it pays
`F` for certain. -/
noncomputable def silentCost (p F : ℝ) (k : ℕ) : ℝ := if k = 0 then p * F else F

/-- **(b) Leniency breaks a cartel's silence (Motta–Polo 2003; Spagnolo 2004).** Let the leniency sanction be below
the expected fine (`rL < p F`) and below the fine (`rL < F`), and let later reporters pay at most the fine
(`rB ≤ F`). Then in every profile in which some member stays silent, that member strictly gains by reporting:
whatever the number `k` of others who report, reporting costs it `reportCost rL rB (k + 1) < silentCost p F k`. So
the only equilibrium of the reporting game is that every member reports. -/
theorem silence_breaks {p F rL rB : ℝ} (hpF : rL < p * F) (hF : rL < F) (hB : rB ≤ F)
    (k : ℕ) : reportCost rL rB (k + 1) < silentCost p F k := by
  unfold reportCost silentCost
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left rfl]
    norm_num
    linarith
  · rw [ite_eq_right hk]
    push_cast
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ k)]

/-- **(b) Every member reporting is an equilibrium**: a member that turns silent while the others report pays the
fine `F` for certain, at least what reporting costs it, provided `rL ≤ F` and `rB ≤ F`. -/
theorem report_eq {F rL rB : ℝ} {n : ℕ} (hn : 1 ≤ n) (hL : rL ≤ F) (hB : rB ≤ F) :
    reportCost rL rB n ≤ F := by
  unfold reportCost
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1)]

/-- **(b) The leniency premise is needed**: if the leniency sanction is not below the expected fine
(`p F ≤ rL`), silence is an equilibrium: a member that reports alone pays `rL`, no less than staying silent. -/
theorem silence_stable {p F rL rB : ℝ} (h : p * F ≤ rL) : silentCost p F 0 ≤ reportCost rL rB 1 := by
  unfold silentCost reportCost
  norm_num
  exact h

/-- **(b) What the cartel then costs each member.** With full leniency for the first reporter (`rL = 0`) and the
full fine for the others (`rB = F`), each of `n` members pays `(n - 1) F / n` in expectation. -/
theorem leniency_cost (F : ℝ) (n : ℕ) : reportCost 0 F n = ((n : ℝ) - 1) / n * F := by
  unfold reportCost
  ring

/-- With at least two members, that is at least half the fine. -/
theorem leniency_cost_ge_half {F : ℝ} {n : ℕ} (hn : 2 ≤ n) (hF : 0 ≤ F) : F / 2 ≤ reportCost 0 F n := by
  rw [leniency_cost]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have e : ((n : ℝ) - 1) / n * F - F / 2 = ((n : ℝ) - 2) / (2 * n) * F := by
    field_simp
    ring
  have : 0 ≤ ((n : ℝ) - 2) / (2 * n) * F := mul_nonneg (div_nonneg (by linarith) (by positivity)) hF
  linarith

/-- **(b) Leniency deters more exactly when detection is unlikely**: the expected sanction under leniency,
`(n - 1) F / n`, exceeds the expected fine without it, `p F`, iff `p < (n - 1)/n`. -/
theorem leniency_deters_more_iff {p F : ℝ} {n : ℕ} (hF : 0 < F) :
    p * F < reportCost 0 F n ↔ p < ((n : ℝ) - 1) / n := by
  rw [leniency_cost]
  exact ⟨fun h => lt_of_mul_lt_mul_right h hF.le, fun h => mul_lt_mul_of_pos_right h hF⟩

/-- **(b) With leniency, deterrence no longer waits on detection (Spagnolo 2004).** Let detection be possible at all
(`0 < p`), the first reporter go free (`rL = 0`) and the others pay the fine `F > 0`. Then silence breaks in every
profile (`silence_breaks`), every member reports, and a cartel of `n ≥ 2` members whose gain per member is at most
`F / 2` is deterred, however small `p` is. Without leniency the same fine deters only gains up to `p F`. -/
theorem leniency_deters_any_p {p F g : ℝ} {n : ℕ} (hn : 2 ≤ n) (hp : 0 < p) (hF : 0 < F) (hg : g ≤ F / 2) :
    (∀ k : ℕ, reportCost 0 F (k + 1) < silentCost p F k) ∧ g ≤ reportCost 0 F n :=
  ⟨silence_breaks (mul_pos hp hF) hF le_rfl, hg.trans (leniency_cost_ge_half hn hF.le)⟩

/-- **(b) An instance** (the premises are consistent): three members, detection chance `1/10`, a fine of 2, a gain of
1 per member. Without leniency the expected fine, `1/5`, is below the gain and deters nothing; with leniency silence breaks and
each member expects to pay `4/3 ≥ 1`. -/
theorem leniency_example :
    (∀ k : ℕ, reportCost 0 2 (k + 1) < silentCost (1 / 10) 2 k) ∧ (1 : ℝ) ≤ reportCost 0 2 3 ∧
      (1 / 10 : ℝ) * 2 < 1 :=
  ⟨(leniency_deters_any_p (g := 1) (n := 3) (p := 1 / 10) (F := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).1,
    (leniency_deters_any_p (g := 1) (n := 3) (p := 1 / 10) (F := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2,
    by norm_num⟩

variable {W : World} {C : Contract W}

/-- **(a) The veil requires a deterring sanction on cartels (every chooser, given transfers).** Under `lVoid`
cartel agreements are only void, so a cartel whose gain (`cartel_gain`) exceeds its expected cost forms and sells
the monopoly output `QM`; under `lFine` a deterring fine (with leniency, `leniency_deters_any_p`) keeps output at the
efficient `QE`, at the enforcement cost `E`. Where `E` is below the deadweight loss `(a - c)²/(8 b)`, `lVoid` is not
justified. -/
theorem cartel_fine_required [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lVoid lFine : C.Law}
    {a b c QM QE E : ℝ} (hT : Contract.Transfers C G) (hlF : lFine ∈ C.feasible)
    (hV : Contract.Surplus C G k0 lVoid ((a - c) * QM - b * QM ^ 2 / 2))
    (hF : Contract.Surplus C G k0 lFine ((a - c) * QE - b * QE ^ 2 / 2 - E))
    (hout : ∀ s x, x ∉ G → C.welfare lVoid s x ≤ C.welfare lFine s x) (hb : 0 < b) (hac : c < a)
    (hQM : 2 * b * QM = a - c) (hQE : b * QE = a - c) (hE : E < (a - c) ^ 2 / (8 * b)) :
    ¬ C.Justified lVoid := by
  obtain ⟨-, -, -, h4, h5, -⟩ := MarketFailures.linear_monopoly hb hac hQM hQE
  exact Contract.Transfers.not_justified_of_surplus hT hlF hV hF hout (by linarith)

end Cartels

/-! ## 2. Tacit and algorithmic collusion (006.11) -/

section Collusion

/-- The value, at the discount factor `δ`, of the profit `s` in every period: `s / (1 - δ)`. -/
noncomputable def stream (δ s : ℝ) : ℝ := s / (1 - δ)

/-- The value of undercutting: the profit `d` for the `k` periods before the rivals react, then the competitive
profit, nothing: `d (1 - δ^k)/(1 - δ)`. -/
noncomputable def devStream (δ d : ℝ) (k : ℕ) : ℝ := d * (1 - δ ^ k) / (1 - δ)

/-- The stream is the discounted sum of its periods (`0 ≤ δ < 1`). -/
theorem stream_eq_tsum {δ s : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) : stream δ s = ∑' t : ℕ, s * δ ^ t := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1, stream, div_eq_mul_inv]

/-- The deviation's value is the discounted sum of its `k` periods. -/
theorem devStream_eq_sum {δ d : ℝ} (h1 : δ ≠ 1) (k : ℕ) : devStream δ d k = ∑ t ∈ range k, d * δ ^ t := by
  rw [← Finset.mul_sum, geom_sum_eq h1, devStream]
  have h2 : δ - 1 ≠ 0 := sub_ne_zero.2 h1
  have h3 : 1 - δ ≠ 0 := fun h => h1 (by linarith)
  field_simp
  ring

/-- **(a) Collusion without communication (the Folk theorem, grim trigger).** Sellers keep a collusive price as
long as nobody undercuts, and compete at cost for ever once an undercut is seen, `k` periods later. Collusion is
stable when undercutting does not pay: `devStream δ d k ≤ stream δ s`, where `s` is a seller's collusive profit per
period and `d` its profit per period while undercutting. -/
def Sustains (δ s d : ℝ) (k : ℕ) : Prop := devStream δ d k ≤ stream δ s

/-- **(a) The condition in closed form**: for `δ < 1`, collusion is stable iff `d (1 - δ^k) ≤ s`. -/
theorem sustains_iff {δ s d : ℝ} {k : ℕ} (h1 : δ < 1) : Sustains δ s d k ↔ d * (1 - δ ^ k) ≤ s := by
  unfold Sustains devStream stream
  exact div_le_div_iff_of_pos_right (by linarith)

/-- **(a) Price competition among `n` equal sellers** (undercutting takes the whole market, `d = π`; collusion gives
each `s = π / n`; rivals react one period later): collusion is stable iff `δ ≥ 1 - 1/n`. It needs no agreement, only
strategies that react to rivals' prices. Calvano et al. (2020) found in simulations that pricing algorithms that
learn reach such strategies; that learning is not modelled here, only the condition under which the strategies are
stable, whoever or whatever plays them. -/
theorem bertrand_iff {δ π : ℝ} {n : ℕ} (hn : 0 < n) (hπ : 0 < π) (h1 : δ < 1) :
    Sustains δ (π / n) π 1 ↔ 1 - 1 / (n : ℝ) ≤ δ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sustains_iff h1, pow_one, le_div_iff₀ hn']
  have e : 1 - 1 / (n : ℝ) ≤ δ ↔ (1 - δ) * n ≤ 1 := by
    rw [sub_le_comm, le_div_iff₀ hn']
  rw [e]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith
  · intro h
    nlinarith

/-- **(a) More sellers make collusion harder**: the threshold `1 - 1/n` rises with `n`, so collusion stable among
`n'` independent sellers is stable among any `n ≤ n'` of them. -/
theorem fewer_sellers {δ π : ℝ} {n n' : ℕ} (hn : 0 < n) (hnn : n ≤ n') (hπ : 0 < π) (h1 : δ < 1)
    (h : Sustains δ (π / n') π 1) : Sustains δ (π / n) π 1 := by
  have hn' : 0 < n' := lt_of_lt_of_le hn hnn
  rw [bertrand_iff hn' hπ h1] at h
  rw [bertrand_iff hn hπ h1]
  have : 1 / (n' : ℝ) ≤ 1 / n :=
    one_div_le_one_div_of_le (by exact_mod_cast hn) (by exact_mod_cast hnn)
  linarith

/-- **(c) Copies of one pricing AI are one seller** (Market-failures M9; `Control.Same`). If `m + 1` of `n` sellers
price through copies of one AI under one controller, there are `n - m` independent sellers; collusion stable among
`n` independent sellers is stable among them. -/
theorem shared_pricer {δ π : ℝ} {n m : ℕ} (hmn : m < n) (hπ : 0 < π) (h1 : δ < 1)
    (h : Sustains δ (π / n) π 1) : Sustains δ (π / ((n - m : ℕ) : ℝ)) π 1 :=
  fewer_sellers (by omega) (by omega) hπ h1 h

/-- **(b) Enough independent sellers break tacit collusion**: if `(1 - δ) n > 1`, no such collusion is stable. This
is the structural remedy: the number of independent sellers, which the caps (M8) and common control (M9) govern. -/
theorem enough_sellers {δ π : ℝ} {n : ℕ} (hn : 0 < n) (hπ : 0 < π) (h1 : δ < 1) (h : 1 < (1 - δ) * n) :
    ¬ Sustains δ (π / n) π 1 := by
  rw [bertrand_iff hn hπ h1]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  intro hd
  have h2 : 1 - δ ≤ 1 / (n : ℝ) := by linarith
  rw [le_div_iff₀ hn'] at h2
  linarith

/-- **(b) Faster reaction makes collusion easier.** If collusion is stable when rivals react after `k` periods, it is
stable when they react sooner, after `k' ≤ k` (`0 ≤ δ < 1`, `d ≥ 0`). A pricing algorithm that reprices every
period is the fastest reaction there is. -/
theorem sustains_of_faster {δ s d : ℝ} {k k' : ℕ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hd : 0 ≤ d) (hk : k' ≤ k)
    (h : Sustains δ s d k) : Sustains δ s d k' := by
  rw [sustains_iff h1] at h ⊢
  have hp : δ ^ k ≤ δ ^ k' := pow_le_pow_of_le_one h0 h1.le hk
  nlinarith [mul_le_mul_of_nonneg_left (show 1 - δ ^ k' ≤ 1 - δ ^ k by linarith) hd]

/-- **(b) A design rule breaks collusion: no reaction to rivals' prices within a stated horizon.** If collusion is
worth less per period than undercutting (`0 ≤ s < d`) and `0 ≤ δ < 1`, there is a horizon `K` such that collusion is
stable for no reaction lag of `K` periods or more. The law binds the design of the conduct (how soon a price may
answer a rival's), not a state of mind, which under G it cannot see. -/
theorem horizon_breaks {δ s d : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hs : 0 ≤ s) (hsd : s < d) :
    ∃ K : ℕ, ∀ k, K ≤ k → ¬ Sustains δ s d k := by
  have hd : 0 < d := lt_of_le_of_lt hs hsd
  have hx : 0 < 1 - s / d := by
    rw [sub_pos, div_lt_one hd]
    exact hsd
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hx h1
  refine ⟨K, fun k hk hS => ?_⟩
  rw [sustains_iff h1] at hS
  have hpow : δ ^ k ≤ δ ^ K := pow_le_pow_of_le_one h0 h1.le hk
  have h2 : d * (s / d) < d * (1 - δ ^ k) := mul_lt_mul_of_pos_left (by linarith) hd
  have e : d * (s / d) = s := by field_simp
  linarith

end Collusion

/-! ## 3. Abuse of dominance (a): predation with recoupment (006.12) -/

section Predation

/-- **The value of predation**: the profit `πP` now (below cost, below the duopoly profit); then, if the entrant
exits (chance `q`), the monopoly profit `πM` in every later period, and otherwise the duopoly profit `πD`. -/
noncomputable def predValue (δ πP πD πM q : ℝ) : ℝ := πP + δ * (q * πM + (1 - q) * πD) / (1 - δ)

/-- **(a) Predation pays exactly with recoupment.** Against accommodation (the duopoly profit `πD` in every period,
`stream δ πD`), predation pays iff the loss now, `πD - πP`, weighted by `1 - δ`, is less than the discounted
expected recoupment `δ q (πM - πD)`. -/
theorem predation_pays_iff {δ πP πD πM q : ℝ} (h1 : δ < 1) :
    stream δ πD < predValue δ πP πD πM q ↔ (1 - δ) * (πD - πP) < δ * q * (πM - πD) := by
  have h : 0 < 1 - δ := by linarith
  have hne : 1 - δ ≠ 0 := h.ne'
  have e : predValue δ πP πD πM q - stream δ πD =
      ((1 - δ) * (πP - πD) + δ * q * (πM - πD)) / (1 - δ) := by
    unfold predValue stream
    field_simp
    ring
  constructor
  · intro hlt
    have h2 : 0 < ((1 - δ) * (πP - πD) + δ * q * (πM - πD)) / (1 - δ) := by rw [← e]; linarith
    have h3 := mul_pos h2 h
    rw [div_mul_cancel₀ _ hne] at h3
    linarith
  · intro hlt
    have h2 : 0 < ((1 - δ) * (πP - πD) + δ * q * (πM - πD)) / (1 - δ) := div_pos (by linarith) h
    rw [← e] at h2
    linarith

/-- **(a) Without recoupment predation never pays** (the recoupment premise is needed): where the entrant never
exits, or exit brings no more than the duopoly profit (`q (πM - πD) ≤ 0`: re-entry is easy), pricing below the
accommodating profit is a pure loss. -/
theorem no_recoupment {δ πP πD πM q : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hrec : q * (πM - πD) ≤ 0)
    (hP : πP < πD) : ¬ stream δ πD < predValue δ πP πD πM q := by
  rw [predation_pays_iff h1]
  intro h
  have ha : 0 < (1 - δ) * (πD - πP) := mul_pos (by linarith) (by linarith)
  have hb : δ * (q * (πM - πD)) ≤ 0 := by nlinarith
  have e : δ * q * (πM - πD) = δ * (q * (πM - πD)) := by ring
  linarith

/-- **(a) Below-cost pricing is rational only with recoupment (Areeda–Turner with a recoupment condition).** A price
below unit cost loses money now (`πP < 0`), while accommodation earns something (`0 ≤ πD`). If predation nonetheless
pays, the entrant must exit with positive chance and exit must raise the incumbent's profit: `0 < q` and
`πD < πM`. -/
theorem predation_needs_recoupment {δ πP πD πM q : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hq : 0 ≤ q) (hP : πP < 0)
    (hD : 0 ≤ πD) (h : stream δ πD < predValue δ πP πD πM q) : 0 < q ∧ πD < πM := by
  rw [predation_pays_iff h1] at h
  have ha : 0 < (1 - δ) * (πD - πP) := mul_pos (by linarith) (by linarith)
  have hpos : 0 < δ * q * (πM - πD) := lt_trans ha h
  constructor
  · by_contra hq0
    push Not at hq0
    have hq' : q = 0 := le_antisymm hq0 hq
    rw [hq'] at hpos
    simp at hpos
  · by_contra hM
    push Not at hM
    nlinarith [mul_nonneg h0 hq]

/-- A price below unit cost loses money on every unit sold. -/
theorem below_cost_loses {p c y : ℝ} (hp : p < c) (hy : 0 < y) : (p - c) * y < 0 :=
  mul_neg_of_neg_of_pos (by linarith) hy

/-- **(a) An instance** (recoupment is not empty): `δ = 1/2`, a loss of 1 now against a duopoly profit of 1, an
entrant that exits for sure, a monopoly profit of 4 afterwards. Predation pays. -/
theorem predation_example : stream (1 / 2) 1 < predValue (1 / 2) (-1) 1 4 1 := by
  rw [predation_pays_iff (by norm_num)]
  norm_num

end Predation

/-! ## 4. Abuse of dominance (b): exclusive dealing (006.12) -/

section Exclusive

/-- **Entry needs scale.** Of `N` buyers, `S` have signed exclusive contracts with the incumbent; the entrant comes in
iff at least `m` buyers are free. -/
def Entry (N S m : ℕ) : Prop := m + S ≤ N

/-- Whether the entrant comes in can be decided: it is a comparison of counts. -/
instance (N S m : ℕ) : Decidable (Entry N S m) := inferInstanceAs (Decidable (m + S ≤ N))

/-- **A free buyer's payoff**: `uE` if the entrant comes in, the monopoly terms `uM` if not. A buyer that signs takes
the payment `x` and buys on the monopoly terms: `uM + x`. -/
noncomputable def freePay (uM uE : ℝ) (N S m : ℕ) : ℝ := if Entry N S m then uE else uM

/-- **(b) Naked exclusion (Rasmusen, Ramseyer and Wiley 1991).** Where the entrant needs at least two buyers
(`2 ≤ m`), all `N` buyers signing is an equilibrium at every payment `x ≥ 0`, the smallest included: entry fails, and
a buyer that refuses alone leaves one buyer free, still too few, so it gets `uM`, not more than `uM + x`. Buyers who
cannot coordinate sign away the entrant they all want. -/
theorem rrw {uM uE x : ℝ} {N m : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) (hx : 0 ≤ x) :
    ¬ Entry N N m ∧ freePay uM uE N (N - 1) m ≤ uM + x := by
  refine ⟨fun h => by unfold Entry at h; omega, ?_⟩
  unfold freePay
  rw [ite_eq_right (by unfold Entry; omega)]
  linarith

/-- **(b) The Chicago case: every buyer pivotal.** Where one free buyer suffices for entry (`m = 1`, or the buyers
act as one), all buyers signing is an equilibrium only if the payment covers each buyer's loss, `uE - uM ≤ x`. -/
theorem chicago_iff {uM uE x : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    freePay uM uE N (N - 1) 1 ≤ uM + x ↔ uE - uM ≤ x := by
  unfold freePay
  rw [ite_eq_left (by unfold Entry; omega)]
  constructor <;> intro h <;> linarith

/-- **(b) In the Chicago case exclusion does not pay** (the premise that buyers cannot coordinate is needed). If entry
raises the joint surplus of the incumbent and its `N` buyers (`πM + N uM < πE + N uE`), the payments that make
exclusion an equilibrium cost the incumbent more than the monopoly adds: `πM - N x < πE`. -/
theorem chicago {uM uE x πM πE : ℝ} {N : ℕ} (hN : 1 ≤ N) (heq : freePay uM uE N (N - 1) 1 ≤ uM + x)
    (heff : πM + N * uM < πE + N * uE) : πM - N * x < πE := by
  have hx := (chicago_iff hN).1 heq
  have : (N : ℝ) * (uE - uM) ≤ N * x := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg N)
  nlinarith

/-- **(b) Signing is dominant for a buyer paid its loss** (Segal and Whinston 2000): if `x ≥ uE - uM ≥ 0`, signing
gives at least what staying free gives, whatever the others do. -/
theorem signing_dominant {uM uE x : ℝ} (hx : uE - uM ≤ x) (huE : uM ≤ uE) (N S m : ℕ) :
    freePay uM uE N S m ≤ uM + x := by
  unfold freePay
  split_ifs <;> linarith

/-- **(b) Paying only the pivotal buyers (Segal and Whinston 2000).** Contracts with `N - m + 1` buyers block entry
(`1 ≤ m ≤ N`). With each paid its loss `d = uE - uM`, they sign in every equilibrium (`signing_dominant`), and the
exclusion costs the incumbent `(N - m + 1) d`, less than the `N d` all buyers lose when `m ≥ 2`. -/
theorem segal_whinston {N m : ℕ} (hm : m ≤ N) : ¬ Entry N (N - m + 1) m := by
  unfold Entry
  omega

/-- **(b) An instance**: three buyers, an entrant that needs two, a loss of 1 per buyer and a monopoly gain of
`5/2`. Paying two buyers 1 each excludes the entrant at a profit (`2 < 5/2`), though the buyers lose 3 in all, more
than the incumbent gains. -/
theorem segal_whinston_example :
    ¬ Entry 3 (3 - 2 + 1) 2 ∧ ((3 - 2 + 1 : ℕ) : ℝ) * 1 < 5 / 2 ∧ (5 / 2 : ℝ) < 3 * 1 := by
  refine ⟨segal_whinston (by norm_num), by norm_num, by norm_num⟩

end Exclusive

/-! ## 5. Abuse of dominance (c): tying (006.12) -/

section Tying

/-- **(c) The single monopoly profit (the Chicago argument, in its stated case).** A monopolist of good `A` ties it
to good `B`, which a rival sells at a price `pR` no higher than the monopolist's own unit cost of `B`, `cM`. A buyer
who values `A` at `vA` and `B` at `vB` buys the bundle at the price `P` only if that leaves it no worse off than
buying `B` alone from the rival. Then the monopolist earns on the bundle no more than it earns selling `A` alone at
`vA`: `P - cA - cM ≤ vA - cA`. -/
theorem single_monopoly_profit {vA vB pR cA cM P : ℝ} (hR : pR ≤ cM) (hbuy : vB - pR ≤ vA + vB - P) :
    P - cA - cM ≤ vA - cA := by
  linarith

/-- **(c) Tying forecloses where the rival needs the tied buyers (Whinston 1990).** `n1` buyers want both goods, `n2`
only `B`. The rival's unit cost of `B` is `cR`, below the monopolist's `cM`, and it has a fixed cost `K`. Without the
tie it sells `B` to all at the price `cM` and covers `K` (`K ≤ (n1 + n2)(cM - cR)`). With the tie only the `n2`
buyers are left to it, and where `(cM - cR) n2 < K` no price it can charge (`pR ≤ cM`) covers `K`, so it stays out.
Then the tie raises the monopolist's profit by `(n1 + n2)(vB - cM) > 0` (it sells `B` at `vB` to all) and lowers
total surplus by `(n1 + n2)(cM - cR) - K ≥ 0` (the dearer producer makes `B`). -/
theorem whinston {n1 n2 vA vB cA cM cR K : ℝ} (h2 : 0 ≤ n2) (hn : 0 < n1 + n2) (hv : cM < vB)
    (hviable : K ≤ (n1 + n2) * (cM - cR)) (hfore : (cM - cR) * n2 < K) :
    (∀ pR, pR ≤ cM → (pR - cR) * n2 - K < 0) ∧
    (n1 * (vA + vB - cA - cM) + n2 * (vB - cM)) - n1 * (vA - cA) = (n1 + n2) * (vB - cM) ∧
    0 < (n1 + n2) * (vB - cM) ∧
    (n1 * (vA - cA) + (n1 + n2) * (vB - cR) - K) - (n1 * (vA - cA) + (n1 + n2) * (vB - cM)) =
      (n1 + n2) * (cM - cR) - K ∧ 0 ≤ (n1 + n2) * (cM - cR) - K := by
  refine ⟨fun pR hpR => ?_, by ring, mul_pos hn (by linarith), by ring, by linarith⟩
  have : (pR - cR) * n2 ≤ (cM - cR) * n2 := mul_le_mul_of_nonneg_right (by linarith) h2
  linarith

/-- **(c) An instance** (the foreclosure condition is not empty): one buyer of each type, the monopolist's cost of `B`
2, the rival's 1, the rival's fixed cost `3/2`, `B` worth 3. Without the tie the rival earns `2 - 3/2 ≥ 0`; with it at
most `1 - 3/2 < 0`. -/
theorem whinston_example : (1 : ℝ) * 1 < 3 / 2 ∧ (3 / 2 : ℝ) ≤ (1 + 1) * (2 - 1) ∧ (2 : ℝ) < 3 := by
  norm_num

/-- **(c) Where the rival does not need the tied buyers, tying gains nothing** (the foreclosure premise is needed): if
the rival covers its fixed cost on the buyers of `B` alone (`K ≤ (cM - cR) n2`), it stays in at the price `cM`, and
`single_monopoly_profit` bounds what the tie can earn. -/
theorem rival_stays {n2 cM cR K : ℝ} (h : K ≤ (cM - cR) * n2) : 0 ≤ (cM - cR) * n2 - K := by
  linarith

end Tying

/-! ## 6. Abuse of dominance (d): refusal to supply an essential facility (006.12) -/

section Facility

/-- **(d) Access is the least costly correction of a facility the rival cannot duplicate.** With total surplus `SM`
under the owner's downstream monopoly, `SC` under downstream competition, a duplication cost `K` and a cost `r` of
regulating access: mandated access beats refusal iff `r < SC - SM`, and beats duplication iff `r < K`. A rival that
would earn `πR` downstream duplicates only if `K ≤ πR`; where `πR < K` (the essential-facility condition) refusal
leaves the monopoly in place. -/
theorem access_least_cost {SM SC K r : ℝ} : (SM < SC - r ↔ r < SC - SM) ∧ (SC - K < SC - r ↔ r < K) := by
  constructor <;> constructor <;> intro h <;> linarith

/-- **(d) An access price that keeps the incentive to build.** The owner builds the facility (cost `I`) under a duty
to supply iff its own downstream profit `πO` plus its access revenue `(a - c) qR` covers `I`. Every access price at
or above `c + (I - πO)/qR` keeps the facility built. -/
theorem access_price_keeps_investment {πO a c qR I : ℝ} (hq : 0 < qR) (ha : c + (I - πO) / qR ≤ a) :
    I ≤ πO + (a - c) * qR := by
  have h : (I - πO) / qR ≤ a - c := by linarith
  rw [div_le_iff₀ hq] at h
  linarith

/-- **(d) Margin squeeze.** An integrated firm that sells the input at the price `a` and the retail product at `p`,
with its own downstream unit cost `d`, squeezes an equally efficient rival when `p - a < d`: every rival whose
downstream cost is at least `d` then loses on each unit it sells. The test is the integrated firm's own margin. -/
theorem margin_squeeze {p a d dR y : ℝ} (hsq : p - a < d) (hR : d ≤ dR) (hy : 0 < y) : (p - a - dR) * y < 0 :=
  mul_neg_of_neg_of_pos (by linarith) hy

end Facility

/-! ## 7. Price discrimination: the output test (006.13) -/

section Discrimination

variable {ι : Type*}

/-- Total surplus of the outputs `q i` in the markets `i ∈ I`: the buyers' gross benefit `u i (q i)` less the cost
`c` per unit. -/
def tsurplus (I : Finset ι) (u : ι → ℝ → ℝ) (c : ℝ) (q : ι → ℝ) : ℝ := ∑ i ∈ I, (u i (q i) - c * q i)

/-- **Varian's upper bound (1985).** If the buyers of each market buy `q0 i` at the price `p0 i` where marginal
benefit equals price (`p0 i` a supergradient of the concave gross benefit `u i` at `q0 i`), the change in total
surplus from any other outputs `q` is at most `Σ (p0 i - c)(q i - q0 i)`. -/
theorem varian_upper {I : Finset ι} {u : ι → ℝ → ℝ} {c : ℝ} {q q0 p0 : ι → ℝ}
    (hsup : ∀ i ∈ I, ∀ y, u i y ≤ u i (q0 i) + p0 i * (y - q0 i)) :
    tsurplus I u c q - tsurplus I u c q0 ≤ ∑ i ∈ I, (p0 i - c) * (q i - q0 i) := by
  unfold tsurplus
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have := hsup i hi (q i)
  nlinarith

/-- **Varian's lower bound (1985).** If at the new outputs `q i` the buyers pay `p i` where marginal benefit equals
price, total surplus changes by at least `Σ (p i - c)(q i - q0 i)`. -/
theorem varian_lower {I : Finset ι} {u : ι → ℝ → ℝ} {c : ℝ} {q q0 p : ι → ℝ}
    (hsup : ∀ i ∈ I, ∀ y, u i y ≤ u i (q i) + p i * (y - q i)) :
    ∑ i ∈ I, (p i - c) * (q i - q0 i) ≤ tsurplus I u c q - tsurplus I u c q0 := by
  unfold tsurplus
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have := hsup i hi (q0 i)
  nlinarith

/-- **Schmalensee (1981) and Varian (1985): discrimination raises total surplus only if it raises total output.**
Against a uniform price `P ≥ c`, at which market `i` buys `q0 i`, discrimination that does not raise total output
(`Σ q i ≤ Σ q0 i`) does not raise total surplus. -/
theorem schmalensee {I : Finset ι} {u : ι → ℝ → ℝ} {c P : ℝ} {q q0 : ι → ℝ}
    (hsup : ∀ i ∈ I, ∀ y, u i y ≤ u i (q0 i) + P * (y - q0 i)) (hP : c ≤ P)
    (hout : ∑ i ∈ I, q i ≤ ∑ i ∈ I, q0 i) : tsurplus I u c q ≤ tsurplus I u c q0 := by
  have h : tsurplus I u c q - tsurplus I u c q0 ≤ ∑ i ∈ I, (P - c) * (q i - q0 i) := varian_upper hsup
  have e : ∑ i ∈ I, (P - c) * (q i - q0 i) = (P - c) * (∑ i ∈ I, q i - ∑ i ∈ I, q0 i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  have h2 : (P - c) * (∑ i ∈ I, q i - ∑ i ∈ I, q0 i) ≤ (P - c) * 0 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- **The output test, strictly**: with the uniform price above cost (`c < P`), discrimination that lowers total
output strictly lowers total surplus. -/
theorem schmalensee_strict {I : Finset ι} {u : ι → ℝ → ℝ} {c P : ℝ} {q q0 : ι → ℝ}
    (hsup : ∀ i ∈ I, ∀ y, u i y ≤ u i (q0 i) + P * (y - q0 i)) (hP : c < P)
    (hout : ∑ i ∈ I, q i < ∑ i ∈ I, q0 i) : tsurplus I u c q < tsurplus I u c q0 := by
  have h : tsurplus I u c q - tsurplus I u c q0 ≤ ∑ i ∈ I, (P - c) * (q i - q0 i) := varian_upper hsup
  have e : ∑ i ∈ I, (P - c) * (q i - q0 i) = (P - c) * (∑ i ∈ I, q i - ∑ i ∈ I, q0 i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  have h2 : (P - c) * (∑ i ∈ I, q i - ∑ i ∈ I, q0 i) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith

/-- **The same with the standard hypotheses**: each market's gross benefit concave, with marginal benefit `P` at the
uniform output (`HasDerivAt (u i) P (q0 i)`), so `P` is a supergradient (`MarketFailures.concave_tangent`). -/
theorem schmalensee_of_deriv {I : Finset ι} {u : ι → ℝ → ℝ} {c P : ℝ} {q q0 : ι → ℝ}
    (hc : ∀ i ∈ I, ConcaveOn ℝ Set.univ (u i)) (hd : ∀ i ∈ I, HasDerivAt (u i) P (q0 i)) (hP : c ≤ P)
    (hout : ∑ i ∈ I, q i ≤ ∑ i ∈ I, q0 i) : tsurplus I u c q ≤ tsurplus I u c q0 :=
  schmalensee (fun i hi y => MarketFailures.concave_tangent (hc i hi) (hd i hi) y) hP hout

/-- **An instance** (the output premise is consistent): two markets with gross benefit `4 q - q²/2`, unit cost 1, the
uniform price 2, at which each buys 2. Discrimination that sells 3 in one market and nothing in the other lowers total
output, and total surplus with it. -/
theorem schmalensee_example :
    tsurplus (univ : Finset (Fin 2)) (fun _ q => 4 * q - q ^ 2 / 2) 1 ![3, 0] <
      tsurplus (univ : Finset (Fin 2)) (fun _ q => 4 * q - q ^ 2 / 2) 1 ![2, 2] := by
  refine schmalensee_strict (P := 2) (fun i _ y => ?_) (by norm_num) ?_
  · fin_cases i <;> norm_num <;> nlinarith [sq_nonneg (y - 2)]
  · norm_num [Fin.sum_univ_two]

/-- **The output premise is needed: discrimination that raises output in every market can raise welfare** (Varian's
lower bound). If at the discriminating prices `p i ≥ c` every market buys at least as much as under the uniform price
(a market the uniform price left unserved is now served), total surplus does not fall. -/
theorem opening_markets {I : Finset ι} {u : ι → ℝ → ℝ} {c : ℝ} {q q0 p : ι → ℝ}
    (hsup : ∀ i ∈ I, ∀ y, u i y ≤ u i (q i) + p i * (y - q i)) (hp : ∀ i ∈ I, c ≤ p i)
    (hq : ∀ i ∈ I, q0 i ≤ q i) : tsurplus I u c q0 ≤ tsurplus I u c q := by
  have h := varian_lower (c := c) (q0 := q0) hsup
  have h2 : 0 ≤ ∑ i ∈ I, (p i - c) * (q i - q0 i) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (by linarith [hp i hi]) (by linarith [hq i hi])
  linarith

variable {W : World} {C : Contract W}

/-- **Prices by kind, substrate or lineage are rejected where the trait carries no cost (Const. Art. 8; every
chooser weakly, the cautious strictly).** If under `lT` each buyer in `G` pays `ρ (τ b)` by a trait `τ` that says
nothing about the cost of serving it, and under `lU` one price `q` that raises as much (`hbud`), and some buyer pays
more than `q` under `lT`, then `lU` is superior and `lT` is not justified: the price difference is a pure transfer
between groups, which the veil refuses (`Insurance.traitRating_not_justified`). -/
theorem traitPrice_not_justified {α : Type*} [Nonempty C.State] {G : Finset W.Being} {lT lU : C.Law} {a q : ℝ}
    (τ : W.Being → α) (ρ : α → ℝ) (hT : ∀ s, ∀ b ∈ G, C.welfare lT s b = a - ρ (τ b))
    (hU : ∀ s, ∀ b ∈ G, C.welfare lU s b = a - q) (hbud : ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (τ b))
    (hout : ∀ s b, b ∉ G → C.welfare lT s b = C.welfare lU s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hdiff : q < ρ (τ b₀)) (hf : lU ∈ C.feasible) : C.Superior lU lT ∧ ¬ C.Justified lT :=
  Insurance.traitRating_not_justified τ ρ hT hU hbud hout hb₀ hdiff hf

end Discrimination

/-! ## 8. Vertical restraints (006.14) -/

section Vertical

/-- **(a) The retailer's price**: facing the wholesale price `w` and demand proportional to `a - p`, a retailer's
best price is `(a + w)/2`. -/
theorem retail_best (a w p : ℝ) : (p - w) * (a - p) ≤ ((a + w) / 2 - w) * (a - (a + w) / 2) := by
  nlinarith [sq_nonneg (p - (a + w) / 2)]

/-- **(a) The manufacturer's wholesale price**: anticipating the retailer's price `(a + w)/2`, a manufacturer with
unit cost `c` sells in proportion to `a - (a + w)/2`, and its best wholesale price is `(a + c)/2`. -/
theorem wholesale_best (a c w : ℝ) :
    (w - c) * (a - (a + w) / 2) ≤ ((a + c) / 2 - c) * (a - (a + (a + c) / 2) / 2) := by
  nlinarith [sq_nonneg (w - (a + c) / 2)]

/-- **(a) Double marginalization (Spengler 1950).** With demand `(a - p)/b` (`b > 0`, `c < a`), two monopolists in
succession charge `(3a + c)/4`, while one integrated firm, or a manufacturer that fixes a maximum resale price of
`(a + c)/2`, charges `(a + c)/2`. The integrated price is lower, the joint profit higher (`(a - c)²/(4b)` against
`3(a - c)²/(16b)`), and the buyers' surplus higher (`(a - c)²/(8b)` against `(a - c)²/(32b)`). -/
theorem spengler {a b c : ℝ} (hb : 0 < b) (hc : c < a) :
    (a + c) / 2 < (3 * a + c) / 4 ∧
    ((a + c) / 2 - c) * ((a - (3 * a + c) / 4) / b) + ((3 * a + c) / 4 - (a + c) / 2) * ((a - (3 * a + c) / 4) / b)
      < ((a + c) / 2 - c) * ((a - (a + c) / 2) / b) ∧
    (a - (3 * a + c) / 4) ^ 2 / (2 * b) < (a - (a + c) / 2) ^ 2 / (2 * b) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hX : 0 < (a - c) ^ 2 := pow_pos (sub_pos.2 hc) 2
  refine ⟨by linarith, ?_, ?_⟩
  · have e : ((a + c) / 2 - c) * ((a - (a + c) / 2) / b) -
        (((a + c) / 2 - c) * ((a - (3 * a + c) / 4) / b) + ((3 * a + c) / 4 - (a + c) / 2) * ((a - (3 * a + c) / 4) / b))
        = (a - c) ^ 2 / (16 * b) := by
      field_simp
      ring
    have : 0 < (a - c) ^ 2 / (16 * b) := div_pos hX (by positivity)
    linarith
  · have e : (a - (a + c) / 2) ^ 2 / (2 * b) - (a - (3 * a + c) / 4) ^ 2 / (2 * b) = 3 * (a - c) ^ 2 / (32 * b) := by
      field_simp
      ring
    have : 0 < 3 * (a - c) ^ 2 / (32 * b) := div_pos (by linarith) (by positivity)
    linarith

/-- **(a) A maximum resale price restores the integrated price.** Under a ceiling at `(a + c)/2` and any wholesale
price `w ≥ c`, no price under the ceiling earns the retailer more than the ceiling itself. -/
theorem max_rpm {a c w p : ℝ} (hcw : c ≤ w) (hp : p ≤ (a + c) / 2) :
    (p - w) * (a - p) ≤ ((a + c) / 2 - w) * (a - (a + c) / 2) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hp) (show (0 : ℝ) ≤ a + w - (a + c) / 2 - p by linarith)]

/-- **(b) Minimum resale prices cannot facilitate collusion in an unconcentrated market.** Resale price maintenance
makes every retail price visible at once, so an undercut is seen after one period instead of `k`. Collusion stable
at any lag is stable at lag one (`sustains_of_faster`); where collusion is not stable even at lag one (price
competition with `(1 - δ) n > 1`, many sellers), resale price maintenance cannot make it so. -/
theorem rpm_harmless_of_many {δ π : ℝ} {n k : ℕ} (hn : 0 < n) (hπ : 0 < π) (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hk : 1 ≤ k) (h : 1 < (1 - δ) * n) : ¬ Sustains δ (π / n) π k := fun hS =>
  enough_sellers hn hπ h1 h (sustains_of_faster h0 h1 hπ.le hk hS)

/-- **(b) ... and in a concentrated market it can** (the facilitation condition is not empty): two sellers,
`δ = 3/5`: collusion is stable when an undercut is seen after one period and not when it is seen after three. -/
theorem rpm_facilitates_example : Sustains (3 / 5) (1 / 2) 1 1 ∧ ¬ Sustains (3 / 5) (1 / 2) 1 3 := by
  rw [sustains_iff (by norm_num), sustains_iff (by norm_num)]
  norm_num

variable {W : World} {C : Contract W}

/-- **(a) The veil rejects a ban on vertical integration or maximum resale prices where they end double
marginalization (every chooser, given transfers between the two firms).** Under `lSep` the two firms' owners (the
group `G`) get `κ s + πS`, under `lInt` `κ s + πI` with `πS < πI` (`spengler`), and every other being (the buyers,
whose surplus rises) is no worse off under `lInt`. A fixed fee between the firms shares the gain, so `lSep` is not
justified. -/
theorem separation_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lSep lInt : C.Law}
    {πS πI : ℝ} (hT : Contract.Transfers C G) (hI : lInt ∈ C.feasible) (hS : Contract.Surplus C G k0 lSep πS)
    (hIs : Contract.Surplus C G k0 lInt πI) (hout : ∀ s b, b ∉ G → C.welfare lSep s b ≤ C.welfare lInt s b)
    (hlt : πS < πI) : ¬ C.Justified lSep :=
  Contract.Transfers.not_justified_of_surplus hT hI hS hIs hout hlt

end Vertical

/-! ## 9. Mergers: the Williamson trade-off and the welfare standard (006.16) -/

section Merger

/-- Total surplus at the output `q`, with inverse demand `a - b q` and unit cost `c`: `(a - c) q - b q²/2`. -/
noncomputable def ts (a b c q : ℝ) : ℝ := (a - c) * q - b * q ^ 2 / 2

/-- **(a) The Williamson trade-off (1968), exact for linear demand.** Before the merger the price is `p0`, the output
`q0` (`b q0 = a - p0`), the unit cost `c0`; after it the price is `p1`, the output `q1` (`b q1 = a - p1`), the cost
`c1`. Total surplus changes by the cost saving on the new output less the surplus lost on the output no longer sold:
`(c0 - c1) q1 - (q0 - q1)((p0 + p1)/2 - c0)`. -/
theorem williamson_identity {a b p0 p1 c0 c1 q0 q1 : ℝ} (h0 : b * q0 = a - p0) (h1 : b * q1 = a - p1) :
    ts a b c1 q1 - ts a b c0 q0 = (c0 - c1) * q1 - (q0 - q1) * ((p0 + p1) / 2 - c0) := by
  have hp0 : p0 = a - b * q0 := by linarith
  have hp1 : p1 = a - b * q1 := by linarith
  subst hp0 hp1
  unfold ts
  ring

/-- **(a) From a competitive price.** If before the merger the price was the cost (`p0 = c0`), the change is
`(c0 - c1) q1 - b (q0 - q1)²/2`: the cost saving is first order in the output, the deadweight loss second order in
the price rise. -/
theorem williamson {a b p1 c0 c1 q0 q1 : ℝ} (h0 : b * q0 = a - c0) (h1 : b * q1 = a - p1) :
    ts a b c1 q1 - ts a b c0 q0 = (c0 - c1) * q1 - b * (q0 - q1) ^ 2 / 2 := by
  rw [williamson_identity h0 h1]
  have hp : p1 = c0 + b * (q0 - q1) := by linarith
  subst hp
  ring

/-- **(a) The exact test**: the merger raises total surplus iff `b (q0 - q1)² < 2 (c0 - c1) q1`. -/
theorem williamson_iff {a b p1 c0 c1 q0 q1 : ℝ} (h0 : b * q0 = a - c0) (h1 : b * q1 = a - p1) :
    ts a b c0 q0 < ts a b c1 q1 ↔ b * (q0 - q1) ^ 2 < 2 * ((c0 - c1) * q1) := by
  have := williamson (c1 := c1) h0 h1
  constructor <;> intro h <;> linarith

/-- **(a) The buyers lose from any price rise**: with `b > 0`, a smaller output `0 ≤ q1 < q0` leaves them less
surplus. -/
theorem consumer_loss {b q0 q1 : ℝ} (hb : 0 < b) (hq1 : 0 ≤ q1) (hq : q1 < q0) :
    consumerSurplus b q1 < consumerSurplus b q0 := by
  unfold consumerSurplus
  have : q1 ^ 2 < q0 ^ 2 := by nlinarith
  nlinarith

/-- **(a) The two standards diverge.** Demand `10 - q`, cost 4 before the merger and 3 after it, price 4 before and
5 after: total surplus rises from 18 to 45/2, the buyers' surplus falls from 18 to 25/2. -/
theorem standards_diverge : ts 10 1 4 6 < ts 10 1 3 5 ∧ consumerSurplus 1 5 < consumerSurplus 1 6 := by
  unfold ts consumerSurplus
  norm_num

variable {W : World} {C : Contract W}

/-- **(b) Decision 7, the welfare standard: total surplus, given transfers (every chooser).** Under `lBlock` the
market's surplus is `x`; under `lMerge` it is `y > x` (`williamson_iff`). Where the transfers of Const. Art. 129 share
the gain among the market's beings (its buyers, the merging firms' owners, the rivals), blocking the merger is not
justified, though the buyers lose from the price rise: the veil's standard is total surplus, not the buyers' surplus. -/
theorem blocking_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lBlock lMerge : C.Law}
    {x y : ℝ} (hT : Contract.Transfers C G) (hM : lMerge ∈ C.feasible) (hB : Contract.Surplus C G k0 lBlock x)
    (hMs : Contract.Surplus C G k0 lMerge y) (hout : ∀ s b, b ∉ G → C.welfare lBlock s b ≤ C.welfare lMerge s b)
    (hxy : x < y) : ¬ C.Justified lBlock :=
  Contract.Transfers.not_justified_of_surplus hT hM hB hMs hout hxy

/-- **(b) Without transfers the buyers' standard protects the worse off (the cautious chooser objects).** If the move
from blocking to merging is regressive (the buyers, who lose, are at or below the level `m`; the owners, who gain,
at or above it) and some buyer loses, the merger is not superior to blocking, however large its total gain:
`min (·, m)` strictly prefers blocking (`Contract.not_superior_of_regressive`). -/
theorem merger_not_superior_of_regressive {lBlock lMerge : C.Law} {m : ℝ} (hR : C.Regressive lMerge lBlock m)
    (hloss : ∃ s b, C.welfare lMerge s b < C.welfare lBlock s b) : ¬ C.Superior lMerge lBlock :=
  Contract.not_superior_of_regressive hR hloss

/-- **(c) The caps are the backstop (every chooser weakly, the utilitarian strictly).** A merger concentrates power.
Under `lMerge` every position gets `G + e` (the efficiency gain `e ≥ 0`) while the merged holder is good, and
`G + e - D` when it is bad; under `lBlock` it gets `G`, and `G - Ds` under a bad holder of the smaller share (premise
X, `Concentration.Exposure`). If `(1 - p) e < p (D - e - Ds)`, the merger is not justified whatever its efficiencies:
total surplus decides only among mergers the caps allow. -/
theorem cap_backstop (E : Concentration.Exposure C) {lMerge lBlock : C.Law} {G e D Ds : ℝ}
    (hM : E.Gives lMerge (G + e) (G + e - D)) (hB : E.Gives lBlock G (G - Ds)) (hBf : lBlock ∈ C.feasible)
    (he : 0 ≤ e) (hDs : 0 ≤ Ds) (hw : e + Ds ≤ D) (h : (1 - E.p) * e < E.p * (D - e - Ds)) :
    ¬ C.Justified lMerge :=
  E.not_justified_riskier hM hB hBf (by linarith) (by linarith) (by linarith) (by
    have : G - Ds - (G + e - D) = D - e - Ds := by ring
    rw [this, show G + e - G = e by ring]
    exact h)

end Merger

/-! ## 10. Platforms: tipping, lock-in, interoperability and portability, two-sided prices (006.19, 004.64) -/

section Platforms

/-- What a user moving alone from platform `A` to platform `B` reaches on `B`: nobody without interoperability, all
`N - 1` other users with it. -/
noncomputable def reachB (interop : Bool) (N : ℕ) : ℝ := if interop then (N : ℝ) - 1 else 0

/-- **Everyone staying on `A` is an equilibrium**: a user moving alone to `B` (stand-alone value `vB`, switching cost
`s`, `β` per user reached) gets no more than staying on `A` (stand-alone value `vA`, reaching the `N - 1` others). -/
def StaysOnA (vA vB β s : ℝ) (interop : Bool) (N : ℕ) : Prop :=
  vB + β * reachB interop N - s ≤ vA + β * ((N : ℝ) - 1)

/-- **(a) Lock-in (Katz–Shapiro 1985; Farrell–Saloner 1985).** Without interoperability, everyone staying on `A` is an
equilibrium iff `vB - vA ≤ β (N - 1) + s`: a better platform's advantage must exceed the network `A` already has. -/
theorem staysOnA_iff {vA vB β s : ℝ} {N : ℕ} : StaysOnA vA vB β s false N ↔ vB - vA ≤ β * ((N : ℝ) - 1) + s := by
  unfold StaysOnA reachB
  simp only [Bool.false_eq_true, ite_false, mul_zero, add_zero]
  constructor <;> intro h <;> linarith

/-- **(a) Every inferior platform is locked in once the network is large enough.** If `β > 0`, then whatever a rival
platform's advantage `vB - vA`, beyond some number of users everyone staying on `A` is an equilibrium, even with no
switching cost; the users then forgo `N (vB - vA)` together. -/
theorem lockin_large {vA vB β : ℝ} (hβ : 0 < β) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → StaysOnA vA vB β 0 false N := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((vB - vA) / β + 1)
  refine ⟨N0, fun N hN => ?_⟩
  rw [staysOnA_iff]
  have hN' : (N0 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (vB - vA) / β < (N : ℝ) - 1 := by linarith
  rw [div_lt_iff₀ hβ] at h2
  nlinarith

/-- **(a) Markets tip.** With equal stand-alone values and `β > 0`, no split of the users is stable: a user of the
platform with fewer users (`k` of them, `2 k ≤ N`) reaches `k - 1` others there and `N - k` on the other platform,
and gains by moving. -/
theorem split_unstable {v β : ℝ} {N k : ℕ} (hβ : 0 < β) (hkN : 2 * k ≤ N) :
    v + β * ((k : ℝ) - 1) < v + β * ((N : ℝ) - k) := by
  have h2 : (2 * k : ℝ) ≤ N := by exact_mod_cast hkN
  have h3 : ((k : ℝ) - 1) < (N : ℝ) - k := by linarith
  nlinarith

/-- **(c) Interoperability ends lock-in by the network**: with it, everyone staying on `A` is an equilibrium iff
`vB - vA ≤ s`, whatever the network's size. -/
theorem staysOnA_interop_iff {vA vB β s : ℝ} {N : ℕ} : StaysOnA vA vB β s true N ↔ vB - vA ≤ s := by
  unfold StaysOnA reachB
  simp only [ite_true]
  constructor <;> intro h <;> linarith

/-- **(c) Interoperability and portability together (004.64)**: with switching made free (portability, `s = 0`),
everyone staying on `A` is an equilibrium iff `vB ≤ vA`: the better platform wins. -/
theorem portability_iff {vA vB β : ℝ} {N : ℕ} : StaysOnA vA vB β 0 true N ↔ vB ≤ vA := by
  rw [staysOnA_interop_iff]
  constructor <;> intro h <;> linarith

/-- **(a) The network premise is needed**: without network effects (`β = 0`) and without switching costs, nobody is
locked in. -/
theorem no_network_no_lockin {vA vB : ℝ} {N : ℕ} : StaysOnA vA vB 0 0 false N ↔ vB ≤ vA := by
  rw [staysOnA_iff]
  constructor <;> intro h <;> linarith

/-- **(c) A split loses network value; interoperability keeps it.** Splitting `N` users into platforms of `k` and
`N - k` users without interoperability cuts the pairs of users who reach each other by `2 k (N - k)`: a loss of
`2 β k (N - k)`. With interoperability nothing is lost. So interoperability (at cost `κI`) beats a split (at cost
`κS`) iff `κI - κS < 2 β k (N - k)`. -/
theorem split_loss {β : ℝ} {N k : ℕ} (hk : k ≤ N) :
    β * ((N : ℝ) * ((N : ℝ) - 1)) - β * ((k : ℝ) * ((k : ℝ) - 1) + ((N - k : ℕ) : ℝ) * (((N - k : ℕ) : ℝ) - 1)) =
      2 * β * k * ((N - k : ℕ) : ℝ) := by
  rw [Nat.cast_sub hk]
  ring

/-- **(b) Two-sided prices (Rochet–Tirole 2003): a side's efficient price is its cost less the benefit it brings the
other side.** A member of side 1 with private value `θ` joins at the price `p` iff `p ≤ θ`; its joining is efficient iff
its value plus the benefit `e` it brings the other side covers its cost `c`: `c ≤ θ + e`. A price gets every member's
decision right, whatever its value, iff `p = c - e`. -/
theorem two_sided_iff {p c e : ℝ} : (∀ θ : ℝ, p ≤ θ ↔ c ≤ θ + e) ↔ p = c - e := by
  constructor
  · intro h
    have h1 := (h p).1 le_rfl
    have h2 := (h (c - e)).2 (by linarith)
    linarith
  · rintro rfl θ
    constructor <;> intro h <;> linarith

/-- **(b) So a price below cost on one side is not predation by itself**: where a side brings the other a benefit
`e > 0`, the price that gets every decision right is below that side's cost. -/
theorem efficient_side_below_cost {p c e : ℝ} (h : ∀ θ : ℝ, p ≤ θ ↔ c ≤ θ + e) (he : 0 < e) : p < c := by
  rw [two_sided_iff.1 h]
  linarith

end Platforms

/-! ## 11. State aid and subsidy races (006.20) -/

section StateAid

/-- **The subsidy race (006.20).** Two polities bid subsidies for a firm that will locate in one of them at equal
cost. Hosting it is worth `B` to the host's residents, and each unit of subsidy costs them `1 + λ` (the excess burden
of the taxes that pay it, `λ ≥ 0`). If the host pays `σ` and neither polity can do better (the loser, which values
the firm alike, gains nothing by outbidding; the host gains nothing by dropping out), then `σ = B / (1 + λ)`: the race
hands the firm the whole value of hosting. -/
theorem race_dissipates {B lam σ : ℝ} (hlam : 0 ≤ lam)
    (hloser : ∀ σ', σ < σ' → B - (1 + lam) * σ' ≤ 0) (hwinner : 0 ≤ B - (1 + lam) * σ) :
    σ = B / (1 + lam) := by
  have h1 : 0 < 1 + lam := by linarith
  have h1ne : (1 + lam) ≠ 0 := h1.ne'
  have hge : B ≤ (1 + lam) * σ := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < (B - (1 + lam) * σ) / (2 * (1 + lam)) := div_pos (by linarith) (by linarith)
    have h3 := hloser (σ + (B - (1 + lam) * σ) / (2 * (1 + lam))) (by linarith)
    have e : (1 + lam) * (σ + (B - (1 + lam) * σ) / (2 * (1 + lam))) = (1 + lam) * σ + (B - (1 + lam) * σ) / 2 := by
      field_simp
    linarith
  rw [eq_div_iff h1ne]
  linarith

/-- **The race loses total surplus.** In the race the firm's owners get `B/(1 + λ)` and the host's residents nothing;
under a discipline binding both polities (no aid that corrects no failure) the host's residents keep `B`, and the firm
locates where its costs are lowest. The race loses `λ B / (1 + λ) > 0` of total surplus when `λ > 0` and `B > 0`. -/
theorem race_loss {B lam : ℝ} (hlam : 0 < lam) (hB : 0 < B) :
    B - (B / (1 + lam) + (B - (1 + lam) * (B / (1 + lam)))) = lam * B / (1 + lam) ∧ 0 < lam * B / (1 + lam) := by
  have h1 : (1 + lam) ≠ 0 := by linarith
  refine ⟨?_, by positivity⟩
  field_simp
  ring

/-- **Aid that corrects a failure: the Pigouvian subsidy** (`MarketFailures.pigou_charge` with the harm read as minus
an external benefit). If a firm's activity `q` brings others the benefit `E q`, with a concave private payoff `π`, and
`qs` maximizes the total `π + E`, a subsidy per unit equal to the marginal external benefit `E'(qs)` makes `qs` the
firm's own best level. This is the aid the veil keeps: it corrects the failure, at no more than the failure's size. -/
theorem aid_pigou {π E : ℝ → ℝ} {qs : ℝ} (hc : ConcaveOn ℝ Set.univ π) (hπ : DifferentiableAt ℝ π qs)
    (hE : DifferentiableAt ℝ E qs) (hs : ∀ q, π q + E q ≤ π qs + E qs) :
    ∀ q, π q + deriv E qs * q ≤ π qs + deriv E qs * qs := by
  have h := MarketFailures.pigou_charge (H := fun y => -E y) hc hπ hE.neg
    (fun q => by simpa [sub_neg_eq_add] using hs q)
  intro q
  have h2 := h q
  have hd : deriv (fun y => -E y) qs = -deriv E qs := by
    have h3 : HasDerivAt (fun y => -E y) (-deriv E qs) qs := hE.hasDerivAt.neg
    exact h3.deriv
  rw [hd] at h2
  linarith

/-- **The excess burden is needed**: with `λ = 0` the race is a pure transfer from the host's residents to the firm's
owners and loses no total surplus; the veil's objection then rests on distribution, which transfers can undo. -/
theorem race_pure_transfer (B : ℝ) : B - (B / (1 + 0) + (B - (1 + 0) * (B / (1 + 0)))) = 0 := by
  ring

variable {W : World} {C : Contract W}

/-- **The veil rejects the subsidy race (every chooser, given transfers).** Under `lRace` the market's beings (the
polities' residents and the firm's owners) get `x + B/(1 + λ)`, under `lDisc` (aid disciplined at a level that reaches
every polity) `x + B`. With `λ > 0`, `B > 0`, `lRace` is not justified. -/
theorem subsidy_race_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lRace lDisc : C.Law}
    {x B lam : ℝ} (hT : Contract.Transfers C G) (hD : lDisc ∈ C.feasible)
    (hR : Contract.Surplus C G k0 lRace (x + B / (1 + lam))) (hDs : Contract.Surplus C G k0 lDisc (x + B))
    (hout : ∀ s b, b ∉ G → C.welfare lRace s b ≤ C.welfare lDisc s b) (hlam : 0 < lam) (hB : 0 < B) :
    ¬ C.Justified lRace :=
  Contract.Transfers.not_justified_of_surplus hT hD hR hDs hout (by
    have : B / (1 + lam) < B := div_lt_self hB (by linarith)
    linarith)

end StateAid

/-! ## 12. Models: the premises consistent with every axiom and G3, and transfers needed for the standard -/

namespace Models

open Worlds.Gen3 (world B3 econS econS_value econS_badMinority allocC allocC_transfers)

/-- Welfare in the merger model: the buyer (being 0), a being of the next generation (1), unaffected, and the owner
of the merging firms (being 2). Blocking (`false`): 1, 0, 3. Merging (`true`): 0, 0, 5. Total surplus rises from 4
to 5; the buyer, the worse off, loses. -/
noncomputable def wMerge (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then ![0, 0, 5] b else ![1, 0, 3] b

/-- The contract: blocking and merging, both feasible, no transfers. -/
noncomputable abbrev mergeC : Contract world := econS Bool Set.univ wMerge

/-- The merger is regressive at the level 1: its gain goes to the owner, at or above 1; its loss to the buyer, at or
below 1. -/
theorem merge_regressive : Regressive mergeC true false 1 := by
  intro s b
  fin_cases b <;> norm_num [Sorted, wMerge]

/-- **Decision 7 needs transfers: without them the choosers split.** In the merger model (G3 holds) the merger raises
total surplus (5 against 4) and the buyer loses; both blocking and merging are justified: the utilitarian strictly
prefers the merger, the cautious chooser `min (·, 1)` strictly prefers blocking. The total-surplus standard is the
veil's only where the gain can be shared (`blocking_not_justified`). -/
theorem standard_needs_transfers :
    (∑ b : B3, wMerge false 0 b < ∑ b : B3, wMerge true 0 b) ∧ mergeC.Justified false ∧ mergeC.Justified true ∧
      BadMinority mergeC := by
  refine ⟨by norm_num [Fin.sum_univ_three, wMerge], ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, econS_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · exact merger_not_superior_of_regressive merge_regressive ⟨0, 0, by norm_num [wMerge]⟩
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wMerge]
    · exact superior_irrefl _

/-- Blocking in the allocation model: the buyer (0) gets 1, the owner (1) 3. -/
noncomputable def lBlock : Fin 3 → B3 → ℝ := fun _ => ![1, 3, 0]

/-- Merging in the allocation model: the buyer gets 0, the owner 5. -/
noncomputable def lMerge : Fin 3 → B3 → ℝ := fun _ => ![0, 5, 0]

/-- **With transfers the total-surplus standard holds, consistently with every axiom and G3.** In the allocation
model (lump-sum transfers within the market `{0, 1}` feasible; `allocC_transfers`), with surplus 4 under blocking and
5 under merging, blocking is not justified (`blocking_not_justified`). -/
theorem standard_consistent : ¬ (allocC fun _ => 5).Justified lBlock ∧ BadMinority (allocC fun _ => 5) := by
  refine ⟨?_, econS_badMinority⟩
  have : Nonempty (allocC fun _ => 5).State := ⟨(0 : Fin 3)⟩
  refine blocking_not_justified (G := {0, 1}) (k0 := fun _ => 0) (lMerge := lMerge) (x := 4) (y := 5)
    (allocC_transfers _) (fun s => ⟨by norm_num [lMerge], by norm_num [lMerge]⟩) (fun s => ?_) (fun s => ?_)
    (fun s b hb => ?_) (by norm_num)
  · norm_num [Contract.total, lBlock]
  · norm_num [Contract.total, lMerge]
  · fin_cases b <;> simp_all [lBlock, lMerge]

/-- A market where the conduct does harm, left free: surplus `-2` (a loss `D = 2`). -/
noncomputable def lFree : Fin 3 → B3 → ℝ := fun _ => ![-2, 0, 0]

/-- The same market under a rule that costs 1. -/
noncomputable def lRule : Fin 3 → B3 → ℝ := fun _ => ![-1, 0, 0]

/-- A market where the conduct is harmless, under a ban that costs 1. -/
noncomputable def lBan : Fin 3 → B3 → ℝ := fun _ => ![0, -1, 0]

/-- The same market under the scoped rule, which costs nothing there. -/
noncomputable def lScoped : Fin 3 → B3 → ℝ := fun _ => ![0, 0, 0]

/-- **The premises of the scoped-rule results are consistent with every axiom and G3.** In the allocation model
(transfers within `{0, 1}`), leaving a harmful conduct free (loss 2) is not justified when a rule costing 1 is
feasible (`rule_required`), and a ban reaching a harmless case (cost 1) is not justified when the scoped rule is
feasible (`ban_not_justified_of_harmless`). -/
theorem scoped_consistent :
    ¬ (allocC fun _ => 0).Justified lFree ∧ ¬ (allocC fun _ => 0).Justified lBan ∧
      BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, ?_, econS_badMinority⟩
  · refine MarketFailures.rule_required (G := {0, 1}) (k0 := fun _ => 0) (lRule := lRule) (x := 0) (D := 2) (e := 1)
      (allocC_transfers _) (fun s => ⟨by norm_num [lRule], by norm_num [lRule]⟩) (fun s => ?_) (fun s => ?_)
      (fun s b hb => ?_) (by norm_num)
    · norm_num [Contract.total, lFree]
    · norm_num [Contract.total, lRule]
    · fin_cases b <;> simp_all [lFree, lRule]
  · refine MarketFailures.ban_not_justified_of_harmless (G := {0, 1}) (k0 := fun _ => 0) (lScoped := lScoped) (x := 0) (e := 1)
      (allocC_transfers _) (fun s => ⟨by norm_num [lScoped], by norm_num [lScoped]⟩) (fun s => ?_) (fun s => ?_)
      (fun s b hb => ?_) (by norm_num)
    · norm_num [Contract.total, lBan]
    · norm_num [Contract.total, lScoped]
    · fin_cases b <;> simp_all [lBan, lScoped]

/-- **Premise X in a world with G3.** In the `econS` world (three beings, three equally likely states, one bad actor
in each), let the merged holder be being 0, which is bad in state 0: every position is exposed to a bad holder in
state 0, with chance `1/3`. -/
noncomputable def expo {L : Type} (F : Set L) (w : L → Fin 3 → B3 → ℝ) :
    Concentration.Exposure (econS L F w) where
  exposed s _ := s = 0
  p := 1 / 3
  uniform _ := by
    rw [Finset.sum_filter]
    norm_num [Fin.sum_univ_three]
    have h3 : Fintype.card (econS L F w).State = 3 := Fintype.card_fin 3
    rw [h3]
    norm_num
  inhabited := ⟨0⟩

/-- The cap model's welfare: merging (`true`) gives every position 1 while the merged holder is good and `-3` when it
is bad (state 0); blocking (`false`) gives 0 throughout. -/
noncomputable def wCap (l : Bool) (s : Fin 3) (_ : B3) : ℝ := if l then (if s = 0 then -3 else 1) else 0

/-- **The cap backstop is consistent with every axiom and G3.** The merger gains 1 for every position whenever the
merged holder is good, so it passes a total-surplus test that assumes good holders; but a bad holder of the merged
power does harm 4 (`G = 0`, `e = 1`, `D = 4`, `Ds = 0`, `p = 1/3`: `(2/3) · 1 < (1/3) · 3`), and the merger is not
justified (`cap_backstop`). -/
theorem backstop_consistent :
    ¬ (econS Bool Set.univ wCap).Justified true ∧ BadMinority (econS Bool Set.univ wCap) := by
  refine ⟨cap_backstop (expo Set.univ wCap) (lBlock := false) (G := 0) (e := 1) (D := 4) (Ds := 0) ?_ ?_
    (Set.mem_univ _)
    (by norm_num) le_rfl (by norm_num) ?_, econS_badMinority⟩
  · intro s b
    fin_cases s
    · norm_num [wCap, expo]
    · norm_num [wCap, expo]
    · norm_num [wCap, expo]
      decide
  · intro s b
    fin_cases s <;> norm_num [wCap, expo]
  · norm_num [expo]

/-- The same merger where a bad holder can do no harm beyond the efficiency gain: 0 in state 0, 1 otherwise. -/
noncomputable def wCap2 (l : Bool) (s : Fin 3) (_ : B3) : ℝ := if l then (if s = 0 then 0 else 1) else 0

/-- **The risk premise of the backstop is needed**: where the merged holder, if bad, does no harm beyond the
efficiency gain (`D = e + Ds`), the merger is no worse for anyone in any state and better in some, so blocking it is
not justified: the cap does not bind, and the efficiencies decide. G3 holds. -/
theorem backstop_needed :
    ¬ (econS Bool Set.univ wCap2).Justified false ∧ BadMinority (econS Bool Set.univ wCap2) := by
  refine ⟨Contract.not_justified_of_better (l' := true) (Set.mem_univ _) (fun s b => ?_) ⟨1, 0, ?_⟩,
    econS_badMinority⟩
  · fin_cases s <;> norm_num [wCap2]
  · norm_num [wCap2]

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias rule_required := MarketFailures.rule_required
@[deprecated (since := "2026-12-11")] alias ban_not_justified_of_harmless := MarketFailures.ban_not_justified_of_harmless

end Lex.Antitrust
