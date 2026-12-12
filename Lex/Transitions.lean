/-
Lex.Transitions: legal change. In the core: the two-point Jensen `jensen2` and `share_loss` are
`Contract.jensen2` and `Contract.share_loss` (Lex.Axioms; deprecated aliases here); `PropertyII.costlier_not_justified` is `Contract.costlier_not_justified`; the models are
built on `Worlds.Space4.spaceC` (formerly `Space.Models.spaceC`). Articles 002.73, 002.74, 006.28 and 007.30,
and Chapter 6's open items "rent taxes introduced on holdings bought at capitalized prices" (Article X4) and "the
transition to the interest charge on deferred gains" (Article X18).

IMPORTS:
`Lex.PropertyII` (`Contract.costlier_not_justified`, formerly `PropertyII.costlier_not_justified`; it
brings `Lex.Space` and `Lex.Worlds`, whose model builder `Worlds.Space4.spaceC` every model here uses, and
`Lex.Property`), `Lex.TaxBases` (`retroKeep`, `switchVal`, `retrospective_neutral`) and `Lex.Criminal`
(`Criminal.margin`; it brings `Lex.DueProcess`: `Sanctions`, `Announced`, `CostOnly`, `nulla_poena`).
Lex.TaxAdmin is NOT imported: the amnesty results are stated here on their own.

PREMISES. The veil (`Contract.Justified`); G1–G3 (every model has four actors and one bad actor per state:
`Worlds.Space4.spaceC_badMinority`); I1 (an actor takes what pays: it invests, evades, complies, anticipates exactly
when that pays it); I (conduct depends on a law only through the rules announced in advance: `DueProcess.Announced`).
"Every chooser" means every increasing concave φ (Rawls and Harsanyi at once); where fewer, the theorem says which.
Premises introduced, each as hypotheses of the theorems: INSURANCE (a holder can insure a reform risk at a fair
premium: its position is then the sure expected value); the TRANSFER instrument (a lump-sum transfer through the
general tax-and-transfer system, `Contract.Transfers` in the veil form); NO ANTICIPATION for losses on positions taken
before a reform could be foreseen; INERTIA (a law outlives the fact that justified it by a delay `D`); the GAIN of a
polluter from harm it did not pay for; the CONCESSION `θ` of an amnesty (tax without the interest or the full fine).

WHAT IS DERIVED
(1) Reform risk (002.73(a), Kaplow 1986). Relief at any rate `r > 0` for a loss from reform makes a holder invest in
  the exposed project although it is worth less than the alternative (`relief_overinvests`, in a band that is never
  empty: `band_nonempty`); with no relief the holder invests exactly when it is worth it (`invests_noRelief_iff`), so no
  relief maximizes the surplus (`surplus_le`). In the role lottery (holder or taxpayer, reform or not), no relief with
  insurance and the general transfer is weakly preferred to relief by EVERY chooser (`kaplow_role_lottery`), strictly
  by the utilitarian in the band (`kaplow_strict`); the utilitarian prefers no relief even without the transfer
  (`kaplow_id`); the transfer is needed where the holder is the poorer (`transfer_needed`). For changes announced before a position is taken there is no risk to insure, and the same holds with
  no insurance premise (`p = 1`). Specific assurances (a licence or concession for a term) are different: compensating
  the holder's reliance makes an office revoke exactly when revoking is worth it (`compensated_revokes_iff`), without
  compensation it revokes too often (`uncompensated_overrevokes`); this is the measure Lex.TradeII TT7(3) defers to.
(2) Uninsurable losses (002.73(b)). A loss on a position taken before the reform could be foreseen, shared out of the
  reform's gains so that the loser is lifted no higher than the gainers end, is weakly preferred by every chooser
  (`Contract.share_loss`); leaving it on the loser alone is then rejected (`Models.gains_consistent`: the maximin-type chooser
  strictly). Where relief can be anticipated, it costs Kaplow's deadweight: the utilitarian rejects it, the cautious
  chooser wants it, both laws are justified (`Models.uninsurable_split`, which also shows INSURANCE needed for (1)).
(3) Grandfathering (002.73(c)). The cheapest exemption schedule exempts exactly the periods in which compliance would
  cost more than the harm (`gfCost_opt`); with costs falling as the old capital ages, that set is an initial segment, a
  transition (`effSet_initial`); permanent grandfathering costs strictly more whenever compliance becomes cheaper than
  the harm (`permanent_lt`) and is then rejected for every chooser given transfers
  (`permanent_grandfathering_not_justified`).
(4) Sunset clauses (002.73(d)). With a review date, a law whose fact has lapsed ends no later than the review date
  instead of after the inertia delay (`sunset_le_of_lapsed`, `sunset_lt_of_lapsed`); while the fact holds the review
  costs its re-enactment (`sunset_extra`); the review date pays exactly when the expected saving covers the expected
  re-enactment cost (`sunset_better_iff`).
(5) Promulgation and clarity (002.74). A sanction under a rule not published before the act is a retroactive sanction
  and is rejected (`unpublished_sanction_not_justified`, every chooser, from `DueProcess.nulla_poena`); a rule the actor
  sees only with chance `π < 1` lowers the deterrence margin as seen (`seen_margin_lt`, on `Criminal.margin`) and
  deters fewer offences (`deterred_mono`); vagueness chills lawful conduct that clarity leaves alone
  (`clear_no_chill`, `vague_chills`), more the vaguer the rule (`chillLoss_mono`).
(6) Legacy contamination (006.28). Liability now for harm that was lawful when done deters nothing, but where the
  polluter gained at least the cleanup cost it is weakly preferred to a fund from general revenue by every chooser
  (`legacy_liability`), strictly by the utilitarian when revenue costs more than its amount (`legacy_id_gain`). It is
  not a sanction in the sense of `DueProcess.CostOnly` (it pays for the cleanup), so `DueProcess.nulla_poena` does not
  bar it (`DueProcess.costOnly_needed`). Capped
  at the gain, with a fund for the rest, it beats a pure fund for every chooser whatever the gain (`legacy_capped`).
  Beyond the gain the choosers split (`legacy_no_gain_split`): DEFAULT a fund.
(7) Retroactive taxes and amnesties (007.30). A tax increase reaching back to past conduct is a lottery for those
  who relied; an announced prospective tax raising the same expected revenue is weakly preferred by every chooser
  (`prospective_beats_retro`), equal for the utilitarian (`retro_id_eq`). An expected amnesty never raises, and with
  any concession lowers, the expected cost of evasion (`evadeCost_le`, `evadeCost_lt`); under discretion it is granted
  whenever it pays ex post, and then evasion beats compliance (`discretion_unravels`); with a credible bar deterrence
  stands (`bar_deters`); a one-off amnesty pays only if its revenue exceeds the expected loss from a broken bar
  (`oneOff_better_iff`).
(8) Rent taxes on capitalized holdings (X4's open item). A rent tax introduced on an existing holding falls wholly on
  the holder at the announcement: the price drops by the present value of every future payment (`holder_bears_all`,
  `holder_loss_path` for any phase-in path), and a later buyer bears nothing (`later_buyer_return`); a phase-in is a
  relief whose cost is the revenue forgone, one for one (`holder_loss_path`); deferral with interest costs nothing in
  present value (`deferral_neutral`).
(9) The transition to the interest charge on deferred gains (X18's open item). Charging interest on the tax deferred on
  every unrealized gain from the reform date removes lock-in whatever the basis (`x18_transition_basis_free`, from
  `TaxBases.retrospective_neutral`): no step-up and no interest for the years before the reform are needed.

MODELS (consistent and needed; all over `Worlds.Space4.spaceC`, four actors, G3). `Models.kaplow_consistent` (no
relief superior to relief, every chooser; no relief justified), `Models.gains_consistent` (sharing an unforeseeable
loss superior to leaving it on the loser), `Models.uninsurable_split` (an uninsurable, anticipable loss: no relief and
partial relief both justified: INSURANCE is needed for (1), NO ANTICIPATION for (2)). Cited:
`DueProcess.retro_consistent`, `DueProcess.costOnly_needed` (premises of (5)); `PropertyII.Models.transfers_GF` (the
transfers premise holds in a model).

NOT DERIVABLE, AND THE SUGGESTED RANK (no rule above the veil is added)
1. The rate of relief for anticipable uninsurable losses: the choosers split (`Models.uninsurable_split`). DEFAULT:
   partial relief from the reform's gains, never above the loss and never lifting the loser above the gainers,
   only for positions taken before the reform was announced.
2. Legacy liability beyond the polluter's gain: the choosers split (`legacy_no_gain_split`). DEFAULT: a fund.
3. The review period of a sunset clause, and the threshold of hardship deferral: weighings for the legislature
   (`sunset_better_iff`).
4. "No retroactive law ever" is NOT derived. Retroactive SANCTIONS are rejected (DueProcess); retroactive taxes and
   other changes reaching back are governed by the transition rules here, and disfavoured (`prospective_beats_retro`)
   but not barred.
5. "Vested rights are sacred" is NOT derived: general reforms owe no relief for insurable risk.

CHOICES MADE
(1) no relief for insurable reform risk; (2) partial relief from the reform's gains for unforeseeable uninsurable
losses; (3) grandfathering only as a transition; (4) review dates (sunset clauses) as DEFAULT for laws resting on a
fact that may change; (5) publication before effect and clarity; (6) legacy liability up to the polluter's unpaid
gain, a fund for the rest; (7) tax changes from their announcement, amnesties barred by the code except one-off;
(8) rent taxes apply to existing holdings, deferral with interest for illiquid holders; (9) the interest charge
from the reform date; (10) early revocation of a specific assurance compensated at the holder's reliance.
-/
import Lex.PropertyII
import Lex.TaxBases
import Lex.Criminal

open Finset

namespace Lex.Transitions

open Contract

/-! ## 1. Reform risk and anticipation (Kaplow 1986; 002.73(a))

A holder chooses before a reform between an exposed project `X` (worth `v` without the reform, `v - L` with it; the
reform comes with chance `p`) and an alternative `Y` worth `y` whatever happens. Relief at rate `r` pays the holder `r L`
if the reform comes; it is paid by a taxpayer, so for society it is a transfer. -/

section Anticipation

/-- The exposed project's value to its holder under relief at rate `r`: `v - p (1 - r) L`. -/
def privX (v p L r : ℝ) : ℝ := v - p * (1 - r) * L

/-- The exposed project's value to society: `v - p L` (relief is a transfer, not a gain). -/
def socX (v p L : ℝ) : ℝ := v - p * L

/-- With no relief the holder values the project as society does. -/
theorem privX_zero (v p L : ℝ) : privX v p L 0 = socX v p L := by
  unfold privX socX; ring

/-- Under relief the holder values the project above its social value by the expected relief `p r L`. -/
theorem privX_eq (v p L r : ℝ) : privX v p L r = socX v p L + p * r * L := by
  unfold privX socX; ring

/-- **I1 with no relief (clean).** The holder invests in the exposed project exactly when it is worth it to society. -/
theorem invests_noRelief_iff (v p L y : ℝ) : y ≤ privX v p L 0 ↔ y ≤ socX v p L := by
  rw [privX_zero]

/-- The social value of the holder's choice under relief at rate `r`: the holder invests when the project is worth at
least `y` to it (I1). -/
noncomputable def surplus (v p L r y : ℝ) : ℝ := if y ≤ privX v p L r then socX v p L else y

/-- With no relief the holder's choice yields the better of the two values. -/
theorem surplus_zero (v p L y : ℝ) : surplus v p L 0 y = max (socX v p L) y := by
  unfold surplus
  rw [privX_zero]
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (not_le.1 h).le).symm

/-- **No relief maximizes the surplus (clean, Kaplow 1986).** Whatever the relief rate, the holder's choice is worth no
more to society than under no relief. -/
theorem surplus_le (v p L r y : ℝ) : surplus v p L r y ≤ surplus v p L 0 y := by
  rw [surplus_zero]
  unfold surplus
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- **Relief invites over-investment (clean).** Where the project is worth less than the alternative to society but
not to the relieved holder, the holder invests and the surplus is strictly lower than under no relief. -/
theorem relief_overinvests {v p L r y : ℝ} (hsoc : socX v p L < y) (hpriv : y ≤ privX v p L r) :
    surplus v p L r y < surplus v p L 0 y := by
  rw [surplus_zero, max_eq_right hsoc.le]
  unfold surplus
  simp only [hpriv, ↓reduceIte]
  exact hsoc

/-- **The band is never empty.** With a positive chance of reform, a positive loss and a positive relief rate, the
holder's value strictly exceeds the social value, so some alternative `y` lies between them. -/
theorem band_nonempty {v p L r : ℝ} (hp : 0 < p) (hL : 0 < L) (hr : 0 < r) : socX v p L < privX v p L r := by
  rw [privX_eq]
  have := mul_pos (mul_pos hp hr) hL
  linarith

/-- The relief the taxpayer pays if the reform comes: `r L` if the holder invested, nothing otherwise. -/
noncomputable def paid (v p L r y : ℝ) : ℝ := if y ≤ privX v p L r then r * L else 0

/-- Under relief the insured holder's sure position is at most its position under no relief plus the expected relief. -/
theorem holder_le (v p L r y : ℝ) :
    max (privX v p L r) y ≤ max (socX v p L) y + p * paid v p L r y := by
  unfold paid
  split_ifs with h
  · rw [max_eq_left h, privX_eq]
    have e : p * (r * L) = p * r * L := by ring
    have := le_max_left (socX v p L) y
    linarith
  · rw [max_eq_right (not_le.1 h).le, mul_zero, add_zero]
    exact le_max_right _ _

/-- **Kaplow in the role lottery (every chooser).** Behind the veil one is the holder or the taxpayer. Under relief the
holder (insuring the rest of its risk at a fair premium) has `max (privX) y` for sure and the taxpayer pays the relief
if the reform comes. Under no relief the holder insures fully and receives, through the general tax-and-transfer
system, the expected relief `p · paid` as a lump sum from the taxpayer. Every chooser weakly prefers the second. -/
theorem kaplow_role_lottery {φ : ℝ → ℝ} (hφ : Chooser φ) {v p L r y t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    φ (max (privX v p L r) y) + (p * φ (t - paid v p L r y) + (1 - p) * φ t) ≤
      φ (max (socX v p L) y + p * paid v p L r y) + φ (t - p * paid v p L r y) := by
  have h1 := hφ.1 (holder_le v p L r y)
  have h2 := Contract.jensen2 hφ (a := t - paid v p L r y) (b := t) hp0 hp1
  have e : p * (t - paid v p L r y) + (1 - p) * t = t - p * paid v p L r y := by ring
  rw [e] at h2
  linarith

/-- **The utilitarian strictly, in the band.** Where relief makes the holder invest in a project worth less than the
alternative, the utilitarian strictly prefers no relief with the transfer: the sum falls by `y - socX`. -/
theorem kaplow_strict {v p L r y t : ℝ} (hsoc : socX v p L < y) (hpriv : y ≤ privX v p L r) :
    max (privX v p L r) y + (p * (t - paid v p L r y) + (1 - p) * t) <
      (max (socX v p L) y + p * paid v p L r y) + (t - p * paid v p L r y) := by
  have hp : paid v p L r y = r * L := by unfold paid; simp only [hpriv, ↓reduceIte]
  rw [hp, max_eq_left hpriv, max_eq_right hsoc.le, privX_eq]
  have e : p * (r * L) = p * r * L := by ring
  nlinarith

/-- **The utilitarian prefers no relief even without the transfer.** The holder's sure position plus the taxpayer's
expected position under relief is at most the holder's position under no relief plus the taxpayer's untouched `t`. -/
theorem kaplow_id (v p L r y t : ℝ) :
    max (privX v p L r) y + (t - p * paid v p L r y) ≤ max (socX v p L) y + t := by
  have := holder_le v p L r y
  linarith

/-- **The transfer is needed where the holder is the poorer (clean).** Without the general transfer, a cautious chooser
can prefer relief: a holder with the exposed project (`v = 3`, `L = 4`, `p = 1/2`; alternative `y = 0`) invests under
both rules, so relief at rate 1/2 is a pure transfer from a taxpayer with `10` to a holder with `1`; the chooser
`min (·, 2)` (`chooser_min 2`) values relief at 4 and no relief at 3. -/
theorem transfer_needed :
    min (max (socX 3 (1 / 2) 4) 0) 2 + min 10 2 <
      min (max (privX 3 (1 / 2) 4 (1 / 2)) 0) 2 +
        (1 / 2 * min (10 - paid 3 (1 / 2) 4 (1 / 2) 0) 2 + (1 - 1 / 2) * min 10 2) := by
  norm_num [socX, privX, paid]

end Anticipation

/-! ## 1a. Specific assurances (002.73; Lex.TradeII TT7(3))

A specific assurance (a licence or permit for a term, a concession) on which a holder relied with a loss `R` if it is
revoked early; revoking it gains others `G`. The office revokes when the gain exceeds what it must pay (I1; under G
the office may be bad, so its decision follows its own account, not society's). -/

section Assurance

/-- **Compensation at reliance makes revocation efficient (clean).** If the office must pay the holder's reliance
loss `R`, it revokes exactly when revoking is worth more to others than it costs the holder. -/
theorem compensated_revokes_iff (G R : ℝ) : 0 < G - R ↔ R < G := by
  constructor <;> intro h <;> linarith

/-- **Without compensation the office revokes too often (clean).** Revoking without paying, the office gains whenever
`G > 0`; where `G < R` the revocation destroys more than it gains. -/
theorem uncompensated_overrevokes {G R : ℝ} (hG : 0 < G) (hGR : G < R) : 0 < G - 0 ∧ G - R < 0 := by
  constructor <;> linarith

end Assurance

/-! ## 2. Uninsurable losses: sharing from the reform's gains (002.73(b))

The result, `share_loss` (every chooser weakly prefers sharing a loss out of the gains, lifting the loser no higher
than the gainers end), moved to the core: `Contract.share_loss` (Lex.Axioms). -/

/-! ## 3. Grandfathering only as a transition (002.73(c))

Periods `t ∈ P`. In a period in which the old activity is exempt (grandfathered) others bear its harm `h`; in a period
in which it must comply, its holder bears the compliance cost `c t` (high while the old capital is young, falling as it
ages). -/

section Grandfathering

/-- The cost of an exemption schedule `E`: the harm in exempt periods, the compliance cost in the others. -/
noncomputable def gfCost (P E : Finset ℕ) (h : ℝ) (c : ℕ → ℝ) : ℝ := ∑ t ∈ P, if t ∈ E then h else c t

/-- The efficient exemption set: exactly the periods in which compliance would cost more than the harm. -/
noncomputable def effSet (P : Finset ℕ) (h : ℝ) (c : ℕ → ℝ) : Finset ℕ := P.filter fun t => h < c t

/-- Period by period, the efficient schedule costs no more than any other. -/
theorem gf_term_le {P E : Finset ℕ} {h : ℝ} {c : ℕ → ℝ} {t : ℕ} (ht : t ∈ P) :
    (if t ∈ effSet P h c then h else c t) ≤ (if t ∈ E then h else c t) := by
  simp only [effSet, Finset.mem_filter]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact h1.2.le
  · push Not at h1
    exact h1 ht
  · exact le_rfl

/-- **The cheapest exemption schedule (clean).** Exempting exactly the periods in which compliance costs more than the
harm costs no more than any other schedule, the permanent exemption and no exemption included. -/
theorem gfCost_opt (P E : Finset ℕ) (h : ℝ) (c : ℕ → ℝ) : gfCost P (effSet P h c) h c ≤ gfCost P E h c :=
  Finset.sum_le_sum fun _ ht => gf_term_le ht

/-- **Grandfathering is a transition (clean).** Where the compliance cost falls as the old capital ages, the efficient
exemption covers an initial segment of the periods: once compliance is cheaper than the harm, it stays so. -/
theorem effSet_initial {P : Finset ℕ} {h : ℝ} {c : ℕ → ℝ} (hc : Antitone c) {t t' : ℕ} (ht : t ∈ effSet P h c)
    (hle : t' ≤ t) (ht' : t' ∈ P) : t' ∈ effSet P h c := by
  simp only [effSet, Finset.mem_filter] at ht ⊢
  exact ⟨ht', ht.2.trans_le (hc hle)⟩

/-- **Permanent grandfathering costs strictly more (clean)** whenever, in some period, compliance would cost less than
the harm. -/
theorem permanent_lt {P : Finset ℕ} {h : ℝ} {c : ℕ → ℝ} {t : ℕ} (ht : t ∈ P) (hlt : c t < h) :
    gfCost P (effSet P h c) h c < gfCost P P h c := by
  refine Finset.sum_lt_sum (fun _ hs => gf_term_le hs) ⟨t, ht, ?_⟩
  have hn : t ∉ effSet P h c := by
    simp only [effSet, Finset.mem_filter, not_and, not_lt]
    exact fun _ => hlt.le
  simp only [hn, ht, ↓reduceIte]
  exact hlt

/-- **Permanent grandfathering is rejected (every chooser, given transfers).** If the group's total under permanent
grandfathering is `κ s` less its cost, and under the transitional schedule `κ s` less the (strictly smaller) efficient
cost, with no one outside the group worse off, the permanent exemption is not justified
(`Contract.costlier_not_justified`). -/
theorem permanent_grandfathering_not_justified {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} (hT : Transfers C G) {lP lE : C.Law} (hlE : lE ∈ C.feasible) {κ : C.State → ℝ}
    {P : Finset ℕ} {h : ℝ} {c : ℕ → ℝ} (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lE s b)
    (hP : ∀ s, total C G lP s = κ s - gfCost P P h c)
    (hE : ∀ s, total C G lE s = κ s - gfCost P (effSet P h c) h c) {t : ℕ} (ht : t ∈ P) (hlt : c t < h) :
    ¬ C.Justified lP :=
  Contract.costlier_not_justified hT hlE hout hP hE (permanent_lt ht hlt)

end Grandfathering

/-! ## 4. Sunset clauses (002.73(d))

A law rests on a fact that lapses at time `τ`. Inertia (INERTIA): without a review date the law outlives the fact by
`D`, costing `c` per unit of time. With a review date `m`, the law lapses at `m` unless re-enacted, which costs `k`
and is done exactly when the fact still holds. -/

section Sunset

/-- The cost of a review date at `m` when the fact lapses at `τ`. -/
noncomputable def sunsetCost (m τ D c k : ℝ) : ℝ := if τ ≤ m then c * (min m (τ + D) - τ) else k + c * D

/-- **A lapsed law ends by the review date (clean).** If the fact lapsed by the review date, the review costs no more
than inertia. -/
theorem sunset_le_of_lapsed {m τ D c k : ℝ} (hτ : τ ≤ m) (hc : 0 ≤ c) : sunsetCost m τ D c k ≤ c * D := by
  unfold sunsetCost
  simp only [hτ, ↓reduceIte]
  have : min m (τ + D) - τ ≤ D := by have := min_le_right m (τ + D); linarith
  exact mul_le_mul_of_nonneg_left this hc

/-- **Strictly, when the review date comes before inertia would end the law.** -/
theorem sunset_lt_of_lapsed {m τ D c k : ℝ} (hτ : τ ≤ m) (hm : m < τ + D) (hc : 0 < c) :
    sunsetCost m τ D c k < c * D := by
  unfold sunsetCost
  simp only [hτ, ↓reduceIte]
  rw [min_eq_left hm.le]
  exact mul_lt_mul_of_pos_left (by linarith) hc

/-- **While the fact holds, the review costs its re-enactment.** -/
theorem sunset_extra {m τ D c k : ℝ} (hτ : m < τ) : sunsetCost m τ D c k - c * D = k := by
  unfold sunsetCost
  simp only [not_le.2 hτ, ↓reduceIte]
  ring

/-- **When a review date pays (clean).** Over scenarios `i ∈ S` with weights `π i` and lapse times `τ i`, the review
date costs no more in expectation than inertia exactly when the expected re-enactment cost (scenarios in which the
fact still holds at `m`) is at most the expected saving (scenarios in which it lapsed). -/
theorem sunset_better_iff {ι : Type*} (S : Finset ι) (π τ : ι → ℝ) (m D c k : ℝ) :
    ∑ i ∈ S, π i * sunsetCost m (τ i) D c k ≤ ∑ i ∈ S, π i * (c * D) ↔
      ∑ i ∈ S, π i * (if τ i ≤ m then 0 else k) ≤
        ∑ i ∈ S, π i * (if τ i ≤ m then c * (τ i + D - min m (τ i + D)) else 0) := by
  have e : ∀ i ∈ S, π i * sunsetCost m (τ i) D c k - π i * (c * D) =
      π i * (if τ i ≤ m then 0 else k) - π i * (if τ i ≤ m then c * (τ i + D - min m (τ i + D)) else 0) := by
    intro i _
    unfold sunsetCost
    split_ifs <;> ring
  rw [← sub_nonpos, ← Finset.sum_sub_distrib, Finset.sum_congr rfl e, Finset.sum_sub_distrib, sub_nonpos]

end Sunset

/-! ## 5. Promulgation and clarity (002.74) -/

section Promulgation

/-- **An unpublished rule's sanction is rejected (every chooser; from `DueProcess.nulla_poena`).** Read the announced
rules of `DueProcess.Sanctions` as the rules published before the act. A law that sanctions a being beyond what the
published rules prescribed for its conduct, for instance under a rule published only afterwards or never, sanctions
retroactively, and under premises I and `CostOnly` it is not justified. -/
theorem unpublished_sanction_not_justified {W : World} {C : Contract W} {S : DueProcess.Sanctions C}
    (hA : DueProcess.Announced S) (hC : DueProcess.CostOnly S) {l : C.Law} (hr : S.Retroactive l) :
    ¬ C.Justified l := fun h => by
  obtain ⟨s, b, hlt⟩ := hr
  exact absurd (DueProcess.nulla_poena hA hC h s b) (not_le.2 hlt)

/-- **A rule seen only with chance `π < 1` lowers the deterrence margin as seen (clean).** An actor who knows the rule
only with chance `π` sees the margin `π · margin`, strictly below the margin of the published, clear rule
(`Criminal.margin`: P(convict | guilty) − P(convict | innocent)). -/
theorem seen_margin_lt {W : World} {C : Contract W} {E : Type} [DecidableEq E] [Fintype E]
    (T : DueProcess.Trial C E) (r : Finset E) {π : ℝ} (hπ : π < 1) (hm : 0 < Criminal.margin T r) :
    π * Criminal.margin T r < Criminal.margin T r := by
  nlinarith

/-- An actor with gain `g` from an offence is deterred when the expected sanction as it sees it, `π · m · S`, is at
least the gain. -/
def Deterred (π m S g : ℝ) : Prop := g ≤ π * m * S

/-- **Publication deters more (clean).** If an actor is deterred when it sees the rule with chance `π`, it is deterred
when it sees it with any higher chance (margin and sanction nonnegative). -/
theorem deterred_mono {π π' m S g : ℝ} (hππ : π ≤ π') (hm : 0 ≤ m) (hS : 0 ≤ S) (h : Deterred π m S g) :
    Deterred π' m S g := by
  unfold Deterred at *
  have : π * m * S ≤ π' * m * S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hππ hm) hS
  linarith

/-- A lawful act worth `u` to its actor is chilled when the chance `a` that a court reads the rule to cover it, times
the sanction `S`, exceeds its worth. -/
def Chilled (a S u : ℝ) : Prop := u < a * S

/-- **A clear rule chills nothing lawful (clean).** -/
theorem clear_no_chill {S u : ℝ} (hu : 0 ≤ u) : ¬ Chilled 0 S u := by
  unfold Chilled; simp [hu]

/-- **A vague rule chills some lawful conduct worth doing (clean).** With any positive chance of being read to cover a
lawful act, and a positive sanction, an act of positive worth is chilled. -/
theorem vague_chills {a S : ℝ} (ha : 0 < a) (hS : 0 < S) : 0 < a * S / 2 ∧ Chilled a S (a * S / 2) := by
  unfold Chilled
  have := mul_pos ha hS
  constructor <;> linarith

open Classical in
/-- The worth of the lawful acts in `A` (worths `u`) that a rule of vagueness `a` chills. -/
noncomputable def chillLoss {ι : Type*} (A : Finset ι) (u : ι → ℝ) (a S : ℝ) : ℝ :=
  ∑ i ∈ A.filter (fun i => Chilled a S (u i)), u i

/-- **The vaguer the rule, the more lawful conduct it chills (clean).** -/
theorem chillLoss_mono {ι : Type*} (A : Finset ι) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {a a' S : ℝ} (haa : a ≤ a')
    (hS : 0 ≤ S) : chillLoss A u a S ≤ chillLoss A u a' S := by
  classical
  unfold chillLoss
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hu i)
  intro i hi
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
  exact Finset.mem_filter.2 ⟨h1, lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right haa hS)⟩

end Promulgation

/-! ## 6. Legacy contamination (006.28)

Cleanup of a harm done when it was lawful costs `c`. Either the polluter pays (liability now for past lawful conduct,
which deters nothing: the conduct is past) or a fund pays, financed by the polluter and `n` others in equal parts `k`;
revenue from general taxes costs at least its amount (`c ≤ (n + 1) k`). The polluter gained `g` from the harm. -/

section Legacy

/-- **Legacy liability where the polluter gained (every chooser).** If the polluter's gain covers the cleanup
(`c ≤ g`), liability is weakly preferred to the fund by every chooser: the others keep `w` instead of `w - k`, and the
polluter, who ends no lower than they do, pays at most what they save. -/
theorem legacy_liability {φ : ℝ → ℝ} (hφ : Chooser φ) {n : ℕ} {w g c k : ℝ} (hk : 0 ≤ k)
    (hck : c ≤ (n + 1) * k) (hg : c ≤ g) :
    n * φ (w - k) + φ (w + g - k) ≤ n * φ w + φ (w + g - c) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hB : φ (w - k) ≤ φ w := hφ.1 (by linarith)
  have hnB := mul_le_mul_of_nonneg_left hB hn
  rcases le_or_gt c k with h | h
  · have hA : φ (w + g - k) ≤ φ (w + g - c) := hφ.1 (by linarith)
    linarith
  · have hkpos : 0 < k := by
      rcases hk.eq_or_lt with h0 | h0
      · rw [← h0] at hck h
        simp at hck
        linarith
      · exact h0
    have key := gain_loss hφ (x := w - k) (g := k) (y := w + g - k) (d := c - k) hk (by linarith)
      (by linarith) (by linarith)
    have e1 : w + g - k - (c - k) = w + g - c := by ring
    have e2 : w - k + k = w := by ring
    rw [e1, e2] at key
    have hB0 : 0 ≤ φ w - φ (w - k) := by linarith
    have h3 : (φ w - φ (w - k)) * (c - k) ≤ (φ w - φ (w - k)) * (n * k) :=
      mul_le_mul_of_nonneg_left (by linarith) hB0
    have h4 : (φ (w + g - k) - φ (w + g - c)) * k ≤ (n * (φ w - φ (w - k))) * k := by
      calc (φ (w + g - k) - φ (w + g - c)) * k ≤ (φ w - φ (w - k)) * (c - k) := key
        _ ≤ (φ w - φ (w - k)) * (n * k) := h3
        _ = (n * (φ w - φ (w - k))) * k := by ring
    have h5 := le_of_mul_le_mul_right h4 hkpos
    have e : (n : ℝ) * (φ w - φ (w - k)) = n * φ w - n * φ (w - k) := by ring
    rw [e] at h5
    linarith

/-- **The utilitarian gain from legacy liability.** The beings' total is higher under liability by what the fund costs
beyond the cleanup, `(n + 1) k - c`: strictly whenever revenue costs more than its amount. -/
theorem legacy_id_gain (n : ℕ) (w g c k : ℝ) :
    (n * w + (w + g - c)) - (n * (w - k) + (w + g - k)) = (n + 1) * k - c := by
  ring

/-- **Liability capped at the gain, a fund for the rest (every chooser).** Let the polluter pay `m ≤ g`, `m ≤ c`, and a
fund pay the rest `c - m` in parts `kr`; against a fund for the whole in parts `K = kr + k'` with `m ≤ (n + 1) k'`, every
chooser weakly prefers the capped liability, whatever the gain. -/
theorem legacy_capped {φ : ℝ → ℝ} (hφ : Chooser φ) {n : ℕ} {w g m kr k' : ℝ} (hk' : 0 ≤ k')
    (hmk : m ≤ (n + 1) * k') (hg : m ≤ g) :
    n * φ (w - (kr + k')) + φ (w + g - (kr + k')) ≤ n * φ (w - kr) + φ (w + g - m - kr) := by
  have := legacy_liability hφ (n := n) (w := w - kr) (g := g) (c := m) (k := k') hk' hmk hg
  have e1 : w - kr - k' = w - (kr + k') := by ring
  have e2 : w - kr + g - k' = w + g - (kr + k') := by ring
  have e3 : w - kr + g - m = w + g - m - kr := by ring
  rw [e1, e2, e3] at this
  exact this

/-- **Beyond the gain the choosers split (clean).** With no gain (`g = 0`) and revenue costing less than `n + 1` times
its amount (`k < c`), the worst-off position is lower under liability (`w - c` against `w - k`), so the maximin
chooser prefers the fund; the utilitarian prefers liability whenever `c < (n + 1) k` (`legacy_id_gain`). -/
theorem legacy_no_gain_split {n : ℕ} {w c k : ℝ} (hkc : k < c) (hck : c < (n + 1) * k) :
    w - c < w - k ∧ 0 < (n * w + (w + 0 - c)) - (n * (w - k) + (w + 0 - k)) := by
  rw [legacy_id_gain]
  constructor <;> linarith

end Legacy

/-! ## 7. Retroactive taxes and amnesties (007.30) -/

section RetroAmnesty

/-- **An announced tax beats a retroactive one raising the same expected revenue (every chooser).** A tax `τ B` on a
past base, imposed with chance `q`, leaves the being `w - τ B` or `w`; the announced tax `q τ B` leaves it the mean for
sure, which every chooser weakly prefers. -/
theorem prospective_beats_retro {φ : ℝ → ℝ} (hφ : Chooser φ) {q w x : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q * φ (w - x) + (1 - q) * φ w ≤ φ (w - q * x) := by
  have := Contract.jensen2 hφ (a := w - x) (b := w) hq0 hq1
  have e : q * (w - x) + (1 - q) * w = w - q * x := by ring
  rw [e] at this
  exact this

/-- The utilitarian is indifferent: the expected positions are equal. -/
theorem retro_id_eq (q w x : ℝ) : q * (w - x) + (1 - q) * w = w - q * x := by ring

/-- The expected cost of evading a tax `t` (fine `f`, detection chance `ρ`) when an amnesty is expected with chance `q`
and charges `t (1 - θ)` (the concession `θ`: interest or part of the tax or fine forgiven); an evader comes forward
only when that is cheaper than the risk. -/
noncomputable def evadeCost (q θ ρ t f : ℝ) : ℝ := q * min (t * (1 - θ)) (ρ * (t + f)) + (1 - q) * (ρ * (t + f))

/-- With no amnesty expected, evading costs the expected penalty `ρ (t + f)`. -/
theorem evadeCost_zero (θ ρ t f : ℝ) : evadeCost 0 θ ρ t f = ρ * (t + f) := by
  unfold evadeCost; ring

/-- **An expected amnesty never raises the cost of evasion (clean).** -/
theorem evadeCost_le {q θ ρ t f : ℝ} (hq : 0 ≤ q) : evadeCost q θ ρ t f ≤ ρ * (t + f) := by
  unfold evadeCost
  have := mul_le_mul_of_nonneg_left (min_le_right (t * (1 - θ)) (ρ * (t + f))) hq
  linarith

/-- **With a concession it lowers it strictly (clean).** -/
theorem evadeCost_lt {q θ ρ t f : ℝ} (hq : 0 < q) (h : t * (1 - θ) < ρ * (t + f)) :
    evadeCost q θ ρ t f < ρ * (t + f) := by
  unfold evadeCost
  rw [min_eq_left h.le]
  nlinarith

/-- **A credible bar keeps deterrence (clean).** With no amnesty expected, a taxpayer deterred by enforcement
(`t ≤ ρ (t + f)`) complies. -/
theorem bar_deters {θ ρ t f : ℝ} (h : t ≤ ρ * (t + f)) : t ≤ evadeCost 0 θ ρ t f := by
  rw [evadeCost_zero]; exact h

/-- **Discretion unravels compliance (clean; Kydland and Prescott 1977).** Without a bar, a government grants an
amnesty whenever it pays ex post, so taxpayers expect it for sure (`q = 1`); with any concession `θ > 0` on a positive
tax, evading then costs strictly less than complying, however strict the enforcement. -/
theorem discretion_unravels {θ ρ t f : ℝ} (hθ : 0 < θ) (ht : 0 < t) : evadeCost 1 θ ρ t f < t := by
  unfold evadeCost
  have h1 : min (t * (1 - θ)) (ρ * (t + f)) ≤ t * (1 - θ) := min_le_left _ _
  have h2 : t * (1 - θ) < t := by nlinarith
  linarith

/-- **When a one-off amnesty pays (clean).** An amnesty raising `R` now, under a bar broken with chance `qb` at a cost
`F` in future compliance, gains in expectation exactly when `qb F < R`: only where the revenue is large and the bar
credible. -/
theorem oneOff_better_iff (R qb F : ℝ) : 0 < R - qb * F ↔ qb * F < R := by
  constructor <;> intro h <;> linarith

end RetroAmnesty

/-! ## 8. Rent taxes on capitalized holdings (Article X4's open item) -/

section Capitalized

/-- The price of a holding yielding the rent `ρ` in each of `N` periods, discounted at `i`, under the announced rent
tax path `τ` (period `t` taxed at `τ t`). -/
noncomputable def priceN (ρ i : ℝ) (τ : ℕ → ℝ) (N : ℕ) : ℝ := ∑ t ∈ range N, (1 - τ t) * ρ / (1 + i) ^ (t + 1)

/-- The present value of the rent tax revenue along the path `τ`. -/
noncomputable def revenuePV (ρ i : ℝ) (τ : ℕ → ℝ) (N : ℕ) : ℝ := ∑ t ∈ range N, τ t * ρ / (1 + i) ^ (t + 1)

/-- **The holder at the announcement bears every future payment (clean).** Announcing any rent tax path lowers the
price of an existing holding at once by the present value of all the tax it will ever pay. A phase-in path is a relief
to present holders that costs the revenue forgone, one for one. -/
theorem holder_loss_path (ρ i : ℝ) (τ : ℕ → ℝ) (N : ℕ) :
    priceN ρ i (fun _ => 0) N - priceN ρ i τ N = revenuePV ρ i τ N := by
  unfold priceN revenuePV
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- The price of a perpetual holding under a constant rent tax `τ`: `(1 - τ) ρ / i`. -/
noncomputable def price (ρ i τ : ℝ) : ℝ := (1 - τ) * ρ / i

/-- **The whole tax falls on the present holder (clean).** The price falls by `τ ρ / i`, the present value of the tax
on the rent for ever. -/
theorem holder_bears_all (ρ i τ : ℝ) : price ρ i 0 - price ρ i τ = τ * ρ / i := by
  unfold price; ring

/-- **A later buyer bears nothing (clean).** Buying at the taxed price, a later buyer earns the market return `i` on
what it paid. -/
theorem later_buyer_return {ρ i τ : ℝ} (hi : i ≠ 0) (hτ : τ ≠ 1) (hρ : ρ ≠ 0) : (1 - τ) * ρ / price ρ i τ = i := by
  unfold price
  have h1 : (1 - τ) ≠ 0 := sub_ne_zero.2 (Ne.symm hτ)
  field_simp

/-- **Deferral with interest is free in present value (clean).** A tax `x` due now, deferred `d` periods with interest
at `i`, is worth `x` today. -/
theorem deferral_neutral (x i : ℝ) (d : ℕ) (hi : 1 + i ≠ 0) : x * (1 + i) ^ d / (1 + i) ^ d = x := by
  field_simp

end Capitalized

/-! ## 9. The transition to the interest charge on deferred gains (Article X18's open item) -/

/-- **The interest charge from the reform date removes lock-in whatever the basis (clean).** At the reform date a
holder compares switching with keeping under the interest charge (`TaxBases.retroKeep`); the difference
`(1 - τ) V (r - rA)` does not depend on the basis, so gains accrued before the reform need neither a step-up nor
interest for the years before it. -/
theorem x18_transition_basis_free (V B B' rA r τ : ℝ) :
    TaxBases.switchVal V B r τ - TaxBases.retroKeep V B rA r τ =
      TaxBases.switchVal V B' r τ - TaxBases.retroKeep V B' rA r τ := by
  rw [TaxBases.retrospective_neutral, TaxBases.retrospective_neutral]

/-! ## 10. Models: every premise consistent with the axioms and G3, and needed

Every model is `Worlds.Space4.spaceC` (Lex.Worlds): four individuals and four equally likely states with one bad actor in
each, so G1–G3 hold (`Worlds.Space4.spaceC_badMinority`) and every axiom of `Lex.Axioms` holds for any welfare table.
States 0 and 1 are the states in which the reform comes (chance 1/2). -/

namespace Models

open Worlds.Space4

/-- Whether the reform comes in a state: in states 0 and 1. -/
def reform (s : Fin 4) : Prop := s.val < 2

/-- Whether the reform comes in a state is decided by the state's index. -/
instance (s : Fin 4) : Decidable (reform s) := inferInstanceAs (Decidable (s.val < 2))

/-- **The Kaplow model (insurable risk).** Being 0 is the holder (exposed project worth 16, or 8 after the reform;
alternative worth 13), being 1 the taxpayer. `true` is no relief: the holder takes the alternative (13 for sure). `false`
is relief at rate 1/2: the holder invests (worth 14 to it, insuring the rest), and the taxpayer pays 4 when the reform
comes. -/
noncomputable def wK (l : Bool) (s : Fin 4) (b : B4) : ℝ :=
  if b = 0 then (if l then 13 else 14) else if b = 1 then (if l then 0 else if reform s then -4 else 0) else 0

/-- The veil's sum in the Kaplow model, for any valuation. -/
theorem wK_value (φ : ℝ → ℝ) (l : Bool) :
    ∑ s : Fin 4, ∑ b : B4, φ (wK l s b) =
      if l then 4 * φ 13 + 12 * φ 0 else 4 * φ 14 + 2 * φ (-4) + 10 * φ 0 := by
  cases l <;> simp [wK, reform, Fin.sum_univ_four] <;> ring

/-- **The Kaplow premises are consistent with the axioms and G3, and relief is rejected.** No relief is superior to
relief (every chooser weakly, by `gain_loss`; the utilitarian strictly), so relief is not justified; no relief is
justified. -/
theorem kaplow_consistent :
    (spaceC Bool Set.univ wK fun _ _ => 2).Superior true false ∧
      ¬ (spaceC Bool Set.univ wK fun _ _ => 2).Justified false ∧
      (spaceC Bool Set.univ wK fun _ _ => 2).Justified true ∧
      BadMinority (spaceC Bool Set.univ wK fun _ _ => 2) := by
  have hsup : (spaceC Bool Set.univ wK fun _ _ => 2).Superior true false := by
    refine ⟨fun φ hφ => Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩, id, chooser_id,
      Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩
    · rw [spaceC_value hT, spaceC_value hT, wK_value, wK_value]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have key := gain_loss hφ (x := -4) (g := 4) (y := 14) (d := 1) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at key
      have h0 : φ (-4) ≤ φ 0 := hφ.1 (by norm_num)
      linarith
    · rw [spaceC_value hT, spaceC_value hT, wK_value, wK_value]
      norm_num
  refine ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    spaceC_badMinority⟩
  cases l'
  · exact superior_asymm hsup
  · exact superior_irrefl _

/-- **The sharing model (an unforeseeable loss).** The reform has come in every state; being 0 lost everything (0),
beings 1–3 gained (6 each). `true` shares the loss: relief 3 paid by the gainers, 1 each. `false` leaves it on the
loser. -/
noncomputable def wS (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then (if l then 3 else 0) else (if l then 5 else 6)

/-- The veil's sum in the sharing model. -/
theorem wS_value (φ : ℝ → ℝ) (l : Bool) :
    ∑ s : Fin 4, ∑ b : B4, φ (wS l s b) = if l then 4 * φ 3 + 12 * φ 5 else 4 * φ 0 + 12 * φ 6 := by
  cases l <;> simp [wS, Fin.sum_univ_four] <;> ring

/-- **Sharing is consistent, and leaving an unforeseeable loss on the loser is rejected.** Sharing is superior (every
chooser weakly, by `Contract.share_loss`; the chooser `min (·, 3)` strictly), so "no relief" is not justified, and sharing is. -/
theorem gains_consistent :
    (spaceC Bool Set.univ wS fun _ _ => 2).Superior true false ∧
      ¬ (spaceC Bool Set.univ wS fun _ _ => 2).Justified false ∧
      (spaceC Bool Set.univ wS fun _ _ => 2).Justified true := by
  have hsup : (spaceC Bool Set.univ wS fun _ _ => 2).Superior true false := by
    refine ⟨fun φ hφ => Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩, fun x => min x 3, chooser_min 3,
      Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩
    · rw [spaceC_value hT, spaceC_value hT, wS_value, wS_value]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have key := Contract.share_loss hφ (n := 3) (by norm_num) (wL := 0) (wG := 6) (x := 3) (by norm_num) (by norm_num)
      norm_num at key
      linarith
    · rw [spaceC_value hT, spaceC_value hT,
        show (∑ s : Fin 4, ∑ b : B4, min (wS false s b) 3) = _ from wS_value (fun x => min x 3) false,
        show (∑ s : Fin 4, ∑ b : B4, min (wS true s b) 3) = _ from wS_value (fun x => min x 3) true]
      norm_num
  refine ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  cases l'
  · exact superior_asymm hsup
  · exact superior_irrefl _

/-- **The uninsurable model (an anticipable loss).** Being 0 holds an uninsurable exposed position: 0 if the reform
comes, 8 otherwise; being 1 is a taxpayer with 8. `true` is no relief. `false` is relief at rate 1/2 paid by the
taxpayer when the reform comes, which, anticipated, costs the holder 1 in every state (Kaplow's deadweight): the holder
has 3 or 7, the taxpayer 4 or 8. -/
noncomputable def wU (l : Bool) (s : Fin 4) (b : B4) : ℝ :=
  if b = 0 then (if l then (if reform s then 0 else 8) else (if reform s then 3 else 7))
  else if b = 1 then (if l then 8 else if reform s then 4 else 8) else 0

/-- The veil's sum in the uninsurable model. -/
theorem wU_value (φ : ℝ → ℝ) (l : Bool) :
    ∑ s : Fin 4, ∑ b : B4, φ (wU l s b) =
      if l then 6 * φ 8 + 10 * φ 0 else 2 * φ 3 + 2 * φ 7 + 2 * φ 4 + 2 * φ 8 + 8 * φ 0 := by
  cases l <;> simp [wU, reform, Fin.sum_univ_four] <;> ring

/-- **INSURANCE is needed for Kaplow's result, and with anticipation the choosers split.** In the uninsurable model
both no relief and relief are justified: the utilitarian strictly prefers no relief (48 against 44), the chooser
`min (·, 3)` strictly prefers relief (24 against 18). -/
theorem uninsurable_split :
    (spaceC Bool Set.univ wU fun _ _ => 2).Justified true ∧
      (spaceC Bool Set.univ wU fun _ _ => 2).Justified false := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [spaceC_value hT, spaceC_value hT, wU_value, wU_value]
      norm_num
    · exact superior_irrefl _
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt (chooser_min 3) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [spaceC_value hT, spaceC_value hT,
        show (∑ s : Fin 4, ∑ b : B4, min (wU false s b) 3) = _ from wU_value (fun x => min x 3) false,
        show (∑ s : Fin 4, ∑ b : B4, min (wU true s b) 3) = _ from wU_value (fun x => min x 3) true]
      norm_num

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias jensen2 := Contract.jensen2
@[deprecated (since := "2026-12-11")] alias share_loss := Contract.share_loss

end Lex.Transitions
