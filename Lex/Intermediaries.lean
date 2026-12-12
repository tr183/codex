/-
Lex.Intermediaries: the liability of intermediaries (hosts, platforms, search, networks) for what their users publish;
the moderation of platforms and due process for their users; the allocation of radio spectrum and the
non-discrimination of traffic by networks (net neutrality).
Moved to the core: the veil's test (`higher_loss_not_justified`, `per_item_not_justified`) to
`Contract.Transfers.not_justified_of_loss` and `Contract.Transfers.not_justified_of_per_item` (deprecated aliases
here); the Mathews test it uses is `Courts.mathews_iff` (from Lex.Regulation).

Imports: Lex.Regulation (brings Lex.Administration, Lex.HumanRights, Lex.ThreeActors, Lex.Courts, Lex.Checks),
Lex.Antitrust (brings Lex.Employment, Lex.CostBenefit, Lex.Concentration, Lex.Speech, Lex.Torts),
Lex.Space (Barzel's race lemma and the Vickrey auction).
Cited, not imported: Lex.Cyberspace (hosting as tenancy, Y4), Lex.Utilities (access pricing: not re-derived),
Lex.IPII (copyright), Lex.Litigation, Lex.CriminalGeneral (the chill of vague rules).

Articles 004.91, 006.70, 006.71. "Every chooser" means every increasing concave valuation (Rawls and Harsanyi at once);
"given transfers" means under the core's `Contract.Transfers`. "Clean" means a statement about real numbers (with
premise I, self-interest, where an actor chooses), no veil.

WHAT IS DERIVED
1. Intermediary liability as an error-cost choice (004.91). One item a host carries is unlawful with chance `q`
   (harm `H` if it stays) and otherwise lawful (worth `v` to speaker and listeners). Per item:
   - immunity keeps everything: `immW = (1 − q) v − q H`; it under-removes wherever `q H > (1 − q) v`
     (`immunity_underremoves`);
   - strict liability: the host keeps the item only if its own share `α` of the lawful value covers the expected
     liability; with `α < 1` it removes items worth keeping (`collateral_censorship`, Hamdani's collateral
     censorship; the band is never empty, `collateral_band_nonempty`); with `α = 1` it would not
     (`strict_no_collateral`: the premise `α < 1` is needed). By premise I a self-interested host does so
     (`strict_host_removes`);
   - notice and takedown with counter-notice: the victim notifies an unlawful item with chance `ν`, a lawful item
     draws a wrong notice with chance `φ`, and its speaker restores it by counter-notice with chance `κ`; at the
     procedural cost `c`: `ntW = (1 − q) v (1 − φ (1 − κ)) − q H (1 − ν) − c` (`nt_sub_imm`). It beats immunity exactly
     when `(1 − q) v φ (1 − κ) + c < q H ν` (`nt_beats_immunity_iff`). Counter-notice prices the error: with `κ = 1`
     no lawful item stays down (`nt_full_counter`), and more counter-notice and fewer false notices only help
     (`nt_mono_counter`, `nt_anti_false`). Neither regime wins everywhere: the veil rejects immunity where notice is
     worth its cost (`immunity_not_justified`) and notice where it is not (`nt_not_justified`), and strict liability
     in the collateral band (`strict_not_justified`); every chooser, given transfers.
   - general monitoring: scanning every item (cost `m`, detection `d`, false positives `f`) is worth it exactly when
     `m + (1 − q) v f < q H d` (`monitoring_worth_iff`), and never where the unlawful share is so rare that
     `q H d ≤ m` (`monitoring_not_worth_of_rare`): no general duty to monitor.
   - the gatekeeper (Kraakman): the primary actor is deterred exactly when `g ≤ π min(S, A)` (identification chance
     `π`, sanction `S`, assets `A`); an anonymous actor (`π = 0`, `anonymous_undeterred`) or a judgment-proof one
     (`A < g`, `judgmentProof_undeterred`) is not, and disclosing identity to a court restores deterrence
     (`disclosure_deters`). Intermediary liability is therefore owed only where the primary actor cannot be reached.
   - one rule whatever the label: the comparison depends only on `q, H, v, ν, φ, κ, c`, so treating copyright and torts
     differently on the same numbers can only lose (`one_rule_for_all_labels`).
2. Platform moderation (006.70). A user removed from a platform loses `vOn − vOut` (`removalLoss`); with a rival
   within switching cost `s` the loss is at most `s` (`removal_loss_le_switch`), and interoperability lowers it
   (`interop_lowers_loss`). Due process (notice, reasons, appeal) is the Mathews test on that loss
   (`appeal_owed_iff`, from `Courts.mathews_iff`): owed a fortiori by larger platforms (`appeal_owed_mono`), not
   owed by a platform with close rivals where it costs more than it saves (`appeal_not_owed_of_competition`). In the
   contract it is superior where worth its cost (`appeal_superior`, every chooser weakly, the utilitarian strictly;
   consistent with G3: `Models.appeal_model`), and in the band the choosers split (`Models.appeal_band`). Reasons
   raise the value of the appeal (`reasons_raise_appeal`); an appeal to a body independent of the platform's
   controller catches strictly more than an internal one (`independent_appeal_better`, Art. 25's `p (1 − p)` term).
   Must-carry against freedom to moderate: must-carry costs the users `u` (content they do not want), freedom to
   moderate costs the removed speaker `L`, interoperability costs `k + sI`. Must-carry is rejected wherever
   competition holds the loss below `u` (`mustcarry_rejected_of_competition`) or interoperability costs less
   (`interop_beats_mustcarry`: where `s + k < u`); the veil rejects must-carry then (`mustcarry_not_justified`), and rejects the
   platform's unchecked freedom where the removed speaker's loss exceeds the users' cost and nothing cheaper is
   feasible (`moderation_not_justified`). A choice of feed never hurts its user (`choice_of_feed`, strictly
   `choice_of_feed_strict`).
3. Spectrum (006.71). Values `v i` of the bidders: a lottery's expected value is their mean, at most the highest value
   (`lottery_le_max`), strictly below it unless all values are equal (`lottery_lt_max`); the second-price auction
   gives the band to the highest value (`Space.vickrey_truthful`, cited). With resale the lottery's loss is
   `min (vmax − vw) t` (`resale_loss_nonneg`), nil only where resale is free (`resale_loss_zero_of_free`: Coase):
   the auction is needed because resale costs. The veil rejects the lottery or a beauty contest where the auction,
   at its cost, loses less (`lottery_not_justified`). Unlicensed commons: `n` users congest each other at `γ n (n − 1)`;
   the commons beats an exclusive licence costing `K` exactly when `γ n (n − 1) < K` (`commons_better_iff`), so for
   light use (`commons_of_light_use`) and not for heavy use (`licence_eventually`).
4. Net neutrality (006.71). Priority helps where delay matters unequally: serving the more delay-sensitive flow first
   saves `(c₁ − c₂)/2` against first-come service (`priority_saves`, strictly `priority_strict`; needed: nothing
   where `c₁ = c₂`, `priority_needed`). But a network selling priority earns more the worse its basic service
   (`degrade_pays`) while every other user loses (`degrade_harms`): a quality floor on the basic service caps the
   price (`floor_caps_price`). A network integrated with a content seller gains from blocking the rival whenever its
   subscribers are locked in (`block_pays_of_lockin`), not where they can leave and the subscription is worth more
   (`no_block_of_competition`); for the content side every subscriber is locked in (the terminating bottleneck). In
   the contract: blocking is not justified where non-discrimination costs less than the users' loss
   (`blocking_not_justified`); a ban on all priority is not justified where priority with a floor costs less than the
   saving (`priority_ban_not_justified`); priority without a floor is not justified where degradation costs more
   (`priority_without_floor_not_justified`).

PREMISES, EACH CONSISTENT AND NEEDED
- Transfers (`Contract.Transfers`, with `Contract.Surplus`): consistent in every model of §5
  (`CostBenefit.Models.allocC`, transfers within `{0, 1}`, G3); needed as in `Utilities.Models.ramsey_needs_transfers`
  (cited: without transfers the choosers split over a surplus gain that leaves the worse-off behind).
- The host's share `α < 1` of the value it carries: consistent (`collateral_band_nonempty`), needed
  (`strict_no_collateral`).
- Notice worth its cost: consistent (`Models.immunity_consistent`), needed (`Models.nt_needed`: at a high procedural
  cost notice is itself rejected).
- Delay sensitivities that differ: needed (`priority_needed`); consistent (`priority_strict`, `Models.priority_model`).
- Lock-in of subscribers: needed (`no_block_of_competition`); consistent (`block_pays_of_lockin`).
- The users' cost of carrying `u` against the removed speaker's loss: both sides occur (`Models.mustcarry_model`,
  `Models.moderation_model`).
- G3 holds in every contract model (`CostBenefit.Models.econS_badMinority`, `ThreeActors.Courts3.court_badMinority`).

NOT DERIVABLE, AND THE RANK (no rule is added above the veil)
- The numbers: the notice form, the time to act on a notice, the counter-notice period, the threshold of reach at
  which a platform owes an independent appeal, the quality floor of basic access, the spectrum bands left unlicensed.
  DEFAULTs below the veil, set by the legislature or the regulator on evidence.
- Which content is unlawful is not this module's question (Lex.Speech: only direct harm; Lex.IPII; Lex.TortsII).
- In the band where an appeal lowers errors but costs more than it saves, the choosers split (`Models.appeal_band`).
  DEFAULT: the Mathews test (utilitarian), except that the removal of a being that lives on the platform (a hosted
  cyber being) is an end of hosting under Lex.Cyberspace Y4 (notice no shorter than the time it needs to move).

CHOICES MADE:
IM1 notice and takedown with counter-notice as the one regime for hosts, whatever the label of the law; IM2 no
general duty to monitor, except a duty to keep down content a court has found unlawful; IM3 disclosure of a user's
identity on a court's order before any liability of the host; IM4 platforms moderate by published terms, with
reasons and an internal appeal, and an independent appeal for platforms whose removals cost users more than a
threshold; IM5 no must-carry where competition or interoperability is feasible, must-carry by a court's order only as
the last resort; IM6 a choice of feed; IM7 spectrum by auction with tradable flexible-use licences, unlicensed bands
where congestion is light; IM8 no blocking, throttling or discrimination of lawful traffic by source, destination or
ownership; priority classes open to all on equal terms, with a published floor on basic access; IM9 charges to
content providers for reaching subscribers are access prices under Lex.Utilities.
-/
import Lex.Regulation
import Lex.Antitrust
import Lex.Space

open Finset Filter

namespace Lex.Intermediaries

/-! ## 0. The veil's test -/

/-! The veil's test of this module, the surplus step given transfers in its loss and per-item forms
(`higher_loss_not_justified`, `per_item_not_justified`), moved to the core:
`Contract.Transfers.not_justified_of_loss` and `Contract.Transfers.not_justified_of_per_item`, beside
`Contract.Transfers.not_justified_of_surplus`. Every veil verdict of this module has this form. -/

/-! ## 1. Intermediary liability (004.91) -/

section Liability

/-- **Welfare per item under immunity.** The host carries every item. An item is unlawful with chance `q` and then
does the harm `H`; otherwise it is lawful and worth `v` to its speaker and listeners. An unlawful item's value to its
speaker is not counted (malice, or a gain the law does not entitle). -/
def immW (q v H : ℝ) : ℝ := (1 - q) * v - q * H

/-- **Welfare per item under notice and takedown with counter-notice.** The host is immune until notified. A victim
notifies an unlawful item with chance `ν`; a lawful item draws a wrong notice with chance `φ`. On notice the host
removes the item; the speaker of a lawful item restores it by counter-notice with chance `κ`, after which the host is
immune and the dispute lies between notifier and speaker. The procedure costs `c` per item. -/
def ntW (q v H ν φ κ c : ℝ) : ℝ := (1 - q) * v * (1 - φ * (1 - κ)) - q * H * (1 - ν) - c

/-- **Welfare per item under strict liability.** The host answers for every unlawful item it carries. It keeps the item
only where its own share `α` of the lawful value covers the expected liability `q H`; otherwise it removes it and the
item is worth nothing to anyone. -/
noncomputable def strictW (α q v H : ℝ) : ℝ := if q * H ≤ α * ((1 - q) * v) then immW q v H else 0

/-- **Welfare per item under a duty of general monitoring.** Each item is scanned at the cost `m`; an unlawful item is
caught with chance `d`, a lawful item wrongly removed with chance `f`. -/
def monW (q v H d f m : ℝ) : ℝ := (1 - q) * v * (1 - f) - q * H * (1 - d) - m

/-- **What notice adds to immunity** (clean): the harm it removes, `q H ν`, less the lawful value wrongly kept down,
`(1 − q) v φ (1 − κ)`, less its cost `c`. -/
theorem nt_sub_imm (q v H ν φ κ c : ℝ) :
    ntW q v H ν φ κ c - immW q v H = q * H * ν - (1 - q) * v * φ * (1 - κ) - c := by
  unfold ntW immW; ring

/-- **Notice and takedown beats immunity exactly when the harm it removes exceeds the lawful speech it wrongly removes
plus its cost** (004.91; clean): `(1 − q) v φ (1 − κ) + c < q H ν`. -/
theorem nt_beats_immunity_iff (q v H ν φ κ c : ℝ) :
    immW q v H < ntW q v H ν φ κ c ↔ (1 - q) * v * φ * (1 - κ) + c < q * H * ν := by
  have h := nt_sub_imm q v H ν φ κ c
  constructor <;> intro h' <;> linarith

/-- **Counter-notice prices the error** (clean): where every wrongly removed lawful item is restored (`κ = 1`), notice
and takedown loses no lawful speech; it costs only the unlawful items nobody notifies and the procedure. -/
theorem nt_full_counter (q v H ν φ c : ℝ) : ntW q v H ν φ 1 c = (1 - q) * v - q * H * (1 - ν) - c := by
  unfold ntW; ring

/-- **More counter-notice never hurts** (clean): where lawful speech has value (`0 ≤ (1 − q) v φ`), restoring more of
it raises welfare. -/
theorem nt_mono_counter {q v H ν φ κ κ' c : ℝ} (h0 : 0 ≤ (1 - q) * v * φ) (hκ : κ ≤ κ') :
    ntW q v H ν φ κ c ≤ ntW q v H ν φ κ' c := by
  have e : ntW q v H ν φ κ' c - ntW q v H ν φ κ c = (1 - q) * v * φ * (κ' - κ) := by unfold ntW; ring
  nlinarith [mul_nonneg h0 (sub_nonneg.2 hκ)]

/-- **False notices cost lawful speech** (clean): where a removed item is not always restored (`κ ≤ 1`) and lawful
speech has value, fewer wrong notices raise welfare. Hence liability for knowingly false notices. -/
theorem nt_anti_false {q v H ν φ φ' κ c : ℝ} (h0 : 0 ≤ (1 - q) * v) (hκ : κ ≤ 1) (hφ : φ ≤ φ') :
    ntW q v H ν φ' κ c ≤ ntW q v H ν φ κ c := by
  have e : ntW q v H ν φ κ c - ntW q v H ν φ' κ c = (1 - q) * v * ((φ' - φ) * (1 - κ)) := by unfold ntW; ring
  have : 0 ≤ (φ' - φ) * (1 - κ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg h0 this]

/-- **Immunity under-removes** (clean): where an item's expected harm exceeds its expected lawful value, carrying it
loses welfare, and immunity carries it. -/
theorem immunity_underremoves {q v H : ℝ} (h : (1 - q) * v < q * H) : immW q v H < 0 := by
  unfold immW; linarith

/-- **Strict liability removes where the host's share does not cover the liability** (clean). -/
theorem strict_removes {α q v H : ℝ} (h : α * ((1 - q) * v) < q * H) : strictW α q v H = 0 := by
  unfold strictW; simp only [not_le.2 h, ↓reduceIte]

/-- **Collateral censorship** (004.91; clean; Hamdani 2002). Where the host's share of an item's lawful value is below
the expected liability, but the item is worth more than the harm it may do, strict liability removes an item that
is worth keeping: welfare falls from `immW > 0` to `0`. The host bears the liability but not the speech's value. -/
theorem collateral_censorship {α q v H : ℝ} (h1 : α * ((1 - q) * v) < q * H) (h2 : q * H < (1 - q) * v) :
    strictW α q v H < immW q v H := by
  rw [strict_removes h1]; unfold immW; linarith

/-- **The collateral band is never empty** (clean): whenever the host keeps only part of the value it carries
(`0 ≤ α < 1`), items are unlawful with some chance (`q > 0`) and lawful items have value (`(1 − q) v > 0`), some harm
`H` puts the item in the band where strict liability removes what is worth keeping. -/
theorem collateral_band_nonempty {α q v : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hq : 0 < q) (hv : 0 < (1 - q) * v) :
    ∃ H, α * ((1 - q) * v) < q * H ∧ q * H < (1 - q) * v := by
  have e : q * ((1 + α) * ((1 - q) * v) / (2 * q)) = (1 + α) * ((1 - q) * v) / 2 := by
    field_simp
  refine ⟨(1 + α) * ((1 - q) * v) / (2 * q), ?_, ?_⟩
  · rw [e]; nlinarith
  · rw [e]; nlinarith

/-- **The premise `α < 1` is needed** (clean): a host that kept the whole value it carries (`α = 1`) would remove
exactly the items not worth keeping. Strict liability then gives the better of carrying and removing, and causes no
collateral censorship. -/
theorem strict_no_collateral (q v H : ℝ) :
    (strictW 1 q v H = immW q v H ∧ 0 ≤ immW q v H) ∨ (strictW 1 q v H = 0 ∧ immW q v H < 0) := by
  unfold strictW immW
  by_cases h : q * H ≤ 1 * ((1 - q) * v)
  · left; simp only [h, ↓reduceIte]; exact ⟨trivial, by linarith⟩
  · right; simp only [h, ↓reduceIte]; exact ⟨trivial, by linarith⟩

variable {W : World} {C : Contract W}

/-- **A self-interested host removes under strict liability** (premise I; the core's `Contract.act_ne_of_lt`). Where
carrying an item pays the host less than removing it (`κ > 0`: the expected liability exceeds its share of the item's
value), a selfish host does not carry it, whatever the item is worth to its speaker and listeners. -/
theorem strict_host_removes {l : C.Law} {s : C.State} {o : W.Being} (ho : W.actor o) (hs : C.selfish s o)
    {carry remove : C.Action} {κ : ℝ} (hκ : 0 < κ)
    (h : C.payoffIf l s o remove = C.payoffIf l s o carry + κ) : C.act l s o ≠ carry :=
  Contract.act_ne_of_lt ho hs (a' := remove) (by linarith)

/-- **General monitoring is worth it exactly when the harm it catches exceeds its cost and the lawful speech it wrongly
removes** (004.91; clean): `m + (1 − q) v f < q H d`. -/
theorem monitoring_worth_iff (q v H d f m : ℝ) :
    immW q v H < monW q v H d f m ↔ m + (1 - q) * v * f < q * H * d := by
  have e : monW q v H d f m - immW q v H = q * H * d - (1 - q) * v * f - m := by unfold monW immW; ring
  constructor <;> intro h <;> linarith

/-- **No general duty to monitor where unlawful items are rare** (004.91; clean): where the harm monitoring would catch,
`q H d`, is no more than the cost of scanning an item, monitoring loses, whatever its precision. -/
theorem monitoring_not_worth_of_rare {q v H d f m : ℝ} (hr : q * H * d ≤ m) (hf : 0 ≤ (1 - q) * v * f) :
    monW q v H d f m ≤ immW q v H := by
  have e : monW q v H d f m - immW q v H = q * H * d - (1 - q) * v * f - m := by unfold monW immW; ring
  linarith

/-- **Monitoring for content a court has already found unlawful** (clean): where the item matched is unlawful for
certain (`q = 1`), monitoring is worth it exactly when its cost is below the harm it catches. -/
theorem monitoring_of_known (v H d f m : ℝ) : immW 1 v H < monW 1 v H d f m ↔ m < H * d := by
  rw [monitoring_worth_iff]; constructor <;> intro h <;> nlinarith

/-- **The primary actor is deterred** (Becker): its gain `g` from the unlawful item is at most the expected sanction,
the chance `π` that it is identified times the sanction `S` it can actually be made to pay (at most its assets `A`). -/
def Deters (g π S A : ℝ) : Prop := g ≤ π * min S A

/-- **An anonymous actor is not deterred** (clean): with no chance of identification, any positive gain is taken. -/
theorem anonymous_undeterred {g S A : ℝ} (hg : 0 < g) : ¬ Deters g 0 S A := by
  unfold Deters; simp; linarith

/-- **A judgment-proof actor is not deterred** (clean; `Torts.judgmentProof_more_risk` in a one-act form): with assets
below its gain, no sanction it can pay deters it. -/
theorem judgmentProof_undeterred {g π S A : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hA0 : 0 ≤ A) (hA : A < g) :
    ¬ Deters g π S A := by
  unfold Deters
  have h1 : min S A ≤ A := min_le_right _ _
  intro h
  rcases le_total 0 (min S A) with h0 | h0
  · nlinarith [mul_le_mul_of_nonneg_left h1 hπ0, mul_le_of_le_one_left hA0 hπ1]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hπ0 h0]

/-- **Disclosure of identity restores deterrence** (clean): where a court's order makes the actor identifiable
(`π = 1`) and its sanction and assets each cover its gain, it is deterred; then the host's liability adds nothing but
collateral censorship (Kraakman 1986: the gatekeeper is for actors who cannot be reached). -/
theorem disclosure_deters {g S A : ℝ} (hS : g ≤ S) (hA : g ≤ A) : Deters g 1 S A := by
  unfold Deters; rw [one_mul]; exact le_min hS hA

/-- **One rule whatever the label** (clean). The comparison of regimes uses only the numbers `q, H, v, ν, φ, κ, c`, not
whether the law broken is copyright, defamation or another tort. Giving two classes with the same numbers different
regimes (welfare `a` and `b`) is never better than giving both the better one. -/
theorem one_rule_for_all_labels (a b : ℝ) : a + b ≤ 2 * max a b := by
  have := le_max_left a b; have := le_max_right a b; linarith

/-- **Immunity is not justified where notice is worth its cost** (004.91; every chooser, given transfers). Over `n`
items, the law of immunity (worth `x + n immW`) is beaten by notice and takedown (worth `x + n ntW`) wherever
`(1 − q) v φ (1 − κ) + c < q H ν`. Full immunity for hosts is not the veil's. -/
theorem immunity_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lI lN : C.Law}
    {x n q v H ν φ κ c : ℝ} (hT : Contract.Transfers C G) (hN : lN ∈ C.feasible)
    (hI : Contract.Surplus C G k0 lI (x + n * immW q v H))
    (hNS : Contract.Surplus C G k0 lN (x + n * ntW q v H ν φ κ c))
    (hout : ∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lN s b) (hn : 0 < n)
    (hlt : (1 - q) * v * φ * (1 - κ) + c < q * H * ν) : ¬ C.Justified lI :=
  Contract.Transfers.not_justified_of_per_item hT hN hI hNS hout hn ((nt_beats_immunity_iff _ _ _ _ _ _ _).2 hlt)

/-- **Notice and takedown is not justified where it costs more than it removes** (004.91; every chooser, given
transfers): the converse, so neither regime is the veil's everywhere. -/
theorem nt_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lI lN : C.Law}
    {x n q v H ν φ κ c : ℝ} (hT : Contract.Transfers C G) (hI : lI ∈ C.feasible)
    (hNS : Contract.Surplus C G k0 lN (x + n * ntW q v H ν φ κ c))
    (hIS : Contract.Surplus C G k0 lI (x + n * immW q v H))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lI s b) (hn : 0 < n)
    (hlt : q * H * ν < (1 - q) * v * φ * (1 - κ) + c) : ¬ C.Justified lN := by
  refine Contract.Transfers.not_justified_of_per_item hT hI hNS hIS hout hn ?_
  have h := nt_sub_imm q v H ν φ κ c
  linarith

/-- **Strict liability is not justified in the collateral band** (004.91; every chooser, given transfers): where the
host's share is below the expected liability and the item is worth more than its expected harm, the law of strict
liability is beaten by any feasible law that carries the item (immunity, or notice where nobody notifies). -/
theorem strict_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lS lI : C.Law}
    {x n α q v H : ℝ} (hT : Contract.Transfers C G) (hI : lI ∈ C.feasible)
    (hSS : Contract.Surplus C G k0 lS (x + n * strictW α q v H))
    (hIS : Contract.Surplus C G k0 lI (x + n * immW q v H))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lI s b) (hn : 0 < n)
    (h1 : α * ((1 - q) * v) < q * H) (h2 : q * H < (1 - q) * v) : ¬ C.Justified lS :=
  Contract.Transfers.not_justified_of_per_item hT hI hSS hIS hout hn (collateral_censorship h1 h2)

end Liability

/-! ## 2. Platform moderation (006.70) -/

section Moderation

/-- **What a removal costs the removed user**: its reach on the platform less the reach it can find elsewhere. -/
def removalLoss (vOn vOut : ℝ) : ℝ := vOn - vOut

/-- **With a rival within the switching cost, a removal costs at most that cost** (clean): where the user can reach
its audience elsewhere at a loss of at most `s`, the removal costs it at most `s`. -/
theorem removal_loss_le_switch {vOn vOut s : ℝ} (h : vOn - s ≤ vOut) : removalLoss vOn vOut ≤ s := by
  unfold removalLoss; linarith

/-- **Interoperability lowers what a removal costs** (clean; `Antitrust.staysOnA_interop_iff`,
`Antitrust.portability_iff`): reaching the same audience from a rival platform raises the outside reach. -/
theorem interop_lowers_loss {vOn vOut vOut' : ℝ} (h : vOut ≤ vOut') :
    removalLoss vOn vOut' ≤ removalLoss vOn vOut := by
  unfold removalLoss; linarith

/-- **Due process for a removal is the Mathews test on its loss** (006.70; clean; `Courts.mathews_iff`). Notice,
reasons and an appeal that take the rate of wrong removals from `e₀` to `e₁` at the cost `h` are worth it exactly
when `h < (e₀ − e₁) (vOn − vOut)`. -/
theorem appeal_owed_iff (e₀ e₁ vOn vOut h : ℝ) :
    Courts.mathewsLoss e₁ (removalLoss vOn vOut) h < Courts.mathewsLoss e₀ (removalLoss vOn vOut) 0 ↔
      h < (e₀ - e₁) * removalLoss vOn vOut :=
  Courts.mathews_iff e₀ e₁ _ h

/-- **The larger the platform, the more process it owes** (clean; `Courts.mathews_mono_stake`): an appeal owed
where a removal costs `L` is owed wherever it costs more (a platform with fewer rivals, more lock-in). -/
theorem appeal_owed_mono {e₀ e₁ L L' h : ℝ} (he : e₁ ≤ e₀) (hL : L ≤ L') (hh : h < (e₀ - e₁) * L) :
    h < (e₀ - e₁) * L' :=
  Courts.mathews_mono_stake he hL hh

/-- **A platform with close rivals owes no costly appeal** (clean): where a removal costs at most the switching cost
`s`, and the appeal costs at least what it would save at that loss, it is not owed. -/
theorem appeal_not_owed_of_competition {e₀ e₁ L s h : ℝ} (he : e₁ ≤ e₀) (hL : L ≤ s) (hh : (e₀ - e₁) * s ≤ h) :
    ¬ h < (e₀ - e₁) * L := by
  have := mul_le_mul_of_nonneg_left hL (sub_nonneg.2 he)
  intro h'; linarith

/-- **Reasons raise the value of the appeal** (006.70; clean; `Regulation.record_raises_review`): an appeal body that
cannot see why content was removed catches no wrong removal; given the platform's statement of reasons and its
published terms it catches the share `r > 0`. -/
theorem reasons_raise_appeal {e r e' : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) (hr : 0 < r) :
    Courts.drop (Courts.errAfter e 0 e') 0 < Courts.drop (Courts.errAfter e r e') 0 :=
  Regulation.record_raises_review he0 he1 hr

/-- **An appeal independent of the platform catches strictly more than an internal one** (006.70; clean;
`Regulation.indep_lt_same`). A platform may remove in its own interest (a critic, a rival seller) with chance `p`:
an internal appeal under the same control is bad whenever the platform is and catches only honest errors; an
independent body leaves strictly fewer wrong removals, by `p (1 − p) r (1 − ε)`. -/
theorem independent_appeal_better {p ε r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hε : ε < 1) :
    Regulation.indepRate p ε r < Regulation.sameRate p ε r :=
  Regulation.indep_lt_same hp0 hp1 hr hε

variable {W : World} {C : Contract W}

/-- **Due process for users is superior where it is worth its cost** (006.70; every chooser weakly, the utilitarian
strictly; `Regulation.hearing_superior`). Read `Courts.Reform C l l'` as the move to a law under which a platform
removing content or a user gives notice and reasons and hears an appeal: the users it may wrongly remove face the
rate `e₀` without and `e₁` with, on the loss `case`; the cost falls on payers no worse off (the platform, its
owners). -/
theorem appeal_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ e₁ : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = e₀ * case b ∧ Courts.mass C R.wrong' b = e₁ * case b)
    (he : e₁ ≤ e₀) (hlt : R.burden < (e₀ - e₁) * R.stake case) : C.Superior l' l :=
  Regulation.hearing_superior R hp hc h he hlt

/-- **Must-carry is rejected where competition holds the removal's cost below the users' cost of carrying** (006.70;
clean). Must-carry costs the platform's users `u` (content they do not want, on a service they chose for its
moderation); freedom to moderate costs the removed speaker at most the switching cost `s`. -/
theorem mustcarry_rejected_of_competition {L s u : ℝ} (hL : L ≤ s) (hs : s < u) : L < u := by linarith

/-- **Interoperability beats must-carry where it costs less** (006.70; clean): reaching the audience from an
interoperable rival leaves the speaker a residual loss `sI`, at most the switching cost `s` between interoperable
platforms, at the cost `k`; must-carry costs the users `u`. Where `s + k < u`, interoperability loses less. -/
theorem interop_beats_mustcarry {sI s k u : ℝ} (hs : sI ≤ s) (h : s + k < u) : sI + k < u := by linarith

/-- **Must-carry is not justified where freedom to moderate, or interoperability, loses less** (006.70; every chooser,
given transfers). Against the intuitive absolute of a duty to carry every lawful item. -/
theorem mustcarry_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lMC lF : C.Law}
    {x u L : ℝ} (hT : Contract.Transfers C G) (hF : lF ∈ C.feasible)
    (hMC : Contract.Surplus C G k0 lMC (x - u)) (hFS : Contract.Surplus C G k0 lF (x - L))
    (hout : ∀ s b, b ∉ G → C.welfare lMC s b ≤ C.welfare lF s b) (hlt : L < u) : ¬ C.Justified lMC :=
  Contract.Transfers.not_justified_of_loss hT hF hMC hFS hout hlt

/-- **Unchecked freedom to moderate is not justified where the removed speaker loses more than carrying costs and
nothing cheaper is feasible** (006.70; every chooser, given transfers). Against the intuitive absolute of a platform's
unlimited right to remove: a dominant platform without interoperable rivals may be ordered to carry. -/
theorem moderation_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lF lMC : C.Law}
    {x u L : ℝ} (hT : Contract.Transfers C G) (hMCf : lMC ∈ C.feasible)
    (hFS : Contract.Surplus C G k0 lF (x - L)) (hMC : Contract.Surplus C G k0 lMC (x - u))
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lMC s b) (hlt : u < L) : ¬ C.Justified lF :=
  Contract.Transfers.not_justified_of_loss hT hMCf hFS hMC hout hlt

/-- **A choice of feed never hurts its user** (006.70; clean). A user offered a second ranking of its feed (one not
based on profiling) besides the platform's own takes the better: at least what the platform's own gives it. -/
theorem choice_of_feed (a b : ℝ) : a ≤ max a b := le_max_left a b

/-- **Strictly, for a user who prefers the alternative** (clean). -/
theorem choice_of_feed_strict {a b : ℝ} (h : a < b) : a < max a b := lt_of_lt_of_le h (le_max_right a b)

end Moderation

/-! ## 3. Spectrum (006.71) -/

section Spectrum

/-- **A lottery's expected value is at most the highest value** (006.71; clean). Each bidder `i ∈ s` values the band
at `v i`; a fair lottery gives it to each with chance `1/|s|`. -/
theorem lottery_le_max {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (v : ι → ℝ) :
    (∑ i ∈ s, v i) / s.card ≤ s.sup' hs v := by
  have h := Finset.sum_le_card_nsmul s v (s.sup' hs v) (fun i hi => Finset.le_sup' v hi)
  rw [nsmul_eq_mul] at h
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [div_le_iff₀ hc]; linarith

/-- **Strictly, unless all values are equal** (006.71; clean): where some bidder values the band below the highest,
the lottery loses value against the auction, which gives the band to the highest value (`Space.vickrey_truthful`). -/
theorem lottery_lt_max {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (v : ι → ℝ)
    (h : ∃ i ∈ s, v i < s.sup' hs v) : (∑ i ∈ s, v i) / s.card < s.sup' hs v := by
  have hlt : ∑ i ∈ s, v i < ∑ _i ∈ s, s.sup' hs v :=
    Finset.sum_lt_sum (fun i hi => Finset.le_sup' v hi) h
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [div_lt_iff₀ hc]; linarith

/-- **The loss of a lottery with resale**: the band is resold to the highest value `vmax` where the gain exceeds the
cost of resale `t`; otherwise the winner's lower value `vw` stays. -/
noncomputable def resaleLoss (vmax vw t : ℝ) : ℝ := min (vmax - vw) t

/-- **Resale never fully repairs an assignment where it costs** (clean): the loss is nonnegative. -/
theorem resale_loss_nonneg {vmax vw t : ℝ} (hv : vw ≤ vmax) (ht : 0 ≤ t) : 0 ≤ resaleLoss vmax vw t :=
  le_min (by linarith) ht

/-- **Coase: with free resale the first assignment does not matter for who ends up using the band** (clean); it is
needed that resale costs (`t > 0`) for the method of assignment to matter. -/
theorem resale_loss_zero_of_free {vmax vw : ℝ} (hv : vw ≤ vmax) : resaleLoss vmax vw 0 = 0 :=
  min_eq_right (by linarith)

/-- **Strictly, where resale costs and the winner is not the highest value** (clean). -/
theorem resale_loss_pos {vmax vw t : ℝ} (hv : vw < vmax) (ht : 0 < t) : 0 < resaleLoss vmax vw t :=
  lt_min (by linarith) ht

/-- **Congestion of an unlicensed band**: each of `n` users imposes `γ` on each other user. -/
def congestion (γ : ℝ) (n : ℕ) : ℝ := γ * n * (n - 1)

/-- **The commons beats an exclusive licence exactly when congestion costs less than the licence** (006.71; clean;
Market-failures M13): with each user's benefit `b`, the commons yields `n b − γ n (n − 1)`, the licence (which manages
congestion at the cost `K`) `n b − K`. -/
theorem commons_better_iff (b γ K : ℝ) (n : ℕ) :
    (n : ℝ) * b - K < n * b - congestion γ n ↔ congestion γ n < K := by
  constructor <;> intro h <;> linarith

/-- **Light use: a band with at most one user at a time does not congest** (clean): the commons wins against any
licence that costs something. -/
theorem commons_of_light_use {γ K : ℝ} {n : ℕ} (hn : n ≤ 1) (hK : 0 < K) : congestion γ n < K := by
  unfold congestion
  interval_cases n <;> simp <;> linarith

/-- **Heavy use: with enough users the licence wins** (clean): wherever users congest each other (`γ > 0`), for every
licence cost `K ≥ 0` there is a number of users beyond which congestion costs more. -/
theorem licence_eventually {γ K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K < congestion γ n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (K / γ + 1)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hKγ : K / γ * γ = K := div_mul_cancel₀ K hγ.ne'
  have h0 : 0 ≤ K / γ := div_nonneg hK hγ.le
  have h1 : K / γ < (n : ℝ) - 1 := by linarith
  unfold congestion
  have h2 : (n : ℝ) - 1 ≤ n * (n - 1) := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left h1 hγ, mul_le_mul_of_nonneg_left h2 hγ.le]

variable {W : World} {C : Contract W}

/-- **A lottery or beauty contest is not justified where the auction loses less** (006.71; every chooser, given
transfers): the band's value under the lottery is the bidders' mean (`lottery_lt_max`), less any resale loss; under
the auction it is the highest value less the auction's cost `e`. Where `e` is below the gap, the lottery is not the
veil's. -/
theorem lottery_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lL lA : C.Law}
    {x mean vmax e : ℝ} (hT : Contract.Transfers C G) (hA : lA ∈ C.feasible)
    (hLS : Contract.Surplus C G k0 lL (x + mean)) (hAS : Contract.Surplus C G k0 lA (x + (vmax - e)))
    (hout : ∀ s b, b ∉ G → C.welfare lL s b ≤ C.welfare lA s b) (hlt : e < vmax - mean) : ¬ C.Justified lL :=
  Contract.Transfers.not_justified_of_surplus hT hA hLS hAS hout (by linarith)

end Spectrum

/-! ## 4. Net neutrality (006.71) -/

section Neutrality

/-- **The delay cost of first-come service**: two flows contend for two slots, with costs `c₁` and `c₂` per slot of
delay; first-come service puts each first with chance one half. -/
noncomputable def fifoCost (c₁ c₂ : ℝ) : ℝ := (c₁ + 2 * c₂) / 2 + (c₂ + 2 * c₁) / 2

/-- **The delay cost with priority** for the first flow. -/
def prioCost (c₁ c₂ : ℝ) : ℝ := c₁ + 2 * c₂

/-- **What priority saves** (006.71; clean): `(c₁ − c₂)/2`. -/
theorem priority_saves (c₁ c₂ : ℝ) : fifoCost c₁ c₂ - prioCost c₁ c₂ = (c₁ - c₂) / 2 := by
  unfold fifoCost prioCost; ring

/-- **Priority to the more delay-sensitive flow lowers the cost of delay** (006.71; clean; the `cμ` rule). A ban on all
priority ("every packet alike") wastes this wherever sensitivities differ. -/
theorem priority_strict {c₁ c₂ : ℝ} (h : c₂ < c₁) : prioCost c₁ c₂ < fifoCost c₁ c₂ := by
  have := priority_saves c₁ c₂; linarith

/-- **The premise is needed** (clean): with equal sensitivities priority saves nothing. -/
theorem priority_needed (c : ℝ) : prioCost c c = fifoCost c c := by
  unfold fifoCost prioCost; ring

/-- **The most a provider with delay cost `c` pays for priority**: the delay it avoids, from the basic service's `d₀`
to the priority class's `d₁`. -/
def prioPrice (c d₀ d₁ : ℝ) : ℝ := c * (d₀ - d₁)

/-- **A network selling priority earns more the worse its basic service** (006.71; clean, premise I): degrading the
basic service raises the price of priority. -/
theorem degrade_pays {c d₀ d₀' d₁ : ℝ} (hc : 0 < c) (hd : d₀ < d₀') : prioPrice c d₀ d₁ < prioPrice c d₀' d₁ := by
  unfold prioPrice; nlinarith

/-- **Degradation harms everyone who stays on the basic service** (clean): a user with delay cost `c' > 0` loses
`c' (d₀' − d₀)`. -/
theorem degrade_harms {c' d₀ d₀' : ℝ} (hc : 0 < c') (hd : d₀ < d₀') : c' * d₀ < c' * d₀' :=
  mul_lt_mul_of_pos_left hd hc

/-- **A floor on the basic service caps the price of priority** (clean): with the basic delay at most `dF`, priority
sells for at most `c (dF − d₁)`, and degrading below the floor is not available. -/
theorem floor_caps_price {c d₀ d₁ dF : ℝ} (hc : 0 ≤ c) (hd : d₀ ≤ dF) : prioPrice c d₀ d₁ ≤ prioPrice c dF d₁ := by
  unfold prioPrice; nlinarith

/-- **The integrated network's payoff from blocking a rival's content.** It earns the subscription margin `M` and,
where the rival is blocked, its own content's margin `m`. The rival's content is worth `Δ` more to subscribers; a
subscriber leaves only if that loss exceeds its switching cost `s`. -/
noncomputable def ispPay (block : Bool) (M m Δ s : ℝ) : ℝ :=
  if block then (if Δ ≤ s then M + m else m) else M

/-- **Blocking pays wherever subscribers are locked in** (006.71; clean, premise I): a network with locked-in
subscribers blocks a better rival whenever its own content earns any margin. For a content provider reaching the
network's subscribers this is always so (the terminating bottleneck: it cannot reach them through another network). -/
theorem block_pays_of_lockin {M m Δ s : ℝ} (hΔ : Δ ≤ s) (hm : 0 < m) : ispPay false M m Δ s < ispPay true M m Δ s := by
  unfold ispPay; simp [hΔ]; linarith

/-- **The premise is needed: competition disciplines blocking** (clean): where subscribers would leave (`s < Δ`) and
the subscription is worth more than the content margin, blocking does not pay. -/
theorem no_block_of_competition {M m Δ s : ℝ} (hs : s < Δ) (hm : m < M) :
    ispPay true M m Δ s < ispPay false M m Δ s := by
  unfold ispPay; simp [not_le.2 hs]; exact hm

variable {W : World} {C : Contract W}

/-- **Blocking is not justified where non-discrimination costs less than the users' loss** (006.71; every chooser,
given transfers). The margin moved to the network is a transfer; the subscribers' loss `Δ` per blocked use is not. -/
theorem blocking_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lB lN : C.Law}
    {x Δ e : ℝ} (hT : Contract.Transfers C G) (hN : lN ∈ C.feasible)
    (hB : Contract.Surplus C G k0 lB (x - Δ)) (hNS : Contract.Surplus C G k0 lN (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lN s b) (hlt : e < Δ) : ¬ C.Justified lB :=
  Contract.Transfers.not_justified_of_loss hT hN hB hNS hout hlt

/-- **A ban on all priority is not justified where priority with a floor costs less than it saves** (006.71; every
chooser, given transfers). Against the intuitive absolute "every packet alike". Under the ban, `n` contentions cost
`fifoCost` each; with priority classes open to all and a floor on basic access (enforced at the cost `e`),
`prioCost` each. -/
theorem priority_ban_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lBan lP : C.Law}
    {x n c₁ c₂ e : ℝ} (hT : Contract.Transfers C G) (hP : lP ∈ C.feasible)
    (hBan : Contract.Surplus C G k0 lBan (x - n * fifoCost c₁ c₂))
    (hPS : Contract.Surplus C G k0 lP (x - (n * prioCost c₁ c₂ + e)))
    (hout : ∀ s b, b ∉ G → C.welfare lBan s b ≤ C.welfare lP s b) (hlt : e < n * ((c₁ - c₂) / 2)) :
    ¬ C.Justified lBan := by
  refine Contract.Transfers.not_justified_of_loss hT hP hBan hPS hout ?_
  have := priority_saves c₁ c₂
  have e2 : n * fifoCost c₁ c₂ = n * prioCost c₁ c₂ + n * ((c₁ - c₂) / 2) := by rw [← this]; ring
  linarith

/-- **Priority without a floor is not justified where the degradation it invites costs more than priority saves**
(006.71; every chooser, given transfers): the alternative absolute, "any priority the network sells", is rejected too. -/
theorem priority_without_floor_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lU lBan : C.Law} {x n c₁ c₂ D : ℝ} (hT : Contract.Transfers C G) (hBanf : lBan ∈ C.feasible)
    (hU : Contract.Surplus C G k0 lU (x - (n * prioCost c₁ c₂ + D)))
    (hBan : Contract.Surplus C G k0 lBan (x - n * fifoCost c₁ c₂))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lBan s b) (hlt : n * ((c₁ - c₂) / 2) < D) :
    ¬ C.Justified lU := by
  refine Contract.Transfers.not_justified_of_loss hT hBanf hU hBan hout ?_
  have := priority_saves c₁ c₂
  have e2 : n * fifoCost c₁ c₂ = n * prioCost c₁ c₂ + n * ((c₁ - c₂) / 2) := by rw [← this]; ring
  linarith

end Neutrality

/-! ## 5. Models: every premise consistent, the main ones needed (G3 in each) -/

namespace Models

open Worlds.Gen3 (world B3 econS econS_value econS_badMinority allocC allocC_transfers)
open ThreeActors.Courts3

/-- Immunity in the allocation model: per item `immW (1/2) 4 4 = 0`, borne by the users (being 0). -/
noncomputable def lImm : Fin 3 → B3 → ℝ := fun _ => ![0, 0, 0]

/-- Notice and takedown with full counter-notice: `ntW (1/2) 4 4 1 (1/2) 1 (1/2) = 3/2`. -/
noncomputable def lNT : Fin 3 → B3 → ℝ := fun _ => ![3 / 2, 0, 0]

/-- **Immunity rejected, consistent with every axiom and G3.** In the allocation model (transfers within `{0, 1}`,
G3), with half the items unlawful, harm and lawful value 4, every unlawful item notified, half the lawful ones wrongly
notified but all restored, at the cost `1/2`: immunity is not justified. -/
theorem immunity_consistent : ¬ (allocC fun _ => 2).Justified lImm ∧ BadMinority (allocC fun _ => 2) := by
  have : Nonempty (allocC fun _ => 2).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine immunity_not_justified (G := {0, 1}) (k0 := fun _ => 0) (lN := lNT) (x := 0) (n := 1) (q := 1 / 2)
    (v := 4) (H := 4) (ν := 1) (φ := 1 / 2) (κ := 1) (c := 1 / 2) (allocC_transfers _)
    (fun s => ⟨by norm_num [lNT], by norm_num [lNT]⟩) (fun s => ?_) (fun s => ?_) (fun s b hb => ?_) one_pos
    (by norm_num)
  · norm_num [Contract.total, lImm, immW]
  · norm_num [Contract.total, lNT, ntW]
  · fin_cases b <;> simp_all [lImm, lNT]

/-- Notice and takedown at a procedural cost 3: `ntW (1/2) 4 4 1 (1/2) 1 3 = −1`. -/
noncomputable def lNTc : Fin 3 → B3 → ℝ := fun _ => ![-1, 0, 0]

/-- **Notice worth its cost is needed** (G3): at the procedural cost 3, notice and takedown is itself not justified
against immunity. -/
theorem nt_needed : ¬ (allocC fun _ => 0).Justified lNTc ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine nt_not_justified (G := {0, 1}) (k0 := fun _ => 0) (lI := lImm) (x := 0) (n := 1) (q := 1 / 2)
    (v := 4) (H := 4) (ν := 1) (φ := 1 / 2) (κ := 1) (c := 3) (allocC_transfers _)
    (fun s => ⟨by norm_num [lImm], by norm_num [lImm]⟩) (fun s => ?_) (fun s => ?_) (fun s b hb => ?_) one_pos
    (by norm_num)
  · norm_num [Contract.total, lNTc, ntW]
  · norm_num [Contract.total, lImm, immW]
  · fin_cases b <;> simp_all [lImm, lNTc]

/-- Strict liability with the host's share `1/2`, half the items unlawful, harm 3, lawful value 4: the host removes
(`strictW = 0`). -/
noncomputable def lStrict : Fin 3 → B3 → ℝ := fun _ => ![0, 0, 0]

/-- Immunity in the same case: `immW (1/2) 4 3 = 1/2`. -/
noncomputable def lImm2 : Fin 3 → B3 → ℝ := fun _ => ![1 / 2, 0, 0]

/-- **Collateral censorship, consistent with every axiom and G3**: strict liability is not justified. -/
theorem strict_consistent : ¬ (allocC fun _ => 1).Justified lStrict ∧ BadMinority (allocC fun _ => 1) := by
  have : Nonempty (allocC fun _ => 1).State := ⟨(0 : Fin 3)⟩
  have hS : strictW (1 / 2) (1 / 2) 4 3 = 0 := strict_removes (by norm_num)
  refine ⟨?_, econS_badMinority⟩
  refine strict_not_justified (G := {0, 1}) (k0 := fun _ => 0) (lI := lImm2) (x := 0) (n := 1) (α := 1 / 2)
    (q := 1 / 2) (v := 4) (H := 3) (allocC_transfers _)
    (fun s => ⟨by norm_num [lImm2], by norm_num [lImm2]⟩) (fun s => ?_) (fun s => ?_) (fun s b hb => ?_) one_pos
    (by norm_num) (by norm_num)
  · rw [hS]; norm_num [Contract.total, lStrict]
  · norm_num [Contract.total, lImm2, immW]
  · fin_cases b <;> simp_all [lStrict, lImm2]

/-- Must-carry: the users bear 2. -/
noncomputable def lMC : Fin 3 → B3 → ℝ := fun _ => ![-2, 0, 0]

/-- Freedom to moderate with a rival within switching cost 1: the removed speaker (being 1) bears 1. -/
noncomputable def lFree : Fin 3 → B3 → ℝ := fun _ => ![0, -1, 0]

/-- **Must-carry rejected under competition, consistent with every axiom and G3.** -/
theorem mustcarry_model : ¬ (allocC fun _ => 0).Justified lMC ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine mustcarry_not_justified (G := {0, 1}) (k0 := fun _ => 0) (lF := lFree) (x := 0) (u := 2) (L := 1)
    (allocC_transfers _) (fun s => ⟨by norm_num [lFree], by norm_num [lFree]⟩) (fun s => ?_) (fun s => ?_)
    (fun s b hb => ?_) (by norm_num)
  · norm_num [Contract.total, lMC]
  · norm_num [Contract.total, lFree]
  · fin_cases b <;> simp_all [lMC, lFree]

/-- A dominant platform without rivals: the removed speaker bears 3. -/
noncomputable def lFreeDom : Fin 3 → B3 → ℝ := fun _ => ![0, -3, 0]

/-- **The other side occurs too** (G3): where the removed speaker loses 3 and carrying costs the users 2, unchecked
freedom to moderate is not justified. So neither a duty to carry nor an absolute right to remove is the veil's: the
premise (which loss is larger) is needed both ways. -/
theorem moderation_model : ¬ (allocC fun _ => 0).Justified lFreeDom ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine moderation_not_justified (G := {0, 1}) (k0 := fun _ => 0) (lMC := lMC) (x := 0) (u := 2) (L := 3)
    (allocC_transfers _) (fun s => ⟨by norm_num [lMC], by norm_num [lMC]⟩) (fun s => ?_) (fun s => ?_)
    (fun s b hb => ?_) (by norm_num)
  · norm_num [Contract.total, lFreeDom]
  · norm_num [Contract.total, lMC]
  · fin_cases b <;> simp_all [lMC, lFreeDom]

/-- A ban on priority: one contention, sensitivities 3 and 1, costs `fifoCost 3 1 = 6`. -/
noncomputable def lBan : Fin 3 → B3 → ℝ := fun _ => ![-6, 0, 0]

/-- Priority with a floor enforced at the cost `1/2`: `prioCost 3 1 + 1/2 = 11/2`. -/
noncomputable def lPrio : Fin 3 → B3 → ℝ := fun _ => ![-11 / 2, 0, 0]

/-- **A ban on all priority rejected, consistent with every axiom and G3.** -/
theorem priority_model : ¬ (allocC fun _ => 0).Justified lBan ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine priority_ban_not_justified (G := {0, 1}) (k0 := fun _ => 0) (lP := lPrio) (x := 0) (n := 1) (c₁ := 3)
    (c₂ := 1) (e := 1 / 2) (allocC_transfers _) (fun s => ⟨by norm_num [lPrio], by norm_num [lPrio]⟩)
    (fun s => ?_) (fun s => ?_) (fun s b hb => ?_) (by norm_num)
  · norm_num [Contract.total, lBan, fifoCost]
  · norm_num [Contract.total, lPrio, prioCost]
  · fin_cases b <;> simp_all [lBan, lPrio]

/-- **Due process for users, consistent with G3** (`ThreeActors.Courts3`'s court model with three individuals, one bad
in each state; cost `1/8`, progressively funded): wrong removals falling from `1/2` to `1/4` make the appeal superior
(`appeal_superior`). -/
theorem appeal_model : BadMinority (CD (1 / 8) (by norm_num) Set.univ) ∧
    (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  refine ⟨court_badMinority _ _ _ _ _ _ _, ?_⟩
  refine appeal_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (e₀ := 1 / 2) (e₁ := 1 / 4)
    (RD_rates (by norm_num) Set.univ) (by norm_num) ?_
  rw [RD_burden, RD_stake]
  norm_num

/-- **In the band the choosers split** (G3; `Regulation.Models.hearing_band_model`): where an appeal lowers wrong
removals but costs more than it saves, removal without appeal and with it are both justified. -/
theorem appeal_band : BadMinority (CD (1 / 2) (by norm_num) {0, 1}) ∧
    (CD (1 / 2) (by norm_num) {0, 1}).Justified 0 ∧ (CD (1 / 2) (by norm_num) {0, 1}).Justified 1 :=
  Regulation.Models.hearing_band_model

/-- **The spectrum lottery loses, an instance** (clean): two bidders valuing the band at 1 and 3; the lottery's mean 2
is below the highest value 3. -/
theorem lottery_example :
    (∑ i ∈ (Finset.univ : Finset (Fin 2)), ![(1 : ℝ), 3] i) / (Finset.univ : Finset (Fin 2)).card < 3 := by
  simp [Fin.sum_univ_two]; norm_num

/-- **Notice against immunity, both sides** (clean): at `q = 1/2`, `v = H = 4`, `ν = 1`, `φ = 1/2`, `κ = 1`, notice
wins at cost `1/2` and loses at cost 3. -/
theorem nt_example : immW (1 / 2) 4 4 < ntW (1 / 2) 4 4 1 (1 / 2) 1 (1 / 2) ∧
    ntW (1 / 2) 4 4 1 (1 / 2) 1 3 < immW (1 / 2) 4 4 := by
  norm_num [immW, ntW]

end Models

/-! ## Names moved to the core (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias higher_loss_not_justified := Contract.Transfers.not_justified_of_loss
@[deprecated (since := "2026-12-11")] alias per_item_not_justified := Contract.Transfers.not_justified_of_per_item

end Lex.Intermediaries
