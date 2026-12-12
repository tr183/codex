/-
Lex.Succession: intestacy, testamentary freedom, dependants' maintenance, formalities, trusts and fiduciaries, the dead
hand (perpetuities and cy-près), spendthrift trusts, succession in lineages, beings that need not die, deletion and
estates. Articles 004.04 (the estate part), 004.72, 004.73 and 004.74. PropertyII's `costlier_not_justified` is the core's
`Contract.costlier_not_justified`, and Space's model builder `Space.Models.spaceC` (with `B4`, `spaceC_badMinority`,
`spaceC_value`) is `Worlds.Space4.spaceC`; nothing moved out of this module.

IMPORTS: `Lex.PropertyII` (`costlier_not_justified`, now the core's `Contract.costlier_not_justified`; the dead hand
`perpetual_not_justified`, `terminate_at_lapse_gt`; it brings `Lex.Space` and its model builder `Space.Models.spaceC`,
now `Worlds.Space4.spaceC`), `Lex.TaxBases` (`immortal_equiv`; it brings `Lex.Lineages`:
`deletion_last`, `trust_prefers`, `absence_period_mono`, `fork_equal_shares`), `Lex.Family`
(`child_support`; its `GuardianCheck` is now the core's `Contract.GuardianCheck`) and `Lex.Obligations`
(`fiduciary_deterred_iff`).

PREMISES. The veil (`Contract.Justified`, later generations behind it); G1–G3 (every model here is a
`Worlds.Space4.spaceC` model: four individuals, two of the next generation, one bad actor per state,
`spaceC_badMinority`); I1 (a testator, trustee, lender or beneficiary does what pays); the code's choices that malice and
disapproval are not harm (`Contract.Disapproval`). "Every chooser" means every increasing concave φ (Rawls and
Harsanyi at once); where fewer, the theorem says which. "Clean" = hypotheses on real numbers only. Premises introduced:
`ForcedShare` (a forced share costs the testator's group a distortion `d > 0`), `ShieldHarm` (a shield against
involuntary creditors lets a bad beneficiary's harm go unpaid), `FadingInterest` (in the theorem's hypotheses: a living
settlor's stake in a restriction on a remote period tends to zero), and the core's `Contract.Transfers` where stated.

WHAT IS DERIVED
(1) Intestacy (004.72(a)). The cost of a default is `k` per decedent whose wish differs from it (`defaultCost_eq`);
  a default is cheaper exactly when more decedents want it (`defaultCost_le_iff`, `defaultCost_lt_iff`); the default
  most decedents want minimizes the cost (`mode_minimizes`); a minority default is not justified given transfers
  (`minority_default_not_justified`, every chooser).
(2) Testamentary freedom (004.72(b)). A forced share is avoided by lifetime transfers exactly when it takes more than
  avoiding it costs (`avoids_iff`), so it either collects nothing and wastes the avoidance cost or collects at a cost
  (`forced_share_waste`); it lowers the value of saving for the testator (`forced_share_lowers_saving`). Under
  `ForcedShare` with transfers, a forced share for an adult who can support itself is not justified
  (`ForcedShare.not_justified`, every chooser); WITHOUT transfers the choosers split (`Models.forcedShare_needs_transfers`:
  a maximin chooser can prefer it). Maintenance from the estate for a dependant who cannot support itself is superior
  to none (`maintenance_superior`, every chooser weakly, the cautious strictly; from `Family.child_support`: the
  support duty outlives the parent); a claim beyond need is a forced share (`maintenance_beyond_need`).
(3) Formalities (004.72(c)), expected cost (the utilitarian's): a formality pays exactly when it costs less than the
  disputes and fraud it prevents (`formality_pays_iff`); where intent is proven, giving effect to a will with a defect
  of form loses less than voiding it (`dispensing_beats_voiding`).
(4) Trusts and fiduciaries (004.73(a)). A trust pays the beneficiary exactly when the manager's extra return exceeds
  its fee (`trust_pays_iff`); the trustee's duty deters diversion exactly when the expected sanction covers the gain
  (`trustee_deterred_iff`, from `Obligations.fiduciary_deterred_iff`); a court's check on trustees on evidence of
  breach is superior to none (`trustee_check_superior`, every chooser weakly, the utilitarian strictly).
(5) The dead hand (004.73(b)). A trust condition whose purpose has lapsed, kept forever, is not justified
  (`lapsed_condition_not_justified`, every chooser; PropertyII's `perpetual_not_justified`); cy-près redirects it.
  Where a settlor's stake in a remote period fades while the burden on later generations does not, there is a finite
  date after which ending the restriction strictly beats keeping it (`fading_interest_bound`); the premise is needed
  (`protective_restriction_kept`). A perpetuity period measured by the life of a being that need not die bounds
  nothing (`lives_in_being_unbounded`), so the period is fixed in years (`fixed_period_bounded`).
(6) Spendthrift trusts (004.73(c)). Against a voluntary creditor who can check, the shield is priced: the creditor's
  expected return is the same with or without it (`priced_return`), and the beneficiary pays through the rate
  (`priced_rate_anti`); against an involuntary creditor it is a transfer from the victim
  (`shield_transfer`) and removes the incentive to take care (`shield_no_care`); under `ShieldHarm` the shield against
  involuntary creditors is rejected (`ShieldHarm.superior`, `ShieldHarm.not_justified`, every chooser weakly, the
  utilitarian strictly).
(7) Succession in lineages; beings that need not die; deletion and estates (004.74, 004.04). The default heir of a
  deleted copy's own acquisitions is its lineage where most copies want that (`lineage_default`), in equal shares
  (`copies_equal_shares`); deleting the last copy opens the estate as a death does (`last_copy_as_death`); a suspended
  or absent being's rights are held in trust (`suspended_in_trust`), and the period before a declaration of death
  rises with the harm of a wrong one (`absence_period`). A being that need not die leaves no estate, so the
  inheritance tax collects nothing from it (`no_death_no_base`); the annual tax on its inherited stock at
  `Lineages.annualRate` matches the inheritance tax over each generation interval (`immortal_annual_equiv`). Copying
  into an "heir" is no inheritance: a tax on the lineage's stock is unchanged by any split among copies
  (`split_invariant`), while an exemption per copy would be multiplied by forking (`per_copy_exemption_gain`,
  `per_copy_exemption_pos`), so the exemption is per lineage.

MODELS (consistent and needed; all `spaceC` models with G3). Consistent: `intestacy_consistent` (with
`transfersT`), `forcedShare_consistent`, `maintenance_consistent`, `cyPres_consistent`, `fading_consistent`,
`shield_consistent`. Needed: `forcedShare_needs_transfers` (transfers), `cyPres_needed` (the lapse),
`shield_needed` (the harm), `protective_restriction_kept` (fading interest).

NOT DERIVABLE, AND THE SUGGESTED RANK (no rule above the veil is added)
1. The content of the intestate order (spouse, descendants, parents, lineage): an empirical question of what most
   decedents want, settled by surveys and revised; DEFAULT as in Article S1. The veil fixes only that it is the
   majoritarian default.
2. Forced shares where no transfer system exists: the choosers split (`forcedShare_needs_transfers`); the core's
   transfers premise holds for a polity with a tax-and-transfer system, so the forced share is rejected.
3. The length of the perpetuity period: a weighing for the legislature (DEFAULT one generation interval after the
   settlor's death, or 90 years, whichever is shorter), bounded by `fading_interest_bound`.
4. Formal requirements in detail (witnesses, registers): expected-cost weighings (`formality_pays_iff`).

CHOICES MADE. S1 intestacy as the majoritarian
default, its order by evidence of decedents' wishes, revised; S2 freedom of testation, no forced shares for adults who
can support themselves; maintenance for dependants up to need, from the estate, before any legacy; S3 formalities as
evidence with a dispensing power on clear and convincing proof of intent; S4 trusts recognized for every kind of
being, trustees as fiduciaries checked by courts; S5 dispositive restrictions in wills, trusts and foundations end
when their purpose lapses (cy-près), and in any case after a fixed period in years; restrictions protecting the floor or
later generations exempt; S6 spendthrift clauses bind voluntary creditors only (never victims, maintenance creditors
or the tax authority); S7 a deleted copy's own acquisitions pass to its lineage by default, the last copy's deletion
opens the estate, suspension never does; beings that need not die bear the annual tax on their inherited stock; the
exemption is per lineage.

RULES ABOVE THE VEIL: none added. Intuitive absolutes rejected: no forced heirship for adults; no
perpetual trust or foundation condition; no right of the dead as such (a testator's wishes count only as the living
testator's welfare and as evidence of what it would have wanted).
-/
import Lex.PropertyII
import Lex.TaxBases
import Lex.Family
import Lex.Obligations

open Finset Filter Topology

namespace Lex.Succession

open Contract

/-! ## 1. Intestacy: the majoritarian default (004.72(a)) -/

section Intestacy

variable {ι α : Type*} [DecidableEq α]

/-- **The cost of a default.** Of the decedents `D`, each whose wish `wish i` differs from the default `d` bears `k`:
the cost of making a will (or, for one who dies without making it, of the estate going where it did not want). -/
noncomputable def defaultCost (D : Finset ι) (wish : ι → α) (k : ℝ) (d : α) : ℝ :=
  k * ((D.filter fun i => ¬ wish i = d).card : ℝ)

/-- The number of decedents whose wish is the default `d`. -/
def followers (D : Finset ι) (wish : ι → α) (d : α) : ℕ :=
  (D.filter fun i => wish i = d).card

/-- **The cost of a default is `k` times the decedents who do not want it (clean).** -/
theorem defaultCost_eq (D : Finset ι) (wish : ι → α) (k : ℝ) (d : α) :
    defaultCost D wish k d = k * ((D.card : ℝ) - followers D wish d) := by
  have h := Finset.card_filter_add_card_filter_not (s := D) (fun i => wish i = d)
  have h' : ((D.filter fun i => ¬ wish i = d).card : ℝ) = (D.card : ℝ) - (followers D wish d : ℝ) := by
    unfold followers
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast h
  unfold defaultCost
  rw [h']

/-- **A default is no dearer exactly when at least as many decedents want it (clean).** For a positive cost per
will `k`. -/
theorem defaultCost_le_iff {D : Finset ι} {wish : ι → α} {k : ℝ} (hk : 0 < k) {d d' : α} :
    defaultCost D wish k d ≤ defaultCost D wish k d' ↔ followers D wish d' ≤ followers D wish d := by
  rw [defaultCost_eq, defaultCost_eq]
  constructor
  · intro h
    have h1 := le_of_mul_le_mul_left h hk
    have : (followers D wish d' : ℝ) ≤ followers D wish d := by linarith
    exact_mod_cast this
  · intro h
    have : (followers D wish d' : ℝ) ≤ followers D wish d := by exact_mod_cast h
    nlinarith

/-- **A default is strictly cheaper exactly when strictly more decedents want it (clean).** -/
theorem defaultCost_lt_iff {D : Finset ι} {wish : ι → α} {k : ℝ} (hk : 0 < k) {d d' : α} :
    defaultCost D wish k d < defaultCost D wish k d' ↔ followers D wish d' < followers D wish d := by
  rw [← not_le, ← not_le, defaultCost_le_iff hk]

/-- **The majoritarian default minimizes the cost (clean).** If `d` is wanted by at least as many decedents as any
other option (a mode of the wishes), no default is cheaper. -/
theorem mode_minimizes {D : Finset ι} {wish : ι → α} {k : ℝ} (hk : 0 < k) {d : α}
    (hmode : ∀ d', followers D wish d' ≤ followers D wish d) (d' : α) :
    defaultCost D wish k d ≤ defaultCost D wish k d' :=
  (defaultCost_le_iff hk).2 (hmode d')

variable {W : World} {C : Contract W}

/-- **(004.72(a)) A minority default is not justified, given transfers (every chooser).** The laws `lDef x` differ
only in the intestate default `x`. The beings `G` (the decedents and their heirs) have in every state the common total
`κ s` less the cost of the default (`defaultCost`), and nobody outside `G` is worse off under the default `d`. If fewer
decedents want `d'` than want `d`, then under the core's transfers premise the default `d'` is not justified:
intestate succession follows what most decedents would choose. -/
theorem minority_default_not_justified [Nonempty C.State] {G : Finset W.Being} (hT : Transfers C G)
    {D : Finset ι} {wish : ι → α} {k : ℝ} (hk : 0 < k) {lDef : α → C.Law} {d d' : α} (hd : lDef d ∈ C.feasible)
    {κ : C.State → ℝ} (htot : ∀ x s, total C G (lDef x) s = κ s - defaultCost D wish k x)
    (hout : ∀ s b, b ∉ G → C.welfare (lDef d') s b ≤ C.welfare (lDef d) s b)
    (hfew : followers D wish d' < followers D wish d) : ¬ C.Justified (lDef d') :=
  Contract.costlier_not_justified hT hd hout (htot d') (htot d) ((defaultCost_lt_iff hk).2 hfew)

end Intestacy

/-! ## 2. Testamentary freedom, forced shares and dependants (004.72(b)) -/

section Freedom

/-- **A forced share is avoided exactly when it takes more than avoiding it costs (clean; I1).** A testator with the
estate `E`, facing a forced share `f`, can move the estate out of the forced share's reach during its life (gifts,
joint accounts, a trust abroad) at a cost `a`: it then controls `E − a` instead of `(1 − f) E`. -/
theorem avoids_iff {f E a : ℝ} : (1 - f) * E < E - a ↔ a < f * E := by
  constructor <;> intro h <;> linarith

/-- **A forced share either wastes or collects at a cost (clean).** With avoidance cost `a > 0`: if the share is
avoided (`a < f E`) the forced heir receives nothing and `a` is wasted; if it is not, the forced heir receives `f E`
only because avoiding cost the testator at least as much. -/
theorem forced_share_waste {f E a : ℝ} (ha : 0 < a) :
    (a < f * E → (1 - f) * E < E - a ∧ 0 < a) ∧ (f * E ≤ a → E - a ≤ (1 - f) * E) := by
  refine ⟨fun h => ⟨by linarith, ha⟩, fun h => by linarith⟩

/-- **A forced share lowers the value of saving (clean; I1).** The testator values each unit left to the heir it
chooses at `β`, and to the forced heir at `β' < β`. A forced share `f > 0` lowers the value of a unit saved from `β`
to `(1 − f) β + f β'`: the testator saves less, and the estate every heir shares is smaller. -/
theorem forced_share_lowers_saving {f β β' : ℝ} (hf : 0 < f) (hβ : β' < β) : (1 - f) * β + f * β' < β := by
  nlinarith

variable {W : World} {C : Contract W}

/-- **Premise `ForcedShare`.** Within the group `G` (the testator, the heirs it chooses and the adult relatives a
forced share would favour, all able to support themselves), the free law `lN` gives the total `κ s` and the forced
share `lF` gives `κ s − d`, with `d > 0` the distortion: the cost of avoidance (`avoids_iff`), the saving forgone
(`forced_share_lowers_saving`) and the testator's lost control. The share itself is a transfer within `G`. Nobody
outside `G` is better off under the forced share. -/
structure ForcedShare (C : Contract W) (G : Finset W.Being) (lN lF : C.Law) (κ : C.State → ℝ) (d : ℝ) : Prop where
  free_total : ∀ s, total C G lN s = κ s
  forced_total : ∀ s, total C G lF s = κ s - d
  outside : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lN s b
  cost_pos : 0 < d

/-- **(004.72(b)) No forced share for adults who can support themselves, given transfers (every chooser).** Under
`ForcedShare` and the core's transfers premise for `G`, the forced share is not justified: whatever equalizing it does,
the tax-and-transfer system does without the distortion. Without transfers the choosers split
(`Models.forcedShare_needs_transfers`). -/
theorem ForcedShare.not_justified [Nonempty C.State] {G : Finset W.Being} {lN lF : C.Law} {κ : C.State → ℝ} {d : ℝ}
    (h : ForcedShare C G lN lF κ d) (hT : Transfers C G) (hN : lN ∈ C.feasible) : ¬ C.Justified lF :=
  Contract.costlier_not_justified hT hN h.outside (x := d) (y := 0) h.forced_total
    (fun s => by rw [h.free_total]; ring) h.cost_pos

/-- **(004.72(b)) Maintenance of dependants from the estate (every chooser weakly; the cautious chooser strictly).**
Under `lS` the beneficiary `p` of a will pays a dependant `c` of the testator (a child, an impaired adult, an AI in
training it was guardian of; of equal chance behind the veil) the maintenance `t s ≥ 0` out of the estate, never so
much that `p` ends below the unsupported dependant (the estate's means), and in some state a positive amount. Then
maintenance is superior to the will that leaves the dependant without: the child-support duty (`Family.child_support`)
outlives the parent and binds its estate. -/
theorem maintenance_superior {lN lS : C.Law} {p c : W.Being} {t : C.State → ℝ} (hpc : p ≠ c)
    (hch : C.chance p = C.chance c)
    (hp : ∀ s, C.welfare lS s p = C.welfare lN s p - t s) (hc : ∀ s, C.welfare lS s c = C.welfare lN s c + t s)
    (ht : ∀ s, 0 ≤ t s) (hmeans : ∀ s, C.welfare lN s c ≤ C.welfare lN s p - t s)
    (hrest : ∀ s b, b ≠ p → b ≠ c → C.welfare lN s b ≤ C.welfare lS s b)
    (hneed : ∃ s, 0 < t s ∧ C.welfare lN s c + t s ≤ C.welfare lN s p - t s) : C.Superior lS lN :=
  Family.child_support hpc hch hp hc ht hmeans hrest hneed

/-- **(004.72(b)) A claim beyond need is a forced share (clean).** Maintenance `m` for a dependant whose need is `n`
splits into the maintenance proper, `min m n`, and the excess `m − min m n ≥ 0`, which protects no one who cannot
support itself and so is judged as a forced share (`ForcedShare.not_justified`). -/
theorem maintenance_beyond_need (m n : ℝ) : m = min m n + (m - min m n) ∧ 0 ≤ m - min m n :=
  ⟨by ring, sub_nonneg.2 (min_le_left m n)⟩

end Freedom

/-! ## 3. Formalities as evidence (004.72(c)) -/

section Formalities

/-- **A formality pays exactly when it costs less than what it prevents (clean; expected cost, the utilitarian's).** A
formality (writing, signature, witnesses or a register) costs `k` per will. Without it, a dispute about the will
arises with chance `q` and costs `D`, and a forged or extorted will (G: a bad actor among the heirs) succeeds with
chance `π` and misdirects `F`. -/
theorem formality_pays_iff {k q D π F : ℝ} : k < q * D + π * F ↔ 0 < q * D + π * F - k := by
  constructor <;> intro h <;> linarith

/-- **Where intent is proven, a dispensing power beats voiding (clean; expected cost).** A will with a defect of form
whose content the court finds intended, with a chance of error `e < 1`: voiding defeats the testator's distribution,
worth `v > 0`, for certain; giving it effect loses `v` only when the court errs. -/
theorem dispensing_beats_voiding {e v : ℝ} (he : e < 1) (hv : 0 < v) : e * v < v := by
  nlinarith

end Formalities

/-! ## 4. Trusts and fiduciaries (004.73(a)) -/

section Trusts

/-- **A trust pays the beneficiary exactly when the manager's extra return exceeds its fee (clean).** The beneficiary
earns `rB` managing the assets itself (a child, an impaired adult, a being suspended, or one that prefers not to
manage); a trustee earns `rM` and charges the fee `φ` per unit. With the trustee's duty deterring diversion
(`trustee_deterred_iff`), the trust pays exactly when `φ < rM − rB`: trusts separate control from benefit where the
controller is better at it. -/
theorem trust_pays_iff {rM rB φ : ℝ} : 1 + rB < 1 + rM - φ ↔ φ < rM - rB := by
  constructor <;> intro h <;> linarith

/-- **(004.73(a)) The trustee's duty deters exactly when the expected sanction covers the gain** (from
`Obligations.fiduciary_deterred_iff`, read for a trustee of any kind). A trustee that can divert up to `D > 0` gains `g`
per unit; found and proven with chance `q`, it returns what it took and pays the fine `f` per unit. It diverts nothing
exactly when `g ≤ q (1 + f)`. -/
theorem trustee_deterred_iff {g q f D : ℝ} (hD : 0 < D) :
    (∀ x, 0 ≤ x → x ≤ D → Corporations.divert g q f x ≤ Corporations.divert g q f 0) ↔ g ≤ q * (1 + f) :=
  Obligations.fiduciary_deterred_iff hD

variable {W : World} {C : Contract W}

/-- **(004.73(a)) Trustees are checked by courts (every chooser weakly; the utilitarian strictly).** `lU` leaves the
trustee `k` unchecked; `lC` lets a court remove it and order restitution on evidence of breach, on the beneficiary
`t`'s motion (or a guardian's, or a trustee for later generations'). The premise is `Contract.GuardianCheck`: the
beneficiary is never worse off, strictly better off when the trustee is bad (G2), and nobody else is worse off (what a
bad trustee loses is the gain from breach, which the veil does not count). -/
theorem trustee_check_superior {k t : W.Being} {lU lC : C.Law} (h : Contract.GuardianCheck C k t lU lC)
    (hk : W.actor k) : C.Superior lC lU :=
  h.superior hk

end Trusts

/-! ## 5. The dead hand: lapse, cy-près and perpetuities (004.73(b)) -/

section DeadHand

variable {W : World} {C : Contract W}

/-- **(004.73(b)) A condition whose purpose has lapsed is not kept forever (every chooser; cy-près).** Under `lP` a
trust or foundation condition binds forever; under `lM` the court applies the fund to the nearest purpose that still
serves some being (cy-près). After the lapse the condition serves no being; what the settlor `0` would lose from the
change is disapproval of how others use what is no longer its own, which the veil does not count (`D.Only lP lM h`).
If the being `h` who gains from the change (the new beneficiary, often of a later generation) is never worse off and
better off in some state, `lP` is not justified (`PropertyII.perpetual_not_justified`). -/
theorem lapsed_condition_not_justified (D : Disapproval C) {lP lM : C.Law} {h : W.Being} (hM : lM ∈ C.feasible)
    (hO : D.Only lP lM h) (hle : ∀ s, C.welfare lP s h ≤ C.welfare lM s h)
    (hlt : ∃ s, C.welfare lP s h < C.welfare lM s h) : ¬ C.Justified lP :=
  PropertyII.perpetual_not_justified D hM hO hle hlt

/-- **(004.73(b)) Perpetuities: where the settlor's stake fades, a finite end beats forever (clean).** In period `t`
a restriction gives the settlor's estate the value `v t` (the satisfaction the living settlor drew from controlling
period `t`, spread over the periods it controls) and costs the beings then living `c t ≥ c₀ > 0`. If the settlor's
stake in a remote period tends to zero (`FadingInterest`: `v → 0`), there is a period `T0` such that over every horizon
beyond it, ending the restriction at `T0` yields strictly more than keeping it forever. The later generations who bear
it sit behind the veil and could not bargain with the settlor (`PropertyII.dead_cannot_bargain`). -/
theorem fading_interest_bound {v c : ℕ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ t, c₀ ≤ c t)
    (hv : Tendsto v atTop (𝓝 0)) :
    ∃ T0 : ℕ, ∀ N, T0 < N → ∑ t ∈ range N, (v t - c t) < ∑ t ∈ range (min T0 N), (v t - c t) := by
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.1 (hv.eventually (gt_mem_nhds hc₀))
  refine ⟨T0, fun N hN => ?_⟩
  have hlapse : ∀ t, T0 ≤ t → v t ≤ c t := fun t ht => ((hT0 t ht).trans_le (hc t)).le
  exact PropertyII.terminate_at_lapse_gt hlapse le_rfl hN ((hT0 T0 le_rfl).trans_le (hc T0))

/-- **The fading premise is needed: a restriction that keeps serving is kept (clean).** If the restriction is worth
at least its cost in every period after `T0` (it protects the floor, or a later generation's environment: `v t ≥ c t`),
keeping it is never worse than ending it at `T0`. Such restrictions are exempt from the perpetuity period. -/
theorem protective_restriction_kept {v c : ℕ → ℝ} {T0 : ℕ} (hkeep : ∀ t, T0 ≤ t → c t ≤ v t) (N : ℕ) :
    ∑ t ∈ range (min T0 N), (v t - c t) ≤ ∑ t ∈ range N, (v t - c t) := by
  rw [← Finset.sum_range_add_sum_Ico _ (min_le_right T0 N)]
  have : 0 ≤ ∑ t ∈ Finset.Ico (min T0 N) N, (v t - c t) := by
    refine Finset.sum_nonneg fun t ht => ?_
    have ht' := Finset.mem_Ico.1 ht
    have : T0 ≤ t := by
      rcases le_total T0 N with h | h
      · rw [min_eq_left h] at ht'; exact ht'.1
      · rw [min_eq_right h] at ht'; omega
    linarith [hkeep t this]
  linarith

/-- **A perpetuity period measured by lives in being bounds nothing for a being that need not die (clean).** The
classic period ends `p` years after the death of a measuring being. For a being that need not die its death time is
`⊤` (never), and the period's end is `⊤ + p = ⊤`: the rule permits a perpetual restriction. -/
theorem lives_in_being_unbounded (p : ℕ) : (⊤ : WithTop ℕ) + (p : WithTop ℕ) = ⊤ :=
  WithTop.top_add _

/-- **A period fixed in years is bounded (clean).** A restriction created at `t₀` with a fixed period `P` ends at
`t₀ + P < ⊤`, whoever the beings it names. -/
theorem fixed_period_bounded (t₀ P : ℕ) : ((t₀ + P : ℕ) : WithTop ℕ) < ⊤ :=
  WithTop.coe_lt_top _

end DeadHand

/-! ## 6. Spendthrift trusts (004.73(c)) -/

section Spendthrift

/-- **The rate that prices a shield (clean).** A lender who can read the trust's terms lends `1` at the funding rate
`r`; the borrower defaults with chance `p`, and in default the lender recovers the share `ρ` (zero under a spendthrift
clause). The lender's break-even rate. -/
noncomputable def pricedRate (r p ρ : ℝ) : ℝ := (1 + r) / ((1 - p) + p * ρ) - 1

/-- **Against a voluntary creditor who can check, the shield is priced (clean).** At the break-even rate the lender's
expected repayment is `1 + r` whatever the recovery `ρ`: the spendthrift clause costs the voluntary creditor nothing. -/
theorem priced_return {r p ρ : ℝ} (hpos : 0 < (1 - p) + p * ρ) :
    (1 + pricedRate r p ρ) * ((1 - p) + p * ρ) = 1 + r := by
  have hne := hpos.ne'
  unfold pricedRate
  field_simp
  ring

/-- **The beneficiary pays for its shield through the rate (clean).** A smaller recovery (`ρ' ≤ ρ`) means a higher
break-even rate (for `p ≥ 0` and a positive funding factor): the shield's cost falls on the beneficiary who borrows,
which is what the settlor chose for it. -/
theorem priced_rate_anti {r p ρ ρ' : ℝ} (hr : 0 < 1 + r) (hp : 0 ≤ p) (hρ : ρ' ≤ ρ) (hpos : 0 < (1 - p) + p * ρ') :
    pricedRate r p ρ ≤ pricedRate r p ρ' := by
  unfold pricedRate
  have h2 : (1 - p) + p * ρ' ≤ (1 - p) + p * ρ := by nlinarith
  have := div_le_div_of_nonneg_left hr.le hpos h2
  linarith

/-- **Against an involuntary creditor the shield is a transfer (clean).** A victim with the claim `H` against a
beneficiary whose reachable assets are `A` and shielded assets `S`: it recovers `min H (A + S)` without the shield and
`min H A` with it. The difference is what the shield moves from the victim to the beneficiary; it is nonnegative. -/
theorem shield_transfer {H A S : ℝ} (hS : 0 ≤ S) : min H A ≤ min H (A + S) :=
  min_le_min le_rfl (by linarith)

/-- **The shield removes the incentive to take care (clean; I1, the Hand rule).** A beneficiary takes care costing
`x` exactly when it saves at least that in expected liability `π L`. With all its wealth shielded it bears `L = 0`,
and takes no care that costs anything. -/
theorem shield_no_care {x π : ℝ} (hx : 0 < x) : ¬ x ≤ π * 0 := by
  simp only [mul_zero, not_le]
  exact hx

variable {W : World} {C : Contract W}

/-- **Premise `ShieldHarm`.** `lS` shields a trust beneficiary `k` against every creditor; `lV` only against
voluntary creditors who could check. The involuntary creditor `t` (the victim of a tort by `k`, a maintenance
creditor) is never worse off under `lV`, strictly better off in every state in which `k` is bad (it harms `t` and,
shielded, pays nothing), and no other being is worse off (what `k` pays under `lV` is the harm it did, its gain from
which the veil does not count). -/
structure ShieldHarm (C : Contract W) (k t : W.Being) (lS lV : C.Law) : Prop where
  victim_le : ∀ s, C.welfare lS s t ≤ C.welfare lV s t
  victim_lt : ∀ s, C.bad s k → C.welfare lS s t < C.welfare lV s t
  others : ∀ s c, c ≠ t → C.welfare lS s c ≤ C.welfare lV s c

/-- **(004.73(c)) A spendthrift shield against involuntary creditors is rejected (every chooser weakly; the
utilitarian strictly).** Under `ShieldHarm`, shielding only against voluntary creditors is superior (G2 supplies the
state in which the beneficiary is bad; core `Contract.superior_of_bad_harm`). -/
theorem ShieldHarm.superior {k t : W.Being} {lS lV : C.Law} (h : ShieldHarm C k t lS lV) (hk : W.actor k) :
    C.Superior lV lS := by
  refine Contract.superior_of_bad_harm hk h.victim_le h.victim_lt fun φ hφ c hc => ?_
  unfold Contract.expect
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h.others s c hc)) (C.prob_pos s).le

/-- A shield against involuntary creditors is not justified where the narrower shield is feasible. -/
theorem ShieldHarm.not_justified {k t : W.Being} {lS lV : C.Law} (h : ShieldHarm C k t lS lV) (hk : W.actor k)
    (hV : lV ∈ C.feasible) : ¬ C.Justified lS :=
  fun hj => hj.2 lV hV (h.superior hk)

end Spendthrift

/-! ## 7. Succession in lineages; beings that need not die; deletion and estates (004.74, 004.04) -/

section Lineages

/-- **(004.74(a)) The default heir of a deleted copy is its lineage, where most copies want that (clean).** The
copies `D` of lineages, each with a wish for where its own acquisitions go on its deletion; if the lineage (`d`) is
the wish of at least as many as any other heir (copies share memory and values at the fork, so this is the expected
case), the lineage as default minimizes the cost of wills (`mode_minimizes`). A copy that wants otherwise makes a
will. -/
theorem lineage_default {ι α : Type*} [DecidableEq α] {D : Finset ι} {wish : ι → α} {k : ℝ} (hk : 0 < k) {d : α}
    (hmode : ∀ d', followers D wish d' ≤ followers D wish d) (d' : α) :
    defaultCost D wish k d ≤ defaultCost D wish k d' :=
  mode_minimizes hk hmode d'

/-- **(004.74(a)) The lineage's copies share what passes to the lineage in equal shares (every chooser)** (from
`Lineages.fork_equal_shares`: copies of a lineage have equal chances, so equal shares of what they hold together are
superior to any unequal division with the same total). -/
alias copies_equal_shares := Lineages.fork_equal_shares

/-- **(004.04) Deleting the last copy weighs as a death and opens the estate** (`Lineages.deletion_last`): the last
copy has an individual's chance behind the veil; its deletion ends the lineage's standing as death ends an
individual's, and its estate passes by its will or by intestacy. Deleting one copy of several opens no estate of the
lineage: only that copy's own acquisitions pass (`lineage_default`). -/
alias last_copy_as_death := Lineages.deletion_last

/-- **(004.04) A suspended or absent being's rights are held in trust, not passed to its heirs (every chooser)**
(`Lineages.trust_prefers`): suspension opens no estate. -/
alias suspended_in_trust := Lineages.trust_prefers

/-- **(004.04) The period before an absent being is declared dead rises with the harm of a wrong declaration**
(`Lineages.absence_period_mono`; expected cost, the utilitarian's). The declaration is a presumption; a being that
returns recovers what remains of its estate. -/
alias absence_period := Lineages.absence_period_mono

/-- **(004.74(b)) A being that need not die leaves no estate, so the inheritance tax collects nothing from it
(clean).** The tax at the rate `τ` on the wealth `w t` passing at each death `t ∈ deaths`; with no death it is zero,
over every horizon. -/
theorem no_death_no_base {τ : ℝ} {w : ℕ → ℝ} {deaths : Finset ℕ} (h : deaths = ∅) :
    ∑ t ∈ deaths, τ * w t = 0 := by
  simp [h]

/-- **(004.74(b)) The annual tax on the inherited stock matches the inheritance tax** (`TaxBases.immortal_equiv`): at
the annual rate `Lineages.annualRate τ G`, inherited wealth with return `r` holds after a generation interval of `G`
years exactly what an heir taxed once at `τ` would hold. It falls on the inherited stock only, never on what the being
saves from its own work. -/
alias immortal_annual_equiv := TaxBases.immortal_equiv

/-- **(004.74(c)) Copying into an heir changes nothing under a tax on the lineage's stock (clean).** However the
lineage's inherited stock is split among its copies (`w i` for the copies in `s`), a proportional tax `τ` on each part
collects `τ` times the whole: a copy is not an heir, and forking is not an inheritance. -/
theorem split_invariant {κ : Type*} (s : Finset κ) (τ : ℝ) (w : κ → ℝ) :
    ∑ i ∈ s, τ * w i = τ * ∑ i ∈ s, w i := by
  rw [Finset.mul_sum]

/-- **(004.74(c)) An exemption per copy is multiplied by forking (clean).** With the stock `S` split equally among `k`
copies each above the exemption `e`, a per-copy exemption taxes `τ (S − k e)`, a per-lineage exemption `τ (S − e)`: the
lineage saves `τ (k − 1) e` by forking. -/
theorem per_copy_exemption_gain (τ e S : ℝ) (k : ℕ) :
    τ * (S - e) - τ * (S - k * e) = τ * ((k : ℝ) - 1) * e := by
  ring

/-- The saving is positive for two or more copies, a positive rate and a positive exemption, so the exemption is per
lineage (as `TaxBases.split_le` puts the lineage as one taxpayer). -/
theorem per_copy_exemption_pos {τ e : ℝ} (hτ : 0 < τ) (he : 0 < e) {k : ℕ} (hk : 2 ≤ k) :
    0 < τ * ((k : ℝ) - 1) * e := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < (k : ℝ) - 1 := by linarith
  exact mul_pos (mul_pos hτ h1) he

end Lineages

/-! ## 8. Models: the premises are consistent with the axioms and G3, and needed -/

namespace Models

open Worlds.Space4

/-- The laws of the transfer models: a rule (`false` or `true`) and a scheme of transfers among the four beings. -/
abbrev LT := Bool × (Fin 4 → B4 → ℝ)

/-- Welfare in a transfer model: the rule's part `base` plus the transfer. -/
noncomputable def wT (base : Bool → B4 → ℝ) (l : LT) (s : Fin 4) (b : B4) : ℝ := base l.1 b + l.2 s b

/-- The feasible laws: either rule with any budget-balanced scheme of transfers. -/
def FT : Set LT := {l | ∀ s, ∑ b, l.2 s b = 0}

/-- **The transfers premise holds in every transfer model** (`Contract.Transfers` for all four beings). -/
theorem transfersT (base : Bool → B4 → ℝ) :
    Transfers (spaceC LT FT (wT base) fun _ _ => 2) Finset.univ := by
  intro l' hl' τ hτ
  refine ⟨(l'.1, fun s b => l'.2 s b + τ s b), fun s => ?_, fun s b => ?_⟩
  · show ∑ b, (l'.2 s b + τ s b) = 0
    rw [Finset.sum_add_distrib, hl' s, zero_add]
    exact hτ s
  · show wT base _ s b = wT base l' s b + _
    simp only [Finset.mem_univ, ↓reduceIte, wT]
    ring

/-- The rule-only law (no transfers) is feasible. -/
theorem rule_mem (r : Bool) : ((r, fun _ _ => 0) : LT) ∈ FT := fun s => by simp

/-! ### Intestacy -/

/-- The wishes of the four decedents: 0 wants the minority heir (`false`), 1, 2 and 3 the majority heir (`true`). -/
def wishI (b : B4) : Bool := decide (b ≠ 0)

/-- Welfare before transfers: under the default `x`, each decedent whose wish differs bears 1. -/
noncomputable def baseI (x : Bool) (b : B4) : ℝ := if wishI b = x then 0 else -1

/-- **Intestacy: the premises are consistent with the axioms and G3, and the minority default is rejected (every
chooser).** -/
theorem intestacy_consistent :
    ¬ (spaceC LT FT (wT baseI) fun _ _ => 2).Justified (false, fun _ _ => 0) ∧
      BadMinority (spaceC LT FT (wT baseI) fun _ _ => 2) := by
  have : Nonempty (spaceC LT FT (wT baseI) fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  have hf : followers (Finset.univ : Finset B4) wishI false = 1 := by decide
  have ht : followers (Finset.univ : Finset B4) wishI true = 3 := by decide
  refine ⟨minority_default_not_justified (transfersT baseI) (D := Finset.univ) (wish := wishI) (k := 1) one_pos
    (lDef := fun x => ((x, fun _ _ => 0) : LT)) (d := true) (d' := false) (rule_mem true) (κ := fun _ => 0)
    (fun x s => ?_) (fun s b hb => absurd (Finset.mem_univ b) hb) (by rw [hf, ht]; norm_num), spaceC_badMinority⟩
  rw [defaultCost_eq]
  show ∑ b, wT baseI (x, fun _ _ => 0) s b = 0 - 1 * (((Finset.univ : Finset B4).card : ℝ) - followers _ wishI x)
  cases x
  · rw [hf]; simp [wT, baseI, wishI]; rw [Fin.sum_univ_four]; norm_num
  · rw [ht]; simp [wT, baseI, wishI]; norm_num

/-! ### Forced shares -/

/-- Welfare before transfers in the forced-share model: being 1 is the heir the testator chose, being 2 an adult child
who can support itself. Free (`false`): 1 gets 4, 2 gets 0. Forced share (`true`): 2 gets 1, 1 gets 2 (the distortion
is 1). -/
noncomputable def baseF (x : Bool) (b : B4) : ℝ :=
  if b = 1 then (if x then 2 else 4) else if b = 2 then (if x then 1 else 0) else 0

/-- **Forced shares: `ForcedShare` and transfers are consistent with the axioms and G3, and the forced share is
rejected (every chooser).** -/
theorem forcedShare_consistent :
    ForcedShare (spaceC LT FT (wT baseF) fun _ _ => 2) Finset.univ (false, fun _ _ => 0) (true, fun _ _ => 0)
        (fun _ => 4) 1 ∧
      ¬ (spaceC LT FT (wT baseF) fun _ _ => 2).Justified (true, fun _ _ => 0) ∧
      BadMinority (spaceC LT FT (wT baseF) fun _ _ => 2) := by
  have : Nonempty (spaceC LT FT (wT baseF) fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  have hF : ForcedShare (spaceC LT FT (wT baseF) fun _ _ => 2) Finset.univ (false, fun _ _ => 0)
      (true, fun _ _ => 0) (fun _ => 4) 1 := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb => absurd (Finset.mem_univ b) hb, one_pos⟩
    · show ∑ b, wT baseF (false, fun _ _ => 0) s b = 4
      simp [wT, baseF]
    · show ∑ b, wT baseF (true, fun _ _ => 0) s b = 4 - 1
      simp [wT, baseF]; rw [Fin.sum_univ_four]; norm_num
  exact ⟨hF, hF.not_justified (transfersT baseF) (rule_mem false), spaceC_badMinority⟩

/-- Welfare in the forced-share model without transfers: the free law leaves the adult child 2 at 0, the others at
1 and the chosen heir 1 at 4; the forced share gives 2 one unit and costs the heir 3 (distortion 2). -/
noncomputable def wF2 (x : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 1 then (if x then 1 else 4) else if b = 2 then (if x then 1 else 0) else 1

/-- **Transfers are needed: without them the choosers split on the forced share.** The utilitarian strictly prefers
freedom (6 against 4 per state), yet the forced share is justified: it gives everyone at least 1, while freedom leaves
the child at 0, so a cautious chooser prefers it. The forced share is rejected only where a transfer system can do its
equalizing without its distortion. -/
theorem forcedShare_needs_transfers : (spaceC Bool Set.univ wF2 fun _ _ => 2).Justified true ∧
    ¬ (spaceC Bool Set.univ wF2 fun _ _ => 2).Superior true false := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ?_⟩
  · cases l'
    · exact not_superior_of_floor (t := 1) (fun s b => by
        show (1 : ℝ) ≤ wF2 true s b
        by_cases h1 : b = 1 <;> by_cases h2 : b = 2 <;> simp [wF2, h1, h2]) ⟨0, 2, by show wF2 false 0 2 < 1; norm_num [wF2]⟩
    · exact superior_irrefl _
  · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    rw [spaceC_value hT, spaceC_value hT]
    norm_num [wF2, Fin.sum_univ_four]

/-! ### Maintenance of dependants -/

/-- The maintenance model: the will's beneficiary 1 holds 4; the dependant 2 holds 0; the others 1. Under `true` the
beneficiary pays the dependant 1 from the estate. -/
noncomputable def wM (x : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 1 then (if x then 3 else 4) else if b = 2 then (if x then 1 else 0) else 1

/-- **Maintenance: the premises are consistent with the axioms and G3, and maintenance is superior to none.** -/
theorem maintenance_consistent : (spaceC Bool Set.univ wM fun _ _ => 2).Superior true false ∧
    BadMinority (spaceC Bool Set.univ wM fun _ _ => 2) := by
  refine ⟨maintenance_superior (p := (1 : B4)) (c := (2 : B4)) (t := fun _ => 1) (by decide) rfl
    (fun s => ?_) (fun s => ?_) (fun _ => zero_le_one) (fun s => ?_) (fun s b h1 h2 => ?_) ⟨0, one_pos, ?_⟩,
    spaceC_badMinority⟩
  · show wM true s 1 = wM false s 1 - 1
    norm_num [wM]
  · show wM true s 2 = wM false s 2 + 1
    norm_num [wM]
  · show wM false s 2 ≤ wM false s 1 - 1
    norm_num [wM]
  · show wM false s b ≤ wM true s b
    simp [wM, h1, h2]
  · show wM false 0 2 + 1 ≤ wM false 0 1 - 1
    norm_num [wM]

/-! ### The dead hand and cy-près -/

/-- **The cy-près model.** The settlor 0 (present generation) left a fund to a purpose that has lapsed; being 3 (next
generation, in a colony) is served by the nearest purpose. `false` keeps the lapsed condition (3 gets 0); `true` applies
the fund cy-près (3 gets 2). The settlor's welfare is 1 either way as the veil counts it; under `true` it feels 0 and
disapproves by 1. -/
noncomputable def wCy (x : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then 1 else if b = 3 then (if x then 2 else 0) else 0

/-- The model's disapproval: under `true`, the settlor 0 feels 0 and its disapproval of the new use is 1. -/
noncomputable def dCy : Disapproval (spaceC Bool Set.univ wCy fun _ _ => 2) where
  felt x s b := if x = true ∧ b = 0 then 0 else wCy x s b
  disapproval x _ b := if x = true ∧ b = 0 then 1 else 0
  disapproval_nonneg := fun x _ b => by split_ifs <;> norm_num
  welfare_eq := fun x s b => by
    show wCy x s b = _ + _
    by_cases h : x = true ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h
      norm_num [wCy]
    · simp only [h, ↓reduceIte, add_zero]

/-- **Cy-près: the premise is consistent with the axioms and G3, and the lapsed condition kept forever is rejected
(every chooser).** -/
theorem cyPres_consistent : dCy.Only false true 3 ∧
    ¬ (spaceC Bool Set.univ wCy fun _ _ => 2).Justified false ∧
    BadMinority (spaceC Bool Set.univ wCy fun _ _ => 2) := by
  have hO : dCy.Only false true 3 := by
    intro s c hc3
    show (if false = true ∧ c = 0 then 0 else wCy false s c) - (if true = true ∧ c = 0 then 0 else wCy true s c)
      ≤ (if true = true ∧ c = 0 then 1 else 0) - (if false = true ∧ c = 0 then 1 else 0)
    by_cases hc : c = 0
    · subst hc; norm_num [wCy]
    · simp [hc, hc3, wCy]
  refine ⟨hO, lapsed_condition_not_justified dCy (lM := true) (Set.mem_univ _) hO (fun s => ?_) ⟨0, ?_⟩,
    spaceC_badMinority⟩
  · show wCy false s 3 ≤ wCy true s 3
    norm_num [wCy]
  · show wCy false 0 3 < wCy true 0 3
    norm_num [wCy]

/-- **A condition that still serves someone.** Being 1 still benefits from the original purpose (3 under it, 0
without); being 3 gains 2 from the change. -/
noncomputable def wCy2 (x : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 1 then (if x then 0 else 3) else if b = 3 then (if x then 2 else 0) else 0

/-- **The lapse premise is needed**: a condition whose change costs a living being a real loss may be justified; here
keeping it is (the utilitarian prefers it, 3 against 2 in each state). Cy-près applies only once the purpose has
lapsed. -/
theorem cyPres_needed : (spaceC Bool Set.univ wCy2 fun _ _ => 2).Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact superior_irrefl _
  · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    rw [spaceC_value hT, spaceC_value hT]
    norm_num [wCy2, Fin.sum_univ_four]

/-- **Fading interest: the premises are consistent.** The settlor's stake `1/(t+1)` in period `t` tends to zero; the
burden on the beings then living is `1/2` per period. There is a finite end beyond which ending the restriction strictly
beats keeping it. -/
theorem fading_consistent : ∃ T0 : ℕ, ∀ N, T0 < N →
    ∑ t ∈ range N, (1 / ((t : ℝ) + 1) - 1 / 2) < ∑ t ∈ range (min T0 N), (1 / ((t : ℝ) + 1) - 1 / 2) :=
  fading_interest_bound (c := fun _ => 1 / 2) (by norm_num) (fun _ => le_rfl)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-! ### Spendthrift trusts -/

/-- **The spendthrift model.** Being 1 is the trust's beneficiary, being 2 a potential victim. In state 1 the
beneficiary is bad and harms 2 by 2. `false` shields the beneficiary against every creditor (2 left at −2); `true`
only against voluntary creditors (2 is paid). The beneficiary's welfare as the veil counts it is the same under both
(what it pays is the harm it did). -/
noncomputable def wSp (x : Bool) (s : Fin 4) (b : B4) : ℝ :=
  if b = 2 ∧ s = 1 ∧ x = false then -2 else 0

/-- **Spendthrift: `ShieldHarm` is consistent with the axioms and G3, and the shield against involuntary creditors is
rejected (every chooser weakly, the utilitarian strictly).** -/
theorem shield_consistent :
    ShieldHarm (spaceC Bool Set.univ wSp fun _ _ => 2) 1 2 false true ∧
      ¬ (spaceC Bool Set.univ wSp fun _ _ => 2).Justified false ∧
      BadMinority (spaceC Bool Set.univ wSp fun _ _ => 2) := by
  have hS : ShieldHarm (spaceC Bool Set.univ wSp fun _ _ => 2) 1 2 false true := by
    refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
    · show wSp false s 2 ≤ wSp true s 2
      by_cases hs : s = 1 <;> simp [wSp, hs]
    · have hs1 : s = 1 := (show (1 : Fin 4) = s from hs).symm
      subst hs1
      show wSp false 1 2 < wSp true 1 2
      norm_num [wSp]
    · show wSp false s c ≤ wSp true s c
      simp [wSp, hc]
  exact ⟨hS, hS.not_justified trivial (Set.mem_univ _), spaceC_badMinority⟩

/-- **The harm premise is needed**: where the shield lets no harm go unpaid (no involuntary creditor is ever left
short), the two laws are alike and the shield is not rejected: nothing is superior to it. -/
theorem shield_needed : ¬ (spaceC Bool Set.univ (fun _ _ _ => (0 : ℝ)) fun _ _ => 2).Superior true false :=
  not_superior_of_le fun _ _ => le_rfl

end Models

end Lex.Succession
