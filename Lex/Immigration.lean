/-
Lex.Immigration: the procedure of admission, removal and detention, and the schemes that ration labour migration
where a restriction stands. The Mathews test it reads for removal is `Courts.mathews_iff` (moved there from
Lex.Regulation), the ledger `Contract.Ledger`.

The substance of migration is Article I4 (Lex.International): movement is free; a restriction stands only where the
others' expected protection, each at its standing, strictly exceeds the mover's expected gain (I4(3),
`International.migration_passes_strict_iff`); nationality adds no weight (I4(4)); a mover is no likelier to be a bad
actor than a resident (I4(5), `International.mover_risk_same`); conduct is for the criminal law, alike for movers and
residents. Refuge and non-refoulement are Lex.HumanRights' (`HumanRights.Refuge`, `return_fails_freedom_step`,
`return_rejected_with_sharing`). None of it is re-derived here. This module derives what I4 leaves to procedure:
who decides, on what standard, with what hearing, detention and review (008.59), and how entry is rationed where I4(3)
admits a restriction (008.60).

Imports: Lex.Regulation (which brings Lex.Administration, Lex.HumanRights, Lex.International, Lex.Courts,
Lex.ThreeActors), Lex.Employment, Lex.CriminalProcedure, Lex.Space (the race lemma Lex.PropertyII uses). Cited, not
imported: Lex.PropertyII (`firstPossession_not_justified`), Lex.Polities,
Lex.Tax, Lex.Elections, Lex.EqualRights, Lex.Education (income-contingent payment).

Articles: 008.59, 008.60. "Every chooser" means every increasing concave valuation (Rawls and Harsanyi at once); where a
result holds for fewer it says so. "Clean" means hypotheses on real numbers, no veil.

WHAT IS DERIVED
1. Standards of proof (008.59). Granting a claim to refuge is worth `π H − k` (`grantGain_cases`): grant exactly when
   the chance of refuge `π` exceeds `k / H` (`grant_iff`), the net cost of a wrong grant over the harm of a wrong
   return; below `1/2` whenever `H > 2k` (`grantThr_lt_half`), falling as the harm rises (`grantThr_anti`); the balance
   of probabilities returns claimants it should protect (`balance_refuses`); where no restriction on ordinary movers
   stands, every claimant is admitted (`grant_of_no_restriction`). Removal: above `g / (g + k)`
   (`removal_iff`, from `CriminalProcedure.detain_iff`), above `1/2` for a settled being (`removalThr_gt_half`).
   A screen loses no grantable claim exactly when its bar is at most the grant bar (`screen_safe_iff`). In the
   contract the lower standard is superior where worth its cost (`asylum_standard_superior`; every chooser weakly).
2. Hearings (008.59). Expedited removal is the Mathews balance (`expedited_iff`, `Courts.mathews_iff`); a claimant
   to refuge is owed a hearing whenever an ordinary mover is (`refugee_hearing_of_ordinary`); a stay of removal pending
   review pays exactly when `d < e r L` (`stay_better_iff`); in the contract the hearing is superior where worth its
   cost (`removal_hearing_superior`; every chooser weakly, the utilitarian strictly).
3. Detention (008.59). A period of detention pays exactly when `D < q f k` (`hold_iff`); never without a prospect of
   removal (`hold_no_prospect`); where the prospect fades it ends (`hold_ends`, `hold_limit`: Zadvydas as a theorem);
   the justified periods form an initial segment (`hold_initial`); a lesser measure comes first
   (`detain_over_report_iff`, `report_first`; `CriminalProcedure.detention_not_justified` in the contract).
4. Removal for crime (008.59). It pays only for harm prevented, not moved (`removal_value_pos_iff`,
   `removal_displaces`, utilitarian); where the sentence alone deters as well it is not justified
   (`crimmigration_not_justified`, every chooser).
5. Rationing entry (008.60). No selection beats a charge equal to the net external cost (`admit_le_charge`), which
   selects exactly the movers I4(3) admits (`charge_attains`); excluding a mover worth admitting, or admitting one
   that costs more than it gains, does strictly worse (`admit_lt_charge_of_excluded`, `admit_lt_charge_of_admitted`);
   with no net cost the charge is zero (`charge_free`); an up-front charge excludes the poor a deferred one admits
   (`upfront_excludes_poor`); a queue dissipates the rent (`queue_dissipates`). In the contract: queues
   (`queue_not_justified`, every chooser, no transfers), points or quotas that exclude a mover worth admitting
   (`quota_not_justified`) and free entry where some mover costs more than it gains (`free_entry_not_justified`) are
   not justified (every chooser, given transfers).
6. Tied visas and settlement (008.60). The tie's protection is never more than the gain it takes (`tied_weighing`); a
   tied visa is not justified where a portable one is feasible (`tied_not_justified`, every chooser). A temporary
   admission turns permanent once the mover's stake in staying reaches the protection (`settle_after`,
   `settle_eventually`).

PREMISES, EACH CONSISTENT AND NEEDED (models in §7, three beings with one bad actor in each state, so G3 holds)
- Court reforms progressively funded and worth their cost: consistent (`Models.removal_hearing_model`,
  `Models.asylum_standard_model`); needed (`Regulation.Models.hearing_band_model`).
- Same conduct for removal as a sanction: consistent (`Models.crimmigration_model`); needed (`removal_value_pos_iff`:
  removal that prevents harm worth more than its cost pays).
- The tie: worker the poorer, total no higher under the tie: consistent (`Models.tied_model`); needed in the clean form
  (`tied_weighing`: the total moves by exactly `m₂ − m₁`).
- Transfers (`Contract.Transfers`) for the charge results; the race (`Space.Race`) for queues: consistent and needed as
  shown in Lex.Employment and Lex.Space (`Space.Models.race_needed`).
- The clean results are exact (`iff`) and have numeric instances (`Models.grant_example`, `Models.removal_example`,
  `Models.hold_example`, `Models.charge_example`).

NOT DERIVABLE, AND THE RANK (no rule is added above the veil)
- The numbers: `k`, `H`, the prospect of removal `q t`, the cost of a period of detention, the net external cost of
  entry, the time to settlement. DEFAULTs below the veil, set by the level that makes the migration rule (I4(7)).
- A fixed cap on detention: not derived; the limit is where the weighing turns (`hold_limit`). DEFAULT backstop: a
  statutory maximum (choice IM6).
- Return to torture abroad and other absolutes of refugee law: Lex.HumanRights' (step 1 and the weighing).

CHOICES MADE: IM1 asylum granted above the error-cost threshold (the benefit of the
doubt); IM2 removal of settled beings on clear and convincing proof; IM3 screens only screen in; IM4 no removal
without a hearing before an independent judge where worth its cost, never summary removal of a claimant to refuge;
IM5 suspensive review; IM6 detention only while it pays, lesser measures first, judicial review at intervals, a
statutory backstop cap, no detention of children; IM7 no removal as a sanction for crime; IM8 entry rationed by a
charge at the net external cost, zero where there is none; IM9 the charge payable from later earnings; IM10 its
proceeds to those who bear the cost; IM11 no individual pricing on unchosen traits, points only as information on
real effects, never as a screen for danger; IM12 sponsorship may pay the charge, visas portable; IM13 settlement after
a time set by the weighing (DEFAULT five years), with the rights of members; IM14 the admitted hold every resident's
rights.
-/
import Lex.Regulation
import Lex.Employment
import Lex.CriminalProcedure
import Lex.Space

open Finset Filter

namespace Lex.Immigration

/-! ## 1. Standards of proof in admission and removal (008.59) -/

section Proof

/-- **The value of granting a claim to refuge, against returning the claimant.** The claimant is, with chance `π` (the
decider's posterior on the evidence), a being that faces the harm `H` if returned (`HumanRights.Refuge`). Where a
restriction on ordinary movers stands under I4(3), admitting a being that is not a refugee costs the others, net of the
mover's own gain, `k > 0`; admitting a refugee costs the same `k` and spares it `H`. The expected value of granting is
`π (H − k) + (1 − π)(− k) = π H − k`. -/
def grantGain (π H k : ℝ) : ℝ := π * H - k

/-- The expected value of granting, written out over the two cases (clean). -/
theorem grantGain_cases (π H k : ℝ) : π * (H - k) + (1 - π) * (-k) = grantGain π H k := by
  unfold grantGain; ring

/-- **Asylum determination as an error-cost problem: grant exactly above the threshold `k / H`** (008.59; clean).
Granting pays exactly when the claimant's chance of being a refugee exceeds the net cost of a wrong grant over the harm
a wrong return does. -/
theorem grant_iff {π H k : ℝ} (hH : 0 < H) : 0 < grantGain π H k ↔ k / H < π := by
  rw [div_lt_iff₀ hH, grantGain]
  constructor <;> intro h <;> linarith

/-- **Where the harm escaped is more than twice the net cost of a wrong grant, the standard is below the balance of
probabilities** (clean): the threshold `k / H` is below `1 / 2`. -/
theorem grantThr_lt_half {H k : ℝ} (hH : 0 < H) (hk : 2 * k < H) : k / H < 1 / 2 := by
  rw [div_lt_iff₀ hH]; linarith

/-- **The graver the harm escaped, the lower the standard** (clean): the threshold falls as `H` rises. -/
theorem grantThr_anti {H H' k : ℝ} (hH : 0 < H) (hHH : H ≤ H') (hk : 0 ≤ k) : k / H' ≤ k / H := by
  rw [div_le_div_iff₀ (by linarith) hH]
  nlinarith [mul_le_mul_of_nonneg_left hHH hk]

/-- **The balance of probabilities returns claimants it should protect** (clean). For a claimant whose chance of being
a refugee lies above `k / H` and at most `1 / 2`, granting pays, and the "more likely than not" rule refuses. -/
theorem balance_refuses {π H k : ℝ} (hH : 0 < H) (h1 : k / H < π) (h2 : π ≤ 1 / 2) :
    0 < grantGain π H k ∧ ¬ (1 / 2 < π) :=
  ⟨(grant_iff hH).2 h1, not_lt.2 h2⟩

/-- **Where no restriction stands, every claimant with any chance of refuge is admitted** (clean): with `k ≤ 0` (the
others' protection does not exceed the mover's gain, I4(3)), granting pays at every positive chance. The claim to
refuge matters only where a restriction on ordinary movers stands. -/
theorem grant_of_no_restriction {π H k : ℝ} (hπ : 0 < π) (hH : 0 < H) (hk : k ≤ 0) : 0 < grantGain π H k := by
  unfold grantGain; nlinarith [mul_pos hπ hH]

/-- **The standard for removal** (008.59; clean; `CriminalProcedure.detain_iff` read for removal). The ground for
removing a being (that a restriction on it stands under I4(3), say that it holds no admission) is true with chance `π`;
removing on a true ground spares the others the net cost `k`, removing on a false ground costs the being `g` (its gain
from staying, at its standing). Removal pays exactly above the threshold `g / (g + k)`. -/
theorem removal_iff {π k g : ℝ} (hgk : 0 < g + k) :
    0 < CriminalProcedure.detainGain π k g ↔ g / (g + k) < π :=
  CriminalProcedure.detain_iff hgk

/-- **Where a wrong removal costs the being more than a wrong stay costs the others, removal needs more than the
balance of probabilities** (clean): `g > k > 0` puts the threshold above `1 / 2` (Woodby v. INS's "clear, unequivocal
and convincing" for settled residents, as an error-cost theorem). -/
theorem removalThr_gt_half {k g : ℝ} (hk : 0 < k) (hkg : k < g) : 1 / 2 < g / (g + k) := by
  rw [lt_div_iff₀ (by linarith)]; linarith

/-- **A screening interview loses no claim that would be granted exactly when its threshold is at most the grant
threshold** (008.59; clean). A screen that sends to a full hearing every claimant whose chance exceeds `θ` passes every
claimant above the grant threshold `t` if and only if `θ ≤ t`. A screen stricter than the standard of the full hearing
(US credible fear "significant possibility" is lower than the asylum standard; an accelerated procedure that refuses
on a higher bar is not) returns claimants who would be granted. -/
theorem screen_safe_iff {θ t : ℝ} : (∀ π : ℝ, t < π → θ < π) ↔ θ ≤ t := by
  constructor
  · intro h
    by_contra hlt
    have hlt' := not_le.1 hlt
    have := h ((t + θ) / 2) (by linarith)
    linarith
  · intro h π hπ
    linarith

end Proof

section ProofVeil

variable {W : World} {C : Contract W}

/-- **The asylum standard set by error costs is superior where worth its cost** (008.59; every chooser weakly, the
utilitarian strictly; Lex.Courts' engine). Read `Courts.Reform C l l'` as the move from the balance of probabilities
(`l`) to the threshold `k / H` (`l'`): the claimants (`parties`) are wrongly returned at the rate `E` under `l` and `E'`
under `l'`, each losing the harm escaped; the wrong grants the lower standard adds cost the receiving members
(`payers`), who stay above every claimant (progressive). Where that cost is below the wrongful returns prevented,
the lower standard is superior. -/
theorem asylum_standard_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b)
    (hE : E' ≤ E) (hlt : R.burden < (E - E') * R.stake case) : C.Superior l' l :=
  R.superior_rates hp h hE hc hlt

end ProofVeil

/-! ## 2. Hearings, expedited removal and the stay of removal (008.59) -/

section Hearings

/-- **Expedited removal is the Mathews balance with the removal at stake** (008.59; clean; `Courts.mathews_iff`).
Removing without a hearing before an independent judge errs at `e₀`, with one at `e₁`; the stake `L` is what a wrong
removal costs the being (its gain from staying, and the harm escaped where it may be a refugee). The hearing is owed
exactly when its cost is below the wrong removals it prevents. -/
theorem expedited_iff (e₀ e₁ L h : ℝ) :
    Courts.mathewsLoss e₁ L h < Courts.mathewsLoss e₀ L 0 ↔ h < (e₀ - e₁) * L :=
  Courts.mathews_iff e₀ e₁ L h

/-- **A claimant to refuge is owed the hearing whenever an ordinary mover is** (clean;
`Courts.mathews_mono_stake`): its stake `g + π H` is at least the ordinary mover's `g`. Summary removal of a being
that claims refuge is never owed less process than summary removal of one that does not. -/
theorem refugee_hearing_of_ordinary {e₀ e₁ g π H h : ℝ} (he : e₁ ≤ e₀) (hπ : 0 ≤ π) (hH : 0 ≤ H)
    (hh : h < (e₀ - e₁) * g) : h < (e₀ - e₁) * (g + π * H) :=
  Courts.mathews_mono_stake he (by nlinarith [mul_nonneg hπ hH]) hh

/-- **The loss of removing before review**: review cannot undo a wrong removal (the being is gone, or harmed abroad),
so the wrong removals (rate `e`, loss `L`) all stand. -/
def removedLoss (e L : ℝ) : ℝ := e * L

/-- **The loss of staying the removal until review**: review catches the share `r` of the wrong removals, and the stay
costs `d` (the others' expected loss while the being stays, the cost of the wait). -/
def stayLoss (e r L d : ℝ) : ℝ := e * (1 - r) * L + d

/-- **A stay pending review pays exactly when its cost is below the wrong removals review would catch** (008.59;
clean). The suspensive effect of an appeal against removal: owed wherever `d < e r L`, and a fortiori wherever the
wrong removal does harm that cannot be undone (`Regulation.exhaust_irreparable`, `HumanRights.return_fails_step0`). -/
theorem stay_better_iff (e r L d : ℝ) : stayLoss e r L d < removedLoss e L ↔ d < e * r * L := by
  have h : stayLoss e r L d - removedLoss e L = d - e * r * L := by unfold stayLoss removedLoss; ring
  constructor <;> intro h' <;> linarith

variable {W : World} {C : Contract W}

/-- **A hearing before removal, or a stay pending review, is superior where worth its cost** (008.59; every chooser
weakly, the utilitarian strictly; `Regulation.hearing_superior` read for removal). Read `Courts.Reform C l l'` as the
move to a law under which no being is removed before an independent judge has heard it (or before review of the
removal order has run), taking the rate of wrong removals from `e₀` to `e₁`, the cost progressively funded. Between
the utilitarian and the cautious chooser the band of `Courts.Reform.band_both_justified` applies as for every
hearing. -/
theorem removal_hearing_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ e₁ : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = e₀ * case b ∧ Courts.mass C R.wrong' b = e₁ * case b)
    (he : e₁ ≤ e₀) (hlt : R.burden < (e₀ - e₁) * R.stake case) : C.Superior l' l :=
  Regulation.hearing_superior R hp hc h he hlt

end Hearings

/-! ## 3. Detention pending a decision or removal (008.59) -/

section Detention

/-- **What one more period of detention pending removal is worth.** In period `t` the removal can still be carried
out with chance `q t`; the being would abscond with chance `f` if released, defeating a removal worth `k` to the
others; the period costs the being `D` (no credit against any sentence: the detention is administrative). -/
def holdGain (q f k D : ℝ) : ℝ := q * f * k - D

/-- **A period of detention pays exactly when its cost is below the removal it secures** (clean): `D < q f k`. Where
the removal is not in prospect (`q = 0`), or the being would not abscond (`f = 0`), detention never pays. -/
theorem hold_iff (q f k D : ℝ) : 0 < holdGain q f k D ↔ D < q * f * k := by
  unfold holdGain; constructor <;> intro h <;> linarith

/-- **No prospect of removal, no detention** (clean). -/
theorem hold_no_prospect {f k D : ℝ} (hD : 0 < D) : ¬ 0 < holdGain 0 f k D := by
  unfold holdGain; simp; linarith

/-- **Detention pending removal ends when removal ceases to be foreseeable** (008.59; clean; Zadvydas v. Davis as a
theorem). If the chance that the removal can still be carried out falls toward zero, every period from some date on
costs the being more than it secures: detention is not justified after that date. -/
theorem hold_ends {q : ℕ → ℝ} {f k D : ℝ} (hq : Tendsto q atTop (nhds 0)) (hD : 0 < D) :
    ∀ᶠ t in atTop, holdGain (q t) f k D < 0 := by
  have h : Tendsto (fun t => q t * f * k - D) atTop (nhds (0 * f * k - D)) :=
    ((hq.mul_const f).mul_const k).sub_const D
  rw [zero_mul, zero_mul, zero_sub] at h
  exact (h.eventually (gt_mem_nhds (show -D < 0 by linarith))).mono fun t ht => by unfold holdGain; exact ht

/-- **The limit exists** (clean): a date after which no period of detention pays. Unlimited administrative detention
is rejected wherever the prospect of removal fades; the limit is where it fades, not a fixed number of days. -/
theorem hold_limit {q : ℕ → ℝ} {f k D : ℝ} (hq : Tendsto q atTop (nhds 0)) (hD : 0 < D) :
    ∃ T, ∀ t ≥ T, ¬ 0 < holdGain (q t) f k D := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hold_ends hq hD)
  exact ⟨T, fun t ht => not_lt.2 (hT t ht).le⟩

/-- **The justified periods form an initial segment** (clean). Where the prospect of removal only fades over time
(`q` antitone), a period that pays makes every earlier one pay: detention is lawful up to its limit and never after,
so it is reviewed periodically and ends at the first review that finds it no longer pays. -/
theorem hold_initial {q : ℕ → ℝ} {f k D : ℝ} (hq : Antitone q) (hfk : 0 ≤ f * k) {t t' : ℕ} (htt : t' ≤ t)
    (h : 0 < holdGain (q t) f k D) : 0 < holdGain (q t') f k D := by
  have h2 : q t * (f * k) ≤ q t' * (f * k) := mul_le_mul_of_nonneg_right (hq htt) hfk
  have e1 : q t * f * k = q t * (f * k) := by ring
  have e2 : q t' * f * k = q t' * (f * k) := by ring
  unfold holdGain at *
  linarith

/-- **The loss under a lesser measure**: reporting duties or a bond cut absconding to `f'`, so the removals defeated
cost the others `q f' k`, and the measure costs the being `c`. Detention (no absconding) costs the being `D`. -/
def reportLoss (q f' k c : ℝ) : ℝ := q * f' * k + c

/-- **Detention beats the lesser measure exactly when its extra cost is below the extra removals it secures**
(clean): `D − c < q f' k`. -/
theorem detain_over_report_iff (q f' k c D : ℝ) : D < reportLoss q f' k c ↔ D - c < q * f' * k := by
  unfold reportLoss; constructor <;> intro h <;> linarith

/-- **A lesser measure that secures the removal as well comes first** (clean): where reporting or a bond leaves no
one absconding (`f' = 0`) and costs the being less than detention, detention never pays
(`CriminalProcedure.detention_not_justified`, bail before detention, is the veil's form). -/
theorem report_first {q k c D : ℝ} (hc : c < D) : reportLoss q 0 k c < D := by
  unfold reportLoss; simp; exact hc

end Detention

/-! ## 4. Removal as an added sanction for crime (008.59; I4(5)) -/

section Crime

/-- **What removing a convicted mover adds to its sentence.** After the sentence the mover would offend again with
chance `ρ`, doing harm `H`; removal prevents the share `δ` of it outright and moves the rest to the beings of the
place it is sent to, who count alike (I4(3)); it costs the mover `g`. -/
def removalValue (δ ρ H g : ℝ) : ℝ := δ * ρ * H - g

/-- **Removal for crime pays only for the harm it prevents, not for the harm it moves** (clean). -/
theorem removal_value_pos_iff (δ ρ H g : ℝ) : 0 < removalValue δ ρ H g ↔ g < δ * ρ * H := by
  unfold removalValue; constructor <;> intro h <;> linarith

/-- **Removal that only moves the harm is rejected** (008.59; clean; utilitarian). Where the risk the mover poses is
carried with it (`δ = 0`: the place it is sent to bears what the place it leaves is spared), removal is a pure loss
`g` to the mover. The repeat risk of an offender is the criminal law's to meet, alike for movers and residents
(I4(5)). -/
theorem removal_displaces {ρ H g : ℝ} (hg : 0 < g) : removalValue 0 ρ H g < 0 := by
  unfold removalValue; simp; linarith

variable {W : World} {C : Contract W}

/-- **Removal as an added sanction is not justified where the sentence alone deters as well** (008.59; every chooser;
the ledger of Lex.CriminalGeneral). Let `lS` punish an offence by the sentence alone and `lR` add removal for movers.
Where the two induce the same conduct (the sentence, sized to the harm, already deters, and a being's outcome turns on
conduct only: removal prevents no harm to anyone), and removal burdens some convicted mover more and no being less,
`lR` is not justified. A resident who committed the same offence would face the sentence only: removal for crime
treats like conduct unlike (I4(5); `International.mover_risk_same`). -/
theorem crimmigration_not_justified (L : Contract.Ledger C) {lS lR : C.Law} (hl : lS ∈ C.feasible)
    (hact : C.act lS = C.act lR) (hb : ∀ s b, L.burden lS s b ≤ L.burden lR s b)
    (hr : ∀ s b, L.receipt lR s b ≤ L.receipt lS s b)
    (hlt : ∃ s b, L.burden lS s b < L.burden lR s b) : ¬ C.Justified lR :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

end Crime

/-! ## 5. Rationing entry where a restriction stands (008.60) -/

section Ration

variable {ι : Type*}

/-- **The surplus of admitting the movers `S`**: each mover's gain `v i` less the net external cost `e i` its entry
imposes on the others (congestion and the use of services net of what it pays in; I4(6)'s real effects). -/
def admitSurplus (S : Finset ι) (v e : ι → ℝ) : ℝ := ∑ i ∈ S, (v i - e i)

/-- **The surplus of an entry charge equal to the external cost**: every applicant in `N` enters exactly when its gain
exceeds the charge, so each contributes `max (v i − e i) 0`. -/
noncomputable def chargeSurplus (N : Finset ι) (v e : ι → ℝ) : ℝ := ∑ i ∈ N, max (v i - e i) 0

/-- **No selection of entrants does better than the charge** (008.60; clean). Whatever rule picks the entrants `S`
among the applicants `N` (points, a quota by lot, a queue, an employer's sponsorship), their surplus is at most what
a charge equal to the external cost yields. -/
theorem admit_le_charge {N S : Finset ι} (hS : S ⊆ N) (v e : ι → ℝ) :
    admitSurplus S v e ≤ chargeSurplus N v e := by
  unfold admitSurplus chargeSurplus
  calc ∑ i ∈ S, (v i - e i) ≤ ∑ i ∈ S, max (v i - e i) 0 := Finset.sum_le_sum fun i _ => le_max_left _ _
    _ ≤ ∑ i ∈ N, max (v i - e i) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg hS fun i _ _ => le_max_right _ _

open Classical in
/-- **The charge selects exactly the movers whose gain exceeds the protection a restriction would give** (clean): the
entrants under the charge are `{i | e i < v i}`, and they reach the bound. This is I4(3) applied mover by mover: the
restriction stands for a mover exactly when the others' protection `e i` strictly exceeds its gain, and at a tie the
mover is free (here it is indifferent, and the surplus is the same). -/
theorem charge_attains (N : Finset ι) (v e : ι → ℝ) :
    admitSurplus (N.filter fun i => e i < v i) v e = chargeSurplus N v e := by
  unfold admitSurplus chargeSurplus
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · exact (max_eq_left (by linarith)).symm
  · exact (max_eq_right (by linarith [not_lt.1 h])).symm

/-- **A selection that excludes a mover worth admitting does strictly worse than the charge** (clean). -/
theorem admit_lt_charge_of_excluded {N S : Finset ι} (hS : S ⊆ N) {v e : ι → ℝ} {i : ι} (hi : i ∈ N) (hiS : i ∉ S)
    (hv : e i < v i) : admitSurplus S v e < chargeSurplus N v e := by
  unfold admitSurplus chargeSurplus
  calc ∑ j ∈ S, (v j - e j) ≤ ∑ j ∈ S, max (v j - e j) 0 := Finset.sum_le_sum fun j _ => le_max_left _ _
    _ < ∑ j ∈ N, max (v j - e j) 0 :=
      Finset.sum_lt_sum_of_subset hS hi hiS (lt_max_of_lt_left (by linarith)) fun j _ _ => le_max_right _ _

/-- **A selection that admits a mover whose entry costs the others more than it gains does strictly worse than the
charge** (clean). Free entry with no charge, where some mover's net external cost exceeds its gain, is such a
selection (`S = N`). -/
theorem admit_lt_charge_of_admitted {N S : Finset ι} (hS : S ⊆ N) {v e : ι → ℝ} {i : ι} (hiS : i ∈ S)
    (hv : v i < e i) : admitSurplus S v e < chargeSurplus N v e := by
  unfold admitSurplus chargeSurplus
  calc ∑ j ∈ S, (v j - e j) < ∑ j ∈ S, max (v j - e j) 0 :=
        Finset.sum_lt_sum (fun j _ => le_max_left _ _) ⟨i, hiS, by rw [max_eq_right (by linarith)]; linarith⟩
    _ ≤ ∑ j ∈ N, max (v j - e j) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg hS fun j _ _ => le_max_right _ _

/-- **Where every mover pays in more than its entry costs the others, the charge is zero and entry free** (clean). With
no net external cost (`e i ≤ 0`, the mover's taxes covering the services it uses and the congestion it causes), every
applicant with a nonnegative gain enters: the charge implements I4's presumption of free movement. -/
theorem charge_free {N : Finset ι} {v e : ι → ℝ} (he : ∀ i ∈ N, e i ≤ 0) (hv : ∀ i ∈ N, 0 ≤ v i) :
    chargeSurplus N v e = admitSurplus N v e := by
  unfold admitSurplus chargeSurplus
  exact Finset.sum_congr rfl fun i hi => max_eq_left (by linarith [he i hi, hv i hi])

/-- **A mover enters under a charge paid up front** if it can pay it and gains more than it. -/
def EntersUpfront (A v c : ℝ) : Prop := c ≤ A ∧ c < v

/-- **A mover enters under a charge paid from what it earns after entry** if it gains more than it. -/
def EntersDeferred (v c : ℝ) : Prop := c < v

/-- **A charge paid up front excludes the poor mover that a deferred charge admits** (008.60; clean). A mover whose
means `A` are below the charge `c`, and whose gain exceeds it, is excluded by an up-front charge and admitted by one
paid out of later earnings. The rationing then sorts by wealth, not by gain (Becker's auction, corrected as
`CriminalProcedure.uniform_detains_poor` corrects the uniform bond). -/
theorem upfront_excludes_poor {A v c : ℝ} (hA : A < c) (hv : c < v) :
    ¬ EntersUpfront A v c ∧ EntersDeferred v c :=
  ⟨fun h => absurd h.1 (not_le.2 hA), hv⟩

/-- **Whoever enters under the up-front charge enters under the deferred one** (clean): deferral only adds entrants
whose gain exceeds the charge. -/
theorem deferred_of_upfront {A v c : ℝ} (h : EntersUpfront A v c) : EntersDeferred v c := h.2

/-- **A queue dissipates the rent of entry** (008.60; clean; Barzel's race lemma, `Space.race_dissipates`). Slots are
given at date `T` to those who joined the queue first; joining at date `t` costs the waiting `w (T − t)`. If no
applicant gains by joining earlier than the last admitted one (`Space.NoPreempt`), the admitted applicant nets
nothing: the queue wastes the whole value `V` of entry in waiting. -/
theorem queue_dissipates {V w T t : ℝ} (h : Space.NoPreempt V (fun x => w * (T - x)) t) :
    V - w * (T - t) ≤ 0 :=
  Space.race_dissipates (c := fun x => w * (T - x)) (t := t) (by fun_prop : Continuous fun x : ℝ => w * (T - x)).continuousWithinAt h

end Ration

section RationVeil

variable {W : World} {C : Contract W}

/-- **A queue (or any race for entry) is not justified where a charge with the proceeds shared out, or a lot, leaves
every applicant better off** (008.60; every chooser; `Space.Race.not_justified`, as `PropertyII.firstPossession_not_justified`
applies it to land). No transfers premise is needed. -/
theorem queue_not_justified [Nonempty C.State] {G : Finset W.Being} {lq : C.Law} {base : W.Being → ℝ} {V : ℝ}
    {c : ℝ → ℝ} {win : C.State → W.Being} {t : C.State → ℝ} {e : C.State → W.Being → ℝ}
    (hR : Space.Race C G lq base V c win t e) {la : C.Law} (hla : la ∈ C.feasible)
    (hgain : ∀ s b, b ∈ G → base b < C.welfare la s b)
    (hout : ∀ s b, b ∉ G → C.welfare lq s b ≤ C.welfare la s b) : ¬ C.Justified lq :=
  hR.not_justified hla hgain hout

/-- **Points, quotas and free entry are not justified where a charge at the external cost is feasible and excludes no
mover worth admitting** (008.60; every chooser, given transfers; `Contract.Transfers.not_justified_of_surplus`). Under
`lQ` the entrants are `S` (chosen by points, by lot, or all applicants), and the total welfare of the beings concerned
(`G`: the applicants and the receiving members) is a constant plus `admitSurplus S v e`; under `lC` a charge at the
external cost admits the movers that gain more than it, and the total is the same constant plus `chargeSurplus N v e`.
If `lQ` excludes some mover whose gain exceeds its external cost, `lQ` is not justified: `lC`, with the gain shared
out, is better for some being and worse for none. -/
theorem quota_not_justified [Nonempty C.State] {ι : Type*} {G : Finset W.Being} {k0 : C.State → ℝ}
    {lQ lC : C.Law} {N S : Finset ι} {v e : ι → ℝ} (hT : Contract.Transfers C G) (hlC : lC ∈ C.feasible)
    (hQ : Contract.Surplus C G k0 lQ (admitSurplus S v e))
    (hC : Contract.Surplus C G k0 lC (chargeSurplus N v e))
    (hout : ∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lC s b) (hS : S ⊆ N) {i : ι} (hi : i ∈ N) (hiS : i ∉ S)
    (hv : e i < v i) : ¬ C.Justified lQ :=
  Contract.Transfers.not_justified_of_surplus hT hlC hQ hC hout (admit_lt_charge_of_excluded hS hi hiS hv)

/-- **Free entry without a charge is not justified where some mover's entry costs the others more than it gains**
(008.60; every chooser, given transfers): the same theorem with `S = N` and an admitted mover with `v i < e i`. The
remedy is the charge, not a ban: the charge excludes exactly the movers a restriction would (I4(3)). -/
theorem free_entry_not_justified [Nonempty C.State] {ι : Type*} {G : Finset W.Being} {k0 : C.State → ℝ}
    {lF lC : C.Law} {N : Finset ι} {v e : ι → ℝ} (hT : Contract.Transfers C G) (hlC : lC ∈ C.feasible)
    (hF : Contract.Surplus C G k0 lF (admitSurplus N v e))
    (hC : Contract.Surplus C G k0 lC (chargeSurplus N v e))
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lC s b) {i : ι} (hi : i ∈ N) (hv : v i < e i) :
    ¬ C.Justified lF :=
  Contract.Transfers.not_justified_of_surplus hT hlC hF hC hout (admit_lt_charge_of_admitted subset_rfl hi hv)

end RationVeil

/-! ## 6. Tied visas, sponsorship, and temporary against permanent admission (008.60) -/

section Tied

/-- **Under a tied visa the employer's loss from portability is at most the worker's gain** (008.60; clean). A worker
tied to employer 1 produces `m₁` there and is paid its reservation wage `wr` (its outside option is to leave the
polity: the monopsony of `Employment.monopsony` with a vertical supply). Free to change employer, it moves to employer 2,
where it produces `m₂ ≥ m₁`, at a wage `wage` between `m₁` (employer 1's best counter-offer) and `m₂`. Employer 1 loses
`m₁ − wr`, the worker gains `wage − wr ≥ m₁ − wr`, employer 2 gains `m₂ − wage ≥ 0`, and the total rises by
`m₂ − m₁`. So the tie fails I4(3)'s weighing: the protection it gives is never more than the gain it takes. -/
theorem tied_weighing {m₁ m₂ wr wage : ℝ} (h1 : m₁ ≤ wage) (h2 : wage ≤ m₂) :
    m₁ - wr ≤ wage - wr ∧ 0 ≤ m₂ - wage ∧ (wage - wr) + (m₂ - wage) - (m₁ - wr) = m₂ - m₁ :=
  ⟨by linarith, by linarith, by ring⟩

variable {W : World} {C : Contract W}

/-- **A visa tied to one employer is not justified where a portable one is feasible** (008.60; every chooser). Let `o`
be the employer (the being behind it) and `a` the worker, of equal standing. If under the tie the worker is no better
off than either is under portability (the worker is the poorer, paid its reservation wage), the pair's total is no
higher under the tie, strictly lower somewhere (`tied_weighing`: `m₂ > m₁`), and no other being (the second employer
included) is better off under the tie, then the portable visa is superior (`Employment.paid_superior`, from
`Contract.superior_of_pair`) and the tie is not justified. -/
theorem tied_not_justified {o a : W.Being} {lT lP : C.Law} (hne : o ≠ a) (hch : C.chance o = C.chance a)
    (hlP : lP ∈ C.feasible)
    (hlow : ∀ s, C.welfare lT s a ≤ C.welfare lP s o ∧ C.welfare lT s a ≤ C.welfare lP s a)
    (htot : ∀ s, C.welfare lT s o + C.welfare lT s a ≤ C.welfare lP s o + C.welfare lP s a)
    (hrest : ∀ s b, b ≠ o → b ≠ a → C.welfare lT s b ≤ C.welfare lP s b)
    (hlt : ∃ s, C.welfare lT s o + C.welfare lT s a < C.welfare lP s o + C.welfare lP s a) :
    ¬ C.Justified lT :=
  Contract.not_justified_of_superior hlP (Employment.paid_superior hne hch hlow htot hrest hlt)

end Tied

section Settle

/-- **A temporary admission turns permanent once the mover's stake in staying outweighs the protection** (008.60;
clean). The mover's gain from staying `g t` grows with the time `t` it has lived in the polity (work, family, ties);
the protection that its removal at the end of a temporary admission gives the others is `P`. Once `g t₀ ≥ P`, a
restriction on staying fails I4(3)'s strict weighing at every later date. -/
theorem settle_after {g : ℕ → ℝ} {P : ℝ} (hg : Monotone g) {t₀ : ℕ} (h0 : P ≤ g t₀) : ∀ t ≥ t₀, ¬ g t < P :=
  fun _ ht => not_lt.2 (h0.trans (hg ht))

/-- **Where ties grow without bound, every temporary admission turns permanent** (clean): from some date on the
mover's gain from staying exceeds any fixed protection. -/
theorem settle_eventually {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) (P : ℝ) : ∀ᶠ t in atTop, P < g t :=
  hg.eventually_gt_atTop P

end Settle

/-! ## 7. Models: consistency under G3, and the premises needed -/

namespace Models

/-- **The asylum threshold, an instance** (clean): with a harm escaped of `10` and a net cost of a wrong grant of `1`,
the threshold is `1/10`; a claimant with chance `1/5` is granted, and the balance of probabilities would refuse it. -/
theorem grant_example : (1 : ℝ) / 10 < 1 / 5 ∧ 0 < grantGain (1 / 5) 10 1 ∧ ¬ (1 / 2 < (1 : ℝ) / 5) := by
  norm_num [grantGain]

/-- **The removal threshold, an instance** (clean): a settled resident who loses `3` if wrongly removed, against a net
cost of `1` to the others if wrongly left: removal needs a chance above `3/4`; at `2/3` it does not pay, at `4/5` it
does. -/
theorem removal_example : ¬ 0 < CriminalProcedure.detainGain (2 / 3) 1 3 ∧
    0 < CriminalProcedure.detainGain (4 / 5) 1 3 := by
  norm_num [CriminalProcedure.detainGain]

/-- **The detention limit, an instance** (clean): the prospect of removal `q t = 1 / (t + 1)`, absconding `f = 1`, a
removal worth `4`, a period of detention costing `1`: detention pays in periods `0, 1, 2` and not from period `3` on. -/
theorem hold_example : (∀ t : ℕ, t ≤ 2 → 0 < holdGain (1 / ((t : ℝ) + 1)) 1 4 1) ∧
    ∀ t : ℕ, 3 ≤ t → ¬ 0 < holdGain (1 / ((t : ℝ) + 1)) 1 4 1 := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have h0 : (t : ℝ) ≤ 2 := by exact_mod_cast ht
    have hp : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    unfold holdGain
    rw [mul_one, div_mul_eq_mul_div, one_mul, sub_pos, lt_div_iff₀ hp]
    linarith
  · have h0 : (3 : ℝ) ≤ t := by exact_mod_cast ht
    have hp : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    unfold holdGain
    rw [mul_one, div_mul_eq_mul_div, one_mul, sub_pos, lt_div_iff₀ hp, not_lt]
    linarith

/-- **The charge against a quota, an instance** (clean): three applicants with gains `3, 1, 2` and an external cost of
`2` each. The charge admits the first alone (surplus `1`); a quota admitting the second and third by points yields
`−1`. -/
theorem charge_example :
    chargeSurplus Finset.univ ![(3 : ℝ), 1, 2] (fun _ => 2) = 1 ∧
      admitSurplus ({1, 2} : Finset (Fin 3)) ![(3 : ℝ), 1, 2] (fun _ => 2) = -1 := by
  refine ⟨?_, ?_⟩
  · simp [chargeSurplus, Fin.sum_univ_three]
    norm_num
  · rw [admitSurplus, Finset.sum_pair (by decide)]
    norm_num

open ThreeActors.Courts3

/-- **A hearing before removal, consistent with G3** (`ThreeActors.Courts3`'s court model with three individuals, one
bad in each state; cost `1/5`, progressively funded): wrong removals fall from `1/2` to `1/4`, and the hearing is
superior (`removal_hearing_superior`). That the hearing must be worth its cost is needed: at a cost above `1/4` both
laws are justified (`Regulation.Models.hearing_band_model`). -/
theorem removal_hearing_model :
    BadMinority (CD (1 / 5) (by norm_num) Set.univ) ∧ (CD (1 / 5) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 5) (by norm_num) (by norm_num) Set.univ
  refine ⟨court_badMinority _ _ _ _ _ _ _, ?_⟩
  refine removal_hearing_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (e₀ := 1 / 2) (e₁ := 1 / 4)
    (RD_rates (by norm_num) Set.univ) (by norm_num) ?_
  rw [RD_burden, RD_stake]
  norm_num

/-- **The lower asylum standard, consistent with G3** (the model of `removal_hearing_model`, cost `1/8`): wrongful
returns fall from `1/2` to `1/4`, and the standard set by error costs is superior (`asylum_standard_superior`). -/
theorem asylum_standard_model :
    BadMinority (CD (1 / 8) (by norm_num) Set.univ) ∧ (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  refine ⟨court_badMinority _ _ _ _ _ _ _, ?_⟩
  refine asylum_standard_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (E := 1 / 2) (E' := 1 / 4)
    (RD_rates (by norm_num) Set.univ) (by norm_num) ?_
  rw [RD_burden, RD_stake]
  norm_num

open ThreeActors.Tax3
open Worlds.Gen3 (B3)

/-- Welfare in the tied-visa model: being `0` is employer 1, being `1` the worker, being `2` employer 2. Under the
tie (`false`) employer 1 has `2` (its base `1` plus the rent `m₁ − wr = 1`), the worker its reservation wage `0`,
employer 2 its base `1`; under portability (`true`) employer 1 has `1`, the worker the wage `2`, employer 2 `2`
(`m₂ − wage = 1` above its base). -/
def wTied (l : Bool) (b : B3) : ℝ :=
  if l then (if b = 0 then 1 else 2) else (if b = 0 then 2 else if b = 1 then 0 else 1)

/-- **The tied visa is not justified, consistent with G3** (`ThreeActors.Tax3.econU3`: three beings, three states, one
bad in each, so every being is bad with chance `1/3`). -/
theorem tied_model : BadMinority (econU3 Bool Set.univ wTied) ∧ ¬ (econU3 Bool Set.univ wTied).Justified false := by
  refine ⟨econU3_badMinority, ?_⟩
  refine tied_not_justified (o := (0 : B3)) (a := (1 : B3)) (lP := true) (by decide) rfl (Set.mem_univ _)
    (fun s => ?_) (fun s => ?_) (fun s b h0 h1 => ?_) ⟨(0 : Fin 3), ?_⟩
  · show wTied false 1 ≤ wTied true 0 ∧ wTied false 1 ≤ wTied true 1
    norm_num [wTied]
  · show wTied false 0 + wTied false 1 ≤ wTied true 0 + wTied true 1
    norm_num [wTied]
  · show wTied false b ≤ wTied true b
    fin_cases b <;> simp_all [wTied]
  · show wTied false 0 + wTied false 1 < wTied true 0 + wTied true 1
    norm_num [wTied]

/-- Welfare in the removal-for-crime model: being `0` is a convicted mover; the sentence alone (`true`) costs it `1`,
the sentence and removal (`false`) `2`; the others are untouched (same conduct, no harm moved). -/
def wCrim (l : Bool) (b : B3) : ℝ := if b = 0 then (if l then -1 else -2) else 0

/-- **Removal as an added sanction is not justified, consistent with G3** (`crimmigration_not_justified` with the
trivial ledger, which books each being's welfare as a negative burden). -/
theorem crimmigration_model :
    BadMinority (econU3 Bool Set.univ wCrim) ∧ ¬ (econU3 Bool Set.univ wCrim).Justified false := by
  refine ⟨econU3_badMinority, ?_⟩
  refine crimmigration_not_justified (Contract.Ledger.trivial _) (lS := true) (Set.mem_univ _) rfl
    (fun s b => ?_) (fun s b => le_rfl) ⟨(0 : Fin 3), (0 : B3), ?_⟩
  · show -wCrim true b ≤ -wCrim false b
    unfold wCrim; split_ifs <;> norm_num at *
  · show -wCrim true 0 < -wCrim false 0
    norm_num [wCrim]

end Models

end Lex.Immigration
