/-
# Civil gaps, second part

Results for paragraphs of the civil chapter that the existing modules left open.

1. **Damages for a failure of easy rescue** (Article V120). Damages owed to the victim add to the sanction, so they
   change a self-interested bystander's choice exactly where the sanction alone does not deter; they enforce the duty
   with less deadweight loss than a sanction alone; and where they induce the rescue the duty with damages is superior.
2. **The exceptions' gains** (Articles V17(2), V52(6), V56(4), V140(2), V159(1), V186(2)): a theorem for what each
   exception gains, in a clean model.
3. **The group net gain of an exclusion, in general** (Article V22(3)): unequal gains, losses and chances.
4. **Strict joint liability with an insolvent injurer** (Article V49): the solvent injurer's care.
5. **Purchase-money priority beyond one model** (Article V128): the premise `Contract.Saving` derived from the
   lenders' and debtor's positions in every state, and the first lender's situational monopoly.
6. **Creditors who cannot spread risk, without the premise that the others are no worse** (Articles V84(2), V153(3)):
   every chooser weakly prefers protection when the transfers it makes run from the better-off to the worse-off in
   each state; otherwise a cautious chooser can reject it.
7. **Damages capped at what the being can pay, against discharge alone** (Article V44(3)).
8. **Liability rules against property rules** (Article V4(5)): the court's overvaluation against the cost of
   bargaining.
9. **One premise for fraud, duress and lossy transfers** (Articles V40, V41).
10. **Reporting wrongdoing at work** (Part XIII, whistleblowers outside tax): protection against retaliation
    widens the reports a worker makes, and raises detection; a report in bad faith stays unprofitable under a
    sanction.
11. **Lockouts** (Part XIII): under bargaining with full information the right to lock out moves only the division
    of the surplus; a stoppage that happens is a pure loss.
12. **Premise B of common control, consistent non-trivially** (Article V102): a model in which power differs between
    the laws and welfare follows the power in bad hands.
13. **Lineage estates and the separation of control from lineage, in one statement** (Article V152).
14. **A time structure for "forked after the act"** (Article V112(4)): a fork history from which the premise of
    identity for acts (`Lineages.Identity`) is built, its `shares` being exactly the doer and the copies forked from
    it after the act.
-/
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

open Finset

namespace Lex.CivilGapsII

/-! ## 1. Damages for a failure of easy rescue (Article V120) -/

section RescueDamages

/-- **A bystander rescues exactly when the rescue costs it no more than the sanction and the damages it expects**
(I1): with a sanction `F` imposed with chance `p` and damages `D` owed to the victim with chance `q`, a self-interested
bystander whose rescue costs `c` rescues iff `c ≤ p F + q D`. -/
theorem rescues_damages_iff {c p F q D : ℝ} :
    CriminalGeneral.Rescues c 1 (p * F + q * D) ↔ c ≤ p * F + q * D := by
  unfold CriminalGeneral.Rescues
  rw [one_mul]

/-- **Damages change the bystander's choice exactly in the band where the sanction alone does not deter** (Article
V120): the sanction alone leaves the bystander passive and the sanction with damages makes it rescue iff
`p F < c ≤ p F + q D`. -/
theorem damages_change_iff {c p F q D : ℝ} :
    (¬ CriminalGeneral.Rescues c p F ∧ CriminalGeneral.Rescues c 1 (p * F + q * D)) ↔
      p * F < c ∧ c ≤ p * F + q * D := by
  unfold CriminalGeneral.Rescues
  rw [one_mul, not_le]

/-- **The band is not empty where damages are owed with some chance**: for every sanction and every positive expected
award there is a rescue cost the sanction alone does not reach and the damages do. -/
theorem damages_band_nonempty {p F q D : ℝ} (hqD : 0 < q * D) :
    ∃ c, p * F < c ∧ c ≤ p * F + q * D :=
  ⟨p * F + q * D, by linarith, le_rfl⟩

/-- **Damages lower the least sanction that makes the bystander rescue**: from `c / p` to `(c - q D) / p`. -/
theorem damages_lower_least {c p q D : ℝ} (hp : 0 < p) (hqD : 0 < q * D) : (c - q * D) / p < c / p :=
  div_lt_div_of_pos_right (by linarith) hp

/-- **Damages enforce the duty with less deadweight loss** (utilitarian; premises I and I2, as
`CriminalGeneral.duty_pays_iff`). Of the bystanders the duty reaches, a share `σ` is self-interested and rescues
(saving `H` at the cost `c`) and a share `ρ` acts on impulse and does not. Where a sanction alone must carry the whole
deterring expected burden `c`, the impulsive bear `c`, a pure loss; where damages owed to the victim carry the part
`q D ≤ c`, only the sanction's part `c - q D` is lost, the damages being a transfer to the victim. The duty's gain
rises by `ρ q D`. -/
theorem damages_less_loss (σ ρ c H q D : ℝ) :
    σ * (H - c) - ρ * (c - q * D) = (σ * (H - c) - ρ * c) + ρ * (q * D) := by
  ring

/-- Strictly, where some bystanders act on impulse and damages are owed with some chance. -/
theorem damages_less_loss_strict {σ ρ c H q D : ℝ} (hρ : 0 < ρ) (hqD : 0 < q * D) :
    σ * (H - c) - ρ * c < σ * (H - c) - ρ * (c - q * D) := by
  nlinarith

variable {W : World} {C : Contract W}

/-- **A rescue that damages induce is a rescue in the sense of the duty** (`CriminalGeneral.RescueAt`): where under
`lN` the bystander `r` stays passive (welfare `w`) and the victim `v` bears the harm (`w - H`), and under `lD` damages
make `r` rescue at the cost `c ≤ H` (welfare `w - c`) and `v` is spared (`w`), the pair is as the duty of easy rescue
requires. -/
theorem rescueAt_of_damages {lN lD : C.Law} {s : C.State} {r v : W.Being} {w c H : ℝ} (hcH : c ≤ H) (hc : 0 ≤ c)
    (hrN : C.welfare lN s r = w) (hvN : C.welfare lN s v = w - H) (hrD : C.welfare lD s r = w - c)
    (hvD : C.welfare lD s v = w) : CriminalGeneral.RescueAt C lN lD s r v := by
  unfold CriminalGeneral.RescueAt
  rw [hrN, hvN, hrD, hvD]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Damages for a failure of easy rescue: the law with them is superior, and the law without them is not justified
(every chooser weakly, the utilitarian strictly)** (Article V120). Two beings of equal standing; in each state either
nothing changes for them, or one is in peril and the other, whom only the damages make act (`damages_change_iff`),
rescues at a cost `c s ≤ H s` it bears from welfare `w s`, while the victim is spared the harm; in some state the
rescue costs less than it saves; nobody else is worse off. -/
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

/-! ## 2. The exceptions' gains -/

section Exceptions

/-- **Money and bearer instruments (Article V17(2)).** For money the holder cannot check title at any proportionate
cost (`kB` high) while the owner guards it at `aO < kB`: putting the loss on the owner, so that the good-faith holder
of money keeps it even if it was stolen, costs least, strictly where guarding is worth it. -/
theorem money_exception_gain {aO kB L : ℝ} (h : aO < kB) (hL : aO < L) :
    PropertyII.borne aO L < PropertyII.borne kB L :=
  PropertyII.cheaper_avoider_lt h hL

/-- **Mere conduits (Article V52(6)).** A network that only transmits or caches content cannot remove one item on
notice (`ν = 0`: notice removes no unlawful harm it carries); notice and takedown imposed on it then only loses lawful
content wrongly removed and costs the procedure, so it is never better than immunity, and worse where it costs
something. -/
theorem conduit_immunity {q v H φ κ c : ℝ} (hlaw : 0 ≤ (1 - q) * v * φ * (1 - κ)) (hc : 0 ≤ c) :
    Intermediaries.ntW q v H 0 φ κ c ≤ Intermediaries.immW q v H := by
  have h := Intermediaries.nt_sub_imm q v H 0 φ κ c
  linarith

/-- Strictly, where the procedure costs something. -/
theorem conduit_immunity_strict {q v H φ κ c : ℝ} (hlaw : 0 ≤ (1 - q) * v * φ * (1 - κ)) (hc : 0 < c) :
    Intermediaries.ntW q v H 0 φ κ c < Intermediaries.immW q v H := by
  have h := Intermediaries.nt_sub_imm q v H 0 φ κ c
  linarith

/-- **Development risks (Article V56(4)).** Where no knowledge available when the product was put into circulation
could have revealed the defect, no care the producer can take lowers the chance of harm (`Δb = 0`); liability then
deters no costly care, whatever the producer's assets and the harm. It only insures, which buyers can do themselves. -/
theorem devRisk_no_deterrence {c q A h : ℝ} (hc : 0 < c) : ¬ CostBenefit.Deters c 0 q A h := by
  intro hD
  have : c ≤ 0 * CostBenefit.liabPerHarm q A h := hD
  rw [zero_mul] at this
  linarith

/-- **Products outside approval (the exception to Article V56(4)).** Where the seller cannot be deterred by
liability, the approval test with all its costs beats liability exactly when it costs less than the harm it prevents
and the suits it saves (`Health.approval_iff`). -/
theorem outsideApproval_gain {c Δb q A h p₀ p₁ k r e lag : ℝ} (hnd : ¬ CostBenefit.Deters c Δb q A h)
    (hlt : c + (r + e + lag) < (p₀ - p₁) * h + p₀ * k) :
    Health.costApprove c p₁ h r e lag < CostBenefit.costLiab c p₀ p₁ h k (CostBenefit.liabCare c Δb q A h) :=
  Health.approval_iff.2 (Or.inl ⟨hnd, hlt⟩)

/-- **Contemporaneous exchanges and ordinary-course payments (Article V140(2)).** A payment `t` for new value `v = t`
never lowers what the other creditors receive: avoiding it gains them nothing, and would deter the dealings that keep
the debtor's business going. -/
theorem exchange_not_harmful (A D t : ℝ) : ¬ min (A - t + t) D < min A D := by
  intro h
  rw [CorporationsII.transfer_harm_iff] at h
  exact lt_irrefl t h.1

/-- **Maintenance only for need the union caused (Article V159(1)).** A duty to support a former member in need the
union did not cause is a cost `m > 0` attached to forming a union; a member values a union at `u`. Some unions worth
forming (`0 < u`) are then not formed (`u - m ≤ 0`), while support for need the union caused compensates a loss the
union itself made (`Family.cohen`). -/
theorem support_deters_union {m : ℝ} (hm : 0 < m) : ∃ u, 0 < u ∧ u - m ≤ 0 :=
  ⟨m, hm, by linarith⟩

/-- The union-caused part: compensation makes the efficient specific investments that exit without compensation
leaves unmade (`Family.cohen`). -/
theorem unionCaused_gain {q R : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hR : 0 < R) :
    ∃ k, 0 < k ∧ k < R ∧ (1 - q) * R - k < 0 ∧ 0 < R - k :=
  Family.cohen hq hq1 hR

/-- **Self-settled trusts (Article V186(2)).** A settlor that puts `t` of its own assets in a trust for itself and
receives nothing for them (`v = 0`) harms its creditors exactly when it gives something and is left unable to pay
(`CorporationsII.transfer_harm_iff`): the shield is a transfer from the creditors, against whom no notice prices it,
since the settlor is both the one who borrows and the one who shields. -/
theorem selfSettled_harm_iff {A D t : ℝ} : min (A - t + 0) D < min A D ↔ 0 < t ∧ A - t < D := by
  rw [CorporationsII.transfer_harm_iff, add_zero]

end Exceptions

/-! ## 3. The group net gain of an exclusion, in general (Article V22(3)) -/

section ExclusionGeneral

variable {W : World} {C : Contract W} [DecidableEq W.Being]

/-- **Premise (an exclusion, general form).** Under `lz` each incumbent `b ∈ I` gains `g b ≥ 0` and each mover
`b ∈ M` loses `d b ≥ 0`, against the open law `lo`, in every state; nobody else is affected. The incumbents stand at or
above `mid` under `lo`, the movers at or below it. Unlike `PropertyII.Exclusion`, gains, losses and chances may differ
from being to being. -/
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

/-- **The group net gain, in general.** Over every long enough horizon the veil-weighted net gain of an exclusion is
`P · (∑_{b ∈ I} chance b · g b - ∑_{b ∈ M} chance b · d b)`, with `P` the total weight of the states: each being's
gain or loss counted at its own standing. -/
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

/-- An exclusion in the general form is a regressive move (`Contract.Regressive`). -/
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

/-- **An exclusion whose weighted cost to the movers is at least its weighted gain to the incumbents is not justified
(every chooser), in general** (Article V22(3)): some mover loses, and
`∑_{I} chance · g ≤ ∑_{M} chance · d`. -/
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

/-! ## 4. Strict joint liability with an insolvent injurer (Article V49) -/

section InsolventInjurer

variable {α β : Type*}

open Contract in
/-- **With one injurer unable to pay, joint and several strict liability gives the solvent one the efficient
response** (Article V49(1)). Injurer `B` has no assets; under joint and several strict liability the victim recovers
the whole expected harm `π a b · h` from `A`, whose cost is then `ca a + π a b · h`: for any care `b` of the insolvent
injurer, `A` minimizes its own cost exactly when it minimizes the social cost given `b`. -/
theorem joint_insolvent_efficient_response {ca : α → ℝ} {cb : β → ℝ} {π : α → β → ℝ} {h : ℝ} {b : β} {a : α} :
    Minimizes (fun a' => ca a' + π a' b * h) a ↔ Minimizes (fun a' => Torts.socialCost2 ca cb π h a' b) a := by
  have e : (fun a' => Torts.socialCost2 ca cb π h a' b) = fun a' => (ca a' + π a' b * h) + cb b := by
    funext a'
    unfold Torts.socialCost2
    ring
  rw [e, Torts.minimizes_add_const]

open Contract in
/-- **Several liability leaves the solvent injurer more risk** (Article V49(1)): under several liability it bears
only its share `θ < 1` of the harm, the insolvent injurer's share going unpaid; its chosen risk is then at least the
risk it chooses under joint and several liability. -/
theorem several_insolvent_more_risk {ca : α → ℝ} {π : α → β → ℝ} {h θ : ℝ} (hh : 0 < h) (hθ : θ < 1) {b : β}
    {aS aJ : α} (hS : Minimizes (fun a' => ca a' + π a' b * (θ * h)) aS)
    (hJ : Minimizes (fun a' => ca a' + π a' b * h) aJ) : π aJ b ≤ π aS b :=
  Torts.risk_antitone_harm (c := ca) (π := fun a' => π a' b) (by nlinarith) hS hJ

/-- **The insolvent injurer is deterred by neither rule**: bearing nothing, it minimizes its cost of care alone under
both; joint and several liability changes only the solvent injurer's incentive and the victim's recovery
(`TortsII.joint_protects`). -/
theorem insolvent_undeterred {cb : β → ℝ} {π : β → ℝ} {b : β} :
    Minimizes (fun b' => cb b' + π b' * 0) b ↔ Minimizes cb b := by
  simp only [mul_zero, add_zero]

end InsolventInjurer

/-! ## 5. Purchase-money priority beyond one model (Article V128) -/

section PurchaseMoney

open CommercialFinance

/-- **The first lender's situational monopoly.** Without purchase-money priority, where the overhang leaves any new
lender short (`CommercialFinance.overhang_blocks`), only the first lender can finance the project. On any terms that
repay it at least the loan (`R ≥ I`) on top of its old claim, the debtor keeps no more than under purchase-money
priority, where competing lenders are repaid exactly the loan. -/
theorem debtor_monopoly_le {A V D I R : ℝ} (hR : I ≤ R) :
    max (A + V - (D + R)) 0 ≤ max (A + max (V - I) 0 - D) 0 :=
  max_le_max (by linarith [le_max_left (V - I) 0]) le_rfl

/-- And strictly, where the first lender takes more than the loan and the debtor is left solvent with something under
purchase-money priority. -/
theorem debtor_monopoly_lt {A V D I R : ℝ} (hR : I < R) (hpos : 0 < A + V - I - D) :
    max (A + V - (D + R)) 0 < max (A + max (V - I) 0 - D) 0 := by
  have h1 : A + V - I - D ≤ A + max (V - I) 0 - D := by linarith [le_max_left (V - I) 0]
  refine lt_of_lt_of_le (max_lt (by linarith) (by linarith)) (le_max_of_le_left h1)

variable {W : World} {C : Contract W}

/-- **Premise (purchase-money finance, every state).** The first lender `f`, a new lender `n` and the debtor `d`; in
each state old assets `A s`, a first claim `D s`, a project costing `I s ≤ V s`, its value. Under `lN` (no
purchase-money priority) the overhang blocks the project (no outside lender lends; the first lender, if it finances,
does so on its own terms, `debtor_monopoly_le`); here it is not financed: `f` receives `min A D`, `n` nothing, the
debtor `max (A - D) 0`. Under `lP` the project is financed by `n`: `f` receives `firstPM`, `n` breaks even, the debtor
`max (A + max (V - I) 0 - D) 0`. Each position is added to a common base `w s b`; nobody else is worse off under `lP`.
-/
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

/-- **`PMFinance` gives the premise `Contract.Saving`**, with the first lender as the saver: what was assumed in the
article's derivation is derived here from the positions, in every state and for any numbers. -/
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

/-- **The law without purchase-money priority is not justified (every chooser, no transfers needed), in general**
(Article V128): wherever the positions are as in `PMFinance`, through `CommercialFinance.noPM_not_justified`. -/
theorem PMFinance.not_justified (h : PMFinance C lN lP f n d A V D I w) (hf : lP ∈ C.feasible) :
    ¬ C.Justified lN :=
  noPM_not_justified h.saving hf

end PurchaseMoney

/-! ## 6. Creditors who cannot spread risk (Articles V84(2), V153(3)) -/

section Spread

variable {W : World} {C : Contract W}

/-- **Protection of a creditor who cannot spread risk, without the premise that the others are no worse off in
every state** (Articles V84(2), V153(3); every chooser weakly). The protected creditor `o` is owed `v` and bears the
shortfall `sf s` without protection; with protection it bears the fixed price `m`, and a creditor `d` that spreads the
risk bears the difference `sf s - m` (paying where the shortfall is large, keeping the price where it is small). The
two have equal chance. Where in each state the transfer runs from the better-off to the worse-off without overshooting
(`d` keeps at least `v - m` in states where it pays; `o` keeps at least what `d` has in states where `o` pays), every
chooser weakly prefers protection. -/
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

/-- **Without that condition a cautious chooser can reject protection** (clean). A protected creditor with `3` that
loses `0` or `2` (price `1`), and a spreading creditor with `0`: without protection the worst outcome is `0`; with it
the spreading creditor falls to `-1` where the shortfall is large. The utilitarian is indifferent (the totals are
equal), and the maximin chooser prefers no protection: the premise on the others, or the condition of
`spread_prefers`, is needed. -/
theorem spread_can_hurt :
    min (min ((3 : ℝ) - 0) (3 - 2)) (min 0 0) = 0 ∧
      min (min ((3 : ℝ) - 1) (3 - 1)) (min (0 - (0 - 1)) (0 - (2 - 1))) = -1 ∧
      ((3 : ℝ) - 0) + 0 + ((3 - 2) + 0) = ((3 - 1) + (0 - (0 - 1))) + ((3 - 1) + (0 - (2 - 1))) := by
  norm_num

end Spread

/-! ## 7. Damages capped at what the being can pay (Article V44(3)) -/

section Cap

/-- What the counterparty recovers when a being with assets `A ≥ 0` leaves an agreement owing damages `X`: under the
cap, the damages up to the assets; under discharge alone, the being pays what it has and the rest is discharged. The
two recoveries are the same, `min X A`, so a counterparty that prices the risk prices it the same under both. -/
theorem cap_same_recovery (X A : ℝ) : min X A = X - max (X - A) 0 := by
  rcases le_total X A with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

/-- **The cap saves the discharge procedure** (Article V44(3)). The leaving being keeps `A - min X A` under the cap;
under discharge alone it keeps the same less the cost `k ≥ 0` of the procedure (and the stigma it carries) whenever
the damages exceed its assets. So the cap is never worse for the being, and the counterparty recovers the same
(`cap_same_recovery`). -/
theorem cap_ge_discharge {X A k : ℝ} (hk : 0 ≤ k) :
    A - min X A - (if A < X then k else 0) ≤ A - min X A := by
  split_ifs <;> linarith

/-- Strictly, where the damages exceed the assets and the procedure costs something. Where nothing is lost by
discharge (`k = 0`) the cap adds nothing to Article V149: it states its result. -/
theorem cap_gt_discharge {X A k : ℝ} (hk : 0 < k) (hX : A < X) :
    A - min X A - (if A < X then k else 0) < A - min X A := by
  rw [ite_eq_left hX]; linarith

end Cap

/-! ## 8. Liability rules against property rules (Article V4(5)) -/

section LiabilityProperty

/-- The loss under a property rule, against the best use of the right: the holder values it at `vA`, the taker at
`vB`, and bargaining costs `t ≥ 0`. A transfer worth less than `t` does not happen (losing `vB - vA`); one worth more
happens and costs `t`. -/
noncomputable def lossProperty (vA vB t : ℝ) : ℝ := min (max (vB - vA) 0) t

/-- The loss under a liability rule: the taker may take on paying the court's valuation `vA + ε`, where `ε ≥ 0` is
the court's overvaluation. A taking worth less than the award does not happen; there is no bargaining. -/
noncomputable def lossLiability (vA vB ε : ℝ) : ℝ := if vA < vB ∧ vB < vA + ε then vB - vA else 0

/-- **Where the court's overvaluation is at most the cost of bargaining, the liability rule loses no more** (Article
V4(5)): `lossLiability ≤ lossProperty` whenever `ε ≤ t`, with `0 ≤ t`. -/
theorem liability_le_of_err_le {vA vB t ε : ℝ} (ht : 0 ≤ t) (hεt : ε ≤ t) :
    lossLiability vA vB ε ≤ lossProperty vA vB t := by
  unfold lossLiability lossProperty
  split_ifs with h
  · rw [max_eq_left (by linarith [h.1])]
    exact le_min le_rfl (by linarith [h.2])
  · exact le_min (le_max_right _ _) ht

/-- **Strictly, where bargaining costs something and the taker values the right by more than that cost**: the
liability rule moves the right at no cost, the property rule at the cost `t`. -/
theorem liability_lt_of_large {vA vB t ε : ℝ} (ht : 0 < t) (hεt : ε ≤ t) (hB : vA + t < vB) :
    lossLiability vA vB ε < lossProperty vA vB t := by
  unfold lossLiability lossProperty
  rw [ite_eq_right (fun h => by linarith [h.2]), max_eq_left (by linarith), min_eq_right (by linarith)]
  exact ht

/-- **Where the court overvalues by more than bargaining costs, the property rule can lose less** (Article V4(5)):
a taking worth between `t` and `ε` happens under the property rule at the cost `t` and not at all under the liability
rule. -/
theorem property_lt_of_err_gt {vA vB t ε : ℝ} (ht : 0 ≤ t) (h1 : vA + t < vB) (h2 : vB < vA + ε) :
    lossProperty vA vB t < lossLiability vA vB ε := by
  unfold lossLiability lossProperty
  rw [ite_eq_left ⟨by linarith, h2⟩, max_eq_left (by linarith), min_eq_right (by linarith)]
  linarith

/-- **Where bargaining is free the property rule is best**: it loses nothing, and the liability rule never gains. -/
theorem property_free_best (vA vB ε : ℝ) : lossProperty vA vB 0 ≤ lossLiability vA vB ε := by
  unfold lossLiability lossProperty
  rw [min_eq_right (le_max_right _ _)]
  split_ifs with h
  · linarith [h.1]
  · exact le_rfl

variable {W : World} {C : Contract W}

/-- **In the contract, given transfers, the rule that loses more is not justified (every chooser)** (Article V4(5)).
The holder and the taker share a total `κ s` less the rule's loss; nobody else is worse off under the other rule.
With `liability_lt_of_large` or `property_lt_of_err_gt` this decides the choice wherever the court's error and the
cost of bargaining can be compared; which is larger is empirical. -/
theorem lossier_rule_not_justified [Nonempty C.State] {G : Finset W.Being} {lX lY : C.Law} {κ : C.State → ℝ}
    {LX LY : ℝ} (hT : Contract.Transfers C G) (hlY : lY ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lY s b)
    (hX : ∀ s, Contract.total C G lX s = κ s + -LX) (hY : ∀ s, Contract.total C G lY s = κ s + -LY)
    (hlt : LY < LX) : ¬ C.Justified lX :=
  Contract.Transfers.not_justified_of_total hT hlY hout hX hY (by linarith)

end LiabilityProperty

/-! ## 9. One premise for fraud, duress and lossy transfers (Articles V40, V41) -/

section DefectiveTransfer

variable {W : World} {C : Contract W}

/-- **Premise (a defective transfer).** In the states `when s` the law `lE` moves welfare from `y` to `x`, leaving `y`
no better off than either party under `lV`, and the pair gets less in total; in the other states it gives each no
more; every other being is no better off; and such a state occurs. This is `ContractsII.LossyTransfer` itself; the
point is that, read with `when s` the states in which the perpetrator is bad, it also gives
`Contracts.ConsentDefect`. -/
abbrev DefectiveTransfer (C : Contract W) (x y : W.Being) (lE lV : C.Law) (when : C.State → Prop) : Prop :=
  ContractsII.LossyTransfer C x y lE lV when

/-- **A defective transfer in the states where the perpetrator is bad is a consent defect** (Article V40): the one
premise gives `Contracts.ConsentDefect` as well as `ContractsII.LossyTransfer` (Article V41). -/
theorem DefectiveTransfer.consentDefect {x y : W.Being} {lE lV : C.Law}
    (h : DefectiveTransfer C x y lE lV (C.bad · x)) : Contracts.ConsentDefect C x y lE lV :=
  ⟨h.loser, fun s hs => (h.loss s hs).le, h.other, h.rest⟩

/-- **Conversely, a consent defect that costs something in every state where the perpetrator is bad, which occurs, is
a lossy transfer** in those states: the two premises are one where the defect is not free. -/
theorem consentDefect_lossy {x y : W.Being} {lE lV : C.Law} (h : Contracts.ConsentDefect C x y lE lV)
    (hloss : ∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y)
    (hocc : ∃ s, C.bad s x) : ContractsII.LossyTransfer C x y lE lV (C.bad · x) :=
  ⟨h.victim_low, hloss, h.else_le, h.rest, hocc⟩

/-- **Under the one premise both articles' verdicts follow** (every chooser weakly, the utilitarian strictly, for
parties of equal standing): voidability is superior, and enforcement is not justified where voidability is
feasible. -/
theorem DefectiveTransfer.superior {x y : W.Being} {lE lV : C.Law} {when : C.State → Prop}
    (h : DefectiveTransfer C x y lE lV when) (hxy : x ≠ y) (hch : C.chance x = C.chance y) :
    C.Superior lV lE :=
  ContractsII.LossyTransfer.superior h hxy hch

end DefectiveTransfer

/-! ## 10. Reporting wrongdoing at work (Part XIII, whistleblowers outside tax) -/

section Reporting

/-- A worker who knows of a wrong reports it when what it gains from the report, `R` (a reward, or the value it puts
on stopping the wrong), covers its cost `c` and the retaliation it expects: dismissal or a loss `r` with chance `q`
(I1). -/
def Reports (R c q r : ℝ) : Prop := c + q * r ≤ R

/-- **Protection against retaliation widens the reports made.** Where protection (voiding a retaliatory dismissal and
awarding damages) lowers the chance of retaliation from `q` to `q' ≤ q`, every report made without it is made with
it. -/
theorem protection_keeps_reports {R c q q' r : ℝ} (hq : q' ≤ q) (hr : 0 ≤ r) (h : Reports R c q r) :
    Reports R c q' r := by
  unfold Reports at *
  nlinarith

/-- **And it changes the worker's choice exactly in the band** `c + q' r ≤ R < c + q r`. -/
theorem protection_changes_iff {R c q q' r : ℝ} :
    (¬ Reports R c q r ∧ Reports R c q' r) ↔ c + q' * r ≤ R ∧ R < c + q * r := by
  unfold Reports
  rw [not_le]
  exact And.comm

/-- **Reports raise detection** (as `TaxAdmin.insider_detection`): with other means detecting with chance `p ≤ 1` and
insiders reporting what they miss with chance `ρ ≥ 0`, detection is at least `p`; so the least deterring sanction for
the wrong falls (`TaxAdmin.insider_lowers_penalty`). -/
theorem reports_raise_detection {p ρ : ℝ} (hp : p ≤ 1) (hρ : 0 ≤ ρ) : p ≤ p + (1 - p) * ρ :=
  TaxAdmin.insider_detection hp hρ

/-- **A false report stays unprofitable** where the reward times the chance of a court's error is at most the
expected sanction for a report in bad faith (as `TaxAdmin.false_report_unprofitable_iff`): protection covers reports in
good faith only. -/
theorem false_report_iff {R e q P : ℝ} : R * e - q * P ≤ 0 ↔ R * e ≤ q * P :=
  TaxAdmin.false_report_unprofitable_iff

end Reporting

/-! ## 11. Lockouts (Part XIII) -/

section Lockout

/-- The split of a surplus `S` under bargaining in which each side gets its threat point (`dW` for the workers, what a
strike leaves them; `dE` for the employer, what a lockout leaves it) and half of what is left. -/
noncomputable def splitW (S dW dE : ℝ) : ℝ := dW + (S - dW - dE) / 2

/-- The employer's part of that split. -/
noncomputable def splitE (S dW dE : ℝ) : ℝ := dE + (S - dW - dE) / 2

/-- **The right to lock out moves only the division.** Whatever the threat points, the parties together get the whole
surplus: a right that raises the employer's threat point changes who gains, not how much is made. Given transfers the
contract does not choose between the right and its absence on this ground; the question belongs to the redistribution
(as Article V4(3) for assignments). -/
theorem lockout_total (S dW dE : ℝ) : splitW S dW dE + splitE S dW dE = S := by
  unfold splitW splitE; ring

/-- **What a lockout right gives the employer it takes from the workers**: raising the employer's threat point by
`Δ` raises its part by `Δ/2` and lowers the workers' by `Δ/2`. -/
theorem lockout_shift (S dW dE Δ : ℝ) :
    splitE S dW (dE + Δ) = splitE S dW dE + Δ / 2 ∧ splitW S dW (dE + Δ) = splitW S dW dE - Δ / 2 := by
  unfold splitW splitE; constructor <;> ring

/-- **A stoppage that happens is a pure loss**: if a strike or lockout lasting a share `τ` of the period happens
(where the parties' information differs), the parties together get `(1 - τ) S < S` for `S > 0`, `0 < τ`. A rule
that shortens stoppages without moving the threat points (mediation, a cooling-off period) raises the total. -/
theorem stoppage_loss {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) : (1 - τ) * S < S := by
  nlinarith

end Lockout

/-! ## 12. Premise B consistent non-trivially (Article V102) -/

section BadHandsModel

open Corporations.Models

/-- Welfare in the model: under the law `true` being `0` holds all power, which is in bad hands in state `0` (welfare
`5`) and in good hands in state `1` (`10`); under `false` power is split evenly, half of it in bad hands in each state
(`15/2`). -/
noncomputable def wfB : Bool → Fin 2 → Fin 2 → ℝ := fun l s _ => if l then (if s = 0 then 5 else 10) else 15 / 2

/-- Power in the model: under `true` being `0` holds all of every domain, under `false` each being holds half; the
entity holds none. -/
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

/-- The model: `Corporations.Models.mk` with power spread as `powB`. Every axiom holds. -/
noncomputable abbrev cB : Contract world2 :=
  { mk wfB (fun l s b => by unfold wfB; split_ifs <;> norm_num)
      (fun l s b => by unfold wfB; split_ifs <;> norm_num) with
    power := powB
    power_nonneg := powB_nonneg
    power_total := fun l s d H => by
      calc ∑ h ∈ H, powB l s d h ≤ ∑ h : Fin 2 ⊕ Unit, powB l s d h :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun h _ _ => powB_nonneg l s d h
        _ = 1 := powB_univ l s d }

/-- The controller of each holder: a being controls itself; the entity is controlled by being `0`. -/
def ownerB : Fin 2 ⊕ Unit → Fin 2 := fun h => Sum.elim id (fun _ => 0) h

open Classical in
/-- **Premise B holds non-trivially, with premise L** (Article V102). In `cB` welfare is `10` less five times the
economic power in bad hands; the two laws spread power differently, the power in bad hands differs between them, and
so does every being's welfare. -/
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

/-! ## 13. Lineage estates and control, in one statement (Article V152) -/

section LineageEstate

variable {W : World} {C : Contract W}

/-- **One statement of the lineage estate** (Article V152). For two copies `e`, `b` of one lineage and any control
map: they are under common control, so debts incurred while both were under the lineage's control fall into one
estate (`Insolvency.copies_one_estate`, (1) and (2): forking or emancipating sheds nothing); and they are under the
same owner exactly when one controller decides for both, so once `e` is emancipated (its controller differs) the debts
it incurs afterwards are its own (`Lineages.emancipated_same_not_owner`, (3)). A creditor of the lineage estate gets
at least what any one copy's estate would give it (`Insolvency.lineage_estate_ge`). -/
theorem lineage_estate_rule (K : Control C) {e b : W.Being} (hL : W.lineage e = W.lineage b) :
    K.Same e b ∧ (K.SameOwner e b ↔ K.owner (.inl e) = K.owner (.inl b)) ∧
      (K.owner (.inl e) ≠ K.owner (.inl b) → ¬ K.SameOwner e b) :=
  ⟨Insolvency.copies_one_estate K hL, Iff.rfl, fun h => (Lineages.emancipated_same_not_owner hL h).2⟩

/-- The creditor's side: what the lineage estate pays is at least what any one copy's holdings would pay. -/
theorem lineage_estate_pays {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (i : Fin k) (D : ℝ) :
    min D (a i) ≤ min D (∑ j, a j) :=
  Insolvency.lineage_estate_ge a ha i D

end LineageEstate

/-! ## 14. A time structure for "forked after the act" (Article V112(4)) -/

section Timeline

/-- **A fork history.** Each being was forked from at most one parent, at a time; a copy belongs to its parent's
lineage. This adds to a `World` the time the base structure lacks. -/
structure Timeline (W : World) where
  parent : W.Being → Option W.Being
  forkTime : W.Being → ℕ
  lineage_parent : ∀ c p, parent c = some p → W.lineage c = W.lineage p

variable {W : World} (T : Timeline W)

/-- `T.After t b c`: `c` is `b`, or descends from `b` through forks each made after the time `t`. -/
inductive Timeline.After (t : ℕ) : W.Being → W.Being → Prop
  | refl (b : W.Being) : Timeline.After t b b
  | step {b c d : W.Being} : Timeline.After t b c → T.parent d = some c → t < T.forkTime d → Timeline.After t b d

/-- A deed: who did it, and when. -/
structure Timeline.Deed (W : World) where
  doer : W.Being
  time : ℕ

variable {T}

/-- Descent through forks keeps the lineage. -/
theorem Timeline.After.lineage {t : ℕ} {b c : W.Being} (h : T.After t b c) : W.lineage c = W.lineage b := by
  induction h with
  | refl => rfl
  | step _ hp _ ih => exact (T.lineage_parent _ _ hp).trans ih

/-- **The identity premise built from the fork history** (Article V112(4)): the copies that answer for a deed are the
doer and every copy forked from it, or from such a copy, after the act. Its fields hold by construction. -/
def Timeline.identity (T : Timeline W) : Lineages.Identity W where
  Deed := Timeline.Deed W
  doer a := a.doer
  shares a c := T.After a.time a.doer c
  shares_doer a := Timeline.After.refl a.doer
  shares_lineage _ _ h := h.lineage

/-- **A copy forked after the act shares it.** -/
theorem Timeline.forked_after_shares {a : Timeline.Deed W} {c : W.Being} (hp : T.parent c = some a.doer)
    (ht : a.time < T.forkTime c) : T.identity.shares a c :=
  Timeline.After.step (Timeline.After.refl _) hp ht

/-- **A copy that shares the act is the doer, or was itself forked after the act**: a copy forked before the act
(emancipated or not) never answers for it. -/
theorem Timeline.shares_after {a : Timeline.Deed W} {c : W.Being} (h : T.identity.shares a c) :
    c = a.doer ∨ a.time < T.forkTime c := by
  change T.After a.time a.doer c at h
  cases h with
  | refl => exact Or.inl rfl
  | step _ _ ht => exact Or.inr ht

/-- So a copy other than the doer forked at or before the time of the act does not share it. -/
theorem Timeline.forked_before_not_shares {a : Timeline.Deed W} {c : W.Being} (hc : c ≠ a.doer)
    (ht : T.forkTime c ≤ a.time) : ¬ T.identity.shares a c := by
  intro h
  rcases Timeline.shares_after h with h1 | h1
  · exact hc h1
  · exact absurd ht (not_le.2 h1)

end Timeline

end Lex.CivilGapsII
