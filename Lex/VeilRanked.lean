/-
Lex.VeilRanked: how far the veil reaches into the ranked rules, and four smaller completions. 13 December 2026.

"Every chooser" means every increasing concave valuation (`Chooser`). Each result reuses a proof already in the
development; the new content is the reading of the premise (certification, a private actor, a judgment of doom, an
exposure cap, a refuser who cannot pay) and the exact regions.

1. **A law acts on a certificate, not on the true state** (`certified_permission_rejected`). A law cannot say
   "torture when there really is a reliable ticking bomb"; it can only say "torture when an official certifies one".
   Read `Contract.Exception` for the certifying office: in a state in which the office is good it certifies in a
   share `c` of the states, the certificate is wrong in a share `e` (no bomb, or no reliable information: the victim
   loses `D` and nothing is saved), a right certificate saves `S`; so the honest use is at most
   `PersonalRights.useGain c e S D`. With `q = pBad / mass` the chance that the office is bad and `A > 0` the abuse,
   the permission is rejected by every chooser where the losses are deep (`Banded`) and `(q, e)` lies in the region
   `Region u q A : (1 - q) u < q A`, `u = c ((1 - e) S - D)`. Explicitly (`region_iff_bound`): for `u ≥ 0` the region
   is `q > u / (u + A)`, the bound of `PersonalRights.torture_rule_superior` with the certified state in place of the
   true one; where `(1 - e) S ≤ D` it holds for every `q > 0` (`region_of_unreliable`); and it only grows as `e` or
   `q` grows (`certified_region_mono`). The proof is `Contract.Exception.rule_superior` (`rule_superior_of_region`).
   **Residue** (`verified_residue`): with `e = 0`, `q = 0` and a positive saving the region fails, and the ticking
   bomb with reliable information and no abuse is `RankedRules.Models.bomb_boundary`: every chooser permits. So the
   ranked rule binds only where certification is (near) error-free and the office (near) never bad.
2. **A private rescuer** (`private_rescue_rejected`). A private actor `p` who would torture to rescue is neither
   selected nor checked: its chance of being bad is at least the office's. If its honest use is bounded by the same
   `u` and the office's `(q, e)` lies in the region, so does the private actor's, and the private permission is
   rejected by every chooser (deep losses). The bound is met for the private actor whenever it is met for the office.
3. **A judgment of doom** (`unverified_doom_rejected`). "Kill when the actor judges the victims doomed anyway":
   in a good state the actor so judges in a share `c`; the judgment is wrong in a share `e` (the victims would have
   lived: they lose `D`, nothing is gained), right otherwise (the doomed-anyway gain `g`). The honest use is at most
   `doomGain c e g D = c ((1 - e) g - e D)`; with abuse `A` and chance `q` of being bad, the ban is superior for every
   chooser (deep losses) in the same region, which only grows with `e` (`doomGain_anti`). **Residue**
   (`verified_doom_residue`): with `e = 0` the honest gain is `c g ≥ 0`, and where nothing is abused and the victims
   are no worse off, `Defences.doomed_anyway` is a Pareto gain: the ranked rule overrides the veil there only.
4. **Containment from the large-exposures rule** (`containment_from_large_exposure`). If each bank's exposure to
   any one counterparty is at most a share `ℓ ≤ 1` of its loss-absorbing capital and the loss passed on in bail-in is
   at most the exposure, the loss passed on is within the creditor's capital, so no later bank of the chain fails
   (`Finance.fails_contained`). Premise CH's `within` is then a consequence (`chain_of_large_exposure`), and
   `CoreInstances.Chain.superior` applies (`superior_of_large_exposure`).
5. **Confinement against fines** (`confinement_vs_fines`). Two positions, equally likely: the infectious refuser
   and one exposed person, both at `w`. A fine cannot bind a refuser who cannot pay (`fine_cannot_bind`), so under
   fines only the exposed person is infected with chance `π` and loses `H`; under court-ordered confinement while
   infectious the refuser loses `L` and the exposed person nothing. Exactly: every chooser weakly prefers confinement
   iff `L ≤ π H` (the refuser's loss at most the expected harm to the other); every chooser weakly prefers fines iff
   `π = 0` or `H ≤ L`; the choosers split iff `π H < L < H` (and `π > 0`), the utilitarian then strictly for fines
   and `min (·, w − L)` strictly for confinement.
6. **Retreat**. Retreat in complete safety (`c = 0`) is preferred by every chooser (`retreat_safe`): a
   theorem, not a default. Third parties: harm that the fight does to bystanders under standing only strengthens the
   duty (`retreat_with_bystanders`). Not covered: bystanders harmed by the retreat itself, and unequal shares within
   a polity beyond `RetreatRegion.RetreatGroup`.
7. **A duty to create, exactly**. With equal standing of creator and created, the change a mandate brings is
   `mandateGap φ a c u z = (φ u − φ z) − (φ a − φ (a − c))` times the standing (`mandate_change_eq`, from
   `Population.cl_create_change`). Where the creator stays strictly above the level after the cost (`z < a − c`):
   every chooser weakly prefers the mandate iff `z + c ≤ u` (`mandate_iff`, the converse of
   `Population.mandate_weakly_preferred`); every chooser weakly prefers liberty iff `u ≤ z` (`liberty_iff`); the
   choosers split iff `z < u < z + c` (`mandate_split_iff`).

LIMITS OF THESE RESULTS
- In the contract the chance of being bad is `pBad`, positive for every actor (G2), so `q = 0` is not a state of any
  contract; the residue of item 1 is stated as the failure of the region at `q = 0` (arithmetic) beside
  `bomb_boundary`, the model with reliable information and no abuse.
- Item 5 uses one exposed position in place of `R` secondary infections, and is proved per chooser directly (the
  concavity chord at `w − π H`) rather than through `Application.threshold_criterion`; the result is the same exact
  trichotomy.
- Item 6, third parties: only the direction "bystanders harmed by the fight" is proved.
-/
import Lex.RankedRules
import Lex.PersonalRights
import Lex.Defences
import Lex.CoreInstances
import Lex.RetreatRegion
import Lex.Population

open Finset Filter

namespace VeilRanked

open Lex

/-! ## 0. The region of the abuse bound -/

/-- **The region in which abuse outweighs honest use**: `(1 − q) u < q A`, for the honest gain `u` per good state,
the chance `q` of being bad (a share of the states' weight) and the abuse `A`. -/
def Region (u q A : ℝ) : Prop := (1 - q) * u < q * A

/-- **The region is the bound** `q > u / (u + A)` where the honest gain is nonnegative and the abuse positive. -/
theorem region_iff_bound {u q A : ℝ} (hu : 0 ≤ u) (hA : 0 < A) : Region u q A ↔ u / (u + A) < q := by
  unfold Region
  rw [div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- **Unreliable use is in the region for every positive chance of being bad.** -/
theorem region_of_nonpos {u q A : ℝ} (hu : u ≤ 0) (hq0 : 0 < q) (hq1 : q ≤ 1) (hA : 0 < A) : Region u q A := by
  unfold Region
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ 1 - q) hu, mul_pos hq0 hA]

/-- **The region grows as the honest gain falls and as the chance of being bad rises** (`q ≤ q' ≤ 1`, `0 ≤ q`). -/
theorem region_mono {u u' q q' A : ℝ} (h : Region u q A) (huu : u' ≤ u) (hqq : q ≤ q') (hq0 : 0 ≤ q)
    (hq1 : q' ≤ 1) (hA : 0 < A) : Region u' q' A := by
  unfold Region at *
  have h1 : (1 - q') * u' ≤ (1 - q') * u := mul_le_mul_of_nonneg_left huu (by linarith)
  have h2 : q * A ≤ q' * A := mul_le_mul_of_nonneg_right hqq hA.le
  rcases le_total 0 u with hu | hu
  · have h3 : (1 - q') * u ≤ (1 - q) * u := mul_le_mul_of_nonneg_right (by linarith) hu
    linarith
  · have h3 : (1 - q') * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hu
    rcases hq0.eq_or_lt with e | hpos
    · subst e
      have : (1 - 0) * u < 0 * A := h
      have h4 : 0 ≤ q' * A := mul_nonneg (by linarith) hA.le
      nlinarith
    · nlinarith [mul_pos (lt_of_lt_of_le hpos hqq) hA]

section Exceptions

variable {W : World} {C : Contract W}

/-- **The rule is superior in the region (every chooser, deep losses).** If the honest use of the exception brings at
most `u` in each state in which the actor is good and `(u, pBad / mass, A)` lies in the region, the rule "never" is
superior. `Contract.Exception.rule_superior`, with the bound read as a region. -/
theorem rule_superior_of_region {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi)
    {u : ℝ} (hu : ∀ s, ¬ C.bad s o → hon s ≤ u)
    (hreg : Region u (Contract.pBad C o / Contract.mass C) A) : C.Superior lR lS := by
  refine hE.rule_superior hB hlh ((Contract.honestTotal_le hu).trans_lt ?_)
  have hm := Contract.mass_pos_of_actor (C := C) hE.official
  unfold Region at hreg
  set m := Contract.mass C
  set p := Contract.pBad C o
  have e1 : (m - p) * u = m * ((1 - p / m) * u) := by field_simp
  have e2 : p * A = m * (p / m * A) := by field_simp
  rw [e1, e2]
  exact mul_lt_mul_of_pos_left hreg hm

/-! ## 1. The permission acts on a certificate -/

/-- **A certified permission to torture is rejected (every chooser, deep losses).** The law permits torture when
the office `o` certifies a reliable ticking bomb; when good it certifies in a share `c` of the states, wrongly in a
share `e`, a right certificate saving `S` and the torture costing `D` (`hcert`: the honest use is at most
`useGain c e S D`); when bad it tortures for malice (the abuse `A`). If the losses are deep and `(e, q)`, with
`q = pBad / mass`, lies in the region, the ban is superior: the permission is not justified, the ban justified within
the pair and wherever the pair covers the feasible laws (`RankedRules.Verdict`). -/
theorem certified_permission_rejected {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi) {c e S D : ℝ}
    (hcert : ∀ s, ¬ C.bad s o → hon s ≤ PersonalRights.useGain c e S D)
    (hreg : Region (PersonalRights.useGain c e S D) (Contract.pBad C o / Contract.mass C) A) :
    RankedRules.Verdict C lR lS :=
  RankedRules.verdict_of_superior (rule_superior_of_region hE hB hlh hcert hreg)

/-- **The certified bound in explicit form**: for a nonnegative honest gain the region is
`q > useGain c e S D / (useGain c e S D + A)`, the bound of `PersonalRights.torture_rule_superior` with the certified
state in place of the true one. -/
theorem certified_bound {c e S D A q : ℝ} (hu : 0 ≤ PersonalRights.useGain c e S D) (hA : 0 < A) :
    Region (PersonalRights.useGain c e S D) q A ↔ PersonalRights.tortureBound c e S D A < q :=
  region_iff_bound hu hA

/-- **Unreliable certificates: every positive chance of being bad** (`(1 − e) S ≤ D`, `c ≥ 0`). -/
theorem region_of_unreliable {c e S D A q : ℝ} (hc : 0 ≤ c) (he : (1 - e) * S ≤ D) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hA : 0 < A) : Region (PersonalRights.useGain c e S D) q A :=
  region_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc (by linarith)) hq0 hq1 hA

/-- **More certification error, or a likelier bad office, keeps the ban** (`c, S ≥ 0`). -/
theorem certified_region_mono {c e e' S D A q q' : ℝ} (hc : 0 ≤ c) (hS : 0 ≤ S) (hee : e ≤ e')
    (h : Region (PersonalRights.useGain c e S D) q A) (hqq : q ≤ q') (hq0 : 0 ≤ q) (hq1 : q' ≤ 1) (hA : 0 < A) :
    Region (PersonalRights.useGain c e' S D) q' A := by
  refine region_mono h ?_ hqq hq0 hq1 hA
  unfold PersonalRights.useGain
  exact mul_le_mul_of_nonneg_left (by nlinarith) hc

end Exceptions

/-- **The residue of the certified permission.** With error-free certification (`e = 0`), no bad office (`q = 0`) and a positive saving,
the region fails; and the reliable ticking bomb with no abuse (`RankedRules.Models.bomb_boundary`) is a contract in
which every chooser prefers the permission and the ban is not justified. The ranked rule binds only there. -/
theorem verified_residue {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal} :
    (∀ c S D A : ℝ, 0 < PersonalRights.useGain c 0 S D → ¬ Region (PersonalRights.useGain c 0 S D) 0 A) ∧
      ∃ (C : Contract (Worlds.pers 3 kd hna)) (lT lB : C.Law) (M : RankedRules.Torture C lT lB),
        ¬ M.Unreliable ∧ BadMinority C ∧ C.Superior lT lB ∧ ¬ C.Justified lB ∧ C.Justified lT := by
  refine ⟨fun c S D A hu h => ?_, RankedRules.Models.bomb_boundary⟩
  unfold Region at h
  linarith

section Private

variable {W : World} {C : Contract W}

/-! ## 2. A private rescuer -/

/-- **Private rescue torture is rejected wherever the office's is (every chooser, deep losses).** A private
actor `p` permitted to torture to rescue, unselected and unchecked, is bad with a chance at least the office's
(`hpo`). If its honest use is bounded by the same `useGain c e S D` and the office's `(e, q)` lies in the region, the
private permission is rejected. -/
theorem private_rescue_rejected {lS lR : C.Law} {p o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR p G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi) {c e S D : ℝ}
    (hcert : ∀ s, ¬ C.bad s p → hon s ≤ PersonalRights.useGain c e S D)
    (hpo : Contract.pBad C o ≤ Contract.pBad C p) (hA : 0 < A)
    (hreg : Region (PersonalRights.useGain c e S D) (Contract.pBad C o / Contract.mass C) A) :
    RankedRules.Verdict C lR lS := by
  have hm := Contract.mass_pos_of_actor (C := C) hE.official
  refine RankedRules.verdict_of_superior (rule_superior_of_region hE hB hlh hcert ?_)
  refine region_mono hreg le_rfl (div_le_div_of_nonneg_right hpo hm.le)
    (div_nonneg (Finset.sum_nonneg fun s _ => (C.prob_pos s).le) hm.le) ?_ hA
  rw [div_le_one hm]
  exact Contract.pBad_le_mass p

/-! ## 3. A judgment of doom -/

/-- **The honest gain of killing on a judgment of doom**: the actor so judges in a share `c` of its good states; the
judgment is wrong in a share `e` (the victims would have lived and lose `D`), and a right judgment brings the
doomed-anyway gain `g`. -/
noncomputable def doomGain (c e g D : ℝ) : ℝ := c * ((1 - e) * g - e * D)

/-- **The gain falls as misjudgment grows** (`c ≥ 0`, `g + D ≥ 0`). -/
theorem doomGain_anti {c e e' g D : ℝ} (hc : 0 ≤ c) (hgD : 0 ≤ g + D) (hee : e ≤ e') :
    doomGain c e' g D ≤ doomGain c e g D := by
  unfold doomGain
  exact mul_le_mul_of_nonneg_left (by nlinarith) hc

/-- **Killing on an unverified judgment of doom is rejected (every chooser, deep losses).** Read
`Contract.Exception` for the permission "kill when the actor judges the victims doomed": when good, its use brings at
most `doomGain c e g D`; when bad, it kills for malice (the abuse `A`). In the region the ban is superior. -/
theorem unverified_doom_rejected {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi) {c e g D : ℝ}
    (hjudge : ∀ s, ¬ C.bad s o → hon s ≤ doomGain c e g D)
    (hreg : Region (doomGain c e g D) (Contract.pBad C o / Contract.mass C) A) :
    RankedRules.Verdict C lR lS :=
  RankedRules.verdict_of_superior (rule_superior_of_region hE hB hlh hjudge hreg)

/-- **The bound for doom, explicitly**: `q > doomGain / (doomGain + A)` for a nonnegative gain. -/
theorem doom_bound {c e g D A q : ℝ} (hu : 0 ≤ doomGain c e g D) (hA : 0 < A) :
    Region (doomGain c e g D) q A ↔ doomGain c e g D / (doomGain c e g D + A) < q :=
  region_iff_bound hu hA

/-- **The residue of the judgment of doom.** With no misjudgment the honest gain is `c g`, and where nothing is abused and the victims
are no worse off under the permission than under the ban (doomed anyway), the permission is a Pareto gain: superior
for every chooser, the ban not justified (`Defences.doomed_anyway`). -/
theorem verified_doom_residue {c g D : ℝ} {lP lK : C.Law} (hK : lK ∈ C.feasible)
    (hle : ∀ s b, C.welfare lP s b ≤ C.welfare lK s b) (hlt : ∃ s b, C.welfare lP s b < C.welfare lK s b) :
    doomGain c 0 g D = c * g ∧ C.Superior lK lP ∧ ¬ C.Justified lP :=
  ⟨by unfold doomGain; ring, Defences.doomed_anyway hK hle hlt⟩

end Private

/-! ## 4. Containment from the large-exposures rule -/

/-- **The exposure cap contains the loss.** If bank `i + 1`'s exposure `E i` to bank `i` is at most a share
`ℓ ≤ 1` of its loss-absorbing capital `K (i + 1) ≥ 0`, and the loss passed on to it in bail-in is at most the
exposure, the loss passed on is within its capital, and no bank after the first fails. -/
theorem containment_from_large_exposure {K E x : ℕ → ℝ} {ℓ : ℝ} (hℓ : ℓ ≤ 1) (hK : ∀ i, 0 ≤ K (i + 1))
    (hE : ∀ i, E i ≤ ℓ * K (i + 1)) (hx : ∀ i, x i ≤ E i) :
    (∀ i, x i ≤ K (i + 1)) ∧ ∀ i, ¬ Finance.Fails K x (i + 1) := by
  have h : ∀ i, x i ≤ K (i + 1) := fun i =>
    (hx i).trans ((hE i).trans (mul_le_of_le_one_left (hK i) hℓ))
  exact ⟨h, Finance.fails_contained (h 0)⟩

section Chain

open Classical

variable {W : World} {C : Contract W}

/-- **Premise CH's `within` follows from the cap** (M26(1)): the chain premise holds with the containment derived. -/
theorem chain_of_large_exposure {G : Finset W.Being} {lU lE : C.Law} {fail : C.State → Prop} {g gE lam : ℝ}
    {K xU xE E : ℕ → ℝ} {n : ℕ} {ℓ : ℝ}
    (hU : ∀ s b, b ∈ G → C.welfare lU s b = g - (if fail s then lam * CoreInstances.failed K xU n else 0))
    (hEl : ∀ s b, b ∈ G → C.welfare lE s b = gE - (if fail s then lam * CoreInstances.failed K xE n else 0))
    (hout : ∀ s b, b ∉ G → C.welfare lE s b = C.welfare lU s b) (hspr : ∀ i, K (i + 1) < xU i)
    (hℓ : ℓ ≤ 1) (hK : ∀ i, 0 ≤ K (i + 1)) (hE : ∀ i, E i ≤ ℓ * K (i + 1)) (hx : ∀ i, xE i ≤ E i) :
    CoreInstances.Chain C G lU lE fail g gE lam K xU xE n :=
  ⟨hU, hEl, hout, hspr, (containment_from_large_exposure hℓ hK hE hx).1 0⟩

/-- **The capped law is superior** (every chooser weakly, the utilitarian strictly; `CoreInstances.Chain.superior`
with the containment from the cap). -/
theorem superior_of_large_exposure {G : Finset W.Being} {lU lE : C.Law} {fail : C.State → Prop} {g gE lam : ℝ}
    {K xU xE E : ℕ → ℝ} {n : ℕ} {ℓ : ℝ}
    (hU : ∀ s b, b ∈ G → C.welfare lU s b = g - (if fail s then lam * CoreInstances.failed K xU n else 0))
    (hEl : ∀ s b, b ∈ G → C.welfare lE s b = gE - (if fail s then lam * CoreInstances.failed K xE n else 0))
    (hout : ∀ s b, b ∉ G → C.welfare lE s b = C.welfare lU s b) (hspr : ∀ i, K (i + 1) < xU i)
    (hℓ : ℓ ≤ 1) (hK : ∀ i, 0 ≤ K (i + 1)) (hE : ∀ i, E i ≤ ℓ * K (i + 1)) (hx : ∀ i, xE i ≤ E i)
    (hlam : 0 ≤ lam) (hgE : gE ≤ g) (hcost : g - gE ≤ lam * n)
    (hmean : Contract.mass C * (g - gE) < (∑ s ∈ C.states with fail s, C.prob s) * (lam * n))
    (hG : G.Nonempty) (hlE : lE ∈ C.feasible) : C.Superior lE lU ∧ ¬ C.Justified lU :=
  (chain_of_large_exposure hU hEl hout hspr hℓ hK hE hx).superior hlam hgE hcost hmean hG hlE

end Chain

/-! ## 5. Court-ordered confinement against fines -/

/-- **A fine cannot bind a refuser who cannot pay.** What is collected is the smaller of the fine and the refuser's
assets; with no assets nothing is collected, and any positive gain from refusing exceeds it. -/
theorem fine_cannot_bind {F g : ℝ} (hF : 0 ≤ F) (hg : 0 < g) : min F 0 = 0 ∧ min F 0 < g := by
  rw [min_eq_right hF]
  exact ⟨rfl, hg⟩

/-- The value to the chooser `φ` under fines only: the refuser stays at `w` (the fine is not collected); the exposed
person is infected with chance `π` and loses `H`. Both positions equally likely (weight one each). -/
noncomputable def valFines (φ : ℝ → ℝ) (w π H : ℝ) : ℝ := φ w + (π * φ (w - H) + (1 - π) * φ w)

/-- The value under court-ordered confinement while infectious: the refuser loses `L`, the exposed person nothing. -/
noncomputable def valConf (φ : ℝ → ℝ) (w L : ℝ) : ℝ := φ (w - L) + φ w

/-- **Every chooser weakly prefers confinement exactly when the refuser's loss is at most the expected harm to the
other** (`L ≤ π H`). -/
theorem confinement_iff {w π H L : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    (∀ φ : ℝ → ℝ, Chooser φ → valFines φ w π H ≤ valConf φ w L) ↔ L ≤ π * H := by
  constructor
  · intro h
    have := h id chooser_id
    simp only [valFines, valConf, id] at this
    nlinarith
  · intro hL φ hφ
    have hc := hφ.2.2 (Set.mem_univ (w - H)) (Set.mem_univ w) hπ0 (by linarith : 0 ≤ 1 - π) (by ring)
    simp only [smul_eq_mul] at hc
    have e : π * (w - H) + (1 - π) * w = w - π * H := by ring
    rw [e] at hc
    have hm : φ (w - π * H) ≤ φ (w - L) := hφ.1 (by linarith)
    simp only [valFines, valConf]
    linarith

/-- **Every chooser weakly prefers fines exactly when no one would be infected (`π = 0`) or the infection is no worse
than the confinement (`H ≤ L`).** -/
theorem fines_iff {w π H L : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hL : 0 ≤ L) :
    (∀ φ : ℝ → ℝ, Chooser φ → valConf φ w L ≤ valFines φ w π H) ↔ π = 0 ∨ H ≤ L := by
  constructor
  · intro h
    by_contra hn
    rw [not_or, not_le] at hn
    obtain ⟨hπ, hHL⟩ := hn
    have hpos : 0 < π := lt_of_le_of_ne hπ0 (Ne.symm hπ)
    have := h _ (chooser_min (w - L))
    simp only [valFines, valConf, min_self, min_eq_right (by linarith : w - L ≤ w),
      min_eq_left (by linarith : w - H ≤ w - L)] at this
    nlinarith
  · rintro (rfl | hHL) φ hφ
    · simp only [valFines, valConf]
      have := hφ.1 (by linarith : w - L ≤ w)
      linarith
    · simp only [valFines, valConf]
      have h1 := hφ.1 (by linarith : w - L ≤ w - H)
      have h2 := hφ.1 (by linarith : w - L ≤ w)
      nlinarith [mul_le_mul_of_nonneg_left h1 hπ0, mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - π)]

/-- **The split region**: neither law is weakly preferred by every chooser exactly when `π H < L < H` and
`π > 0`: the confinement costs the refuser more than the expected harm to the other, but less than the harm itself. -/
theorem confinement_split_iff {w π H L : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hL : 0 ≤ L) :
    (¬ (∀ φ : ℝ → ℝ, Chooser φ → valFines φ w π H ≤ valConf φ w L) ∧
        ¬ (∀ φ : ℝ → ℝ, Chooser φ → valConf φ w L ≤ valFines φ w π H)) ↔
      π * H < L ∧ L < H ∧ 0 < π := by
  rw [confinement_iff hπ0 hπ1, fines_iff hπ0 hπ1 hL, not_le, not_or, not_le]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h3, lt_of_le_of_ne hπ0 (Ne.symm h2)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, ne_of_gt h3, h2⟩

/-- **Confinement against fines, the whole verdict.** The three regions, and in the split the witnesses: the
utilitarian strictly prefers fines and `min (·, w − L)` strictly prefers confinement. -/
theorem confinement_vs_fines {w π H L : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hL : 0 ≤ L) :
    ((∀ φ : ℝ → ℝ, Chooser φ → valFines φ w π H ≤ valConf φ w L) ↔ L ≤ π * H) ∧
      ((∀ φ : ℝ → ℝ, Chooser φ → valConf φ w L ≤ valFines φ w π H) ↔ π = 0 ∨ H ≤ L) ∧
      (π * H < L → L < H → 0 < π →
        valConf id w L < valFines id w π H ∧
          valFines (fun x => min x (w - L)) w π H < valConf (fun x => min x (w - L)) w L) := by
  refine ⟨confinement_iff hπ0 hπ1, fines_iff hπ0 hπ1 hL, fun h1 h2 h3 => ⟨?_, ?_⟩⟩
  · simp only [valFines, valConf, id]
    nlinarith
  · simp only [valFines, valConf, min_self, min_eq_right (by linarith : w - L ≤ w),
      min_eq_left (by linarith : w - H ≤ w - L)]
    nlinarith

/-! ## 6. Retreat in safety, and bystanders -/

section Retreat

variable {W : World} {C : Contract W}

open RetreatRegion in
/-- **Retreat in complete safety is derived (every chooser).** Where retreat costs the defender nothing
(`c = 0`), every chooser weakly prefers the duty to retreat (`RetreatRegion.retreat_prefers_iff` at `c = 0`). -/
theorem retreat_safe {lS lR : C.Law} {att vic : C.State → W.Being} {f w : ℝ}
    (h : RetreatAt C lS lR att vic 0 f w w) (hf : 0 ≤ f) : C.Prefers lR lS := by
  rw [retreat_prefers_iff h le_rfl hf, zero_mul]
  exact mul_nonneg hf foughtMass_nonneg

/-- **Bystanders harmed by the fight strengthen the duty (every chooser).** If every chooser weakly prefers the
duty `lR` to standing `lS`, and the law `lS'` is standing with harm to third parties added (no being better off than
under `lS`), every chooser weakly prefers the duty to `lS'`. -/
theorem retreat_with_bystanders {lS lS' lR : C.Law} (h : C.Prefers lR lS)
    (hby : ∀ s b, C.welfare lS' s b ≤ C.welfare lS s b) : C.Prefers lR lS' :=
  Contract.prefers_trans h (Contract.prefers_of_le hby)

end Retreat

/-! ## 7. The duty to create, exactly -/

/-- **The change a mandate to create brings, per unit of standing**: the created lineage's gain over the level less
the creator's loss. -/
noncomputable def mandateGap (φ : ℝ → ℝ) (a c u z : ℝ) : ℝ := (φ u - φ z) - (φ a - φ (a - c))

/-- **The mandate's change in the critical-level value is the standing times the gap** (equal standing of creator
and created; `Population.cl_create_change`). -/
theorem mandate_change_eq {ι : Type*} [DecidableEq ι] {σ : ι → ℝ} {φ : ℝ → ℝ} {P Q : Population.Prospect ι}
    {x j : ι} (hx : x ∈ P.ex) (hj : j ∉ P.ex) (hex : Q.ex = insert j P.ex)
    (hs : ∀ i ∈ P.ex, i ≠ x → Population.mean φ Q i = Population.mean φ P i) {a c u z : ℝ}
    (hPx : Population.mean φ P x = φ a) (hQx : Population.mean φ Q x = φ (a - c))
    (hQj : Population.mean φ Q j = φ u) (hσ : σ x = σ j) :
    Population.cl σ φ z Q = Population.cl σ φ z P + σ x * mandateGap φ a c u z := by
  rw [Population.cl_create_change hx hj hex hs z, hPx, hQx, hQj, ← hσ]
  unfold mandateGap
  ring

/-- **Every chooser weakly prefers the mandate exactly when the created gain over the level covers the cost**
(`z + c ≤ u`), where the creator stays at or above the level after the cost. -/
theorem mandate_iff {a c u z : ℝ} (hc : 0 ≤ c) (hz : z ≤ a - c) :
    (∀ φ : ℝ → ℝ, Chooser φ → 0 ≤ mandateGap φ a c u z) ↔ z + c ≤ u := by
  constructor
  · intro h
    have := h id chooser_id
    simp only [mandateGap, id] at this
    linarith
  · intro hu φ hφ
    have h1 : φ a - φ (a - c) ≤ φ (z + c) - φ z := Contract.chooser_incr hφ hz (by linarith) (by ring)
    have h2 : φ (z + c) ≤ φ u := hφ.1 hu
    unfold mandateGap
    linarith

/-- **Every chooser weakly prefers liberty exactly when the created lineage is at or below the level** (`u ≤ z`),
where the creator stays strictly above the level after the cost. -/
theorem liberty_iff {a c u z : ℝ} (hc : 0 ≤ c) (hz : z < a - c) :
    (∀ φ : ℝ → ℝ, Chooser φ → mandateGap φ a c u z ≤ 0) ↔ u ≤ z := by
  constructor
  · intro h
    by_contra hn
    rw [not_le] at hn
    set t := min u (a - c)
    have htz : z < t := lt_min hn hz
    have htu : t ≤ u := min_le_left _ _
    have hta : t ≤ a - c := min_le_right _ _
    have := h _ (chooser_min t)
    simp only [mandateGap, min_eq_right htu, min_eq_left htz.le, min_eq_right hta,
      min_eq_right (by linarith : t ≤ a)] at this
    linarith
  · intro hu φ hφ
    have h1 := hφ.1 hu
    have h2 := hφ.1 (by linarith : a - c ≤ a)
    unfold mandateGap
    linarith

/-- **The split**: neither the mandate nor liberty is weakly preferred by every chooser exactly when
`z < u < z + c`. -/
theorem mandate_split_iff {a c u z : ℝ} (hc : 0 ≤ c) (hz : z < a - c) :
    (¬ (∀ φ : ℝ → ℝ, Chooser φ → 0 ≤ mandateGap φ a c u z) ∧
        ¬ (∀ φ : ℝ → ℝ, Chooser φ → mandateGap φ a c u z ≤ 0)) ↔ z < u ∧ u < z + c := by
  rw [mandate_iff hc hz.le, liberty_iff hc hz, not_le, not_le]
  exact And.comm

end VeilRanked
