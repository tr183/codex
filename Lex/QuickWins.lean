/-
Lex.QuickWins: short results for open items of the market, tax and civil chapters.

Every chooser means every increasing concave `φ` (`Chooser`); a result for fewer says so. "Clean" means a model
without the veil. "Given transfers" means the core's premise `Contract.Transfers` for the group concerned.

1. **A correction where gains cannot be shared (Market failures M2(4)).** Where the only feasible laws are the market
   law and a correction, the utilitarian strictly preferring the correction and some other chooser the market, both
   are justified (`both_justified_of_split`). In Model B with G3, where TU fails, the correction is justified beside
   the uncorrected market (`modelB3_correction_admitted`): the contract admits the correction without TU but does not
   require it; the choosers split.
2. **Prudence (Market failures M47).** In the lottery form of prudence (a zero-mean risk is better met where one has not
   suffered a loss), no chooser of the form `min (·, c)` is prudent (`min_not_prudent`), while the utilitarian is
   (`id_prudent`): the family of choosers neither implies nor excludes prudence, so it fixes no precautionary term.
3. **Restrictiveness is a partial order (Market failures M4).** Measured by the liberties a law leaves free, or by the
   welfare it leaves the beings it regulates, "no more restrictive" is reflexive and transitive
   (`noMoreRestrictive_refl`, `noMoreRestrictive_trans`), and two corrections each of which curtails something the
   other leaves free are incomparable (`incomparable_of_cross`, `burden_incomparable_of_cross`).
4. **A bottom rate below the guarantee (Tax X6(1)).** A tax at rate `t` on income, the guarantee `G` included, with the
   guarantee withdrawn at rate `w`, gives every earner exactly the net income of an untaxed guarantee `(1 - t) G`
   withdrawn at the combined rate `t + w` (`netTaxed_eq`); a tax on earnings alone is the withdrawal rate raised by
   `t` (`netEarnings_eq`). Laws with the same net schedule are judged alike (`justified_iff_of_same_welfare`,
   `justified_iff_of_same_net`).
5. **Rebating a production charge where the market abroad charges (Tax X33(2)).** In Lex.TradeII's market, keeping the
   home charge `h` on exports beats rebating it by `h f / 3` when the market abroad charges its own producers `f`
   (`keep_minus_rebate`, `keep_better_iff`): neutral only at `f = 0`. The best charge on exports is `(h + f)/2`
   (`export_charge_best`), the full charge `h` exactly when `f = h`. Given transfers, rebating is not justified where
   `h, f > 0` (`rebate_not_justified`).
6. **Honest errors and a second verifier (Market failures M33(3)).** With a bad controller with chance `p` and honest
   misses with chance `e` for one verifier and `j` for both, a second verifier lowers the chance of a miss by
   `(1 - p)(e - j)` (`second_verifier_gain`); for independent errors (`j = e²`) by `(1 - p) e (1 - e)`
   (`independent_errors`), positive for `p < 1`, `0 < e < 1` (`independent_gain_pos`). Given transfers the veil adds
   it exactly as the cost–benefit test says (`one_verifier_not_justified`, `two_verifiers_not_justified`).
7. **Insuring one's own intentional harm (Civil V63).** Cover of the damages for an intentional harm removes the
   deterrence damages give: an insured with any positive gain or malice acts, whatever the harm (`insured_acts`,
   `deterred_iff`); given transfers a law allowing such cover is not justified where damages would otherwise deter an
   act worth less than its harm (`cover_not_justified`).
8. **Managers' liability for failing to file (Civil V148).** A manager who gains `g` per unit of loss a delay causes the
   creditors, answering for the loss with chance `q` and `f` beyond it, files without delay exactly when
   `g ≤ q (1 + f)` (`delay_deterred_iff`), and without liability delays all it can (`no_liability_delays`); given
   transfers, no liability is not justified where the delay costs the creditors more than it gives the manager
   (`noLiability_not_justified`).
9. **Creditors who cannot spread risk (Civil V84(2), V153(3)).** Protection that gives a creditor who bears a shortfall
   its expected repayment for certain, leaving the others (who price and spread the risk) no worse, is superior: every
   chooser weakly, a cautious chooser strictly (`undiversified_protection_superior`). Rank and fund, where they give
   every being the same welfare, are judged alike (`justified_iff_of_same_welfare`).
10. **Prizes with a corruptible funder (Civil V71).** For any chance `q < 1` that the funding office is bad, given
   transfers, and with the diverted prize a transfer within the group, the prize is not justified where
   `d (1 - q) < ex π` (`prize_not_justified`) and the exclusive right is not justified where `ex π < d (1 - q)`
   (`right_not_justified`): Lex.IP's surplus condition holds in the contract for every chooser.
-/
import Lex.MarketFailures
import Lex.TradeII
import Lex.Corporations
import Lex.IP

open Finset Filter

namespace Lex.QuickWins

open Contract

variable {W : World} {C : Contract W}

/-! ## 1. A correction where the gains cannot be shared (M2(4)) -/

section NoTU

/-- **Both laws of a split menu are justified** (general). Where every feasible law is `l` or `l'`, a chooser `φ`
strictly prefers `l` and a chooser `ψ` strictly prefers `l'`, each over every long enough horizon, neither defeats the
other and both are justified. Supports M2(4) and M3(1): with `φ` the utilitarian and `l` the correction, the
market law does not defeat the correction, whether or not its gains can be shared. -/
theorem both_justified_of_split {l l' : C.Law} (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (hmenu : ∀ x ∈ C.feasible, x = l ∨ x = l') {φ ψ : ℝ → ℝ} (hφ : Chooser φ) (hψ : Chooser ψ)
    (h1 : ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l)
    (h2 : ∀ᶠ T in atTop, C.value T ψ l < C.value T ψ l') :
    C.Justified l ∧ C.Justified l' := by
  refine ⟨⟨hl, fun x hx => ?_⟩, ⟨hl', fun x hx => ?_⟩⟩
  · rcases hmenu x hx with rfl | rfl
    · exact superior_irrefl _
    · exact not_superior_of_lt hφ h1
  · rcases hmenu x hx with rfl | rfl
    · exact not_superior_of_lt hψ h2
    · exact superior_irrefl _

/-- **A correction the utilitarian prefers is never defeated by the market law** (general, with or without TU). -/
theorem correction_not_defeated {lM lR : C.Law} (h : ∀ᶠ T in atTop, C.value T id lM < C.value T id lR) :
    ¬ C.Superior lM lR :=
  not_superior_of_lt chooser_id h

open MarketFailures.Models in
/-- **Without TU the contract admits the correction too (Model B with G3; M2(4)).** In Lex.MarketFailures' Model B,
where the gains of the Pigouvian correction cannot be shared (TU fails), the uncorrected market and the correction are
both justified: the utilitarian prefers the correction (total `1/2` against `0`), the cautious chooser `min (·, -1)`
the market. The contract neither requires nor forbids the correction there: the choosers split. -/
theorem modelB3_correction_admitted :
    (extC3 FB (-3) 1).Justified lfB ∧ (extC3 FB (-3) 1).Justified lpB ∧
      ¬ Contract.TU (extC3 FB (-3) 1) {0, 1} := by
  refine ⟨modelB3_justified.1, ⟨Or.inr rfl, fun p' hp' => ?_⟩, modelB3_not_TU⟩
  simp only [FB, Set.mem_insert_iff, Set.mem_singleton_iff] at hp'
  rcases hp' with rfl | rfl
  · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    rw [extC3_value _ _ _ hT, extC3_value _ _ _ hT]
    simp only [lfB, lpB, id]
    norm_num
  · exact superior_irrefl _

end NoTU

/-! ## 2. Prudence (M47) -/

section Prudence

/-- **Prudence**, in its lottery form (for a smooth `φ` it is `φ''' ≥ 0`): for every
wealth `x`, loss `k ≥ 0` and zero-mean risk `±e`, the chooser prefers an even chance of the loss or the risk to an even
chance of nothing or both together. Doubled, the expected values compare as stated. -/
def Prudent (φ : ℝ → ℝ) : Prop :=
  ∀ x k e : ℝ, 0 ≤ k → 0 ≤ e →
    φ x + (φ (x - k + e) + φ (x - k - e)) / 2 ≤ φ (x - k) + (φ (x + e) + φ (x - e)) / 2

/-- **The utilitarian is prudent** (with equality: it is indifferent to where a zero-mean risk falls). -/
theorem id_prudent : Prudent id := fun x k e _ _ => by
  simp only [id]
  linarith

/-- **No cautious chooser `min (·, c)` is prudent** (M47). At `x = c`, loss `1`, risk `±1`, it strictly prefers
meeting the risk after the loss: the family of choosers does not imply prudence, so it fixes no precautionary term in
discounting. -/
theorem min_not_prudent (c : ℝ) : ¬ Prudent fun z => min z c := by
  intro h
  have h0 := h c 1 1 zero_le_one zero_le_one
  have h1 : min (c - 1 + 1) c = c := by rw [sub_add_cancel, min_self]
  have h2 : min (c - 1 - 1) c = c - 1 - 1 := min_eq_left (by linarith)
  have h3 : min (c - 1) c = c - 1 := min_eq_left (by linarith)
  have h4 : min (c + 1) c = c := min_eq_right (by linarith)
  simp only [min_self] at h0
  rw [h1, h2, h3, h4] at h0
  linarith

/-- **The choosers split on prudence** (M47): some chooser is prudent and some is not. -/
theorem choosers_split_on_prudence :
    (∃ φ, Chooser φ ∧ Prudent φ) ∧ ∃ φ, Chooser φ ∧ ¬ Prudent φ :=
  ⟨⟨id, chooser_id, id_prudent⟩, ⟨fun z => min z 0, chooser_min 0, min_not_prudent 0⟩⟩

end Prudence

/-! ## 3. Restrictiveness (M4) -/

section Restrictive

/-- `l` is no more restrictive than `l'`: it leaves every being free to exercise every liberty `l'` leaves it free to
exercise. -/
def NoMoreRestrictive (C : Contract W) (l l' : C.Law) : Prop :=
  ∀ b y, C.free l' b y → C.free l b y

theorem noMoreRestrictive_refl (l : C.Law) : NoMoreRestrictive C l l := fun _ _ h => h

theorem noMoreRestrictive_trans {l₁ l₂ l₃ : C.Law} (h₁₂ : NoMoreRestrictive C l₁ l₂)
    (h₂₃ : NoMoreRestrictive C l₂ l₃) : NoMoreRestrictive C l₁ l₃ :=
  fun b y h => h₁₂ b y (h₂₃ b y h)

/-- **Two corrections can be incomparable in restrictiveness** (M4). If each leaves free a liberty the other
curtails (a charge curtails the polluter's output, a price cap the monopolist's price), neither is less restrictive:
restrictiveness orders measures only partially, and no ordering of all measures by restrictiveness exists in general. -/
theorem incomparable_of_cross {l l' : C.Law} {b b' : W.Being} {y y' : W.Liberty}
    (h1 : C.free l b y) (h1' : ¬ C.free l' b y) (h2 : C.free l' b' y') (h2' : ¬ C.free l b' y') :
    ¬ NoMoreRestrictive C l l' ∧ ¬ NoMoreRestrictive C l' l :=
  ⟨fun h => h2' (h b' y' h2), fun h => h1' (h b y h1)⟩

/-- `l` burdens the beings of `R` no more than `l'`: none of them is worse off under `l` in any state. -/
def NoMoreBurdensome (C : Contract W) (R : Set W.Being) (l l' : C.Law) : Prop :=
  ∀ s b, b ∈ R → C.welfare l' s b ≤ C.welfare l s b

/-- **Burdens too are only partially ordered** (M4): where one correction is worse for one regulated being and the
other for another, neither burdens the regulated less. -/
theorem burden_incomparable_of_cross {R : Set W.Being} {l l' : C.Law} {s s' : C.State} {b b' : W.Being}
    (hb : b ∈ R) (hb' : b' ∈ R) (h1 : C.welfare l s b < C.welfare l' s b)
    (h2 : C.welfare l' s' b' < C.welfare l s' b') :
    ¬ NoMoreBurdensome C R l l' ∧ ¬ NoMoreBurdensome C R l' l :=
  ⟨fun h => absurd (h s b hb) (not_le.2 h1), fun h => absurd (h s' b' hb') (not_le.2 h2)⟩

end Restrictive

/-! ## 4. The bottom rate and the guarantee (X6(1)) -/

section NetSchedule

/-- Net income with earnings `y` under a guarantee `G` withdrawn at rate `w`, income (the guarantee included) taxed at
rate `t`. -/
def netTaxed (G w t y : ℝ) : ℝ := (1 - t) * (G + y) - w * y

/-- Net income with an untaxed guarantee `G` (a tax-free subsistence minimum) and one combined rate `r` on
earnings. -/
def netFree (G r y : ℝ) : ℝ := G + y - r * y

/-- **A positive bottom rate below the guarantee is a smaller guarantee** (clean; X6(1)): taxing income at `t`, the
guarantee included, gives every earner the net income of the untaxed guarantee `(1 - t) G` with the combined rate
`t + w` on earnings. -/
theorem netTaxed_eq (G w t y : ℝ) : netTaxed G w t y = netFree ((1 - t) * G) (t + w) y := by
  unfold netTaxed netFree
  ring

/-- **A tax on earnings alone is a higher withdrawal rate** (clean): the guarantee withdrawn at `w`, earnings taxed at
`t`, is the guarantee withdrawn at `t + w`. -/
theorem netEarnings_eq (G w t y : ℝ) : (G - w * y) + (1 - t) * y = netFree G (t + w) y := by
  unfold netFree
  ring

/-- Conversely, every untaxed guarantee `G'` with a combined rate `r ≥ t` is a tax at `t < 1` on income, the
guarantee `G' / (1 - t)` included, with the withdrawal rate `r - t`. -/
theorem netFree_eq_taxed {t : ℝ} (ht : t < 1) (G' r y : ℝ) :
    netFree G' r y = netTaxed (G' / (1 - t)) (r - t) t y := by
  unfold netFree netTaxed
  have h : (1 - t) ≠ 0 := sub_ne_zero.2 (ne_of_gt ht)
  field_simp
  ring

/-- **Laws that give every being the same welfare are judged alike** (every chooser). -/
theorem justified_iff_of_same_welfare {l l' : C.Law} (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l' s b = C.welfare l s b) : C.Justified l ↔ C.Justified l' :=
  ⟨fun hl => justified_congr hl hf' h, fun hl' => justified_congr hl' hf fun s b => (h s b).symm⟩

/-- **Only the net schedule matters** (every chooser; X6(1)). Where each being's welfare depends on its net income
and its earnings alone (`u`), and earnings are the same under both laws (the budget sets are the same, so the same
choices are best), a law taxing income below the guarantee at `t` and the law with the untaxed guarantee `(1 - t) G`
and the combined rate `t + w` are justified alike. -/
theorem justified_iff_of_same_net {l l' : C.Law} (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible)
    {u : C.State → W.Being → ℝ → ℝ → ℝ} {y : C.State → W.Being → ℝ} {G w t : ℝ}
    (hl : ∀ s b, C.welfare l s b = u s b (netTaxed G w t (y s b)) (y s b))
    (hl' : ∀ s b, C.welfare l' s b = u s b (netFree ((1 - t) * G) (t + w) (y s b)) (y s b)) :
    C.Justified l ↔ C.Justified l' :=
  justified_iff_of_same_welfare hf hf' fun s b => by rw [hl, hl', netTaxed_eq]

end NetSchedule

/-! ## 5. Rebating a production charge where the market abroad charges (X33(2)) -/

section Rebate

open TradeII

/-- **Keeping against rebating, with a charge abroad** (clean; X33(2)): in a market abroad that charges its own
producers `f` per unit, keeping the home charge `h` on exports gives the world `h f / 3` more than rebating it. At
`f = 0` this is `TradeII.rebate_neutral`. -/
theorem keep_minus_rebate (c h f : ℝ) : mWorld c h h f - mWorld c h 0 f = h * f / 3 := by
  rw [mWorld_eq, mWorld_eq]
  ring

/-- **Keeping is strictly better exactly when the market abroad charges** (clean), for a harm `h > 0`. -/
theorem keep_better_iff {c h f : ℝ} (hh : 0 < h) : mWorld c h 0 f < mWorld c h h f ↔ 0 < f := by
  have e := keep_minus_rebate c h f
  constructor
  · intro hlt
    by_contra hf
    have : h * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le (not_lt.1 hf)
    linarith
  · intro hf
    have := mul_pos hh hf
    linarith

/-- **The best charge on exports** (clean): with the market abroad charging `f`, the world surplus is greatest when
the exports bear `(h + f)/2`. Keeping the full charge `h` is best exactly when `f = h`; otherwise a partial rebate is
best, and neither keeping nor rebating reaches the first best, which needs the charge `h` abroad
(`TradeII.harm_charge_best`). -/
theorem export_charge_best (c h f g : ℝ) : mWorld c h g f ≤ mWorld c h ((h + f) / 2) f := by
  rw [mWorld_eq, mWorld_eq]
  nlinarith [sq_nonneg (g - (h + f) / 2)]

/-- **Rebating is not justified where both charge** (every chooser, given transfers; X33(2)(a)). Where the law
rebating the home charge and the law keeping it differ, for the group concerned, only in the surplus of the export
market, and the market abroad charges `f > 0`, the rebate is not justified. -/
theorem rebate_not_justified [Nonempty C.State] {G : Finset W.Being} {lR lK : C.Law} {κ : C.State → ℝ}
    {c h f : ℝ} (hT : Contract.Transfers C G) (hlK : lK ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lR s x ≤ C.welfare lK s x)
    (hR : ∀ s, total C G lR s = κ s + mWorld c h 0 f) (hK : ∀ s, total C G lK s = κ s + mWorld c h h f)
    (hh : 0 < h) (hf : 0 < f) : ¬ C.Justified lR :=
  Transfers.not_justified_of_total hT hlK hout hR hK ((keep_better_iff hh).2 hf)

end Rebate

/-! ## 6. Honest errors and a second verifier (M33(3)) -/

section Verifiers

/-- The chance a misuse is missed: the controller is bad with chance `p` (and then defeats every check of its own),
and an honest check misses with chance `e`. -/
def missChance (p e : ℝ) : ℝ := p + (1 - p) * e

/-- **A second verifier of the same control, against honest errors** (clean): if one verifier misses honestly with
chance `e` and the two together with chance `j`, the second lowers the chance of a miss by `(1 - p)(e - j)`. Against
a bad controller it does nothing (the `p` term is unchanged: M33(2)). -/
theorem second_verifier_gain (p e j : ℝ) : missChance p e - missChance p j = (1 - p) * (e - j) := by
  unfold missChance
  ring

/-- **Independent honest errors** (clean): with `j = e²` the gain is `(1 - p) e (1 - e)`, so the chance of a miss
falls from `p + (1 - p) e` to `p + (1 - p) e²`. -/
theorem independent_errors (p e : ℝ) : missChance p e - missChance p (e * e) = (1 - p) * e * (1 - e) := by
  unfold missChance
  ring

theorem independent_gain_pos {p e : ℝ} (hp : p < 1) (he0 : 0 < e) (he1 : e < 1) : 0 < (1 - p) * e * (1 - e) :=
  mul_pos (mul_pos (sub_pos.2 hp) he0) (sub_pos.2 he1)

/-- **One verifier is not justified where a second is worth its cost** (every chooser, given transfers; M33(3)).
With misuse attempted with chance `π`, harm `H`, the second verifier's cost `c` below `π (1 - p)(e - j) H`, the law
with one verifier is not justified. -/
theorem one_verifier_not_justified [Nonempty C.State] {G : Finset W.Being} {l1 l2 : C.Law} {κ : C.State → ℝ}
    {π H c p e j : ℝ} (hT : Contract.Transfers C G) (hl2 : l2 ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare l1 s x ≤ C.welfare l2 s x)
    (h1 : ∀ s, total C G l1 s = κ s + -(π * missChance p e * H))
    (h2 : ∀ s, total C G l2 s = κ s + (-c - π * missChance p j * H))
    (hc : c < π * ((1 - p) * (e - j)) * H) : ¬ C.Justified l1 := by
  refine Transfers.not_justified_of_total hT hl2 hout h1 h2 ?_
  have key : π * missChance p e * H - π * missChance p j * H = π * ((1 - p) * (e - j)) * H := by
    unfold missChance
    ring
  linarith

/-- **A second verifier is not justified where it costs more than it saves** (every chooser, given transfers). -/
theorem two_verifiers_not_justified [Nonempty C.State] {G : Finset W.Being} {l1 l2 : C.Law} {κ : C.State → ℝ}
    {π H c p e j : ℝ} (hT : Contract.Transfers C G) (hl1 : l1 ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare l2 s x ≤ C.welfare l1 s x)
    (h1 : ∀ s, total C G l1 s = κ s + -(π * missChance p e * H))
    (h2 : ∀ s, total C G l2 s = κ s + (-c - π * missChance p j * H))
    (hc : π * ((1 - p) * (e - j)) * H < c) : ¬ C.Justified l2 := by
  refine Transfers.not_justified_of_total hT hl1 hout h2 h1 ?_
  have key : π * missChance p e * H - π * missChance p j * H = π * ((1 - p) * (e - j)) * H := by
    unfold missChance
    ring
  linarith

end Verifiers

/-! ## 7. Insuring one's own intentional harm (V63) -/

section IntentionalCover

/-- What a being that harms on purpose keeps: its gain `g` and malice `μ`, less the damages `D` it bears itself, the
share `ι` of them being paid by its liability insurer. A premium fixed in advance does not depend on the act, so it
does not enter the margin. -/
def keeps (g μ D ι : ℝ) : ℝ := g + μ - (1 - ι) * D

/-- **Deterrence by damages under cover** (clean): the act is deterred exactly when `g + μ ≤ (1 - ι) D`. -/
theorem deterred_iff (g μ D ι : ℝ) : keeps g μ D ι ≤ 0 ↔ g + μ ≤ (1 - ι) * D := by
  unfold keeps
  constructor <;> intro h <;> linarith

/-- **Full cover removes deterrence** (clean; V63): fully insured, a being acts on any positive gain or malice,
whatever the harm and the damages. -/
theorem insured_acts {g μ : ℝ} (D : ℝ) (h : 0 < g + μ) : 0 < keeps g μ D 1 := by
  unfold keeps
  simpa using h

/-- **Cover of one's own intentional harm is not justified** (every chooser, given transfers; V63). Where the act
adds `g - h` to the group's total when done and nothing otherwise, damages equal to the harm deter it uninsured
(`g + μ ≤ h`), the actor has some gain or malice (`0 < g + μ`), and the act is worth less than its harm (`g < h`), the
law allowing full cover of the damages for it is not justified against the law excluding such cover. -/
theorem cover_not_justified [Nonempty C.State] {G : Finset W.Being} {lI lX : C.Law} {κ : C.State → ℝ}
    {g μ h : ℝ} (hT : Contract.Transfers C G) (hlX : lX ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lI s x ≤ C.welfare lX s x)
    (hI : ∀ s, total C G lI s = κ s + (if 0 < keeps g μ h 1 then g - h else 0))
    (hX : ∀ s, total C G lX s = κ s + (if 0 < keeps g μ h 0 then g - h else 0))
    (hdet : g + μ ≤ h) (hpos : 0 < g + μ) (hlt : g < h) : ¬ C.Justified lI := by
  have e1 : (if 0 < keeps g μ h 1 then g - h else 0) = g - h := ite_eq_left (insured_acts h hpos)
  have e0 : (if 0 < keeps g μ h 0 then g - h else 0) = 0 :=
    ite_eq_right (not_lt.2 ((deterred_iff g μ h 0).2 (by linarith)))
  refine Transfers.not_justified_of_total hT hlX hout (κ := κ) (x := g - h) (y := 0) (fun s => ?_) (fun s => ?_)
    (by linarith)
  · rw [hI, e1]
  · rw [hX, e0]

end IntentionalCover

/-! ## 8. Managers' liability for failing to file (V148) -/

section DutyToFile

open Corporations (divert)

/-- **Liability deters delay exactly when the expected sanction covers the gain** (clean; V148, the pattern of
V89(2)). A manager of an insolvent entity that gains `g` per unit of loss its delay in filing causes the creditors,
and answers for that loss, found and proven with chance `q`, with `f` beyond restoring it, has payoff
`divert g q f d` from a delay costing the creditors `d`; filing at once is a best choice for every possible delay up
to `D > 0` exactly when `g ≤ q (1 + f)`. -/
theorem delay_deterred_iff {g q f D : ℝ} (hD : 0 < D) :
    (∀ d, 0 ≤ d → d ≤ D → divert g q f d ≤ divert g q f 0) ↔ g ≤ q * (1 + f) :=
  Corporations.divert_deterred_iff hD

/-- **Without liability the manager delays all it can** (clean): with no chance of answering for the loss and a
positive gain, every shorter delay pays less than the longest. -/
theorem no_liability_delays {g f D d : ℝ} (hg : 0 < g) (hd : d < D) : divert g 0 f d < divert g 0 f D :=
  Corporations.no_governance_diverts hg hd

/-- **No liability for failing to file is not justified** (every chooser, given transfers; V148). Where, without
liability, the delay costs the creditors `D` and gives the manager `g D`, and with liability that deters it no delay
occurs, the law without liability is not justified when the delay costs the creditors more than it gives the manager
(`g < 1`) and `D > 0`. -/
theorem noLiability_not_justified [Nonempty C.State] {G : Finset W.Being} {lN lL : C.Law} {κ : C.State → ℝ}
    {g D : ℝ} (hT : Contract.Transfers C G) (hlL : lL ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lN s x ≤ C.welfare lL s x)
    (hN : ∀ s, total C G lN s = κ s + (g * D - D)) (hL : ∀ s, total C G lL s = κ s + 0)
    (hg : g < 1) (hD : 0 < D) : ¬ C.Justified lN :=
  Transfers.not_justified_of_total hT hlL hout hN hL (by nlinarith)

end DutyToFile

/-! ## 9. Creditors who cannot spread risk (V84(2), V153(3)) -/

section Undiversified

/-- **Protection of a creditor who cannot spread risk is superior** (every chooser weakly, a cautious chooser
strictly; V84(2), V153(3)). The creditor `o` is owed `v` and bears the shortfall `sf s` without protection. Under
protection (a first rank, or a guarantee fund, at the fair price) it gets `v` less the expected shortfall in every
state. Premise: every other being is no worse off in any state (the creditors who price and spread the risk, and the
contributors to a fund, are compensated by the price). If the shortfall exceeds its mean in some state, protection
is superior. -/
theorem undiversified_protection_superior {lN lP : C.Law} {o : W.Being} {v : ℝ} {sf : C.State → ℝ}
    (hN : ∀ s, C.welfare lN s o = v - sf s)
    (hP : ∀ s, C.welfare lP s o = v - (∑ t ∈ C.states, C.prob t * sf t) / mass C)
    (hrest : ∀ s b, b ≠ o → C.welfare lN s b ≤ C.welfare lP s b) {s0 : C.State}
    (h0 : (∑ t ∈ C.states, C.prob t * sf t) / mass C < sf s0) : C.Superior lP lN := by
  have hm : 0 < mass C := Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s0, C.mem_states s0⟩
  refine superior_of_certain_risk (o := o) (fun s => ?_) hrest (s0 := s0) ?_
  · rw [hP s]
    have e : ∑ t ∈ C.states, C.prob t * C.welfare lN t o =
        v * mass C - ∑ t ∈ C.states, C.prob t * sf t := by
      unfold mass
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by rw [hN]; ring
    rw [e, sub_div, mul_div_assoc, div_self hm.ne', mul_one]
  · rw [hN, hP]
    linarith

end Undiversified

/-! ## 10. Prizes with a corruptible funder (V71) -/

section Prizes

open IP

/-- **The prize loses where `d (1 - q) < ex π`** (every chooser, given transfers; V71(1)). The funding office is bad
with chance `q < 1` and then withholds the prize, so the least prize that induces creation is `(C - u)/(1 - q)`
(`IP.Work.leastPrize`). Premise: the group's total in every state is `κ s` plus the work's surplus under the
instrument (`IP.Work.prizeSurplus` for the prize, `IP.Work.surplus` at the least sufficient term for the right): what
a bad funder withholds is a transfer within the group, and the excess burden of the prize is borne whatever the
funder does. -/
theorem prize_not_justified [Nonempty C.State] {G : Finset W.Being} {lP lR : C.Law} {κ : C.State → ℝ}
    {w : Work} {ex q : ℝ} (hT : Contract.Transfers C G) (hlR : lR ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lP s x ≤ C.welfare lR s x)
    (hP : ∀ s, total C G lP s = κ s + w.prizeSurplus ex q (w.leastPrize q))
    (hR : ∀ s, total C G lR s = κ s + w.surplus w.least)
    (hπ : 0 < w.prof) (hq : q < 1) (hu : w.own < w.cost) (hcond : w.dwl * (1 - q) < ex * w.prof) :
    ¬ C.Justified lP :=
  Transfers.not_justified_of_total hT hlR hout hP hR ((Work.right_better_iff (w := w) hπ hq hu).2 hcond)

/-- **The exclusive right loses where `ex π < d (1 - q)`** (every chooser, given transfers; V71(1)), under the same
premise. -/
theorem right_not_justified [Nonempty C.State] {G : Finset W.Being} {lP lR : C.Law} {κ : C.State → ℝ}
    {w : Work} {ex q : ℝ} (hT : Contract.Transfers C G) (hlP : lP ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lR s x ≤ C.welfare lP s x)
    (hP : ∀ s, total C G lP s = κ s + w.prizeSurplus ex q (w.leastPrize q))
    (hR : ∀ s, total C G lR s = κ s + w.surplus w.least)
    (hπ : 0 < w.prof) (hq : q < 1) (hu : w.own < w.cost) (hcond : ex * w.prof < w.dwl * (1 - q)) :
    ¬ C.Justified lR :=
  Transfers.not_justified_of_total hT hlP hout hR hP ((Work.prize_better_iff (w := w) hπ hq hu).2 hcond)

end Prizes

end Lex.QuickWins

