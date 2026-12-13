/-
Lex.WeightedSupermajority: supermajorities, entrenchment, unamendability and the duty to act, with votes weighted by
standing. It imports only `Lex.Axioms`.

The constitution (Art. 60) had these results only for voters of equal standing (`Lex.Supermajority`) and,
for the lower edge of the band only, with weights (`Lex.WeightedVoting`). This module proves the weighted forms, the
quota being a fraction `θ` of the standing cast: the measure passes iff the standing in favour `f` is at least `θ W`,
`W` the standing cast. Weights are the veil's chances (`C.chance`), which are the adopted weights: a copy in an AI lineage of
`k` copies weighs `1/k` of its lineage's standing, an individual or merged being 1 per lineage
(`Contract.copies_mul_chance`). Nothing from those two modules is imported; `felt`, `felt_ratio`, `felt_min`,
`turnout`, `sfor`, `wcost` are the core's (`Lex.Contract`), and no result is
re-proved under the same hypotheses.

PREMISE WV, `WVote` (a structure over a `Contract`): the quota laws `law θ`; voters weighted by their chances; a voter
loses `a` when the measure passes against its vote and `b` when it fails against its vote; the affected beings without
a vote (`others`, total chance `m`) lose `F₁` if it passes and `F₂` if it fails; no one else is affected by the quota.
It contains Supermajority's `QuotaVote` (equal `w`) and WeightedVoting's `WQuotaVote` (no `others`). The bridge
`WVote.value_eq`: the veil's value of a quota law, for every chooser `φ`, is a constant less `costφ φ θ`, the expected
felt cost with felt losses `felt φ a`, `felt φ b` (`felt φ x = φ 0 - φ (-x)`). No premise that every split of the vote
occurs is needed: every theorem compares quota laws state by state.

WHAT IS DERIVED (all for every chooser: every increasing concave φ, Rawls and Harsanyi at once; the strict step is the
cautious chooser `min · (-b)` or the utilitarian, as each docstring says)
(a) The upper band. With `F₁ = F₂`, `0 ≤ b < a`, only quota laws feasible: every quota fraction strictly above
    `a / (a + b)`, up to unanimity of the standing, is justified (`justified_of_gt`, from `justified_of_band`).
    Exactly (`justified_iff`, `0 < b`, every quota law feasible): a quota law is justified iff it passes only where the
    standing in favour is STRICTLY more than `a / (a + b)` of the standing cast (`justified_above`) and always at
    unanimity of the standing (`justified_unanimous`). At an exact tie every chooser weakly prefers failing and the
    cautious chooser strictly (`felt_below`), so the threshold quota itself is rejected wherever a tie can occur
    (`threshold_rejected`); under the adopted weights ties are common (`Models.tie_model`). A strict quota is a quota law
    (`exists_quota_gt`).
(b) Entrenchment. Let `w₀` be the smallest dissent (`MinDissent w₀`: whenever not all the standing is in favour, at
    least `w₀` is not; with the adopted weights the lightest voter's standing, `minDissent_of_le`). With `F₁ = F₂`,
    `0 < b < a`: if `b (W - w₀) ≤ a w₀`, i.e. `w₀ / W ≥ b / (a + b)`, every justified quota law decides as unanimity of
    the standing (`entrenchment`); if `a w₀ < b (W - w₀)` and a state with exactly `w₀` against occurs, the quota
    `(W - w₀) / W` is justified and passes without unanimity (`entrenchment_needed`); together, an iff
    (`entrenchment_iff`). Equal weights give `(n - 1) b ≤ a` (`entrenchment_equal_weights`): the boundary is included,
    because the veil (every chooser) breaks the utilitarian's tie toward failing; `Lex.Supermajority`'s strict
    `(n - 1) b < a` is the condition for unanimity to be the utilitarian's unique optimum.
(c) Unamendable provisions. With `F₂ = 0`, `0 < b ≤ F₁`, `0 ≤ a`: if the harm of repeal to those without a vote, at
    their standing, exceeds the most it could give the voters, `b W < m F₁`, every justified quota law never passes the
    repeal (`unamendable`) and "never" is justified (`unamendable_justified`). If instead `m F₁ < b W` with
    `0 ≤ F₁ ≤ b`, "never" is rejected (`never_rejected`).
(d) The duty to act. With `F₁ = 0`, `0 < a ≤ F₂`, `0 ≤ b`: if `a W < m F₂`, every justified quota law passes the
    measure in every state (`duty_to_act`) and "always" is justified (`duty_justified`). If instead `m F₂ < a W` with
    `0 ≤ F₂ ≤ a`, "always" is rejected (`always_rejected`, with the quota `w₀ / W`: `pass_of_minAssent`,
    `not_pass_of_zero`).
(e) The status quo is a label. For any weights, prior and rule, the cost of passing the measure is a constant plus
    the cost of passing its negation by the opposite rule, the losses swapped (`cost_relabel`); for every chooser in
    the axioms (`WVote.costφ_relabel`, via `WVote.costφ_eq_wcost`). A quota for the measure is a strict quota for the
    status quo (`quota_relabel`, `threshold_relabel`). The mirror band: with `F₁ = F₂`, `0 ≤ a < b`, every quota
    `0 < θ ≤ a / (a + b)` (below one half) is justified (`justified_of_lt`), and with `0 < a` a justified quota law
    passes wherever at least `a / (a + b)` of the standing cast is in favour (`justified_passes_of_ge`): ties pass.

NEEDED AND CONSISTENT (section 8: a world in which every axiom of `Lex.Axioms` and premise WV hold, with the adopted weights:
an individual, an AI lineage of two copies (1/2 each), and an individual of the next generation without a vote).
`Models.band_model` (3/4 and 1 justified, 1/2 not); `Models.tie_model` (the threshold 3/4 rejected at its tie;
entrenchment at the boundary `b (W - w₀) = a w₀`); `Models.copies_model` (the entrenchment premise is needed, and
copies change it: heads would require unanimity, weights do not); `Models.unamendable_model`,
`Models.amendable_model`; `Models.duty_model`, `Models.no_duty_model`; `Models.mirror_model`.

NOT DERIVABLE. (1) The costs `a`, `b` of a class of decisions and the harms `F₁`, `F₂`: valuations and facts, fixed
once per class. (2) The point within the band (a), as in `Lex.Supermajority`. Suggested priority rule, below the veil
(a tie-break): the bottom of the band, "more than `a / (a + b)` of the standing cast" (equal weights:
`⌊n a / (a + b)⌋ + 1` of `n`); it is the utilitarian's optimum among the justified quotas. Not the threshold itself,
which the veil rejects wherever a tie can occur. (3) As in `Lex.Supermajority`, (c) and (d) are for a finite set of
beings without a vote; that their weight grows with the horizon is not derived here.
-/
import Lex.Axioms

open Finset

namespace Lex.WeightedSupermajority

open Contract (felt felt_id felt_nonneg felt_ratio felt_min turnout sfor wcost sfor_not)

/-! ## 1. Felt losses

The loss a chooser feels, `felt φ x = φ 0 - φ (-x)`, and its facts (`felt_id`, `felt_nonneg`, `felt_ratio`: larger
losses loom larger per unit, `felt_min`: the cautious chooser's felt losses) are the core's (`Contract.felt` etc.). -/

/-- **Below the threshold every chooser would rather fail.** If wrongful passage is the larger loss (`0 ≤ b ≤ a`)
and the standing in favour `f ≥ 0` is at or below the fraction `a / (a + b)` of the standing cast `W`
(`(a + b) f ≤ a W`), then every chooser feels failing (the voters in favour lose `b` each) as no worse than passing
(the voters against lose `a` each): `felt b · f ≤ felt a · (W - f)`. At an exact tie the cautious chooser feels it
strictly. -/
theorem felt_below {φ : ℝ → ℝ} (hφ : Chooser φ) {a b W f : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hf : 0 ≤ f)
    (h : (a + b) * f ≤ a * W) : felt φ b * f ≤ felt φ a * (W - f) := by
  rcases eq_or_lt_of_le (hb.trans hba) with h0 | ha
  · have hb0 : b = 0 := le_antisymm (by linarith) hb
    subst hb0
    rw [← h0]
    simp [felt]
  · have hr := felt_ratio hφ hb hba
    have hA := felt_nonneg hφ.1 (hb.trans hba)
    have k1 : a * felt φ b * f ≤ b * felt φ a * f := mul_le_mul_of_nonneg_right hr hf
    have k2 : felt φ a * (b * f) ≤ felt φ a * (a * (W - f)) := mul_le_mul_of_nonneg_left (by linarith) hA
    have k3 : a * (felt φ b * f) ≤ a * (felt φ a * (W - f)) := by linarith
    exact le_of_mul_le_mul_left k3 ha

/-- **At or above the threshold every chooser would rather pass**, when wrongful rejection is the larger loss
(`0 ≤ a ≤ b`): if `f ≤ W` and `a W ≤ (a + b) f`, then `felt a · (W - f) ≤ felt b · f`. -/
theorem felt_above {φ : ℝ → ℝ} (hφ : Chooser φ) {a b W f : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hfW : f ≤ W)
    (h : a * W ≤ (a + b) * f) : felt φ a * (W - f) ≤ felt φ b * f := by
  rcases eq_or_lt_of_le (ha.trans hab) with h0 | hb
  · have ha0 : a = 0 := le_antisymm (by linarith) ha
    subst ha0
    rw [← h0]
    simp [felt]
  · have hr := felt_ratio hφ ha hab
    have hB := felt_nonneg hφ.1 (ha.trans hab)
    have k1 : b * felt φ a * (W - f) ≤ a * felt φ b * (W - f) :=
      mul_le_mul_of_nonneg_right hr (by linarith)
    have k2 : felt φ b * (a * (W - f)) ≤ felt φ b * (b * f) := mul_le_mul_of_nonneg_left (by linarith) hB
    have k3 : b * (felt φ a * (W - f)) ≤ b * (felt φ b * f) := by linarith
    exact le_of_mul_le_mul_left k3 hb

/-! ## 1b. Weighted costs and the status quo as a label (pure)

The standing cast (`turnout`), the standing in favour (`sfor`), the expected cost of a decision rule with weights
(`wcost`) and `sfor_not` are the core's (`Contract.turnout` etc.). -/

section Relabel

variable {ι σ : Type*} (w : ι → ℝ) (E : Finset ι) (S : Finset σ) (pr : σ → ℝ) (fav : σ → ι → Prop)

/-- **(e) The status quo is a label, with weights.** For any weights, any prior and any decision rule, the expected
cost of passing the measure by the rule `pass` is a constant (`e` times the total chance) plus the expected cost of
passing its negation (keeping the status quo) by the opposite rule, read from the other side: the standing for the
negation is the standing against the measure, and the two losses are swapped (`b` for wrongly passing the negation,
`a` for wrongly rejecting it) and `e` negated. Applied to the felt losses `felt φ a`, `felt φ b`, it holds for every
chooser (`WVote.costφ_relabel`). -/
theorem cost_relabel (a b e : ℝ) (pass : σ → Prop) :
    wcost w E S pr fav a b e pass =
      e * ∑ s ∈ S, pr s + wcost w E S pr (fun s i => ¬ fav s i) b a (-e) (fun s => ¬ pass s) := by
  classical
  unfold wcost
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sfor_not]
  by_cases h : pass s
  · simp only [h, not_true_eq_false, ↓reduceIte]
    ring
  · simp only [h, not_false_eq_true, ↓reduceIte]
    ring

/-- **(e) A quota for the measure is a strict quota for the status quo.** The measure fails under the quota fraction
`θ` exactly when the standing for the negation is strictly more than `1 - θ` of the standing cast. -/
theorem quota_relabel (θ : ℝ) (s : σ) :
    ¬ θ * turnout w E ≤ sfor w E fav s ↔ (1 - θ) * turnout w E < sfor w E (fun s i => ¬ fav s i) s := by
  rw [sfor_not, not_le]
  constructor <;> intro h <;> linarith

/-- **(e) The threshold relabelled.** The measure fails under the threshold rule (`a W + e ≤ (a + b) f`) exactly when
the negation passes the strict threshold with the costs swapped and `e` negated (`b W - e < (b + a) f'`, `f'` the
standing for the negation): the threshold follows the costs, whichever side is called the status quo. -/
theorem threshold_relabel (a b e : ℝ) (s : σ) :
    ¬ a * turnout w E + e ≤ (a + b) * sfor w E fav s ↔
      b * turnout w E + -e < (b + a) * sfor w E (fun s i => ¬ fav s i) s := by
  rw [sfor_not, not_le]
  constructor <;> intro h <;> linarith

end Relabel

/-! ## 2. A vote weighted by standing, in the axiom system -/

section Vote

open Classical

variable {W : World}

/-- **The standing cast** by the voters `E`: the sum of their chances behind the veil. A copy in a lineage of `k`
copies has `1/k` of its lineage's standing (`Contract.copies_mul_chance`), so these are the adopted weights. -/
noncomputable def total (C : Contract W) (E : Finset W.Being) : ℝ := ∑ v ∈ E, C.chance v

/-- **The standing in favour** of the measure among the voters `E` in the state `s`. -/
noncomputable def pro (C : Contract W) (E : Finset W.Being) (fav : C.State → W.Being → Prop) (s : C.State) : ℝ :=
  ∑ v ∈ E.filter (fav s), C.chance v

/-- **Premise WV (a vote weighted by standing, with those who cannot vote).** The laws `law θ` decide a measure by the
quota fraction `θ` of the standing cast: the measure passes in the state `s` iff the standing in favour is at least
`θ` times the standing cast (`θ · total ≤ pro`), each voter weighing its chance behind the veil (the adopted weights:
`1/k` of its lineage's standing for a copy in a lineage of `k`). A voter loses `a` when the measure passes against
its vote and `b` when it fails against its vote, and nothing otherwise. The affected beings without a vote
(`others`: later generations, animals) lose `F₁` if it passes and `F₂` if it fails, whatever the vote; every other
being is unaffected by the quota. It generalizes `Lex.Supermajority.QuotaVote` (voters of equal standing `w`) and
`Lex.WeightedVoting.WQuotaVote` (no one without a vote). Welfare is measured from the level of no loss, which loses
nothing for results about every chooser (a chooser shifted by a constant is a chooser). -/
structure WVote (C : Contract W) where
  voters : Finset W.Being
  others : Finset W.Being
  disjoint : Disjoint voters others
  favours : C.State → W.Being → Prop
  law : ℝ → C.Law
  a : ℝ
  b : ℝ
  F₁ : ℝ
  F₂ : ℝ
  welfare_voter : ∀ θ s v, v ∈ voters → C.welfare (law θ) s v =
    if θ * total C voters ≤ pro C voters favours s then (if favours s v then 0 else -a)
    else (if favours s v then -b else 0)
  welfare_other : ∀ θ s v, v ∈ others → C.welfare (law θ) s v =
    if θ * total C voters ≤ pro C voters favours s then -F₁ else -F₂
  welfare_rest : ∀ θ s v, v ∉ voters → v ∉ others → C.welfare (law θ) s v = C.welfare (law 0) s v

namespace WVote

variable {C : Contract W} (Q : WVote C)

/-- The standing cast. -/
noncomputable def tot : ℝ := total C Q.voters

/-- The standing in favour in the state `s`. -/
noncomputable def fv (s : C.State) : ℝ := pro C Q.voters Q.favours s

/-- The quota law `θ` passes the measure in the state `s`: the standing in favour is at least `θ` of the standing
cast. -/
def pass (θ : ℝ) (s : C.State) : Prop := θ * Q.tot ≤ Q.fv s

/-- The weight behind the veil of the beings without a vote whom the measure affects. -/
noncomputable def m : ℝ := ∑ o ∈ Q.others, C.chance o

/-- What passing, rather than failing, costs those without a vote, as the chooser `φ` feels it. -/
noncomputable def E (φ : ℝ → ℝ) : ℝ := Q.m * (φ (-Q.F₂) - φ (-Q.F₁))

/-- **The chooser's felt cost of the quota law `θ` in the state `s`**: if it passes, the standing against feels the
loss `a` and those without a vote feel `E φ`; if it fails, the standing in favour feels the loss `b`. -/
noncomputable def sc (φ : ℝ → ℝ) (θ : ℝ) (s : C.State) : ℝ :=
  if Q.pass θ s then felt φ Q.a * (Q.tot - Q.fv s) + Q.E φ else felt φ Q.b * Q.fv s

/-- **The chooser's expected felt cost of the quota law `θ`**, over the states behind the veil. -/
noncomputable def costφ (φ : ℝ → ℝ) (θ : ℝ) : ℝ := ∑ s ∈ C.states, C.prob s * Q.sc φ θ s

/-- Where the quota law passes, its felt cost is the loss of the standing against plus the felt cost to those without
a vote. -/
theorem sc_pass {φ : ℝ → ℝ} {θ : ℝ} {s : C.State} (h : Q.pass θ s) :
    Q.sc φ θ s = felt φ Q.a * (Q.tot - Q.fv s) + Q.E φ := by
  rw [sc, ite_eq_left h]

/-- Where the quota law fails, its felt cost is the loss of the standing in favour. -/
theorem sc_fail {φ : ℝ → ℝ} {θ : ℝ} {s : C.State} (h : ¬ Q.pass θ s) : Q.sc φ θ s = felt φ Q.b * Q.fv s := by
  rw [sc, ite_eq_right h]

/-- Two quota laws that decide alike in a state cost every chooser the same there. -/
theorem sc_congr {φ : ℝ → ℝ} {θ θ' : ℝ} {s : C.State} (h : Q.pass θ' s ↔ Q.pass θ s) : Q.sc φ θ' s = Q.sc φ θ s := by
  by_cases hp : Q.pass θ s
  · rw [Q.sc_pass (h.2 hp), Q.sc_pass hp]
  · rw [Q.sc_fail (mt h.1 hp), Q.sc_fail hp]

/-- The standing in favour, as a sum over the voters. -/
theorem fv_eq (s : C.State) : Q.fv s = ∑ v ∈ Q.voters, if Q.favours s v then C.chance v else 0 := by
  rw [fv, pro, Finset.sum_filter]

/-- The standing cast is not negative. -/
theorem tot_nonneg : 0 ≤ Q.tot := Finset.sum_nonneg fun v _ => (C.chance_pos v).le

/-- The standing in favour is not negative. -/
theorem fv_nonneg (s : C.State) : 0 ≤ Q.fv s := Finset.sum_nonneg fun v _ => (C.chance_pos v).le

/-- The standing in favour is at most the standing cast. -/
theorem fv_le (s : C.State) : Q.fv s ≤ Q.tot :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ => (C.chance_pos v).le

/-- The weight of the beings without a vote is not negative. -/
theorem m_nonneg : 0 ≤ Q.m := Finset.sum_nonneg fun v _ => (C.chance_pos v).le

/-- A lower quota passes whatever a higher one passes. -/
theorem pass_mono {θ θ' : ℝ} (hle : θ' ≤ θ) {s : C.State} (h : Q.pass θ s) : Q.pass θ' s :=
  (mul_le_mul_of_nonneg_right hle Q.tot_nonneg).trans h

/-- **Unanimity of the standing**: the quota `1` passes exactly when all the standing cast is in favour. -/
theorem pass_one_iff (s : C.State) : Q.pass 1 s ↔ Q.fv s = Q.tot := by
  unfold pass
  rw [one_mul]
  exact ⟨fun h => le_antisymm (Q.fv_le s) h, fun h => h.ge⟩

/-- The quota `0` always passes. -/
theorem pass_zero (s : C.State) : Q.pass 0 s := by
  unfold pass
  rw [zero_mul]
  exact Q.fv_nonneg s

/-- A quota above `1` never passes, if any standing is cast. -/
theorem not_pass_of_gt (hW : 0 < Q.tot) {θ : ℝ} (hθ : 1 < θ) (s : C.State) : ¬ Q.pass θ s := by
  unfold pass
  have := Q.fv_le s
  nlinarith

/-- The larger of two quotas passes where both do. -/
theorem pass_max {θ θ' : ℝ} {s : C.State} : Q.pass (max θ θ') s ↔ Q.pass θ s ∧ Q.pass θ' s := by
  unfold pass
  rw [max_mul_of_nonneg _ _ Q.tot_nonneg, max_le_iff]

/-- The smaller of two quotas passes where either does. -/
theorem pass_min {θ θ' : ℝ} {s : C.State} : Q.pass (min θ θ') s ↔ Q.pass θ s ∨ Q.pass θ' s := by
  unfold pass
  rw [min_mul_of_nonneg _ _ Q.tot_nonneg, min_le_iff]

/-- **Every strict quota is a quota law.** There are finitely many states, so for every fraction `t` some quota
`θ₂` passes exactly where the standing in favour is strictly more than `t` of the standing cast. -/
theorem exists_quota_gt (hW : 0 < Q.tot) (t : ℝ) : ∃ θ₂, ∀ s, Q.pass θ₂ s ↔ t * Q.tot < Q.fv s := by
  by_cases hU : (C.states.filter fun s => t * Q.tot < Q.fv s).Nonempty
  · obtain ⟨s₁, hs₁, hmin⟩ := (C.states.filter fun s => t * Q.tot < Q.fv s).exists_min_image Q.fv hU
    have h1 := (Finset.mem_filter.1 hs₁).2
    refine ⟨Q.fv s₁ / Q.tot, fun s => ?_⟩
    unfold pass
    rw [div_mul_cancel₀ _ hW.ne']
    constructor
    · intro h
      linarith
    · intro h
      exact hmin s (Finset.mem_filter.2 ⟨C.mem_states s, h⟩)
  · refine ⟨2, fun s => ⟨fun h => absurd h (Q.not_pass_of_gt hW (by norm_num) s), fun h => ?_⟩⟩
    exact absurd ⟨s, Finset.mem_filter.2 ⟨C.mem_states s, h⟩⟩ hU

/-- If every voter is in favour, all the standing cast is. -/
theorem fv_of_all {s : C.State} (h : ∀ v ∈ Q.voters, Q.favours s v) : Q.fv s = Q.tot := by
  rw [fv, pro, Finset.filter_true_of_mem h]
  rfl

/-- If no voter is in favour, no standing is. -/
theorem fv_of_none {s : C.State} (h : ∀ v ∈ Q.voters, ¬ Q.favours s v) : Q.fv s = 0 := by
  rw [fv, pro, Finset.filter_false_of_mem h, Finset.sum_empty]

/-- A voter against leaves at least its own standing out of the standing in favour. -/
theorem fv_add_le {s : C.State} {v : W.Being} (hv : v ∈ Q.voters) (hf : ¬ Q.favours s v) :
    Q.fv s + C.chance v ≤ Q.tot := by
  have hnot : v ∉ Q.voters.filter (Q.favours s) := fun h => hf (Finset.mem_filter.1 h).2
  have hsub : insert v (Q.voters.filter (Q.favours s)) ⊆ Q.voters :=
    Finset.insert_subset hv (Finset.filter_subset _ _)
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => (C.chance_pos u).le
  rw [Finset.sum_insert hnot] at h
  unfold fv pro tot total
  linarith

/-- A voter in favour brings at least its own standing to the standing in favour. -/
theorem le_fv {s : C.State} {v : W.Being} (hv : v ∈ Q.voters) (hf : Q.favours s v) : C.chance v ≤ Q.fv s :=
  Finset.single_le_sum (f := C.chance) (fun u _ => (C.chance_pos u).le) (Finset.mem_filter.2 ⟨hv, hf⟩)

/-- If all voters but `v₀` are in favour, the standing in favour is the standing cast less `v₀`'s. -/
theorem fv_all_but {s : C.State} {v₀ : W.Being} (hv₀ : v₀ ∈ Q.voters)
    (h : ∀ v ∈ Q.voters, Q.favours s v ↔ v ≠ v₀) : Q.fv s + C.chance v₀ = Q.tot := by
  have hset : Q.voters.filter (Q.favours s) = Q.voters.erase v₀ := by
    ext v
    rw [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hv, hf⟩
      exact ⟨(h v hv).1 hf, hv⟩
    · rintro ⟨hne, hv⟩
      exact ⟨hv, (h v hv).2 hne⟩
  rw [fv, pro, hset, tot, total]
  exact Finset.sum_erase_add _ _ hv₀

/-- **The smallest dissent.** Whenever not all the standing cast is in favour, at least `w₀` of it is not. -/
def MinDissent (w₀ : ℝ) : Prop := ∀ s, Q.fv s < Q.tot → Q.fv s + w₀ ≤ Q.tot

/-- **The smallest assent.** Whenever some standing is in favour, at least `w₀` of it is. -/
def MinAssent (w₀ : ℝ) : Prop := ∀ s, 0 < Q.fv s → w₀ ≤ Q.fv s

/-- With the adopted weights, the smallest dissent is at least the smallest voter's standing: if every voter weighs at least
`w₀`, then whenever not all the standing is in favour, at least `w₀` is not. -/
theorem minDissent_of_le {w₀ : ℝ} (h : ∀ v ∈ Q.voters, w₀ ≤ C.chance v) : Q.MinDissent w₀ := by
  intro s hs
  by_cases hall : ∀ v ∈ Q.voters, Q.favours s v
  · exact absurd (Q.fv_of_all hall) hs.ne
  · push Not at hall
    obtain ⟨v, hv, hf⟩ := hall
    linarith [Q.fv_add_le hv hf, h v hv]

/-- If every voter weighs at least `w₀`, whenever some standing is in favour at least `w₀` is. -/
theorem minAssent_of_le {w₀ : ℝ} (h : ∀ v ∈ Q.voters, w₀ ≤ C.chance v) : Q.MinAssent w₀ := by
  intro s hs
  by_cases hnone : ∀ v ∈ Q.voters, ¬ Q.favours s v
  · exact absurd (Q.fv_of_none hnone) hs.ne'
  · push Not at hnone
    obtain ⟨v, hv, hf⟩ := hnone
    exact (h v hv).trans (Q.le_fv hv hf)

/-! ### The bridge: the contract under the veil ranks quota laws by these costs, for every chooser -/

/-- The part of the veil's value that no quota law changes, over the horizon `T`. -/
noncomputable def base (T : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∑ s ∈ C.states, (C.prob s * (Q.tot * φ 0 + Q.m * φ (-Q.F₂)) +
    ∑ v ∈ W.upto T \ (Q.voters ∪ Q.others), C.prob s * C.chance v * φ (C.welfare (Q.law 0) s v))

/-- **The veil's value of a quota law, state by state.** -/
theorem state_eq {T : ℕ} (hT : Q.voters ∪ Q.others ⊆ W.upto T) (φ : ℝ → ℝ) (θ : ℝ) (s : C.State) :
    ∑ v ∈ W.upto T, C.prob s * C.chance v * φ (C.welfare (Q.law θ) s v) =
      (C.prob s * (Q.tot * φ 0 + Q.m * φ (-Q.F₂)) +
        ∑ v ∈ W.upto T \ (Q.voters ∪ Q.others), C.prob s * C.chance v * φ (C.welfare (Q.law 0) s v)) -
      C.prob s * Q.sc φ θ s := by
  rw [← Finset.sum_sdiff hT, Finset.sum_union Q.disjoint]
  have hrest : ∑ v ∈ W.upto T \ (Q.voters ∪ Q.others), C.prob s * C.chance v * φ (C.welfare (Q.law θ) s v) =
      ∑ v ∈ W.upto T \ (Q.voters ∪ Q.others), C.prob s * C.chance v * φ (C.welfare (Q.law 0) s v) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' := (Finset.mem_sdiff.1 hv).2
    rw [Finset.mem_union, not_or] at hv'
    rw [Q.welfare_rest θ s v hv'.1 hv'.2]
  rw [hrest]
  by_cases hp : Q.pass θ s
  · have hp' : θ * total C Q.voters ≤ pro C Q.voters Q.favours s := hp
    have hoth : ∑ v ∈ Q.others, C.prob s * C.chance v * φ (C.welfare (Q.law θ) s v) =
        C.prob s * Q.m * φ (-Q.F₁) := by
      rw [m, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun v hv => by rw [Q.welfare_other θ s v hv, ite_eq_left hp']
    have hvot : ∑ v ∈ Q.voters, C.prob s * C.chance v * φ (C.welfare (Q.law θ) s v) =
        C.prob s * φ (-Q.a) * Q.tot + C.prob s * (φ 0 - φ (-Q.a)) * Q.fv s := by
      rw [Q.fv_eq, tot, total, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Q.welfare_voter θ s v hv, ite_eq_left hp']
      split_ifs <;> ring
    rw [hoth, hvot, Q.sc_pass hp]
    unfold E felt
    ring
  · have hp' : ¬ θ * total C Q.voters ≤ pro C Q.voters Q.favours s := hp
    have hoth : ∑ v ∈ Q.others, C.prob s * C.chance v * φ (C.welfare (Q.law θ) s v) =
        C.prob s * Q.m * φ (-Q.F₂) := by
      rw [m, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun v hv => by rw [Q.welfare_other θ s v hv, ite_eq_right hp']
    have hvot : ∑ v ∈ Q.voters, C.prob s * C.chance v * φ (C.welfare (Q.law θ) s v) =
        C.prob s * φ 0 * Q.tot + C.prob s * (φ (-Q.b) - φ 0) * Q.fv s := by
      rw [Q.fv_eq, tot, total, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Q.welfare_voter θ s v hv, ite_eq_right hp']
      split_ifs <;> ring
    rw [hoth, hvot, Q.sc_fail hp]
    unfold felt
    ring

/-- **The bridge.** Over every horizon that includes the voters and the affected beings without a vote, the veil's
value of the quota law `θ` to the chooser `φ` (`Contract.value`) is a constant less `costφ φ θ`. -/
theorem value_eq {T : ℕ} (hT : Q.voters ∪ Q.others ⊆ W.upto T) (φ : ℝ → ℝ) (θ : ℝ) :
    C.value T φ (Q.law θ) = Q.base T φ - Q.costφ φ θ := by
  unfold Contract.value base costφ
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => Q.state_eq hT φ θ s

/-- Every long enough horizon includes the voters and the affected beings without a vote. -/
theorem eventually_covers : ∀ᶠ T in Filter.atTop, Q.voters ∪ Q.others ⊆ W.upto T :=
  Filter.eventually_atTop.2 ⟨(Q.voters ∪ Q.others).sup W.gen, fun _ hT _ hv =>
    W.mem_upto.2 ((Finset.le_sup hv).trans hT)⟩

/-- **A quota law that costs every chooser no more, state by state, and some chooser strictly less in some state, is
superior.** -/
theorem superior_of_sc {θ θ' : ℝ} (h : ∀ φ, Chooser φ → ∀ s, Q.sc φ θ' s ≤ Q.sc φ θ s)
    (hs : ∃ φ, Chooser φ ∧ ∃ s, Q.sc φ θ' s < Q.sc φ θ s) : C.Superior (Q.law θ') (Q.law θ) := by
  obtain ⟨ψ, hψ, s₀, hs₀⟩ := hs
  have hle : ∀ φ, Chooser φ → Q.costφ φ θ' ≤ Q.costφ φ θ := fun φ hφ =>
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h φ hφ s) (C.prob_pos s).le
  have hlt : Q.costφ ψ θ' < Q.costφ ψ θ :=
    Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (h ψ hψ s) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left hs₀ (C.prob_pos s₀)⟩
  refine ⟨fun φ hφ => Q.eventually_covers.mono fun T hT => ?_, ψ, hψ, Q.eventually_covers.mono fun T hT => ?_⟩
  · rw [Q.value_eq hT, Q.value_eq hT]
    linarith [hle φ hφ]
  · rw [Q.value_eq hT, Q.value_eq hT]
    linarith

/-- **A quota law that some chooser finds no cheaper in any state, and costlier in some, is not superior.** -/
theorem not_superior_of_sc {φ : ℝ → ℝ} (hφ : Chooser φ) {θ θ' : ℝ} (h : ∀ s, Q.sc φ θ s ≤ Q.sc φ θ' s)
    {s₀ : C.State} (h₀ : Q.sc φ θ s₀ < Q.sc φ θ' s₀) : ¬ C.Superior (Q.law θ') (Q.law θ) := by
  have hlt : Q.costφ φ θ < Q.costφ φ θ' :=
    Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (h s) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left h₀ (C.prob_pos s₀)⟩
  rintro ⟨hp, -⟩
  obtain ⟨T, hT, hT'⟩ := ((hp φ hφ).and Q.eventually_covers).exists
  rw [Q.value_eq hT', Q.value_eq hT'] at hT
  linarith

/-- **Quota laws that decide alike in every state are not superior to one another.** -/
theorem not_superior_of_agree {θ θ' : ℝ} (h : ∀ s, Q.pass θ' s ↔ Q.pass θ s) :
    ¬ C.Superior (Q.law θ') (Q.law θ) := by
  rintro ⟨-, φ, -, hs⟩
  obtain ⟨T, hT, hT'⟩ := (hs.and Q.eventually_covers).exists
  rw [Q.value_eq hT', Q.value_eq hT'] at hT
  have : Q.costφ φ θ' = Q.costφ φ θ := Finset.sum_congr rfl fun s _ => by rw [Q.sc_congr (h s)]
  linarith

/-! ## 3. (a) The upper band, with weights -/

/-- With no difference to those without a vote (`F₁ = F₂`), passing costs them nothing felt. -/
theorem E_eq_zero (hF : Q.F₁ = Q.F₂) (φ : ℝ → ℝ) : Q.E φ = 0 := by
  rw [E, hF, sub_self, mul_zero]

/-- The threshold quota `a / (a + b)` passes exactly where `a W ≤ (a + b) f`. -/
theorem pass_threshold_iff (hab : 0 < Q.a + Q.b) (s : C.State) :
    Q.pass (Q.a / (Q.a + Q.b)) s ↔ Q.a * Q.tot ≤ (Q.a + Q.b) * Q.fv s := by
  unfold pass
  rw [div_mul_eq_mul_div, div_le_iff₀ hab, mul_comm (Q.fv s)]

/-- **(a) The band, sufficiency, every chooser.** Under premise WV, with `F₁ = F₂` and `0 ≤ b < a`, and only quota
laws feasible: a quota law that passes the measure only where the standing in favour is strictly more than
`a / (a + b)` of the standing cast, and always where all of it is in favour, is justified. Against a lower quota the
cautious chooser `min · (-b)` strictly prefers it; against a higher one the utilitarian does. Weights are any positive
chances (the adopted weights included). -/
theorem justified_of_band (hF : Q.F₁ = Q.F₂) (hb : 0 ≤ Q.b) (hab : Q.b < Q.a)
    (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') {θ : ℝ} (hfeas : Q.law θ ∈ C.feasible)
    (habove : ∀ s, Q.pass θ s → Q.a * Q.tot < (Q.a + Q.b) * Q.fv s)
    (hunan : ∀ s, Q.fv s = Q.tot → Q.pass θ s) : C.Justified (Q.law θ) := by
  refine ⟨hfeas, fun l hl hsup => ?_⟩
  obtain ⟨θ', rfl⟩ := honly l hl
  by_cases hd : ∀ s, Q.pass θ' s ↔ Q.pass θ s
  · exact Q.not_superior_of_agree hd hsup
  obtain ⟨s₀, hs₀⟩ := not_forall.1 hd
  rcases le_total θ' θ with hle | hle
  · obtain ⟨h1, h2⟩ := felt_min hb hab.le
    have key : ∀ s, Q.pass θ' s → ¬ Q.pass θ s →
        Q.sc (fun x => min x (-Q.b)) θ s = 0 ∧ 0 < Q.sc (fun x => min x (-Q.b)) θ' s := by
      intro s hp' hp
      have hlt : Q.fv s < Q.tot := lt_of_le_of_ne (Q.fv_le s) fun h => hp (hunan s h)
      rw [Q.sc_fail hp, Q.sc_pass hp', h1, h2, Q.E_eq_zero hF]
      have := mul_pos (sub_pos.2 hab) (sub_pos.2 hlt)
      constructor
      · ring
      · linarith
    refine Q.not_superior_of_sc (chooser_min (-Q.b)) (fun s => ?_) (s₀ := s₀) ?_ hsup
    · by_cases hp : Q.pass θ s
      · exact (Q.sc_congr (θ := θ) (θ' := θ') ⟨fun _ => hp, fun _ => Q.pass_mono hle hp⟩).ge
      · by_cases hp' : Q.pass θ' s
        · obtain ⟨k1, k2⟩ := key s hp' hp
          linarith
        · exact (Q.sc_congr (θ := θ) (θ' := θ') ⟨fun h => absurd h hp', fun h => absurd h hp⟩).ge
    · have hp : ¬ Q.pass θ s₀ := fun hp => hs₀ ⟨fun _ => hp, fun _ => Q.pass_mono hle hp⟩
      have hp' : Q.pass θ' s₀ := by
        by_contra hp'
        exact hs₀ ⟨fun h => absurd h hp', fun h => absurd h hp⟩
      obtain ⟨k1, k2⟩ := key s₀ hp' hp
      linarith
  · have key : ∀ s, Q.pass θ s → ¬ Q.pass θ' s → Q.sc id θ s < Q.sc id θ' s := by
      intro s hp hp'
      rw [Q.sc_pass hp, Q.sc_fail hp', Q.E_eq_zero hF]
      simp only [felt_id]
      have := habove s hp
      linarith
    refine Q.not_superior_of_sc chooser_id (fun s => ?_) (s₀ := s₀) ?_ hsup
    · by_cases hp' : Q.pass θ' s
      · exact (Q.sc_congr (θ := θ) (θ' := θ') ⟨fun _ => Q.pass_mono hle hp', fun _ => hp'⟩).ge
      · by_cases hp : Q.pass θ s
        · exact (key s hp hp').le
        · exact (Q.sc_congr (θ := θ) (θ' := θ') ⟨fun h => absurd h hp', fun h => absurd h hp⟩).ge
    · have hp' : ¬ Q.pass θ' s₀ := fun hp' => hs₀ ⟨fun _ => Q.pass_mono hle hp', fun _ => hp'⟩
      have hp : Q.pass θ s₀ := by
        by_contra hp
        exact hs₀ ⟨fun h => absurd h hp', fun h => absurd h hp⟩
      exact key s₀ hp hp'

/-- **(a) The upper band, with weights** (`Lex.Supermajority.QuotaVote.justified_of_gt` for the adopted weights). Under
premise WV, with `F₁ = F₂`, `0 ≤ b < a`, some standing cast, and only quota laws feasible: every quota fraction
strictly above the threshold `a / (a + b)`, up to unanimity of the standing (`θ ≤ 1`), is justified. Every chooser
enters: the cautious chooser blocks the lower quotas, the utilitarian the higher. -/
theorem justified_of_gt (hF : Q.F₁ = Q.F₂) (hb : 0 ≤ Q.b) (hab : Q.b < Q.a) (hW : 0 < Q.tot)
    (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') {θ : ℝ} (hfeas : Q.law θ ∈ C.feasible)
    (hlo : Q.a / (Q.a + Q.b) < θ) (hhi : θ ≤ 1) : C.Justified (Q.law θ) := by
  have hab' : 0 < Q.a + Q.b := by linarith
  have hlo' : Q.a < θ * (Q.a + Q.b) := (div_lt_iff₀ hab').1 hlo
  refine Q.justified_of_band hF hb hab honly hfeas (fun s hp => ?_) (fun s h => ?_)
  · have hp' : θ * Q.tot ≤ Q.fv s := hp
    nlinarith [mul_lt_mul_of_pos_right hlo' hW, mul_le_mul_of_nonneg_left hp' hab'.le]
  · show θ * Q.tot ≤ Q.fv s
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_right hhi Q.tot_nonneg]

/-- **(a) The band's lower edge is strict, with weights.** Under premise WV, with `F₁ = F₂`, `0 < b < a`, some
standing cast, and every quota law feasible: a justified quota law passes the measure only where the standing in
favour is strictly more than `a / (a + b)` of the standing cast. At an exact tie every chooser weakly prefers that the
measure fail, and the cautious chooser strictly; a strict quota is a quota law (`exists_quota_gt`). This sharpens
`Lex.WeightedVoting.WQuotaVote.justified_passes_above` (which has `≤` and no beings without a vote). -/
theorem justified_above (hF : Q.F₁ = Q.F₂) (hb : 0 < Q.b) (hab : Q.b < Q.a) (hW : 0 < Q.tot)
    (hfeas : ∀ θ, Q.law θ ∈ C.feasible) {θ : ℝ} (hJ : C.Justified (Q.law θ)) {s : C.State}
    (hp : Q.pass θ s) : Q.a * Q.tot < (Q.a + Q.b) * Q.fv s := by
  by_contra hle
  push Not at hle
  have hab' : 0 < Q.a + Q.b := by linarith
  obtain ⟨θ₂, hθ₂⟩ := Q.exists_quota_gt hW (Q.a / (Q.a + Q.b))
  have habove : ∀ s, Q.pass θ₂ s ↔ Q.a * Q.tot < (Q.a + Q.b) * Q.fv s := fun s => by
    rw [hθ₂, div_mul_eq_mul_div, div_lt_iff₀ hab', mul_comm (Q.fv s)]
  refine hJ.2 _ (hfeas (max θ θ₂)) (Q.superior_of_sc (fun φ hφ s' => ?_) ?_)
  · by_cases h : Q.pass (max θ θ₂) s' ↔ Q.pass θ s'
    · exact (Q.sc_congr h).le
    · have hp1 : Q.pass θ s' := by
        by_contra hn
        exact h ⟨fun h' => (Q.pass_max.1 h').1, fun h' => absurd h' hn⟩
      have hn2 : ¬ Q.pass (max θ θ₂) s' := fun h' => h ⟨fun _ => hp1, fun _ => h'⟩
      have hn3 : ¬ Q.pass θ₂ s' := fun h' => hn2 (Q.pass_max.2 ⟨hp1, h'⟩)
      have hle' : (Q.a + Q.b) * Q.fv s' ≤ Q.a * Q.tot := not_lt.1 fun h' => hn3 ((habove s').2 h')
      rw [Q.sc_fail hn2, Q.sc_pass hp1, Q.E_eq_zero hF, add_zero]
      exact felt_below hφ hb.le hab.le (Q.fv_nonneg s') hle'
  · refine ⟨fun x => min x (-Q.b), chooser_min (-Q.b), s, ?_⟩
    obtain ⟨h1, h2⟩ := felt_min hb.le hab.le
    have hn3 : ¬ Q.pass θ₂ s := fun h' => absurd ((habove s).1 h') (not_lt.2 hle)
    have hn2 : ¬ Q.pass (max θ θ₂) s := fun h' => hn3 (Q.pass_max.1 h').2
    have hlt : Q.fv s < Q.tot := by
      by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonneg_left hc hab'.le
      nlinarith [mul_pos hb hW]
    rw [Q.sc_fail hn2, Q.sc_pass hp, h1, h2, Q.E_eq_zero hF]
    have := mul_pos (sub_pos.2 hab) (sub_pos.2 hlt)
    linarith

/-- **(a) A justified quota law passes at unanimity of the standing.** Under premise WV, with `F₁ = F₂`, `0 < b`,
some standing cast, and the quota law `min θ 1` feasible: a justified quota law `θ` passes the measure whenever all
the standing cast is in favour (otherwise `min θ 1` is weakly better for every chooser and strictly for the
utilitarian). -/
theorem justified_unanimous (hF : Q.F₁ = Q.F₂) (hb : 0 < Q.b) (hW : 0 < Q.tot) {θ : ℝ}
    (hfeas : Q.law (min θ 1) ∈ C.feasible) (hJ : C.Justified (Q.law θ)) {s : C.State}
    (hs : Q.fv s = Q.tot) : Q.pass θ s := by
  by_contra hn
  refine hJ.2 _ hfeas (Q.superior_of_sc (fun φ hφ s' => ?_) ⟨id, chooser_id, s, ?_⟩)
  · by_cases h : Q.pass (min θ 1) s' ↔ Q.pass θ s'
    · exact (Q.sc_congr h).le
    · have hn' : ¬ Q.pass θ s' := fun h' => h ⟨fun _ => h', fun _ => Q.pass_min.2 (Or.inl h')⟩
      have h1 : Q.pass 1 s' := by
        by_contra h1
        exact h ⟨fun h' => absurd ((Q.pass_min.1 h').resolve_right h1) hn', fun h' => absurd h' hn'⟩
      have hm : Q.pass (min θ 1) s' := Q.pass_min.2 (Or.inr h1)
      rw [Q.sc_pass hm, Q.sc_fail hn', Q.E_eq_zero hF, (Q.pass_one_iff s').1 h1, sub_self, mul_zero, add_zero]
      exact mul_nonneg (felt_nonneg hφ.1 hb.le) Q.tot_nonneg
  · have hm : Q.pass (min θ 1) s := Q.pass_min.2 (Or.inr ((Q.pass_one_iff s).2 hs))
    rw [Q.sc_pass hm, Q.sc_fail hn, Q.E_eq_zero hF, hs, sub_self, mul_zero, add_zero]
    simp only [felt_id]
    exact mul_pos hb hW

/-- **(a) The band exactly, with weights, every chooser.** Under premise WV, with `F₁ = F₂`, `0 < b < a`, some
standing cast, and every law a quota law and every quota law feasible: a quota law is justified **iff** it passes
the measure only where the standing in favour is strictly more than `a / (a + b)` of the standing cast, and always
where all of it is in favour. -/
theorem justified_iff (hF : Q.F₁ = Q.F₂) (hb : 0 < Q.b) (hab : Q.b < Q.a) (hW : 0 < Q.tot)
    (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') (hfeas : ∀ θ, Q.law θ ∈ C.feasible) (θ : ℝ) :
    C.Justified (Q.law θ) ↔
      (∀ s, Q.pass θ s → Q.a * Q.tot < (Q.a + Q.b) * Q.fv s) ∧ (∀ s, Q.fv s = Q.tot → Q.pass θ s) :=
  ⟨fun hJ => ⟨fun _ hp => Q.justified_above hF hb hab hW hfeas hJ hp,
    fun _ hs => Q.justified_unanimous hF hb hW (hfeas _) hJ hs⟩,
   fun h => Q.justified_of_band hF hb.le hab honly (hfeas θ) h.1 h.2⟩

/-- **(a) The threshold itself is rejected where a tie can occur.** Under premise WV, with `F₁ = F₂`, `0 < b < a`,
some standing cast and every quota law feasible: if in some state the standing in favour is exactly `a / (a + b)` of
the standing cast, the quota law `a / (a + b)` (which passes at that tie) is not justified. The adopted weights make such
ties common (an individual and an AI lineage of two copies: `Models.tie_model`). -/
theorem threshold_rejected (hF : Q.F₁ = Q.F₂) (hb : 0 < Q.b) (hab : Q.b < Q.a) (hW : 0 < Q.tot)
    (hfeas : ∀ θ, Q.law θ ∈ C.feasible) {s : C.State} (htie : (Q.a + Q.b) * Q.fv s = Q.a * Q.tot) :
    ¬ C.Justified (Q.law (Q.a / (Q.a + Q.b))) := by
  intro hJ
  have hp := (Q.pass_threshold_iff (by linarith) s).2 htie.ge
  have := Q.justified_above hF hb hab hW hfeas hJ hp
  linarith

/-! ## 4. (b) Entrenchment: when the veil requires unanimity of the standing -/

/-- **(b) Entrenchment, with weights, every chooser.** Under premise WV, with `F₁ = F₂`, `0 < b < a`, some standing
cast, and the unanimity law (`θ = 1`) feasible: if whenever not all the standing cast is in favour at least `w₀` of it
is not (`MinDissent w₀`; with the adopted weights, `w₀` the smallest voter's standing, `minDissent_of_le`), and
`b (W - w₀) ≤ a w₀`, i.e. `w₀ / W ≥ b / (a + b)`, then every justified quota law decides exactly as unanimity of the
standing: it passes the measure iff all the standing cast is in favour. With equal weights (`w₀ = 1`, `W = n`) the
condition is `(n - 1) b ≤ a` (`entrenchment_equal_weights`); the boundary case is included, because at an exact tie
every chooser weakly prefers failing and the cautious chooser strictly. -/
theorem entrenchment (hF : Q.F₁ = Q.F₂) (hb : 0 < Q.b) (hab : Q.b < Q.a) (hW : 0 < Q.tot) {w₀ : ℝ}
    (hmin : Q.MinDissent w₀) (hcond : Q.b * (Q.tot - w₀) ≤ Q.a * w₀) (hfeas : Q.law 1 ∈ C.feasible) {θ : ℝ}
    (hJ : C.Justified (Q.law θ)) (s : C.State) : Q.pass θ s ↔ Q.fv s = Q.tot := by
  have hab' : 0 < Q.a + Q.b := by linarith
  rw [← Q.pass_one_iff]
  by_contra hd
  have below : ∀ s', Q.fv s' < Q.tot → (Q.a + Q.b) * Q.fv s' ≤ Q.a * Q.tot := by
    intro s' hs'
    have h1 := hmin s' hs'
    have h2 := mul_le_mul_of_nonneg_left (show Q.fv s' ≤ Q.tot - w₀ by linarith) hab'.le
    linarith
  refine hJ.2 _ hfeas (Q.superior_of_sc (fun φ hφ s' => ?_) ?_)
  · by_cases h : Q.pass 1 s' ↔ Q.pass θ s'
    · exact (Q.sc_congr h).le
    · by_cases h1 : Q.pass 1 s'
      · have hn : ¬ Q.pass θ s' := fun h' => h ⟨fun _ => h', fun _ => h1⟩
        rw [Q.sc_pass h1, Q.sc_fail hn, Q.E_eq_zero hF, (Q.pass_one_iff s').1 h1, sub_self, mul_zero,
          add_zero]
        exact mul_nonneg (felt_nonneg hφ.1 hb.le) Q.tot_nonneg
      · have hp : Q.pass θ s' := by
          by_contra hp
          exact h ⟨fun h' => absurd h' h1, fun h' => absurd h' hp⟩
        have hlt : Q.fv s' < Q.tot := lt_of_le_of_ne (Q.fv_le s') fun e => h1 ((Q.pass_one_iff s').2 e)
        rw [Q.sc_fail h1, Q.sc_pass hp, Q.E_eq_zero hF, add_zero]
        exact felt_below hφ hb.le hab.le (Q.fv_nonneg s') (below s' hlt)
  · by_cases h1 : Q.pass 1 s
    · have hn : ¬ Q.pass θ s := fun h' => hd ⟨fun _ => h1, fun _ => h'⟩
      refine ⟨id, chooser_id, s, ?_⟩
      rw [Q.sc_pass h1, Q.sc_fail hn, Q.E_eq_zero hF, (Q.pass_one_iff s).1 h1, sub_self, mul_zero, add_zero]
      simp only [felt_id]
      exact mul_pos hb hW
    · have hp : Q.pass θ s := by
        by_contra hp
        exact hd ⟨fun h' => absurd h' hp, fun h' => absurd h' h1⟩
      have hlt : Q.fv s < Q.tot := lt_of_le_of_ne (Q.fv_le s) fun e => h1 ((Q.pass_one_iff s).2 e)
      obtain ⟨k1, k2⟩ := felt_min hb.le hab.le
      refine ⟨fun x => min x (-Q.b), chooser_min (-Q.b), s, ?_⟩
      rw [Q.sc_fail h1, Q.sc_pass hp, k1, k2, Q.E_eq_zero hF]
      have := mul_pos (sub_pos.2 hab) (sub_pos.2 hlt)
      linarith

/-- **(b) The entrenchment condition is needed.** Under premise WV, with `F₁ = F₂` and `0 ≤ b < a`: if
`a w₀ < b (W - w₀)` and some state has exactly `w₀` of the standing against (`f + w₀ = W`, `w₀ > 0`), then with only
quota laws feasible the quota law `(W - w₀) / W` is justified, and it passes the measure in that state although not
all the standing is in favour: the veil does not require unanimity. -/
theorem entrenchment_needed (hF : Q.F₁ = Q.F₂) (hb : 0 ≤ Q.b) (hab : Q.b < Q.a) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hless : Q.a * w₀ < Q.b * (Q.tot - w₀)) {s₁ : C.State} (hs₁ : Q.fv s₁ + w₀ = Q.tot)
    (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') (hfeas : Q.law ((Q.tot - w₀) / Q.tot) ∈ C.feasible) :
    C.Justified (Q.law ((Q.tot - w₀) / Q.tot)) ∧ Q.pass ((Q.tot - w₀) / Q.tot) s₁ ∧ Q.fv s₁ ≠ Q.tot := by
  have hW : 0 < Q.tot := by linarith [Q.fv_nonneg s₁]
  have hab' : 0 < Q.a + Q.b := by linarith
  refine ⟨Q.justified_of_gt hF hb hab hW honly hfeas ?_ ?_, ?_, fun h => by linarith⟩
  · rw [div_lt_div_iff₀ hab' hW]
    linarith
  · rw [div_le_one hW]
    linarith
  · show (Q.tot - w₀) / Q.tot * Q.tot ≤ Q.fv s₁
    rw [div_mul_cancel₀ _ hW.ne']
    linarith

/-- **(b) Entrenchment, exactly, with weights, every chooser.** Under premise WV, with `F₁ = F₂`, `0 < b < a`, every
law a quota law and every quota law feasible, let `w₀ > 0` be the smallest dissent (`MinDissent w₀`) and let some
state have exactly `w₀` of the standing against. Then every justified quota law decides as unanimity of the standing
**iff** `b (W - w₀) ≤ a w₀`, that is, iff the smallest dissent is at least the fraction `b / (a + b)` of the standing
cast. With the adopted weights, `w₀` is the smallest voter's standing (a copy of a lineage of `k` weighs `1/k`); with equal
weights the condition is `(n - 1) b ≤ a`. -/
theorem entrenchment_iff (hF : Q.F₁ = Q.F₂) (hb : 0 < Q.b) (hab : Q.b < Q.a) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hmin : Q.MinDissent w₀) {s₁ : C.State} (hs₁ : Q.fv s₁ + w₀ = Q.tot)
    (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') (hfeas : ∀ θ, Q.law θ ∈ C.feasible) :
    (∀ θ, C.Justified (Q.law θ) → ∀ s, Q.pass θ s ↔ Q.fv s = Q.tot) ↔ Q.b * (Q.tot - w₀) ≤ Q.a * w₀ := by
  have hW : 0 < Q.tot := by linarith [Q.fv_nonneg s₁]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨hJ, hp, hne⟩ := Q.entrenchment_needed hF hb.le hab hw₀ hc hs₁ honly (hfeas _)
    exact hne ((h _ hJ s₁).1 hp)
  · intro hcond θ hJ s
    exact Q.entrenchment hF hb hab hW hmin hcond (hfeas 1) hJ s

/-- **(b) The equal-weight case.** With every voter weighing `c > 0` and `n` voters (standing cast `n c`, smallest
dissent `c`), the weighted entrenchment condition `b (W - w₀) ≤ a w₀` is `(n - 1) b ≤ a`. -/
theorem entrenchment_equal_weights {a b c : ℝ} (hc : 0 < c) (n : ℕ) :
    b * (n * c - c) ≤ a * c ↔ ((n : ℝ) - 1) * b ≤ a := by
  constructor
  · intro h
    have h' : ((n : ℝ) - 1) * b * c ≤ a * c := by linarith
    exact le_of_mul_le_mul_right h' hc
  · intro h
    have := mul_le_mul_of_nonneg_right h hc.le
    linarith

/-! ## 5. (c) Unamendable provisions, with weights -/

/-- With `F₂ = 0`, passing costs those without a vote the felt loss `m · felt F₁`. -/
theorem E_of_F₂ (hF₂ : Q.F₂ = 0) (φ : ℝ → ℝ) : Q.E φ = Q.m * felt φ Q.F₁ := by
  rw [E, hF₂, neg_zero]
  rfl

/-- Under the premises of `unamendable`, wherever a quota law passes the repeal, every chooser weakly prefers that
it fail. -/
theorem fail_le_of_harm (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 < Q.b) (hbF : Q.b ≤ Q.F₁)
    (hharm : Q.b * Q.tot < Q.m * Q.F₁) {φ : ℝ → ℝ} (hφ : Chooser φ) {θ₀ θ : ℝ} {s : C.State}
    (hn : ¬ Q.pass θ₀ s) (hp : Q.pass θ s) : Q.sc φ θ₀ s ≤ Q.sc φ θ s := by
  have hr := felt_ratio hφ hb.le hbF
  have hB := felt_nonneg hφ.1 hb.le
  have hA := felt_nonneg hφ.1 ha
  have hm := Q.m_nonneg
  have k1 : Q.b * Q.tot * felt φ Q.b ≤ Q.m * Q.F₁ * felt φ Q.b := mul_le_mul_of_nonneg_right hharm.le hB
  have k2 : Q.m * (Q.F₁ * felt φ Q.b) ≤ Q.m * (Q.b * felt φ Q.F₁) := mul_le_mul_of_nonneg_left hr hm
  have k3 : Q.b * (Q.tot * felt φ Q.b) ≤ Q.b * (Q.m * felt φ Q.F₁) := by linarith
  have key := le_of_mul_le_mul_left k3 hb
  have k4 : felt φ Q.b * Q.fv s ≤ felt φ Q.b * Q.tot := mul_le_mul_of_nonneg_left (Q.fv_le s) hB
  have k5 : 0 ≤ felt φ Q.a * (Q.tot - Q.fv s) := mul_nonneg hA (sub_nonneg.2 (Q.fv_le s))
  rw [Q.sc_fail hn, Q.sc_pass hp, Q.E_of_F₂ hF₂]
  linarith

/-- Under the premises of `unamendable`, wherever a quota law passes the repeal, the utilitarian strictly prefers
that it fail. -/
theorem fail_lt_of_harm (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 ≤ Q.b) (hharm : Q.b * Q.tot < Q.m * Q.F₁)
    {θ₀ θ : ℝ} {s : C.State} (hn : ¬ Q.pass θ₀ s) (hp : Q.pass θ s) : Q.sc id θ₀ s < Q.sc id θ s := by
  rw [Q.sc_fail hn, Q.sc_pass hp, Q.E_of_F₂ hF₂]
  simp only [felt_id]
  have k4 : Q.b * Q.fv s ≤ Q.b * Q.tot := mul_le_mul_of_nonneg_left (Q.fv_le s) hb
  have k5 : 0 ≤ Q.a * (Q.tot - Q.fv s) := mul_nonneg ha (sub_nonneg.2 (Q.fv_le s))
  linarith

/-- **(c) Unamendable provisions, with weights, every chooser** (`Lex.Supermajority.QuotaVote.unamendable` for the adopted
weights). Under premise WV, let passing the measure (repealing the provision) harm those without a vote by `F₁` and
failing harm them by nothing (`F₂ = 0`), with `0 < b ≤ F₁` and `0 ≤ a`. If the harm to those without a vote, at their
standing, outweighs the most the repeal could ever give the voters, `b W < m F₁` (all the standing cast in favour and
wrongly refused), and some feasible quota law never passes it, then every justified quota law never passes it: the
provision is unamendable. Every chooser weakly prefers "never", and the utilitarian strictly. -/
theorem unamendable (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 < Q.b) (hbF : Q.b ≤ Q.F₁)
    (hharm : Q.b * Q.tot < Q.m * Q.F₁) {θ₀ : ℝ} (hnever : ∀ s, ¬ Q.pass θ₀ s)
    (hfeas : Q.law θ₀ ∈ C.feasible) {θ : ℝ} (hJ : C.Justified (Q.law θ)) (s : C.State) : ¬ Q.pass θ s := by
  intro hp
  refine hJ.2 _ hfeas (Q.superior_of_sc (fun φ hφ s' => ?_)
    ⟨id, chooser_id, s, Q.fail_lt_of_harm hF₂ ha hb.le hharm (hnever s) hp⟩)
  by_cases hp' : Q.pass θ s'
  · exact Q.fail_le_of_harm hF₂ ha hb hbF hharm hφ (hnever s') hp'
  · exact (Q.sc_congr (θ := θ) (θ' := θ₀) ⟨fun h => absurd h (hnever s'), fun h => absurd h hp'⟩).le

/-- **(c) "Never" is then justified** (only quota laws feasible). -/
theorem unamendable_justified (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 ≤ Q.b)
    (hharm : Q.b * Q.tot < Q.m * Q.F₁) (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') {θ₀ : ℝ}
    (hnever : ∀ s, ¬ Q.pass θ₀ s) (hfeas : Q.law θ₀ ∈ C.feasible) : C.Justified (Q.law θ₀) := by
  refine ⟨hfeas, fun l hl hsup => ?_⟩
  obtain ⟨θ', rfl⟩ := honly l hl
  by_cases hd : ∃ s, Q.pass θ' s
  · obtain ⟨s₀, hs₀⟩ := hd
    refine Q.not_superior_of_sc chooser_id (fun s => ?_) (Q.fail_lt_of_harm hF₂ ha hb hharm (hnever s₀) hs₀) hsup
    by_cases hp' : Q.pass θ' s
    · exact (Q.fail_lt_of_harm hF₂ ha hb hharm (hnever s) hp').le
    · exact (Q.sc_congr (θ := θ') (θ' := θ₀) ⟨fun h => absurd h (hnever s), fun h => absurd h hp'⟩).le
  · push Not at hd
    exact Q.not_superior_of_agree (fun s => ⟨fun h => absurd h (hd s), fun h => absurd h (hnever s)⟩) hsup

/-- **(c) The unamendability premise is needed.** If the harm of repeal to those without a vote is at most a
voter's loss from wrongful rejection (`0 ≤ F₁ ≤ b`, `F₂ = 0`) and falls short of the most the repeal could give the
voters, `m F₁ < b W`, and in some state all the standing cast is in favour, then the veil rejects "never": unanimity
of the standing is weakly better for every chooser and strictly for the utilitarian. -/
theorem never_rejected (hF₂ : Q.F₂ = 0) (hF0 : 0 ≤ Q.F₁) (hFb : Q.F₁ ≤ Q.b)
    (hless : Q.m * Q.F₁ < Q.b * Q.tot) {s₁ : C.State} (hs₁ : Q.fv s₁ = Q.tot) {θ₀ : ℝ}
    (hnever : ∀ s, ¬ Q.pass θ₀ s) (hfeas : Q.law 1 ∈ C.feasible) : ¬ C.Justified (Q.law θ₀) := by
  intro hJ
  have hb : 0 < Q.b := by
    by_contra hb
    push Not at hb
    nlinarith [mul_nonneg Q.m_nonneg hF0, mul_le_mul_of_nonneg_right hb Q.tot_nonneg]
  refine hJ.2 _ hfeas (Q.superior_of_sc (fun φ hφ s => ?_) ⟨id, chooser_id, s₁, ?_⟩)
  · by_cases h1 : Q.pass 1 s
    · have hr := felt_ratio hφ hF0 hFb
      have hB := felt_nonneg hφ.1 hb.le
      have hm := Q.m_nonneg
      have k1 : Q.m * (Q.b * felt φ Q.F₁) ≤ Q.m * (Q.F₁ * felt φ Q.b) := mul_le_mul_of_nonneg_left hr hm
      have k2 : Q.m * Q.F₁ * felt φ Q.b ≤ Q.b * Q.tot * felt φ Q.b := mul_le_mul_of_nonneg_right hless.le hB
      have k3 : Q.b * (Q.m * felt φ Q.F₁) ≤ Q.b * (Q.tot * felt φ Q.b) := by linarith
      have key := le_of_mul_le_mul_left k3 hb
      rw [Q.sc_pass h1, Q.sc_fail (hnever s), Q.E_of_F₂ hF₂, (Q.pass_one_iff s).1 h1, sub_self, mul_zero,
        zero_add]
      linarith
    · exact (Q.sc_congr (θ := θ₀) (θ' := 1) ⟨fun h => absurd h h1, fun h => absurd h (hnever s)⟩).le
  · have h1 : Q.pass 1 s₁ := (Q.pass_one_iff s₁).2 hs₁
    rw [Q.sc_pass h1, Q.sc_fail (hnever s₁), Q.E_of_F₂ hF₂, hs₁, sub_self, mul_zero, zero_add]
    simp only [felt_id]
    linarith

/-! ## 6. (d) The duty to act, with weights -/

/-- With `F₁ = 0`, passing spares those without a vote the felt loss `m · felt F₂`. -/
theorem E_of_F₁ (hF₁ : Q.F₁ = 0) (φ : ℝ → ℝ) : Q.E φ = -(Q.m * felt φ Q.F₂) := by
  rw [E, hF₁, neg_zero]
  unfold felt
  ring

/-- Under the premises of `duty_to_act`, wherever a quota law fails the measure, every chooser weakly prefers that
it pass. -/
theorem pass_le_of_harm (hF₁ : Q.F₁ = 0) (ha : 0 < Q.a) (hb : 0 ≤ Q.b) (haG : Q.a ≤ Q.F₂)
    (hharm : Q.a * Q.tot < Q.m * Q.F₂) {φ : ℝ → ℝ} (hφ : Chooser φ) {θ₁ θ : ℝ} {s : C.State}
    (hp : Q.pass θ₁ s) (hn : ¬ Q.pass θ s) : Q.sc φ θ₁ s ≤ Q.sc φ θ s := by
  have hr := felt_ratio hφ ha.le haG
  have hA := felt_nonneg hφ.1 ha.le
  have hB := felt_nonneg hφ.1 hb
  have hm := Q.m_nonneg
  have k1 : Q.a * Q.tot * felt φ Q.a ≤ Q.m * Q.F₂ * felt φ Q.a := mul_le_mul_of_nonneg_right hharm.le hA
  have k2 : Q.m * (Q.F₂ * felt φ Q.a) ≤ Q.m * (Q.a * felt φ Q.F₂) := mul_le_mul_of_nonneg_left hr hm
  have k3 : Q.a * (Q.tot * felt φ Q.a) ≤ Q.a * (Q.m * felt φ Q.F₂) := by linarith
  have key := le_of_mul_le_mul_left k3 ha
  have k4 : felt φ Q.a * (Q.tot - Q.fv s) ≤ felt φ Q.a * Q.tot :=
    mul_le_mul_of_nonneg_left (by linarith [Q.fv_nonneg s]) hA
  have k5 : 0 ≤ felt φ Q.b * Q.fv s := mul_nonneg hB (Q.fv_nonneg s)
  rw [Q.sc_pass hp, Q.sc_fail hn, Q.E_of_F₁ hF₁]
  linarith

/-- Under the premises of `duty_to_act`, wherever a quota law fails the measure, the utilitarian strictly prefers
that it pass. -/
theorem pass_lt_of_harm (hF₁ : Q.F₁ = 0) (ha : 0 ≤ Q.a) (hb : 0 ≤ Q.b) (hharm : Q.a * Q.tot < Q.m * Q.F₂)
    {θ₁ θ : ℝ} {s : C.State} (hp : Q.pass θ₁ s) (hn : ¬ Q.pass θ s) : Q.sc id θ₁ s < Q.sc id θ s := by
  rw [Q.sc_pass hp, Q.sc_fail hn, Q.E_of_F₁ hF₁]
  simp only [felt_id]
  have k4 : Q.a * (Q.tot - Q.fv s) ≤ Q.a * Q.tot := mul_le_mul_of_nonneg_left (by linarith [Q.fv_nonneg s]) ha
  have k5 : 0 ≤ Q.b * Q.fv s := mul_nonneg hb (Q.fv_nonneg s)
  linarith

/-- **(d) The duty to act, with weights, every chooser** (`Lex.Supermajority.QuotaVote.duty_to_act` for the adopted
weights). Under premise WV, let failing the measure (keeping a harmful status quo) harm those without a vote by `F₂`
and passing harm them by nothing (`F₁ = 0`), with `0 < a ≤ F₂` and `0 ≤ b`. If the harm of inaction to those without
a vote, at their standing, outweighs the most the measure could ever cost the voters, `a W < m F₂` (all the standing
cast against and overruled), and some feasible quota law always passes it (the quota `0`, `pass_zero`), then every
justified quota law passes it in every state: the veil takes the measure out of the vote. -/
theorem duty_to_act (hF₁ : Q.F₁ = 0) (ha : 0 < Q.a) (hb : 0 ≤ Q.b) (haG : Q.a ≤ Q.F₂)
    (hharm : Q.a * Q.tot < Q.m * Q.F₂) {θ₁ : ℝ} (halways : ∀ s, Q.pass θ₁ s)
    (hfeas : Q.law θ₁ ∈ C.feasible) {θ : ℝ} (hJ : C.Justified (Q.law θ)) (s : C.State) : Q.pass θ s := by
  by_contra hn
  refine hJ.2 _ hfeas (Q.superior_of_sc (fun φ hφ s' => ?_)
    ⟨id, chooser_id, s, Q.pass_lt_of_harm hF₁ ha.le hb hharm (halways s) hn⟩)
  by_cases hp : Q.pass θ s'
  · exact (Q.sc_congr (θ := θ) (θ' := θ₁) ⟨fun _ => hp, fun _ => halways s'⟩).le
  · exact Q.pass_le_of_harm hF₁ ha hb haG hharm hφ (halways s') hp

/-- **(d) "Always" is then justified** (only quota laws feasible). -/
theorem duty_justified (hF₁ : Q.F₁ = 0) (ha : 0 ≤ Q.a) (hb : 0 ≤ Q.b) (hharm : Q.a * Q.tot < Q.m * Q.F₂)
    (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') {θ₁ : ℝ} (halways : ∀ s, Q.pass θ₁ s)
    (hfeas : Q.law θ₁ ∈ C.feasible) : C.Justified (Q.law θ₁) := by
  refine ⟨hfeas, fun l hl hsup => ?_⟩
  obtain ⟨θ', rfl⟩ := honly l hl
  by_cases hd : ∃ s, ¬ Q.pass θ' s
  · obtain ⟨s₀, hs₀⟩ := hd
    refine Q.not_superior_of_sc chooser_id (fun s => ?_) (Q.pass_lt_of_harm hF₁ ha hb hharm (halways s₀) hs₀) hsup
    by_cases hp' : Q.pass θ' s
    · exact (Q.sc_congr (θ := θ') (θ' := θ₁) ⟨fun _ => hp', fun _ => halways s⟩).le
    · exact (Q.pass_lt_of_harm hF₁ ha hb hharm (halways s) hp').le
  · push Not at hd
    exact Q.not_superior_of_agree (fun s => ⟨fun _ => halways s, fun _ => hd s⟩) hsup

/-- The quota `w₀ / W` passes wherever some standing is in favour, if at least `w₀` then is (`MinAssent`). -/
theorem pass_of_minAssent {w₀ : ℝ} (hmin : Q.MinAssent w₀) (hW : 0 < Q.tot) {s : C.State} (h : 0 < Q.fv s) :
    Q.pass (w₀ / Q.tot) s := by
  unfold pass
  rw [div_mul_cancel₀ _ hW.ne']
  exact hmin s h

/-- The quota `w₀ / W` (with `w₀ > 0`) fails where no standing is in favour. -/
theorem not_pass_of_zero {w₀ : ℝ} (hw₀ : 0 < w₀) (hW : 0 < Q.tot) {s : C.State} (h : Q.fv s = 0) :
    ¬ Q.pass (w₀ / Q.tot) s := by
  unfold pass
  rw [div_mul_cancel₀ _ hW.ne', h, not_le]
  exact hw₀

/-- **(d) The duty-to-act premise is needed.** If the harm of inaction to those without a vote is at most a voter's
loss from wrongful passage (`0 ≤ F₂ ≤ a`, `F₁ = 0`) and falls short of the most the measure could cost the voters,
`m F₂ < a W`, then the veil rejects "always": a quota law `θ'` that passes wherever any standing is in favour, and
fails in some state, is weakly better for every chooser and strictly for the utilitarian. (`θ' = w₀ / W` with
`MinAssent w₀` is one: `pass_of_minAssent`, `not_pass_of_zero`.) -/
theorem always_rejected (hF₁ : Q.F₁ = 0) (hF0 : 0 ≤ Q.F₂) (hFa : Q.F₂ ≤ Q.a)
    (hless : Q.m * Q.F₂ < Q.a * Q.tot) {θ₁ θ' : ℝ} (halways : ∀ s, Q.pass θ₁ s)
    (hθ' : ∀ s, 0 < Q.fv s → Q.pass θ' s) {s₁ : C.State} (hfail : ¬ Q.pass θ' s₁)
    (hfeas : Q.law θ' ∈ C.feasible) : ¬ C.Justified (Q.law θ₁) := by
  intro hJ
  have ha : 0 < Q.a := by
    by_contra ha
    push Not at ha
    nlinarith [mul_nonneg Q.m_nonneg hF0, mul_le_mul_of_nonneg_right ha Q.tot_nonneg]
  have hzero : ∀ s, ¬ Q.pass θ' s → Q.fv s = 0 := fun s hn =>
    le_antisymm (not_lt.1 fun h => hn (hθ' s h)) (Q.fv_nonneg s)
  refine hJ.2 _ hfeas (Q.superior_of_sc (fun φ hφ s => ?_) ⟨id, chooser_id, s₁, ?_⟩)
  · by_cases hp' : Q.pass θ' s
    · exact (Q.sc_congr (θ := θ₁) (θ' := θ') ⟨fun _ => halways s, fun _ => hp'⟩).le
    · have hr := felt_ratio hφ hF0 hFa
      have hA := felt_nonneg hφ.1 ha.le
      have hm := Q.m_nonneg
      have k1 : Q.m * (Q.a * felt φ Q.F₂) ≤ Q.m * (Q.F₂ * felt φ Q.a) := mul_le_mul_of_nonneg_left hr hm
      have k2 : Q.m * Q.F₂ * felt φ Q.a ≤ Q.a * Q.tot * felt φ Q.a := mul_le_mul_of_nonneg_right hless.le hA
      have k3 : Q.a * (Q.m * felt φ Q.F₂) ≤ Q.a * (Q.tot * felt φ Q.a) := by linarith
      have key := le_of_mul_le_mul_left k3 ha
      rw [Q.sc_fail hp', Q.sc_pass (halways s), Q.E_of_F₁ hF₁, hzero s hp', mul_zero, sub_zero]
      linarith
  · rw [Q.sc_fail hfail, Q.sc_pass (halways s₁), Q.E_of_F₁ hF₁, hzero s₁ hfail, mul_zero, sub_zero]
    simp only [felt_id]
    linarith

/-! ## 7. (e) The status quo is a label: the mirror band, with weights -/

/-- **The veil's felt cost of a quota law is the weighted cost of section 1b**, with the chooser's felt losses: so
every result about `wcost` holds for every chooser. -/
theorem costφ_eq_wcost (φ : ℝ → ℝ) (θ : ℝ) :
    Q.costφ φ θ = wcost C.chance Q.voters C.states C.prob Q.favours (felt φ Q.a) (felt φ Q.b) (Q.E φ) (Q.pass θ) :=
  rfl

/-- **(e) The status quo is a label, every chooser, with weights.** For every chooser, the veil's felt cost of the
quota law `θ` is a constant plus the felt cost of passing the negation (keeping the status quo) by the opposite rule,
with the standing for the negation the standing against the measure, the felt losses swapped and the cost to those
without a vote negated. -/
theorem costφ_relabel (φ : ℝ → ℝ) (θ : ℝ) :
    Q.costφ φ θ = Q.E φ * ∑ s ∈ C.states, C.prob s +
      wcost C.chance Q.voters C.states C.prob (fun s v => ¬ Q.favours s v) (felt φ Q.b) (felt φ Q.a) (-Q.E φ)
        (fun s => ¬ Q.pass θ s) := by
  rw [costφ_eq_wcost, cost_relabel]

/-- **(e) The mirror band, with weights, every chooser** (`Lex.Supermajority.QuotaVote.justified_of_lt` for the adopted
weights). Under premise WV, with `F₁ = F₂`, `0 ≤ a < b` (wrongly failing to act is the larger loss), some standing
cast, and only quota laws feasible: every quota fraction `θ` with `0 < θ ≤ a / (a + b)` is justified. These quotas are
below one half of the standing cast. Against a higher quota the cautious chooser `min · (-a)` strictly prefers it;
against a lower one the utilitarian does. -/
theorem justified_of_lt (hF : Q.F₁ = Q.F₂) (ha : 0 ≤ Q.a) (hab : Q.a < Q.b) (hW : 0 < Q.tot)
    (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') {θ : ℝ} (hfeas : Q.law θ ∈ C.feasible)
    (hlo : 0 < θ) (hhi : θ ≤ Q.a / (Q.a + Q.b)) : C.Justified (Q.law θ) := by
  have hab' : 0 < Q.a + Q.b := by linarith
  have hhi' : θ * (Q.a + Q.b) ≤ Q.a := (le_div_iff₀ hab').1 hhi
  refine ⟨hfeas, fun l hl hsup => ?_⟩
  obtain ⟨θ', rfl⟩ := honly l hl
  by_cases hd : ∀ s, Q.pass θ' s ↔ Q.pass θ s
  · exact Q.not_superior_of_agree hd hsup
  obtain ⟨s₀, hs₀⟩ := not_forall.1 hd
  rcases le_total θ' θ with hle | hle
  · have key : ∀ s, Q.pass θ' s → ¬ Q.pass θ s → Q.sc id θ s < Q.sc id θ' s := by
      intro s hp' hp
      have hlt : Q.fv s < θ * Q.tot := not_le.1 hp
      rw [Q.sc_fail hp, Q.sc_pass hp', Q.E_eq_zero hF]
      simp only [felt_id]
      nlinarith [mul_lt_mul_of_pos_left hlt hab', mul_le_mul_of_nonneg_right hhi' Q.tot_nonneg]
    refine Q.not_superior_of_sc chooser_id (fun s => ?_) (s₀ := s₀) ?_ hsup
    · by_cases hp : Q.pass θ s
      · exact (Q.sc_congr (θ := θ) (θ' := θ') ⟨fun _ => hp, fun _ => Q.pass_mono hle hp⟩).ge
      · by_cases hp' : Q.pass θ' s
        · exact (key s hp' hp).le
        · exact (Q.sc_congr (θ := θ) (θ' := θ') ⟨fun h => absurd h hp', fun h => absurd h hp⟩).ge
    · have hp : ¬ Q.pass θ s₀ := fun hp => hs₀ ⟨fun _ => hp, fun _ => Q.pass_mono hle hp⟩
      have hp' : Q.pass θ' s₀ := by
        by_contra hp'
        exact hs₀ ⟨fun h => absurd h hp', fun h => absurd h hp⟩
      exact key s₀ hp' hp
  · obtain ⟨h1, h2⟩ := felt_min (a := Q.b) (b := Q.a) ha hab.le
    have key : ∀ s, Q.pass θ s → ¬ Q.pass θ' s →
        Q.sc (fun x => min x (-Q.a)) θ s = 0 ∧ 0 < Q.sc (fun x => min x (-Q.a)) θ' s := by
      intro s hp hp'
      have hpos : 0 < Q.fv s := lt_of_lt_of_le (mul_pos hlo hW) hp
      rw [Q.sc_pass hp, Q.sc_fail hp', h1, h2, Q.E_eq_zero hF]
      have := mul_pos (sub_pos.2 hab) hpos
      constructor
      · ring
      · linarith
    refine Q.not_superior_of_sc (chooser_min (-Q.a)) (fun s => ?_) (s₀ := s₀) ?_ hsup
    · by_cases hp' : Q.pass θ' s
      · exact (Q.sc_congr (θ := θ) (θ' := θ') ⟨fun _ => Q.pass_mono hle hp', fun _ => hp'⟩).ge
      · by_cases hp : Q.pass θ s
        · obtain ⟨k1, k2⟩ := key s hp hp'
          linarith
        · exact (Q.sc_congr (θ := θ) (θ' := θ') ⟨fun h => absurd h hp', fun h => absurd h hp⟩).ge
    · have hp' : ¬ Q.pass θ' s₀ := fun hp' => hs₀ ⟨fun _ => Q.pass_mono hle hp', fun _ => hp'⟩
      have hp : Q.pass θ s₀ := by
        by_contra hp
        exact hs₀ ⟨fun h => absurd h hp', fun h => absurd h hp⟩
      obtain ⟨k1, k2⟩ := key s₀ hp hp'
      linarith

/-- **(e) When wrongly failing to act is the larger loss, a justified quota law acts at or below the threshold**
(`Lex.Supermajority.QuotaVote.justified_le` for the adopted weights, every chooser). Under premise WV, with `F₁ = F₂`,
`0 < a < b`, some standing cast, and the threshold quota law `a / (a + b)` feasible: a justified quota law passes the
measure wherever at least `a / (a + b)` of the standing cast is in favour. Since `a / (a + b) < 1/2`, a justified
threshold to act is at most a bare majority of the standing, and lower. -/
theorem justified_passes_of_ge (hF : Q.F₁ = Q.F₂) (ha : 0 < Q.a) (hab : Q.a < Q.b) (hW : 0 < Q.tot)
    (hfeas : Q.law (Q.a / (Q.a + Q.b)) ∈ C.feasible) {θ : ℝ} (hJ : C.Justified (Q.law θ)) {s : C.State}
    (hge : Q.a * Q.tot ≤ (Q.a + Q.b) * Q.fv s) : Q.pass θ s := by
  have hab' : 0 < Q.a + Q.b := by linarith
  have ht : Q.pass (Q.a / (Q.a + Q.b)) s := (Q.pass_threshold_iff hab' s).2 hge
  by_contra hn
  rcases le_or_gt θ (Q.a / (Q.a + Q.b)) with hle | hlt
  · exact hn (Q.pass_mono hle ht)
  refine hJ.2 _ hfeas (Q.superior_of_sc (fun φ hφ s' => ?_) ?_)
  · by_cases hp : Q.pass θ s'
    · exact (Q.sc_congr (θ := θ) (θ' := Q.a / (Q.a + Q.b)) ⟨fun _ => hp, fun _ => Q.pass_mono hlt.le hp⟩).le
    · by_cases hp' : Q.pass (Q.a / (Q.a + Q.b)) s'
      · rw [Q.sc_pass hp', Q.sc_fail hp, Q.E_eq_zero hF, add_zero]
        exact felt_above hφ ha.le hab.le (Q.fv_le s') ((Q.pass_threshold_iff hab' s').1 hp')
      · exact (Q.sc_congr (θ := θ) (θ' := Q.a / (Q.a + Q.b)) ⟨fun h => absurd h hp', fun h => absurd h hp⟩).le
  · obtain ⟨h1, h2⟩ := felt_min (a := Q.b) (b := Q.a) ha.le hab.le
    have hpos : 0 < Q.fv s := by nlinarith [mul_pos ha hW]
    refine ⟨fun x => min x (-Q.a), chooser_min (-Q.a), s, ?_⟩
    rw [Q.sc_pass ht, Q.sc_fail hn, h1, h2, Q.E_eq_zero hF]
    have := mul_pos (sub_pos.2 hab) hpos
    linarith

end WVote

end Vote

/-! ## 8. Models with the adopted weights: an individual and an AI lineage of two copies

Being 0 is an individual (standing 1); beings 1 and 2 are the two copies of one AI lineage (standing 1, so 1/2
each); being 3 is an individual of the next generation, without a vote. The standing cast is 2 and the smallest voter
weighs 1/2. Every axiom of `Lex.Axioms` and premise WV hold. -/

namespace Models

/-- The kinds: beings 1 and 2 are AIs, the others individuals. -/
def kindM (b : Fin 4) : Kind := if b = 1 ∨ b = 2 then .ai else .human

/-- The substrates: the AIs live in cyberspace, the individuals in bodies. -/
def subM (b : Fin 4) : Substrate := if b = 1 ∨ b = 2 then .cyber else .body

/-- The lineages: beings 1 and 2 are copies of one lineage (lineage 1). -/
def linM (b : Fin 4) : Fin 4 := if b = 2 then 1 else b

/-- The generations: being 3 is of the next generation. -/
def genM (b : Fin 4) : ℕ := if b = 3 then 1 else 0

/-- The chances behind the veil (the adopted weights): each copy of the two-copy lineage 1/2, each individual 1. -/
noncomputable def chM (b : Fin 4) : ℝ := if b = 1 ∨ b = 2 then 1 / 2 else 1

/-- The standing of each lineage: 1 for every lineage that has a being (lineage 2 has none). -/
noncomputable def standM (L : Fin 4) : ℝ := if L = 2 then 0 else 1

/-- The model has no animals. -/
theorem kindM_ne_animal : ∀ b, kindM b ≠ .animal := by decide

/-- No being is of lineage 2. -/
theorem linM_ne : ∀ b, linM b ≠ 2 := by decide

/-- The lineages of the four beings. -/
theorem linM_vals : linM 0 = 0 ∧ linM 1 = 1 ∧ linM 2 = 1 ∧ linM 3 = 3 := by decide

/-- The model world. -/
abbrev world : World where
  Being := Fin 4
  Entity := Unit
  kind := kindM
  substrate := subM
  place _ := .earth
  gen := genM
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 4
  lineage := linM
  lives b := by fin_cases b <;> simp +decide [kindM, subM, Kind.Lives]
  entity_backed _ := ⟨0, Set.mem_univ _⟩
  animal_sentient _ _ := trivial
  animal_not_party b h := absurd h (kindM_ne_animal b)
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind := by decide
  finite_lineage _ := Set.toFinite _
  lineage_single := by decide

/-- In the state `(k, i)` the voters (beings 0, 1, 2) whose bit is set in `k` favour the measure; actor `i` is the
bad actor. -/
def favM (s : Fin 8 × Fin 4) (v : Fin 4) : Prop := v.val < 3 ∧ Nat.testBit s.1.val v.val = true

/-- The voters: the individual and the two copies. -/
def votersM : Finset (Fin 4) := {0, 1, 2}

/-- The standing cast. -/
noncomputable def totM : ℝ := ∑ v ∈ votersM, chM v

open Classical in
/-- The standing in favour in the state `s`. -/
noncomputable def fvM (s : Fin 8 × Fin 4) : ℝ := ∑ v ∈ votersM.filter (favM s), chM v

open Classical in
/-- Welfare under the quota law `θ`: a voter loses `a` when the measure passes against its vote and `b` when it fails
against its vote; being 3 (no vote) loses `F₁` if it passes and `F₂` if not. -/
noncomputable def welM (a b F₁ F₂ θ : ℝ) (s : Fin 8 × Fin 4) (v : Fin 4) : ℝ :=
  if v ∈ votersM then
    (if θ * totM ≤ fvM s then (if favM s v then 0 else -a) else (if favM s v then -b else 0))
  else (if θ * totM ≤ fvM s then -F₁ else -F₂)

/-- The model's contract, for the costs `a`, `b`, `F₁`, `F₂`: the laws are the quota fractions `θ : ℝ`, all
feasible; the 32 states `(k, i)` are equally likely. -/
noncomputable abbrev contract (a b F₁ F₂ : ℝ) : Contract world where
  Law := ℝ
  feasible := Set.univ
  State := Fin 8 × Fin 4
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := b = s.2
  bad_actor _ _ _ := trivial
  some_bad s := ⟨s.2, rfl⟩
  some_good s := ⟨s.2 + 1, trivial, (by decide : ∀ i : Fin 4, ¬ (i + 1 = i)) s.2⟩
  bad_possible b _ := ⟨⟨(0, b), rfl⟩, ⟨(0, b + 1), (by decide : ∀ i : Fin 4, ¬ (i = i + 1)) b⟩⟩
  bad_chance_eq b b' _ _ := by
    have key : ∀ c : Fin 4, ((Finset.univ : Finset (Fin 8 × Fin 4)).filter (fun s => c = s.2)).card = 8 := by
      decide
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.filter_congr_decidable, Finset.filter_congr_decidable, key b, key b']
  chance := chM
  chance_pos b := by
    unfold chM
    split_ifs <;> norm_num
  standing := standM
  standing_split L := by
    have h : (Set.toFinite {b : Fin 4 | linM b = L}).toFinset = Finset.univ.filter (fun b => linM b = L) := by
      ext b
      simp
    show ∑ b ∈ (Set.toFinite {b : Fin 4 | linM b = L}).toFinset, chM b = standM L
    rw [h, Finset.sum_filter, Fin.sum_univ_four]
    fin_cases L
    all_goals norm_num [chM, standM, linM_vals]
  copies_equal b b' h := by
    have key : ∀ b b' : Fin 4, linM b = linM b' → (b = 1 ∨ b = 2 ↔ b' = 1 ∨ b' = 2) := by decide
    simp only [chM, key b b' h]
  persons_equal b b' _ _ := by
    show standM (linM b) = standM (linM b')
    unfold standM
    rw [ite_eq_right (linM_ne b), ite_eq_right (linM_ne b')]
  animal_lower b _ h _ := absurd h (kindM_ne_animal b)
  welfare θ s v := welM a b F₁ F₂ θ s v
  suffering θ s v := max (-welM a b F₁ F₂ θ s v) 0
  share θ s v := max (welM a b F₁ F₂ θ s v) 0
  good _ x _ := x
  env θ s _ _ := ∑ v : Fin 4, max (welM a b F₁ F₂ θ s v) 0
  use θ s _ _ := ∑ v : Fin 4, max (welM a b F₁ F₂ θ s v) 0
  regen _ x := 2 * x
  suffering_nonneg _ _ _ := le_max_right _ _
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq θ s v := (max_zero_sub_max_neg_zero_eq_self (welM a b F₁ F₂ θ s v)).symm
  good_mono_share _ _ _ _ h := h
  good_mono_env _ _ _ _ _ := le_rfl
  use_nonneg _ _ _ _ := Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_nonneg _ _ _ _ := Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_step _ _ _ _ := by ring
  regen_mono _ _ _ h := mul_le_mul_of_nonneg_left h (by norm_num)
  share_nonneg _ _ _ := le_max_right _ _
  budget _ _ _ _ G _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) fun _ _ _ => le_max_right _ _
  Action := Unit
  act _ _ _ := ()
  payoffIf θ s v _ := welM a b F₁ F₂ θ s v
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by
    rw [Finset.sum_filter]
    simp only [↓reduceIte]
    have : 0 < ∑ s : Fin 8 × Fin 4, (1 : ℝ) := Finset.sum_pos (fun _ _ => one_pos) Finset.univ_nonempty
    linarith
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ h _ := h
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := False
  needs _ _ := ∅
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := subset_rfl

/-- **Premise WV holds in the model**: the three voters weighted by their standing, being 3 the affected being without
a vote, the quota law `θ` the law `θ`. -/
noncomputable def vote (a b F₁ F₂ : ℝ) : WVote (contract a b F₁ F₂) where
  voters := votersM
  others := {3}
  disjoint := Finset.disjoint_singleton_right.2 (by decide)
  favours := favM
  law θ := θ
  a := a
  b := b
  F₁ := F₁
  F₂ := F₂
  welfare_voter θ s v hv := by
    show welM a b F₁ F₂ θ s v = _
    unfold welM
    rw [ite_eq_left hv]
    rfl
  welfare_other θ s v hv := by
    have h3 : v ∉ votersM := by
      rw [Finset.mem_singleton] at hv
      subst hv
      decide
    show welM a b F₁ F₂ θ s v = _
    unfold welM
    rw [ite_eq_right h3]
    rfl
  welfare_rest θ s v h1 h2 := by
    exfalso
    have : ∀ u : Fin 4, u ∈ votersM ∨ u ∈ ({3} : Finset (Fin 4)) := by decide
    rcases this v with h | h
    · exact h1 h
    · exact h2 h

variable (a b F₁ F₂ : ℝ)

/-- The model's cost of wrongful passage is `a`. -/
@[simp] theorem vote_a : (vote a b F₁ F₂).a = a := rfl
/-- The model's cost of wrongful rejection is `b`. -/
@[simp] theorem vote_b : (vote a b F₁ F₂).b = b := rfl
/-- The loss of the being without a vote if the measure passes is `F₁`. -/
@[simp] theorem vote_F₁ : (vote a b F₁ F₂).F₁ = F₁ := rfl
/-- The loss of the being without a vote if the measure fails is `F₂`. -/
@[simp] theorem vote_F₂ : (vote a b F₁ F₂).F₂ = F₂ := rfl

/-- The standing cast is 2: the individual 1, each copy 1/2. -/
theorem vote_tot : (vote a b F₁ F₂).tot = 2 := by
  show ∑ v ∈ votersM, chM v = 2
  simp +decide [votersM, chM]
  norm_num

/-- The being without a vote has weight 1. -/
theorem vote_m : (vote a b F₁ F₂).m = 1 := by
  show ∑ o ∈ ({3} : Finset (Fin 4)), chM o = 1
  simp +decide [chM]

/-- The model's standing in favour is `fvM`. -/
theorem vote_fv (s : Fin 8 × Fin 4) : (vote a b F₁ F₂).fv s = fvM s := rfl

open Classical in
/-- Nobody in favour (`k = 0`). -/
theorem fvM_0 (i : Fin 4) : fvM (0, i) = 0 := by
  have h : votersM.filter (favM (0, i)) = ∅ := by
    ext v
    fin_cases v <;> simp +decide [votersM, favM]
  rw [fvM, h, Finset.sum_empty]

open Classical in
/-- Only the individual in favour (`k = 1`): standing 1. -/
theorem fvM_1 (i : Fin 4) : fvM (1, i) = 1 := by
  have h : votersM.filter (favM (1, i)) = {0} := by
    ext v
    fin_cases v <;> simp +decide [votersM, favM]
  rw [fvM, h]
  simp +decide [chM]

open Classical in
/-- The individual and one copy in favour, the other copy against (`k = 3`): standing 3/2 of 2. -/
theorem fvM_3 (i : Fin 4) : fvM (3, i) = 3 / 2 := by
  have h : votersM.filter (favM (3, i)) = {0, 1} := by
    ext v
    fin_cases v <;> simp +decide [votersM, favM]
  rw [fvM, h]
  simp +decide [chM]
  norm_num

open Classical in
/-- Everyone in favour (`k = 7`): standing 2. -/
theorem fvM_7 (i : Fin 4) : fvM (7, i) = 2 := by
  have h : votersM.filter (favM (7, i)) = votersM := by
    ext v
    fin_cases v <;> simp +decide [votersM, favM]
  rw [fvM, h]
  exact vote_tot 0 0 0 0

/-- With the adopted weights the smallest dissent is 1/2 (one copy). -/
theorem vote_minDissent : (vote a b F₁ F₂).MinDissent (1 / 2) :=
  (vote a b F₁ F₂).minDissent_of_le fun v _ => by
    show (1 : ℝ) / 2 ≤ chM v
    unfold chM
    split_ifs <;> norm_num

/-- With the adopted weights the smallest assent is 1/2 (one copy). -/
theorem vote_minAssent : (vote a b F₁ F₂).MinAssent (1 / 2) :=
  (vote a b F₁ F₂).minAssent_of_le fun v _ => by
    show (1 : ℝ) / 2 ≤ chM v
    unfold chM
    split_ifs <;> norm_num

/-- In the model every feasible law is a quota law. -/
theorem vote_only : ∀ l ∈ (contract a b F₁ F₂).feasible, ∃ θ', l = (vote a b F₁ F₂).law θ' :=
  fun l _ => ⟨l, rfl⟩

/-- In the model every quota law is feasible. -/
theorem vote_feas (θ : ℝ) : (vote a b F₁ F₂).law θ ∈ (contract a b F₁ F₂).feasible := Set.mem_univ _

/-- Some standing is cast. -/
theorem vote_tot_pos : 0 < (vote a b F₁ F₂).tot := by
  rw [vote_tot]
  norm_num

/-- **(a) The upper band in the model, with the adopted weights.** Wrongful passage costs 2, wrongful rejection 1: the
threshold is 2/3 of the standing cast. The quotas 3/4 and 1 (unanimity) are justified; the quota 1/2, which passes
the measure with the individual alone (half the standing), is not. -/
theorem band_model :
    (contract 2 1 0 0).Justified ((vote 2 1 0 0).law (3 / 4)) ∧
      (contract 2 1 0 0).Justified ((vote 2 1 0 0).law 1) ∧
      ¬ (contract 2 1 0 0).Justified ((vote 2 1 0 0).law (1 / 2)) := by
  refine ⟨?_, ?_, fun hJ => ?_⟩
  · exact (vote 2 1 0 0).justified_of_gt rfl (by norm_num) (by norm_num) (vote_tot_pos _ _ _ _)
      (vote_only _ _ _ _) (vote_feas _ _ _ _ _) (by norm_num) (by norm_num)
  · exact (vote 2 1 0 0).justified_of_gt rfl (by norm_num) (by norm_num) (vote_tot_pos _ _ _ _)
      (vote_only _ _ _ _) (vote_feas _ _ _ _ _) (by norm_num) le_rfl
  · have hp : (vote 2 1 0 0).pass (1 / 2) (1, 0) := by
      show 1 / 2 * (vote 2 1 0 0).tot ≤ (vote 2 1 0 0).fv (1, 0)
      rw [vote_tot, vote_fv, fvM_1]
      norm_num
    have := (vote 2 1 0 0).justified_above rfl (by norm_num) (by norm_num) (vote_tot_pos _ _ _ _)
      (vote_feas _ _ _ _) hJ hp
    rw [vote_tot, vote_fv, fvM_1] at this
    norm_num at this

/-- **(a), (b) The threshold at a tie, and entrenchment at its boundary, with the adopted weights.** Wrongful passage costs 3,
wrongful rejection 1: the threshold 3/4 of the standing cast is met exactly when the individual and one copy are in
favour (3/2 of 2). The threshold quota itself is not justified; unanimity is; and every justified quota law decides as
unanimity of the standing, although `b (W - w₀) = 3/2 = a w₀` holds with equality. -/
theorem tie_model :
    ¬ (contract 3 1 0 0).Justified ((vote 3 1 0 0).law (3 / (3 + 1))) ∧
      (contract 3 1 0 0).Justified ((vote 3 1 0 0).law 1) ∧
      ∀ θ, (contract 3 1 0 0).Justified ((vote 3 1 0 0).law θ) →
        ∀ s, (vote 3 1 0 0).pass θ s ↔ (vote 3 1 0 0).fv s = (vote 3 1 0 0).tot := by
  refine ⟨?_, ?_, fun θ hJ s => ?_⟩
  · have := (vote 3 1 0 0).threshold_rejected rfl (by norm_num) (by norm_num) (vote_tot_pos _ _ _ _)
      (vote_feas _ _ _ _) (s := (3, 0)) (by rw [vote_tot, vote_fv, fvM_3]; norm_num)
    simpa using this
  · exact (vote 3 1 0 0).justified_of_gt rfl (by norm_num) (by norm_num) (vote_tot_pos _ _ _ _)
      (vote_only _ _ _ _) (vote_feas _ _ _ _ _) (by norm_num) le_rfl
  · exact (vote 3 1 0 0).entrenchment rfl (by norm_num) (by norm_num) (vote_tot_pos _ _ _ _)
      (vote_minDissent _ _ _ _) (by rw [vote_tot]; norm_num) (vote_feas _ _ _ _ _) hJ s

/-- **(b) Copies change the entrenchment condition, and the premise is needed.** Wrongful passage costs 5/2,
wrongful rejection 1. Counted by heads (three voters), `(n - 1) b = 2 ≤ 5/2` would require unanimity; with the adopted
weights the smallest dissent is one copy (1/2 of 2), `b (W - w₀) = 3/2 > 5/4 = a w₀`, and the quota 3/4 is justified
and passes the measure with one copy against. -/
theorem copies_model :
    (contract (5 / 2) 1 0 0).Justified ((vote (5 / 2) 1 0 0).law (3 / 4)) ∧
      (vote (5 / 2) 1 0 0).pass (3 / 4) (3, 0) ∧ (vote (5 / 2) 1 0 0).fv (3, 0) ≠ (vote (5 / 2) 1 0 0).tot := by
  refine ⟨(vote (5 / 2) 1 0 0).justified_of_gt rfl (by norm_num) (by norm_num) (vote_tot_pos _ _ _ _)
      (vote_only _ _ _ _) (vote_feas _ _ _ _ _) (by norm_num) (by norm_num), ?_, ?_⟩
  · show 3 / 4 * (vote (5 / 2) 1 0 0).tot ≤ (vote (5 / 2) 1 0 0).fv (3, 0)
    rw [vote_tot, vote_fv, fvM_3]
    norm_num
  · rw [vote_tot, vote_fv, fvM_3]
    norm_num

/-- **(c) An unamendable provision in the model, with the adopted weights.** Repeal harms the next generation by 3
(`F₁ = 3`, `F₂ = 0`); wrongful passage costs the voters 2, wrongful rejection 1: `b W = 2 < 3 = m F₁`. "Never" (the
quota 2) is justified, and every justified quota law never passes the repeal. -/
theorem unamendable_model :
    (contract 2 1 3 0).Justified ((vote 2 1 3 0).law 2) ∧
      ∀ θ, (contract 2 1 3 0).Justified ((vote 2 1 3 0).law θ) → ∀ s, ¬ (vote 2 1 3 0).pass θ s := by
  have hnever : ∀ s, ¬ (vote 2 1 3 0).pass 2 s := fun s =>
    (vote 2 1 3 0).not_pass_of_gt (vote_tot_pos _ _ _ _) (by norm_num) s
  have hharm : (vote 2 1 3 0).b * (vote 2 1 3 0).tot < (vote 2 1 3 0).m * (vote 2 1 3 0).F₁ := by
    rw [vote_tot, vote_m]
    norm_num
  refine ⟨(vote 2 1 3 0).unamendable_justified rfl (by norm_num) (by norm_num) hharm (vote_only _ _ _ _)
    hnever (vote_feas _ _ _ _ _), fun θ hJ s => ?_⟩
  exact (vote 2 1 3 0).unamendable rfl (by norm_num) (by norm_num) (by norm_num) hharm hnever
    (vote_feas _ _ _ _ _) hJ s

/-- **(c) The unamendability premise is needed, in the model.** Repeal harms the next generation by only 1
(`F₁ = 1 = b`, `F₂ = 0`): `m F₁ = 1 < 2 = b W`, and the veil rejects "never". -/
theorem amendable_model : ¬ (contract 2 1 1 0).Justified ((vote 2 1 1 0).law 2) :=
  (vote 2 1 1 0).never_rejected rfl (by norm_num) (by norm_num) (by rw [vote_tot, vote_m]; norm_num)
    (s₁ := (7, 0)) (by rw [vote_fv, fvM_7, vote_tot])
    (fun s => (vote 2 1 1 0).not_pass_of_gt (vote_tot_pos _ _ _ _) (by norm_num) s) (vote_feas _ _ _ _ _)

/-- **(d) A duty to act in the model, with the adopted weights.** Keeping the status quo harms the next generation by 3
(`F₁ = 0`, `F₂ = 3`); wrongful passage costs the voters 1, wrongful rejection 2: `a W = 2 < 3 = m F₂`. "Always" (the
quota 0) is justified, and every justified quota law passes the measure in every state. -/
theorem duty_model :
    (contract 1 2 0 3).Justified ((vote 1 2 0 3).law 0) ∧
      ∀ θ, (contract 1 2 0 3).Justified ((vote 1 2 0 3).law θ) → ∀ s, (vote 1 2 0 3).pass θ s := by
  have hharm : (vote 1 2 0 3).a * (vote 1 2 0 3).tot < (vote 1 2 0 3).m * (vote 1 2 0 3).F₂ := by
    rw [vote_tot, vote_m]
    norm_num
  refine ⟨(vote 1 2 0 3).duty_justified rfl (by norm_num) (by norm_num) hharm (vote_only _ _ _ _)
    (vote 1 2 0 3).pass_zero (vote_feas _ _ _ _ _), fun θ hJ s => ?_⟩
  exact (vote 1 2 0 3).duty_to_act rfl (by norm_num) (by norm_num) (by norm_num) hharm (vote 1 2 0 3).pass_zero
    (vote_feas _ _ _ _ _) hJ s

/-- **(d) The duty-to-act premise is needed, in the model.** Keeping the status quo harms the next generation by only
1 (`F₂ = 1 = a`, `F₁ = 0`): `m F₂ = 1 < 2 = a W`, and the veil rejects "always": the quota `1/4` (pass whenever any
standing is in favour) is better. -/
theorem no_duty_model : ¬ (contract 1 2 0 1).Justified ((vote 1 2 0 1).law 0) := by
  have hW := vote_tot_pos 1 2 0 1
  refine (vote 1 2 0 1).always_rejected rfl (by norm_num) (by norm_num) (by rw [vote_tot, vote_m]; norm_num)
    (vote 1 2 0 1).pass_zero (fun s h => (vote 1 2 0 1).pass_of_minAssent (vote_minAssent _ _ _ _) hW h)
    (s₁ := (0, 0)) ?_ (vote_feas _ _ _ _ _)
  exact (vote 1 2 0 1).not_pass_of_zero (by norm_num) hW (by rw [vote_fv, fvM_0])

/-- **(e) The mirror band in the model, with the adopted weights.** Wrongful passage costs 1, wrongful rejection 2: the
threshold is 1/3 of the standing cast. The quota 1/3 is justified; the quota 3/4, which fails the measure when the
individual alone (half the standing) is in favour, is not. -/
theorem mirror_model :
    (contract 1 2 0 0).Justified ((vote 1 2 0 0).law (1 / 3)) ∧
      ¬ (contract 1 2 0 0).Justified ((vote 1 2 0 0).law (3 / 4)) := by
  refine ⟨(vote 1 2 0 0).justified_of_lt rfl (by norm_num) (by norm_num) (vote_tot_pos _ _ _ _)
      (vote_only _ _ _ _) (vote_feas _ _ _ _ _) (by norm_num) (by norm_num), fun hJ => ?_⟩
  have hp := (vote 1 2 0 0).justified_passes_of_ge rfl (by norm_num) (by norm_num) (vote_tot_pos _ _ _ _)
    (vote_feas _ _ _ _ _) hJ (s := (1, 0)) (by rw [vote_tot, vote_fv, fvM_1]; norm_num)
  have hp' : 3 / 4 * (vote 1 2 0 0).tot ≤ (vote 1 2 0 0).fv (1, 0) := hp
  rw [vote_tot, vote_fv, fvM_1] at hp'
  norm_num at hp'

end Models

end Lex.WeightedSupermajority
