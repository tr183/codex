/-
Lex.FederalCourts: levels of government in conflict, and courts of several levels, derived from the veil.
Moved to the core: `OperatesAs` and `superior_of_operatesAs` to `Lex.Contract`; §0's restated court-reform lemmas are
the core's `Courts.Reform.burden_nonneg`, `superior_of_rates`, `not_superior_of_raises`, `not_justified_of_rates`
(deprecated aliases here).

Articles 002.79 (supremacy and preemption between levels; who decides disputes over competence) and 003.63
(courts of several levels: which court hears which law, vertical review, the reference procedure, collateral review,
justiciability: political questions, advisory opinions, mootness).

Imports `Lex.ThreeActors` (which brings `Lex.Courts`, `Lex.Majority`, `Lex.Criminal`, `Lex.Tax`; its court model
`ThreeActors.Courts3` holds G3 with three individuals) and `Lex.Subsidiarity`. `Lex.Checks`, `Lex.Polities`, `Lex.ConflictOfLaws`, `Lex.Administration`, `Lex.HumanRights` and
`Lex.Adjudication` are cited, not imported: what this module needed from Adjudication (lemmas on court reforms in
rates) is in the core (`Courts.Reform`).

DERIVED.
1. Supremacy within the task (002.79 (a); general axiom system, every chooser). A conflict rule is read through what
   it does: a law under which one level's rule prevails on a task operates as the law handing that task to that
   level (`OperatesAs`).
   (i) Blanket supremacy (the higher level's rule prevails on every task it legislates on) is not justified where it
       displaces a smaller level capable of the task: under Subsidiarity's premises R and H (as stated there), the law
       operating as the hand-up is beaten by the hand-down (`overreach_superior`, `overreach_not_justified`).
   (ii) Nullification (the lower level's rule prevails within the higher level's task) is not justified where the
       lower level is not capable of the task: premise U (`nullification_not_justified`); in a subsidiary law, every
       level smaller than the assigned one is incapable, so the lower level yields there
       (`lower_yields_within_task`).
   (iii) The rule "each level's law prevails exactly within its assigned task" operates as the justified law itself
       and is justified with it (`taskBound_justified`).
   Premise H is needed (`Models.overreach_needs_devolution`: in Subsidiarity's tie world blanket supremacy is
   justified); premise U is needed (`Models.split_*`: a lower level that is safer but worse on average is not
   capable, yet its rule prevailing is justified, since the choosers split). Consistent: `Models.overreach_model`
   (Oates's world), `Models.nullification_model` (economies of scale at the centre).
2. Floors and the race to the bottom (002.79 (c); clean). Two polities choose a high or low standard; going low
   attracts a mobile base worth `γ` and costs the other polity `σ`; a high standard is worth `Δ` to residents. Low is
   dominant iff `Δ < γ` (`low_dominant_iff`); a floor beats the race iff `γ − σ < Δ` (`floor_beats_race_iff`); a
   race to the bottom is exactly `Δ < γ < Δ + σ` (`race_to_bottom`). Without spillover (`σ ≤ 0`) every floor that
   binds makes both polities worse (`floor_needs_spillover`): charter competition is then efficient. The level that
   sets a floor must reach both polities (`Subsidiarity.spill_paretoBetter`, cited).
3. The competence court (002.79 (b)). A court of either level is a party to a dispute over that level's competence:
   under premise I a selfish judge for whom ruling for its level pays more does not rule on the merits
   (`Contract.act_ne_of_lt`), and insulation is superior wherever worth its cost (`Courts.insulation_superior`).
   What this module adds is the direction of the error: a court dependent on the higher level drifts tasks upward
   by `(1 − μ) β (1 − e₀)` per dispute more than an independent court (`drift_gap`), and over many disputes the drift
   is unbounded (`drift_unbounded`), each wrongful step being an overreach of (1)(i). Appointment by concurrence of
   both levels is captured with `p²` instead of `p` (`bilateral_gap`; Adjudication's `concurrence_superior`, cited);
   by two appointers bad together, with `p` (`together_no_gain`).
4. Courts of several levels (003.63).
   (a) The reference procedure against appeal (clean): with `N` like cases on a question of higher-level law, a
       reference answered once costs `c_R + N e_H L`, appeals `N (a c_A + e (1 − a r) L)` (`referCost`,
       `appealCost`); the reference is cheaper for every large enough `N` iff its answer's error, per case, is below
       appeals' residual error plus their cost (`refer_wins_eventually`, `refer_needs_better_answer`); in the
       contract (`reference_superior`, every chooser).
   (b) Vertical review as auditing (premise I; Kornhauser, Cameron–Segal–Songer): a selfish lower judge whose gain
       `g` from deviating is below the review chance `ρ` times the sanction `P` complies (`audited_judge_complies`);
       a review rate `ρ > g/P` suffices and is below one when `g < P` (`audit_rate_below_one`); with `ρ P < g` the
       deviation pays (`audit_fails`). In the contract, deterrence that takes the rate from `e₀ + p (1 − e₀)` to `e₀`
       (`audit_superior`, every chooser).
   (c) Collateral review across levels: a reviewer under the reviewed level's control catches none of the errors
       that come from that level's bad state; one of another level, bad with chance `q`, catches `(1 − q) r` of them
       (`collateral_gap`, `same_level_no_gain`); in the contract (`collateral_superior`).
   (d) Political questions: a court without a standard (reversing with the same chance `x` whatever the merits)
       lowers the rate iff the office errs more often than not (`standardless_lowers_iff`); where the office errs
       less than half the time, as under G3 for errors from bad holders, it raises it (`standardless_raises`), and the
       reform is never superior (`standardless_not_superior`). A class exemption from review is not justified where
       review with a standard lowers the rate by more than its cost (`exemption_not_justified`).
   (e) Advisory opinions and abstract review: deciding before a concrete case is better iff its extra error costs
       less than the harm of waiting (`advisory_better_iff`); with no harm while waiting it is worse
       (`advisory_worse_without_delay`); in the contract (`abstract_review_superior`).
   (f) Mootness: a decision with nothing at stake is never superior at any cost (`moot_not_superior`); the exception
       for questions capable of repetition yet evading review is worth it iff the recurring stake exceeds the cost
       (`repetition_worth_iff`).
5. Joint consistency under G3 (`Models.consistent`): in `ThreeActors.Courts3`'s court model (three individuals, rates
   1/2 → 1/4, cost 1/8) every contract theorem of §§3–4 receives its verdict.

PREMISES, each shown needed and consistent: Subsidiarity's R, H, U as above; progressive funding and
"worth its cost" (`ThreeActors.Courts3.progressive_needed`, `worth_needed`, cited); spillover for floors
(`floor_needs_spillover`); a better answer for the reference (`refer_needs_better_answer`); the audit threshold
(`audit_fails`); an independent reviewer (`same_level_no_gain`); an office erring less than half the time for the
political-question result (`standardless_lowers_iff`); a stake for review (`moot_not_superior`).

NOT DERIVABLE, and the rank suggested. The numbers (thresholds of abstract review, review rates, the size of a
question class worth a reference) are DEFAULTs below the veil. Whether the higher level's highest court reviews lower
courts on lower-level law beyond rights and competence: not derived (DEFAULT: no). No rule above the veil is added.

CHOICES MADE.
- FC1 Supremacy within the task: a higher level's law prevails over a lower level's only within the higher level's
  assigned task, to the extent of the conflict; beyond that task it is void; a lower level's law stands wherever the
  higher level has not acted within its task. Blanket supremacy ("federal law breaks state law") is not
  adopted; the alternative (blanket supremacy) is beaten wherever a smaller level is capable of the task.
- FC2 A competence court independent of both levels, its judges confirmed by both (bilateral concurrence), on the
  petition of either level's government or of any being affected.
- FC3 Floors by the higher level only where lower levels' competition imposes costs on others (spillover).
- FC4 Reference procedure for questions of higher-level law that recur; appeal on law otherwise; the highest court of
  each level is final on its own level's law, except on rights and competence (DEFAULT).
- FC5 Collateral review of convictions by courts of another level, on rights, after exhaustion.
- FC6 No class of acts exempt from review; a question is non-justiciable only where no court has a standard better
  than chance. The US political-question doctrine is not adopted beyond its "no manageable standard"
  ground.
- FC7 Abstract review of a law before it is applied, on petition of an office or a level (DEFAULT: a quarter of the
  legislature, or any level's government), where waiting would cost more than the extra error. Advisory opinions
  without a petitioner with standing: no.
- FC8 Mootness: dismissed when nothing remains at stake, except questions capable of repetition yet evading review.
-/
import Lex.ThreeActors
import Lex.Subsidiarity

open Finset Filter

namespace Lex.FederalCourts

open Contract (superior_irrefl OperatesAs superior_of_operatesAs)
open Subsidiarity (Reassign DevolutionC UnableC)

variable {W : World} {C : Contract W}

/-! ## 1. Supremacy within the task (002.79 (a)): the general axiom system

A conflict rule between levels is part of a law. What matters behind the veil is what it does: when the higher level
`k`'s rule prevails on a task `t`, the task is in effect handled by `k`, whatever the assignment says. So a law with
that conflict rule operates as `move l t k` (Subsidiarity's hand-over, premise R). -/

section Supremacy

variable {move : C.Law → C.Task → C.Level → C.Law} {can : C.Level → C.Task → Prop}

/-- **Overreach is beaten by the hand-down, for every chooser** (premise H). Where a smaller level `j`
is capable of the task `t` (`Capable`: it reaches every being affected, can do it, and does it at least as well as
any larger level), handing `t` to `j` is superior to handing it to the larger level `k`. -/
theorem overreach_superior (hH : DevolutionC C move can) {l : C.Law} (hl : l ∈ C.feasible) {t : C.Task}
    {j k : C.Level} (hjk : C.smaller j k) (hj : Contract.Capable C move can j t) (hk : can k t) :
    C.Superior (move l t j) (move l t k) := by
  obtain ⟨φ, hφ, hev⟩ := hH.gain l hl t j k hjk hj hk
  exact ⟨hj.2.2 l hl k hjk hk, φ, hφ, hev⟩

/-- **Blanket supremacy is not justified where it displaces a capable smaller level** (every chooser; premises R and
H). A law under which the larger level `k`'s rule prevails on the task `t` (operating as `move l t k`), where a smaller
level `j` is capable of `t`, is rejected by the contract: the hand-down to `j` is feasible and superior. -/
theorem overreach_not_justified (hR : Reassign C move can) (hH : DevolutionC C move can) {l : C.Law}
    (hl : l ∈ C.feasible) {t : C.Task} {j k : C.Level} (hjk : C.smaller j k) (hj : Contract.Capable C move can j t)
    (hk : can k t) {l' : C.Law} (ho : OperatesAs C l' (move l t k)) : ¬ C.Justified l' := fun hJ =>
  hJ.2 _ (hR.feasible l hl t j hj.2.1) (superior_of_operatesAs (overreach_superior hH hl hjk hj hk) ho)

/-- **Nullification is not justified where the lower level is not capable of the task** (every chooser; premises R and
U). A law under which the level `j`'s rule prevails on the task `t` (operating as `move l t j`), where `j` can do `t`
but is not capable of it in the reading adopted here, is rejected by the contract. -/
theorem nullification_not_justified (hR : Reassign C move can) (hU : UnableC C move can) {l : C.Law}
    (hl : l ∈ C.feasible) {t : C.Task} {j : C.Level} (hcj : can j t) (hnot : ¬ Contract.Capable C move can j t)
    {l' : C.Law} (ho : OperatesAs C l' (move l t j)) : ¬ C.Justified l' := by
  intro hJ
  obtain ⟨l'', hl'', hs⟩ := hU.costly (move l t j) (hR.feasible l hl t j hcj) t (by rw [hR.assigned]; exact hnot)
  exact hJ.2 l'' hl'' (superior_of_operatesAs hs ho)

/-- **Within the higher level's task the lower level yields** (every chooser; premises R and U). If the law `l` is
subsidiary (P4, `Contract.SubsidiaryCapable`, which `Subsidiarity.Justified.subsidiaryCapable` derives for every
justified law), every level smaller than the one `l` assigns the task `t` to is incapable of `t`, so a law under which
such a level's rule prevails on `t` is not justified. -/
theorem lower_yields_within_task (hR : Reassign C move can) (hU : UnableC C move can) {l : C.Law}
    (hl : l ∈ C.feasible) (hsub : C.SubsidiaryCapable move can l) {t : C.Task} {j : C.Level}
    (hj : C.smaller j (C.assigned l t)) (hcj : can j t) {l' : C.Law} (ho : OperatesAs C l' (move l t j)) :
    ¬ C.Justified l' :=
  nullification_not_justified hR hU hl hcj ((hsub t).2 j hj) ho

/-- **Supremacy bounded by the task is justified with the law** (every chooser). A conflict rule under which each
level's rule prevails exactly within its assigned task operates as the law itself; when the law is justified and the
rule feasible, the rule is justified. -/
theorem taskBound_justified {l l' : C.Law} (hJ : C.Justified l) (hf : l' ∈ C.feasible) (ho : OperatesAs C l' l) :
    C.Justified l' :=
  Contract.justified_congr hJ hf ho

/-- **Supremacy within the task, both halves, for a justified law** (every chooser; premises R, H and
U). Let `l` be justified, so subsidiary (`Subsidiarity.Justified.subsidiaryCapable`). (1) Where `l` gives the task
`t` to a level capable of it and a larger level `k` can do it, a law under which `k`'s rule prevails on `t` is not
justified; (2) a law under which a level smaller than `t`'s assigned level prevails on `t` is not justified. -/
theorem supremacy_within_task (hR : Reassign C move can) (hH : DevolutionC C move can) (hU : UnableC C move can)
    {l : C.Law} (hJ : C.Justified l) (t : C.Task) :
    (∀ k, C.smaller (C.assigned l t) k → can k t → ∀ l', OperatesAs C l' (move l t k) → ¬ C.Justified l') ∧
      (∀ j, C.smaller j (C.assigned l t) → can j t → ∀ l', OperatesAs C l' (move l t j) → ¬ C.Justified l') := by
  have hsub := Subsidiarity.Justified.subsidiaryCapable hJ hR hH hU
  exact ⟨fun k hk hck l' ho => overreach_not_justified hR hH hJ.1 hk (hsub t).1 hck ho,
    fun j hj hcj l' ho => lower_yields_within_task hR hU hJ.1 hsub hj hcj ho⟩

end Supremacy

/-! ## 2. Floors and the race to the bottom (002.79 (c); clean)

Two polities each choose a high (`true`) or low (`false`) standard. A high standard is worth `Δ` to a polity's own
residents; going low attracts a mobile base (capital, firms, charters) worth `γ`, and costs the other polity `σ` (the
base it loses, or harm that crosses the border). Cary (1974) and Bebchuk (1992) on a race to the bottom; Romano (1985)
and Winter (1977) on competition that is efficient when the chooser bears all costs. -/

/-- A polity's payoff from its own standard `x` and the other's `y`. -/
def pay (Δ γ σ : ℝ) (x y : Bool) : ℝ := (if x then Δ else γ) - (if y then 0 else σ)

/-- **Going low is dominant exactly when the base it attracts is worth more than the standard** (clean). -/
theorem low_dominant_iff {Δ γ σ : ℝ} : (∀ y, pay Δ γ σ true y < pay Δ γ σ false y) ↔ Δ < γ := by
  constructor
  · intro h
    have := h true
    simp only [pay] at this
    norm_num at this
    linarith
  · intro h y
    cases y <;> simp only [pay] <;> norm_num <;> linarith

/-- **A floor at the high standard beats the race exactly when `γ − σ < Δ`** (clean): each polity gets `Δ` under the
floor and `γ − σ` when both go low. -/
theorem floor_beats_race_iff {Δ γ σ : ℝ} : pay Δ γ σ false false < pay Δ γ σ true true ↔ γ - σ < Δ := by
  simp only [pay]
  norm_num

/-- **A race to the bottom** (clean): when `Δ < γ < Δ + σ`, going low is dominant for each polity, yet both are worse
off than under a floor. The higher level that reaches both may then set the floor (`Subsidiarity.spill_paretoBetter`:
a spillover is internalized at a level reaching every polity). -/
theorem race_to_bottom {Δ γ σ : ℝ} (h1 : Δ < γ) (h2 : γ < Δ + σ) :
    (∀ y, pay Δ γ σ true y < pay Δ γ σ false y) ∧ pay Δ γ σ false false < pay Δ γ σ true true :=
  ⟨low_dominant_iff.2 h1, floor_beats_race_iff.2 (by linarith)⟩

/-- **Spillover is needed for a floor** (clean). Where going low costs the other polity nothing (`σ ≤ 0`: the
chooser bears all costs, as Romano argues of charter competition), whenever the low standard would be chosen at all
(`Δ < γ`), a floor at the high standard leaves each polity worse off. -/
theorem floor_needs_spillover {Δ γ σ : ℝ} (hσ : σ ≤ 0) (h : Δ < γ) :
    pay Δ γ σ true true < pay Δ γ σ false false := by
  simp only [pay]
  norm_num
  linarith

/-! ## 3. The competence court (002.79 (b))

A dispute over whether the higher level `k` acted within its task. The merits favour `k` with chance `μ`. A court
dependent on `k` errs honestly at `e₀` each way and, where the merits are against `k`, also rules for `k` in the share
`β` of the remaining cases (Lex.Courts' `dependence_rate`). An independent court errs at `e₀` each way. -/

/-- The chance, per dispute, that a court dependent on the higher level wrongly moves a task up, less the chance it
wrongly moves one down: the net upward drift. -/
def driftDep (μ e₀ β : ℝ) : ℝ := (1 - μ) * (e₀ + β * (1 - e₀)) - μ * e₀

/-- The net upward drift of an independent court. -/
def driftInd (μ e₀ : ℝ) : ℝ := (1 - μ) * e₀ - μ * e₀

/-- **A court of the higher level drifts tasks upward** (clean): per dispute its net upward drift exceeds an
independent court's by `(1 − μ) β (1 − e₀)`. Each wrongful step up is an overreach (§1, `overreach_not_justified`). -/
theorem drift_gap (μ e₀ β : ℝ) : driftDep μ e₀ β - driftInd μ e₀ = (1 - μ) * β * (1 - e₀) := by
  unfold driftDep driftInd
  ring

/-- **The drift accumulates without bound** (clean): over `n` disputes the expected excess of tasks moved up by a
court of the higher level, over an independent court, is `n (1 − μ) β (1 − e₀)`, which grows without bound whenever
the merits sometimes favour the lower level (`μ < 1`), the court is dependent (`β > 0`) and errs less than always
(`e₀ < 1`). Bednar's "encroachment" of the centre, from a court that is a party. -/
theorem drift_unbounded {μ e₀ β : ℝ} (hμ : μ < 1) (hβ : 0 < β) (he₀ : e₀ < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * (driftDep μ e₀ β - driftInd μ e₀)) atTop atTop := by
  rw [drift_gap]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const
    (mul_pos (mul_pos (by linarith) hβ) (by linarith))

/-- **Bilateral appointment** (clean). A judge of the competence court leaning to one level gets past appointment by
that level alone with chance `p` (its appointing office bad); past the concurrence of both levels, opposed parties to
every competence dispute, only when the other level's office is bad too: `p²`, independent under G. The fall is
`p (1 − p)`; in the contract, `Adjudication.concurrence_superior` (cited). -/
theorem bilateral_gap (p : ℝ) : p - p ^ 2 = p * (1 - p) := by ring

/-- **Two appointers bad together add nothing** (clean): where the two levels' appointing offices are under common
control (bad in the same states, `Adjudication.ControlTogether`), the concurrence is captured with chance `p`, as one
office is. -/
theorem together_no_gain (p : ℝ) : p - p = 0 := sub_self p

/-! ## 4. Courts of several levels (003.63)

### (a) The reference procedure against appeal

A question of higher-level law arises in `N` like cases before lower courts, each of which errs on it with chance `e`
(at loss `L` to the party). Under appeal, a share `a` of the decisions is appealed (at cost `c_A` each) and review
catches an error with chance `r`. Under a reference, the question is put once to the higher court (at cost `c_R`),
whose answer, wrong with chance `e_H`, binds all `N` cases (the EU preliminary reference, Art. 267 TFEU; the QPC's
transmission, Art. 61-1 of the French Constitution). -/

/-- The expected cost of `N` like cases under appeal. -/
def appealCost (N e a r cA L : ℝ) : ℝ := N * (a * cA + e * (1 - a * r) * L)

/-- The expected cost of `N` like cases under a reference. -/
def referCost (N eH cR L : ℝ) : ℝ := cR + N * (eH * L)

/-- **A reference is cheaper for every large enough class of like cases** (clean, utilitarian expected cost) when the
higher court's answer costs less per case, `e_H L`, than appeals do, `a c_A + e (1 − a r) L`. -/
theorem refer_wins_eventually {e a r cA L eH cR : ℝ} (h : eH * L < a * cA + e * (1 - a * r) * L) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → referCost N eH cR L < appealCost N e a r cA L := by
  set m := a * cA + e * (1 - a * r) * L - eH * L with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (cR / m)
  refine ⟨N₀, fun N hN => ?_⟩
  have hNr : cR / m < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
  have h1 : cR < N * m := by rwa [div_lt_iff₀ hm0] at hNr
  unfold referCost appealCost
  rw [hm] at h1
  nlinarith

/-- **A reference needs a better answer** (clean): if the higher court's answer costs per case no less than appeals
do, the reference, at any positive cost, is dearer for every number of cases. -/
theorem refer_needs_better_answer {e a r cA L eH cR : ℝ} (h : a * cA + e * (1 - a * r) * L ≤ eH * L) (hc : 0 < cR)
    {N : ℝ} (hN : 0 ≤ N) : appealCost N e a r cA L < referCost N eH cR L := by
  unfold referCost appealCost
  nlinarith [mul_le_mul_of_nonneg_left h hN]

/-- **The reference procedure in the contract, for every chooser.** A progressively funded reform that replaces
appeals on a question of higher-level law by a reference, taking each party's rate of wrong decisions from
`e (1 − a r)` to `e_H`, is superior when its expected cost is below the fall in the rate times the stake. -/
theorem reference_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e a r eH : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = e * (1 - a * r) * case b ∧
      Courts.mass C R.wrong' b = eH * case b)
    (hE : eH ≤ e * (1 - a * r)) (hlt : R.burden < (e * (1 - a * r) - eH) * R.stake case) : C.Superior l' l :=
  Courts.Reform.superior_of_rates R hp hc h hE hlt

/-! ### (b) Vertical review as auditing -/

/-- **An audited lower judge complies** (premise I, general axiom system). If a lower judge `b`, an actor selfish in
the state `s`, would gain `g` by deviating from the higher court's law but is reviewed with chance `ρ` and then bears
the sanction `P` (reversal, a mark on its record), and `g < ρ P`, it does not deviate. -/
theorem audited_judge_complies {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {dev comply : C.Action} {g ρ P : ℝ}
    (hpay : C.payoffIf l s b dev = C.payoffIf l s b comply + g - ρ * P) (hlt : g < ρ * P) :
    C.act l s b ≠ dev :=
  Contract.act_ne_of_lt hb hs (a' := comply) (by rw [hpay]; linarith)

/-- **Review of every case is not needed to deter** (clean): when the gain from deviating is below the sanction
(`g < P`), some review rate below one deters (`g < ρ P` with `ρ < 1`). Review beyond deterrence buys only correction. -/
theorem audit_rate_below_one {g P : ℝ} (hg : 0 ≤ g) (hgP : g < P) : ∃ ρ, ρ < 1 ∧ g < ρ * P := by
  have hP : 0 < P := lt_of_le_of_lt hg hgP
  refine ⟨(g / P + 1) / 2, ?_, ?_⟩
  · have : g / P < 1 := (div_lt_one hP).2 hgP
    linarith
  · have h1 : (g / P + 1) / 2 * P = (g + P) / 2 := by field_simp
    rw [h1]
    linarith

/-- **The audit threshold is needed** (clean): where `ρ P < g`, deviating pays the selfish lower judge more than
complying. -/
theorem audit_fails {g ρ P x : ℝ} (hlt : ρ * P < g) : x < x + g - ρ * P := by linarith

/-- **Auditing in the contract, for every chooser.** Where without effective review a bad lower judge (chance `p`)
deviates in the remaining cases, so that the rate of wrong decisions is `e₀ + p (1 − e₀)`, and review at a deterring
rate brings it to `e₀`, the progressively funded review is superior when its cost is below `p (1 − e₀)` times the
stake. -/
theorem audit_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ p : ℝ} (hp0 : 0 ≤ p) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + p * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b)
    (hlt : R.burden < p * (1 - e₀) * R.stake case) : C.Superior l' l := by
  have h0 : 0 ≤ p * (1 - e₀) := mul_nonneg hp0 (by linarith)
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by ring))

/-! ### (c) Collateral review across levels

A level `j` whose government is bad (chance `p`) has its courts convict wrongly, in the share `β`, those it targets.
A reviewing court under `j`'s control is bad with it (`HumanRights.BadTogether`) and catches none of these; a court of
another level, bad with chance `q` independently, catches them with chance `(1 − q) r`. -/

/-- The rate of such wrongful convictions left after review by a court of another level. -/
def collateralRate (p β q r : ℝ) : ℝ := p * β * (1 - (1 - q) * r)

/-- **Review by another level lowers the rate by `p β (1 − q) r`** (clean); review under the level's own control
leaves `p β`. -/
theorem collateral_gap (p β q r : ℝ) : p * β - collateralRate p β q r = p * β * (1 - q) * r := by
  unfold collateralRate
  ring

/-- **A reviewer bad whenever the reviewed level is adds nothing** (clean; the independence premise is needed): with
`q = 1` the rate after review is the rate before. -/
theorem same_level_no_gain (p β r : ℝ) : collateralRate p β 1 r = p * β := by
  unfold collateralRate
  ring

/-- **Collateral review by another level, in the contract, for every chooser.** A progressively funded reform giving
those convicted under a level's courts review by a court of another level is superior when its cost is below
`p β (1 − q) r` times the stake. -/
theorem collateral_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p β q r : ℝ} (hp0 : 0 ≤ p) (hβ : 0 ≤ β) (hq : q ≤ 1) (hr : 0 ≤ r)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = p * β * case b ∧
      Courts.mass C R.wrong' b = collateralRate p β q r * case b)
    (hlt : R.burden < p * β * (1 - q) * r * R.stake case) : C.Superior l' l := by
  have hg := collateral_gap p β q r
  have h0 : 0 ≤ p * β * (1 - q) * r := mul_nonneg (mul_nonneg (mul_nonneg hp0 hβ) (by linarith)) hr
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by rw [hg]))

/-! ### (d) Political questions

Review of an office's act is the first layer of `Courts.errAfter`: the office errs with chance `e`; the court catches
an error with chance `r` and wrongly reverses a right act with chance `e'`. A court with no standard for the question
reverses with the same chance `x` whatever the merits: `r = e' = x`. -/

/-- **A court without a standard helps only against an office that errs more often than not** (clean): its review
lowers the rate of wrong acts iff `e > 1/2`. -/
theorem standardless_lowers_iff {e x : ℝ} (hx : 0 < x) :
    Courts.errAfter e x x 1 < Courts.errAfter e x x 0 ↔ 1 / 2 < e := by
  rw [Courts.appeal_lowers_iff]
  constructor
  · intro h
    have := lt_of_mul_lt_mul_right h hx.le
    linarith
  · intro h
    nlinarith

/-- **Where the office errs less than half the time, review without a standard raises the rate** (clean). Under G3,
an office whose wrong acts come from bad holders errs less than half the time (`BadMinority.share_lt_half`). -/
theorem standardless_raises {e x : ℝ} (hx : 0 < x) (he : e < 1 / 2) :
    Courts.errAfter e x x 0 < Courts.errAfter e x x 1 := by
  simp only [Courts.errAfter]
  nlinarith

/-- **Review without a standard is never superior** (the utilitarian rejects it, whoever pays): a reform adding review
by a court with no standard to an office erring less than half the time raises the rate. This, and only this, is the
ground for leaving a question to the political offices. -/
theorem standardless_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {e x : ℝ}
    (hx : 0 < x) (he : e < 1 / 2)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = Courts.errAfter e x x 0 * case b ∧
      Courts.mass C R.wrong' b = Courts.errAfter e x x 1 * case b)
    (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  Courts.Reform.not_superior_of_raises R h (standardless_raises hx he) hs

/-- **No class exemption from review where review lowers the rate by more than it costs** (every chooser). A law that
exempts a class of acts from review is not justified when review by a court with a standard (catching `r`, wrongly
reversing `e'`) is feasible, progressively funded, and costs less than `(e r − (1 − e) e')` times the stake. -/
theorem exemption_not_justified {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e r e' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = Courts.errAfter e r e' 0 * case b ∧
      Courts.mass C R.wrong' b = Courts.errAfter e r e' 1 * case b)
    (hD : 0 ≤ e * r - (1 - e) * e') (hlt : R.burden < (e * r - (1 - e) * e') * R.stake case)
    (hf : l' ∈ C.feasible) : ¬ C.Justified l := by
  have e1 : Courts.errAfter e r e' 0 - Courts.errAfter e r e' 1 = e * r - (1 - e) * e' := by
    simp only [Courts.errAfter]; ring
  exact Courts.Reform.not_justified_of_rates R hp hc h (by linarith) (hlt.trans_eq (by rw [e1])) hf

/-! ### (e) Advisory opinions and abstract review

A law's validity is decided either in the abstract, before any case (error `e_A`), or in a concrete case (error
`e_C`, usually lower: the facts are before the court). Waiting for a case costs: with chance `v` the law is invalid
and harms `h` per period over the `D` periods before a case is decided. A wrong decision costs `H`. -/

/-- **Deciding in the abstract is better iff its extra error costs less than waiting** (clean, utilitarian expected
loss). -/
theorem advisory_better_iff {eA eC H v h D : ℝ} : eA * H < eC * H + v * h * D ↔ (eA - eC) * H < v * h * D := by
  constructor <;> intro k <;> linarith

/-- **With nothing lost by waiting, deciding in the abstract is worse** (clean) wherever it errs more. -/
theorem advisory_worse_without_delay {eA eC H : ℝ} (he : eC < eA) (hH : 0 < H) : eC * H + 0 < eA * H := by
  nlinarith

/-- **Abstract review in the contract, for every chooser.** Where waiting for a concrete case leaves each party wrongly
treated with chance `e_C + w` (the error of the concrete case and the harm while waiting), and abstract review with
chance `e_A`, a progressively funded reform allowing abstract review is superior when its cost is below
`(e_C + w − e_A)` times the stake. -/
theorem abstract_review_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {eA eC w : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (eC + w) * case b ∧ Courts.mass C R.wrong' b = eA * case b)
    (hE : eA ≤ eC + w) (hlt : R.burden < (eC + w - eA) * R.stake case) : C.Superior l' l :=
  Courts.Reform.superior_of_rates R hp hc h hE hlt

/-! ### (f) Mootness -/

/-- **A decision with nothing at stake is never superior** (every chooser; the utilitarian rejects it at any positive
cost): a reform whose parties have no stake gains nothing. -/
theorem moot_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b)
    (hs : R.stake case = 0) (hb : 0 < R.burden) : ¬ C.Superior l' l :=
  R.not_superior_rates h (by rw [hs, mul_zero]; exact hb)

/-- **Capable of repetition, yet evading review** (clean): deciding a question that becomes moot before review but
recurs `k` times, each time with the fall `E − E'` in the rate at stake `s`, is worth its cost `c` iff
`c < k (E − E') s`. -/
theorem repetition_worth_iff {c k E E' s : ℝ} : 0 < k * (E - E') * s - c ↔ c < k * (E - E') * s := by
  constructor <;> intro h <;> linarith

/-! ## 5. Models: each premise needed, all consistent -/

namespace Models

open Subsidiarity.Models (mk mv mk_welfare het het_premises het_premisesC het_result tie tie_needs_devolution scale
  scale_result lt_two fin2_cases)

/-! ### Supremacy -/

/-- **Blanket supremacy rejected in Oates's world** (consistency of §1's premises). Local needs differ; level `0` is
the region's, level `1` the larger. Premises R, H and U hold, and the law under which the larger level's rule prevails
(law `1`, operating as the hand-up of the task) is not justified, by `overreach_not_justified`. -/
theorem overreach_model :
    Reassign het mv (fun _ _ => True) ∧ DevolutionC het mv (fun _ _ => True) ∧ ¬ het.Justified 1 := by
  obtain ⟨hR, hH, -, -⟩ := het_premisesC (fun _ _ => True) fun _ _ => trivial
  obtain ⟨-, hA, -, -⟩ := het_premises (fun _ _ => True) fun _ _ => trivial
  refine ⟨hR, hH, overreach_not_justified (l := 0) (t := ()) (j := 0) (k := 1) hR hH (Set.mem_univ _)
    (by decide) ((hA.able_iff 0 ()).1 trivial) trivial (l' := 1) fun _ _ => rfl⟩

/-- **Premise H is needed for §1(i)** (`Subsidiarity.Models.tie_needs_devolution`): where both levels do the task
equally well, the law under which the larger level's rule prevails is justified. -/
theorem overreach_needs_devolution : tie.Justified 1 :=
  (tie_needs_devolution (fun _ _ => True) fun _ _ => trivial).2.2.2.2.1

/-- **Nullification rejected where the centre has economies of scale** (consistency of §1(ii)'s premises). Only the
larger level is capable; premises R and U hold; the law under which the smaller level's rule prevails on the larger
level's task (law `0`) is not justified, and the law assigning the task to the larger level is. -/
theorem nullification_model :
    Reassign scale mv (fun _ _ => True) ∧ UnableC scale mv (fun _ _ => True) ∧ scale.Justified 1 ∧
      ¬ scale.Justified 0 := by
  obtain ⟨hR, hA, -, hU, hJ, -, -⟩ := scale_result (fun _ _ => True) fun _ _ => trivial
  have hU' := Subsidiarity.Unable.toC hA hU
  refine ⟨hR, hU', hJ, nullification_not_justified (l := 1) (t := ()) (j := 0) hR hU' (Set.mem_univ _) trivial
    (fun hc => ?_) (l' := 0) fun _ _ => rfl⟩
  have := (hA.able_iff 0 ()).2 hc
  exact absurd this (by decide)

/-! ### Premise U is needed: a safe lower level against a risky higher one

Level `0` gives every being 1 in both states; level `1` gives 3 in state `0` and 0 in state `1`. The utilitarian
prefers level `1`, the cautious chooser `min (·) 1` level `0`: neither law is superior, so both are justified. Level
`0` is not capable in the reading adopted here (not every chooser prefers it), and yet the law under which its rule prevails on the
task assigned to level `1` is justified: premise U fails, and so does §1(ii)'s conclusion. -/

/-- The split model's welfare by law and state. -/
noncomputable def splitF (l s : Fin 2) : ℝ := if l = 1 then (if s = 0 then 3 else 0) else 1

/-- The split model's welfare is not negative. -/
theorem splitF_nonneg (l s : Fin 2) : 0 ≤ splitF l s := by
  unfold splitF; split_ifs <;> norm_num

/-- The split model: both levels reach everyone; the core's `able` is set to "level 1" (it plays no part). -/
noncomputable abbrev split := mk (fun l s _ => splitF l s) (fun l s _ => splitF_nonneg l s) (fun _ => Set.univ)
  subset_rfl (fun j => j = 1)

/-- The split model's value is the number of beings reached times the sum over the two states. -/
theorem split_value (T : ℕ) (φ : ℝ → ℝ) (l : Fin 2) :
    split.value T φ l = ((World.upto (W := Subsidiarity.Models.world) T).card : ℝ) *
      (φ (splitF l 0) + φ (splitF l 1)) := by
  unfold Contract.value
  rw [Fin.sum_univ_two]
  simp only [Finset.sum_const, nsmul_eq_mul, zero_add, sub_zero, one_mul]
  ring

/-- Some being is always reached. -/
theorem split_card_pos (T : ℕ) : (0 : ℝ) < (World.upto (W := Subsidiarity.Models.world) T).card := by
  have : (0 : Fin 2) ∈ World.upto (W := Subsidiarity.Models.world) T := Subsidiarity.Models.world.mem_upto.2 (by simp)
  exact_mod_cast Finset.card_pos.2 ⟨0, this⟩

/-- Not every chooser prefers level `0`'s law: the utilitarian strictly prefers level `1`'s. -/
theorem split_not_prefers01 : ¬ split.Prefers 0 1 := by
  intro h
  obtain ⟨T, hT⟩ := (h.apply id chooser_id).exists
  rw [split_value, split_value] at hT
  have := split_card_pos T
  simp only [splitF, id] at hT
  norm_num at hT
  nlinarith

/-- Not every chooser prefers level `1`'s law: the cautious chooser `min (·) 1` strictly prefers level `0`'s. -/
theorem split_not_prefers10 : ¬ split.Prefers 1 0 := by
  intro h
  obtain ⟨T, hT⟩ := (h.apply (fun x => min x 1) (chooser_min 1)).exists
  rw [split_value, split_value] at hT
  have := split_card_pos T
  simp only [splitF] at hT
  norm_num at hT
  nlinarith

/-- **Premise U is needed for §1(ii).** In the split model premise R holds, level `0` can do the task but is not
capable of it (`Capable`), premise U fails, and the law under which level `0`'s rule prevails on the task assigned to
level `1` (law `0`, operating as `mv 1 () 0`) is justified. -/
theorem split_needs_unable :
    Reassign split mv (fun _ _ => True) ∧ ¬ Contract.Capable split mv (fun _ _ => True) 0 () ∧
      ¬ UnableC split mv (fun _ _ => True) ∧ OperatesAs split 0 (mv 1 () 0) ∧ split.Justified 0 := by
  have hnc : ¬ Contract.Capable split mv (fun _ _ => True) 0 () := fun h =>
    split_not_prefers01 (h.2.2 0 (Set.mem_univ _) 1 (by decide) trivial)
  have hJ : split.Justified 0 := ⟨Set.mem_univ _, fun l' _ hs => by
    rcases fin2_cases l' with rfl | rfl
    · exact superior_irrefl _ hs
    · exact split_not_prefers10 hs.1⟩
  refine ⟨Subsidiarity.Models.reassign _, hnc, fun hU => ?_, fun _ _ => rfl, hJ⟩
  obtain ⟨l'', -, hs⟩ := hU.costly 0 (Set.mem_univ _) () hnc
  exact hJ.2 l'' (Set.mem_univ _) hs

/-! ### Courts: joint consistency under G3 -/

open ThreeActors.Courts3 (CD RD RD_progressive RD_rates RD_burden RD_stake)

/-- **The contract theorems of §§3–4 are jointly consistent under G3.** In `ThreeActors.Courts3`'s court model (three
individuals, one bad actor per state, each bad with chance 1/3; the publicly funded reform `1` halves the litigant's
rate of wrong decisions from 1/2 to 1/4 at cost 1/8), the reform receives the verdict of `reference_superior` (`e = 1`,
`a = 1`, `r = 1/2`, `e_H = 1/4`), `audit_superior` (`e₀ = 1/4`, `p = 1/3`), `collateral_superior` (`p = 1/2`, `β = 1`,
`q = 1/2`, `r = 1`), `abstract_review_superior` (`e_C = w = e_A = 1/4`), and the law without it that of
`exemption_not_justified` (`e = r = 1/2`, `e' = 0`). -/
theorem consistent :
    (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧ (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧
      (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧ (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧
      ¬ (CD (1 / 8) (by norm_num) Set.univ).Justified 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hc : ∀ b ∈ (RD (1 / 8) (by norm_num) Set.univ).parties, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) b :=
    fun _ _ => zero_le_one
  have hr := RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have hb : (RD (1 / 8) (by norm_num) Set.univ).burden = 1 / 8 := RD_burden _ _
  have hs : (RD (1 / 8) (by norm_num) Set.univ).stake (fun _ => 1) = 1 := RD_stake _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine reference_superior (e := 1) (a := 1) (r := 1 / 2) (eH := 1 / 4) _ hp hc (fun b hb' => ?_)
      (by norm_num) (by rw [hb, hs]; norm_num)
    rw [(hr b hb').1, (hr b hb').2]; norm_num
  · refine audit_superior (e₀ := 1 / 4) (p := 1 / 3) _ hp hc (by norm_num) (by norm_num) (fun b hb' => ?_)
      (by rw [hb, hs]; norm_num)
    rw [(hr b hb').1, (hr b hb').2]; norm_num
  · refine collateral_superior (p := 1 / 2) (β := 1) (q := 1 / 2) (r := 1) _ hp hc (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun b hb' => ?_) (by rw [hb, hs]; norm_num)
    rw [(hr b hb').1, (hr b hb').2]; norm_num [collateralRate]
  · refine abstract_review_superior (eA := 1 / 4) (eC := 1 / 4) (w := 1 / 4) _ hp hc (fun b hb' => ?_)
      (by norm_num) (by rw [hb, hs]; norm_num)
    rw [(hr b hb').1, (hr b hb').2]; norm_num
  · refine exemption_not_justified (e := 1 / 2) (r := 1 / 2) (e' := 0) _ hp hc (fun b hb' => ?_) (by norm_num)
      (by rw [hb, hs]; norm_num) (Set.mem_univ _)
    rw [(hr b hb').1, (hr b hb').2]; norm_num [Courts.errAfter]

/-- **The clean results' hypotheses are consistent, and each premise bites** (worked numbers). A race to the bottom
with `Δ = 1`, `γ = 2`, `σ = 2`; without spillover (`σ = 0`) the floor hurts; review without a standard (`x = 1/2`) of an
office erring `1/4` raises the rate to `1/2`; the reference wins for large classes with `e_H = 1/4` against
`e = 1, a = 1, r = 1/2, c_A = 0, L = 1`. -/
theorem clean_consistent :
    ((∀ y, pay 1 2 2 true y < pay 1 2 2 false y) ∧ pay 1 2 2 false false < pay 1 2 2 true true) ∧
      pay 1 2 0 true true < pay 1 2 0 false false ∧
      Courts.errAfter (1 / 4) (1 / 2) (1 / 2) 0 < Courts.errAfter (1 / 4) (1 / 2) (1 / 2) 1 ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → referCost N (1 / 4) 1 1 < appealCost N 1 1 (1 / 2) 0 1 :=
  ⟨race_to_bottom (by norm_num) (by norm_num), floor_needs_spillover le_rfl (by norm_num),
    standardless_raises (by norm_num) (by norm_num), refer_wins_eventually (by norm_num)⟩

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias burden_nonneg := Courts.Reform.burden_nonneg
@[deprecated (since := "2026-12-11")] alias superior_of_rates := Courts.Reform.superior_of_rates
@[deprecated (since := "2026-12-11")] alias not_superior_of_raises := Courts.Reform.not_superior_of_raises
@[deprecated (since := "2026-12-11")] alias not_justified_of_rates := Courts.Reform.not_justified_of_rates
@[deprecated (since := "2026-12-11")] alias OperatesAs := Contract.OperatesAs
@[deprecated (since := "2026-12-11")] alias superior_of_operatesAs := Contract.superior_of_operatesAs

end Lex.FederalCourts
