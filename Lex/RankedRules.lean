/-
Lex.RankedRules: the three rules the code ranks above the contract (Volume 01 Part III.C; constitution Articles 13(1)
and (5), 24(3), 64(1)), derived from the veil wherever named premises hold, with the counterexamples that mark where
they do not. 12 December 2026.

"Every chooser" means every increasing concave valuation (`Chooser`); where a result needs less (only monotonicity) or
holds for fewer choosers, it says so. Each derivation states its premises as the fields of a structure, and each
structure has a witness model (three persons, `Worlds.mk3`, every axiom of `Lex.Axioms` holding and bad actors a
minority, G3) in which every premise holds, the menu has two (or three) distinct laws and the effects are not zero.

WHAT IS DERIVED

0. **The veil's verdict on a permission** (§0, `Verdict`). Where the prohibiting law `lB` is superior to the permitting
   law `lP`, the permission is not justified, the prohibition is justified within the pair `{lB, lP}`, and it is
   justified over all feasible laws wherever the pair covers them (`Bridges.Covers`, `Bridges.justified_of_family`).
   Pareto gives a verdict (`verdict_of_pareto`). Where a verdict holds for every law a priority rule excludes, the
   rule changes nothing (`rule_idle`, from `Contract.justifiedWithin_iff_of_dominated`; Article 64(4)(d)); for the
   torture rule under premise U, `torture_rule_idle`; for the rule against killing an innocent under premise T,
   `sacrifice_rule_idle`.

1. **Torture** (§1, Article 24: because torture's results are unreliable, everyone would agree to live in a world
   without it).
   - `Torture`: what torture does to anyone other than its victim, it does through the information it yields
     (`avert`, increasing in the net actionable information `info`, true leads less the harm of acting on false ones);
     it does its victim a harm `pain ≥ 0`, positive somewhere.
   - Premise U (`Torture.Unreliable`): the net actionable information obtained under the permission is no greater, in
     any state, than under the ban, where lawful interrogation is used instead (torture's yield is unreliable: false
     confessions, false leads, the loss of rapport-based interrogation).
   - `Torture.ban_verdict`: under U the ban is Pareto-better; EVERY chooser rejects the permission, whatever the
     officials' chance of being bad, without the deep-loss premise and without any bound.
   - Robust form (`torture_ban_of_deep`): where torture does add information in some states (a guilty suspect) but
     not in others (an innocent one, a wrong answer), and its losses are deep (`Contract.Banded`), every chooser
     rejects it as soon as the utilitarian does (expected prevention below expected harm). Model `robust_model`:
     the suspect is innocent in half the states, U fails, the ban still wins for every chooser.
   - Boundary (`Models.bomb_boundary`): the ticking bomb with reliable information (U fails: torture yields what
     lawful interrogation cannot) and no abuse: the permission is superior for EVERY chooser and the ban is not
     justified. So the absolute rule is not derivable from the veil alone; U (or the abuse bound of Lex.PersonalRights,
     or deep losses with expected harm above expected prevention) is the premise that carries it.

2. **Killing an innocent to save others** (§2, Article 64(1)(c)).
   - `DeathToll`: the welfare of the dead is `lo` (no higher under the permission, no lower under the ban); every
     living being under the permission is at most `m ≥ lo` (the insecurity of living where anyone may be sacrificed
     may lower it) and every living being under the ban at least `m`.
   - Premise T (`DeathToll.toll`): the chance-weighted death toll under the permission (the beings it fails to save,
     those it sacrifices on a right judgment, those killed on a wrong one, those killed by abuse of the power, and
     those who die because they shun the places where one may be sacrificed) is at least the toll under the ban.
   - `DeathToll.ban_verdict`: under T, with the toll strictly greater or any insecurity cost, EVERY chooser rejects
     the permission. Only monotonicity is used: the result holds for every increasing valuation, concave or not.
   - `prohibition_never_beaten`: where being killed as a means is a loss deeper than any the prohibition leaves (the
     floor `t`), the permission is never superior to the prohibition (the cautious chooser `min (·, t)` objects), and
     the prohibition is justified within the pair. So the rule never overrides the veil there; it settles a split.
   - Stationary reading (`toll_stationary`, `numbers_defeat_fixed_costs`): per emergency that would kill `k`, with a
     judgment wrong in a share `e`, abuse deaths `a` and avoidance deaths `v`, T holds iff `(1 − e) k − 1 ≤ a + v`. For
     any fixed `e < 1`, `a`, `v`, some `k` breaks it: T cannot hold "whatever the numbers" unless the costs of the
     permission grow with the numbers it claims to save.
   - Boundary (`sacrifice_boundary`, which is `Defences.Models.lives_model`): perfect judgment, no abuse, no
     avoidance, no insecurity and an equal loss: the permission is superior for every chooser and the prohibition is
     not justified. In the bare trolley the rule is NOT derivable; it stays a priority rule there.

3. **Hard paternalism** (§3, Article 13(1) and (5)).
   - `SelfKnowledge`: the curtailing law `lC` only removes options from the being `b` (`sub`); under the lift `lL` the
     being, knowing its own state (capacity and self-knowledge), picks an option best for it (`best`); its welfare
     is what the option gives it; nobody else is worse off under the lift (no externality, or compensated); the
     removed options are better for it in some state. `SelfKnowledge.lift_verdict`: EVERY chooser rejects the
     curtailment.
   - Reversibility restores self-knowledge (`Models.reversal_model`): a being that may try the liberty and undo it at
     no cost once it learns how it turns out picks, in each state, the better outcome; the same gamble that splits the
     choosers when irreversible (`Models.risk_boundary`: the utilitarian lifts, the cautious chooser bans, both laws
     justified; cf. `Freedom.Small.risk_rule`) is then rejected as a ban by every chooser. This is why the rule turns
     on irreversibility.
   - Misinformation (`Models.inform_model`): where the being errs about its state, the veil does not reject the ban
     against the uninformed liberty, but a soft measure that informs it (Article 13(4)) beats both for every chooser.
   - `Exit`: an agreement surrendering a liberty; under the law that does not enforce it irreversibly (`lN`) the
     later self may leave on paying damages and does so only when leaving is better for it (`welfare_N_b`, the max);
     damages make the counterparty whole; nobody else is affected; in some state the later self would leave.
     `Exit.lift_verdict`: EVERY chooser rejects the irreversible enforcement (`lE`). That is Article 13(5) exactly:
     irreversible surrender is not enforced, a reversible commitment with damages may be.
   - Boundary (`Models.judgmentProof_boundary`): where the being cannot pay damages and the counterparty's loss is
     deeper than the being's gain from leaving, the veil itself prefers enforcement for every chooser, and the law
     that does not enforce is not justified. Beyond the premises the rule overrides the contract.

STATUS IN THE CODE (Articles 7, 9c, 24 and their notes)
- Torture: DERIVED under U (every chooser), and under deep losses with expected harm above expected prevention;
  beyond them (the reliable ticking bomb below the abuse bound) the priority rule is kept as a backstop.
- Killing an innocent: DERIVED where the permission does not lower the death toll (every chooser); NOT REJECTED by
  the veil wherever being killed as a means is the deepest loss; NOT DERIVABLE in the bare trolley: priority rule there.
- Hard paternalism: DERIVED under self-knowledge, or reversibility, without externality (every chooser); for
  irreversible surrender, DERIVED where damages make the counterparty whole; beyond (risky irreversible choices,
  judgment-proof promisors) the priority rule is kept.
-/
import Lex.Bridges

open Finset Filter

namespace Lex.RankedRules

open Contract

/-! ## 0. The veil's verdict on a permission -/

section Verdict

variable {W : World} {C : Contract W}

/-- **The veil's verdict against a permission**: the prohibiting law `lB` is superior to the permitting law `lP`
(every chooser weakly, some chooser strictly); with `lB` feasible, the permission is not justified, the prohibition is
justified within the pair `{lB, lP}`, and over all feasible laws wherever the pair covers them. -/
structure Verdict (C : Contract W) (lB lP : C.Law) : Prop where
  superior : C.Superior lB lP
  not_justified : lB ∈ C.feasible → ¬ C.Justified lP
  within_pair : lB ∈ C.feasible → C.JustifiedWithin {lB, lP} lB
  justified : lB ∈ C.feasible → Bridges.Covers C {lB, lP} → C.Justified lB

/-- A law superior to another is justified within the pair of the two. -/
theorem justifiedWithin_pair {lB lP : C.Law} (hB : lB ∈ C.feasible) (h : ¬ C.Superior lP lB) :
    C.JustifiedWithin {lB, lP} lB := by
  refine ⟨hB, Set.mem_insert _ _, fun m _ hm hsup => ?_⟩
  rcases Set.mem_insert_iff.1 hm with rfl | hm'
  · exact Contract.superior_irrefl _ hsup
  · rw [Set.mem_singleton_iff] at hm'
    subst hm'
    exact h hsup

/-- **Superiority gives the verdict.** -/
theorem verdict_of_superior {lB lP : C.Law} (h : C.Superior lB lP) : Verdict C lB lP where
  superior := h
  not_justified hB hj := hj.2 lB hB h
  within_pair hB := justifiedWithin_pair hB (Contract.superior_asymm h)
  justified hB hF := Bridges.justified_of_family hF (justifiedWithin_pair hB (Contract.superior_asymm h))

/-- **Pareto gives the verdict** (every chooser): the prohibition is no worse for any being in any state, and better
for some. -/
theorem verdict_of_pareto {lB lP : C.Law} (hle : ∀ s b, C.welfare lP s b ≤ C.welfare lB s b)
    (hlt : ∃ s b, C.welfare lP s b < C.welfare lB s b) : Verdict C lB lP :=
  verdict_of_superior (superior_of_paretoBetter ⟨hle, hlt⟩)

/-- **Where the verdict holds against every law a rule excludes, the rule changes nothing** (Article 64(4)(d)). If
every feasible law outside `S` meets a verdict from a feasible law in `S`, being justified within `S` is being justified
and in `S`. The core's `Contract.justifiedWithin_iff_of_dominated`. -/
theorem rule_idle {S : Set C.Law}
    (h : ∀ l ∈ C.feasible, l ∉ S → ∃ l' ∈ C.feasible, l' ∈ S ∧ Verdict C l' l) {l : C.Law} :
    C.JustifiedWithin S l ↔ C.Justified l ∧ l ∈ S :=
  justifiedWithin_iff_of_dominated fun l hl hS => by
    obtain ⟨l', hl', hS', hV⟩ := h l hl hS
    exact ⟨l', hl', hS', hV.superior⟩

end Verdict

/-! ## 1. Torture: unreliability (Article 24) -/

section Torture

variable {W : World} {C : Contract W}

/-- **What torture does** (premises about the world). Under the law permitting torture `lT` and the law banning it
`lB` (lawful interrogation only), every being's welfare is a base level, plus the harm averted for it by the net
actionable information the law's interrogation yields (`avert`, increasing in that information: true leads, less the
harm of acting on false ones), less, under `lT`, the harm torture does it (`pain ≥ 0`, positive for some being in some
state: someone is tortured). Torture reaches anyone other than its victim only through the information it yields. -/
structure Torture (C : Contract W) (lT lB : C.Law) where
  info : C.Law → C.State → ℝ
  base : C.State → W.Being → ℝ
  avert : C.State → W.Being → ℝ → ℝ
  avert_mono : ∀ s b, Monotone (avert s b)
  pain : C.State → W.Being → ℝ
  pain_nonneg : ∀ s b, 0 ≤ pain s b
  pain_some : ∃ s b, 0 < pain s b
  welfare_T : ∀ s b, C.welfare lT s b = base s b + avert s b (info lT s) - pain s b
  welfare_B : ∀ s b, C.welfare lB s b = base s b + avert s b (info lB s)

/-- **Premise U (unreliability).** In no state does the permission to torture yield more net actionable information
than lawful interrogation under the ban. -/
def Torture.Unreliable {lT lB : C.Law} (M : Torture C lT lB) : Prop := ∀ s, M.info lT s ≤ M.info lB s

/-- **The ban on torture is derived from unreliability (every chooser).** Under U the ban is no worse for any being in
any state and better for the tortured: every chooser rejects the permission, whatever the officials' chance of being
bad, without the deep-loss premise and without a bound; the permission is not justified, and the ban is justified
within the pair, and over all feasible laws wherever the pair covers them. -/
theorem Torture.ban_verdict {lT lB : C.Law} (M : Torture C lT lB) (hU : M.Unreliable) : Verdict C lB lT := by
  refine verdict_of_pareto (fun s b => ?_) ?_
  · rw [M.welfare_T, M.welfare_B]
    linarith [M.avert_mono s b (hU s), M.pain_nonneg s b]
  · obtain ⟨s, b, h⟩ := M.pain_some
    refine ⟨s, b, ?_⟩
    rw [M.welfare_T, M.welfare_B]
    linarith [M.avert_mono s b (hU s)]

/-- **Robust form: expected prevention below expected harm, with deep losses (every chooser).** Where torture does add
information in some states (a guilty suspect who knows) but not in others (an innocent suspect, a wrong answer), so
that U fails, the ban is still superior for every chooser when the move from the ban to the permission is banded (each
loss it imposes falls at least as deep as each gain it brings starts: the tortured fall below the level from which the
saved are raised) and the utilitarian's net gain is eventually negative (the expected harm exceeds the expected
prevention, the innocent suspects counted). The core's `Contract.superior_of_banded`, read for torture. -/
theorem torture_ban_of_deep {lT lB : C.Law} {lo hi : ℝ} (hB : Banded C lT lB lo hi) (hlh : lo < hi)
    (hnet : ∀ᶠ T in atTop, netGain C lT lB T < 0) : Verdict C lB lT :=
  verdict_of_superior (superior_of_banded hB hlh hnet)

/-- **Under U the torture rule changes nothing** (Article 24(3), 64(1)(b), 64(4)(d)). If every feasible law that
permits torture has a feasible counterpart that does not, with premise U between them, the laws justified within the
rule against torture (`Contract.TortureRule`) are exactly the justified laws that do not permit it. -/
theorem torture_rule_idle {permits : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, permits l → ∃ l' ∈ C.feasible, ¬ permits l' ∧ ∃ M : Torture C l l', M.Unreliable)
    {l : C.Law} : C.JustifiedWithin (TortureRule C permits) l ↔ C.Justified l ∧ ¬ permits l :=
  rule_idle fun l hl hS => by
    obtain ⟨l', hl', hn, M, hU⟩ := h l hl (not_not.1 hS)
    exact ⟨l', hl', hn, M.ban_verdict hU⟩

end Torture

/-! ## 2. Killing an innocent to save others (Article 64(1)(c)) -/

section Killing

variable {W : World} {C : Contract W}

open Classical in
/-- **The death toll of a law** over the horizon `T`: the veil-weighted mass of the positions (state, being) in which
the being is dead under it. -/
noncomputable def toll (C : Contract W) (dead : C.Law → C.State → W.Being → Prop) (l : C.Law) (T : ℕ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (if dead l s b then 1 else 0)

/-- **Lives under a permission to sacrifice** (premises about the world). `lP` lets a being kill an innocent (neither
an attacker nor the source of the danger) when it judges that this saves more; `lB` forbids it. The dead are at `lo`
(no higher under `lP`: being killed as a means may be worse than dying of the danger; no lower under `lB`); every
living being under `lP` is at most `m`, every living being under `lB` at least `m`, with `lo ≤ m` (the insecurity of
living where anyone may be sacrificed may only lower the living under `lP`).

Premise T (`toll`): the death toll under the permission, counting the beings it fails to save, those it sacrifices on
a right judgment, those killed on a wrong one, those killed by abuse of the power and those who die because they shun
the places where one may be sacrificed, is eventually at least the toll under the ban. Strictness (`strict`): either
the toll is eventually strictly greater (with `lo < m`), or the insecurity costs some living position something. -/
structure DeathToll (C : Contract W) (lB lP : C.Law) where
  dead : C.Law → C.State → W.Being → Prop
  lo : ℝ
  m : ℝ
  lo_le : lo ≤ m
  deadP : ∀ s b, dead lP s b → C.welfare lP s b ≤ lo
  deadB : ∀ s b, dead lB s b → lo ≤ C.welfare lB s b
  aliveP : ∀ s b, ¬ dead lP s b → C.welfare lP s b ≤ m
  aliveB : ∀ s b, ¬ dead lB s b → m ≤ C.welfare lB s b
  toll : ∀ᶠ T in atTop, RankedRules.toll C dead lB T ≤ RankedRules.toll C dead lP T
  strict : (lo < m ∧ ∀ᶠ T in atTop, RankedRules.toll C dead lB T < RankedRules.toll C dead lP T) ∨
    ∃ s b, ¬ dead lP s b ∧ C.welfare lP s b < m

namespace DeathToll

variable {lB lP : C.Law}

open Classical in
/-- The value of a law is bounded by the two-level profile: `φ m` everywhere, less `φ m − φ lo` on the dead. -/
theorem level_eq (M : DeathToll C lB lP) (φ : ℝ → ℝ) (l : C.Law) (T : ℕ) :
    ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (φ M.m - (φ M.m - φ M.lo) * (if M.dead l s b then 1 else 0))
      = (∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ M.m) -
        (φ M.m - φ M.lo) * RankedRules.toll C M.dead l T := by
  unfold RankedRules.toll
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

open Classical in
/-- Under the ban every position is at least the two-level profile (every increasing valuation). -/
theorem le_valueB (M : DeathToll C lB lP) {φ : ℝ → ℝ} (hφ : Monotone φ) (T : ℕ) :
    ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (φ M.m - (φ M.m - φ M.lo) * (if M.dead lB s b then 1 else 0))
      ≤ C.value T φ lB := by
  unfold Contract.value
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (weight_pos s b).le
  by_cases h : M.dead lB s b
  · simp only [h, ↓reduceIte]
    linarith [hφ (M.deadB s b h)]
  · simp only [h, ↓reduceIte]
    linarith [hφ (M.aliveB s b h)]

open Classical in
/-- Under the permission every position is at most the two-level profile (every increasing valuation). -/
theorem valueP_le (M : DeathToll C lB lP) {φ : ℝ → ℝ} (hφ : Monotone φ) (T : ℕ) :
    C.value T φ lP ≤
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (φ M.m - (φ M.m - φ M.lo) * (if M.dead lP s b then 1 else 0)) := by
  unfold Contract.value
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (weight_pos s b).le
  by_cases h : M.dead lP s b
  · simp only [h, ↓reduceIte]
    linarith [hφ (M.deadP s b h)]
  · simp only [h, ↓reduceIte]
    linarith [hφ (M.aliveP s b h)]

/-- **Every increasing valuation weakly prefers the ban under premise T.** -/
theorem value_le (M : DeathToll C lB lP) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    ∀ᶠ T in atTop, C.value T φ lP ≤ C.value T φ lB := by
  refine M.toll.mono fun T hT => ?_
  have h1 := M.valueP_le hφ T
  have h2 := M.le_valueB hφ T
  rw [M.level_eq] at h1 h2
  have hc : 0 ≤ φ M.m - φ M.lo := sub_nonneg.2 (hφ M.lo_le)
  nlinarith [mul_le_mul_of_nonneg_left hT hc]

/-- **The rule against killing an innocent is derived from the death toll (every chooser; indeed every increasing
valuation).** Under premise T the prohibition is superior to the permission: every chooser weakly prefers it, the
utilitarian strictly (a greater toll, or the insecurity cost). The permission is not justified; the prohibition is
justified within the pair, and over all feasible laws wherever the pair covers them. -/
theorem ban_verdict (M : DeathToll C lB lP) : Verdict C lB lP := by
  refine verdict_of_superior ⟨M.toll.mono fun T hT φ hφ => ?_, id, chooser_id, ?_⟩
  · have h1 := M.valueP_le hφ.1 T
    have h2 := M.le_valueB hφ.1 T
    rw [M.level_eq] at h1 h2
    have hc : 0 ≤ φ M.m - φ M.lo := sub_nonneg.2 (hφ.1 M.lo_le)
    nlinarith [mul_le_mul_of_nonneg_left hT hc]
  rcases M.strict with ⟨hlm, hlt⟩ | ⟨s₀, b₀, hd, hlt⟩
  · refine hlt.mono fun T hT => ?_
    have h1 := M.valueP_le (φ := id) monotone_id T
    have h2 := M.le_valueB (φ := id) monotone_id T
    rw [M.level_eq] at h1 h2
    have hc : 0 < id M.m - id M.lo := by simp only [id]; linarith
    nlinarith [mul_lt_mul_of_pos_left hT hc]
  · classical
    refine (M.toll.and (eventually_ge_atTop (W.gen b₀))).mono fun T ⟨hT, hgen⟩ => ?_
    have hb₀ : b₀ ∈ W.upto T := W.mem_upto.2 hgen
    have h1 : C.value T id lP <
        ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b *
          (id M.m - (id M.m - id M.lo) * (if M.dead lP s b then 1 else 0)) := by
      unfold Contract.value
      refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_
        (weight_pos s b).le) ⟨s₀, C.mem_states s₀, ?_⟩
      · by_cases h : M.dead lP s b
        · simp only [h, ↓reduceIte]; simp only [id]; linarith [M.deadP s b h]
        · simp only [h, ↓reduceIte]; simp only [id]; linarith [M.aliveP s b h]
      · refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left ?_ (weight_pos s₀ b).le)
          ⟨b₀, hb₀, mul_lt_mul_of_pos_left ?_ (weight_pos s₀ b₀)⟩
        · by_cases h : M.dead lP s₀ b
          · simp only [h, ↓reduceIte]; simp only [id]; linarith [M.deadP s₀ b h]
          · simp only [h, ↓reduceIte]; simp only [id]; linarith [M.aliveP s₀ b h]
        · simp only [hd, ↓reduceIte]; simp only [id]; linarith
    have h2 := M.le_valueB (φ := id) monotone_id T
    rw [M.level_eq] at h1 h2
    have hc : 0 ≤ id M.m - id M.lo := by simp only [id]; linarith [M.lo_le]
    nlinarith [mul_le_mul_of_nonneg_left hT hc]

end DeathToll

/-- **Under premise T the rule against killing an innocent changes nothing** (Article 64(1)(c), 64(4)(d)). If every
feasible law that lets a being kill an innocent has a feasible counterpart that does not, with premise T between
them, the laws justified within the rule (`Contract.SacrificeRule`) are exactly the justified laws that do not let
one kill an innocent. -/
theorem sacrifice_rule_idle {kills : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, kills l → ∃ l' ∈ C.feasible, ¬ kills l' ∧ Nonempty (DeathToll C l' l))
    {l : C.Law} : C.JustifiedWithin (SacrificeRule C kills) l ↔ C.Justified l ∧ ¬ kills l :=
  rule_idle fun l hl hS => by
    obtain ⟨l', hl', hn, ⟨M⟩⟩ := h l hl (not_not.1 hS)
    exact ⟨l', hl', hn, M.ban_verdict⟩

/-- **Where being killed as a means is the deepest loss, the veil never rejects the prohibition** (the cautious chooser
`min (·, t)` objects). If the prohibition leaves every position at least `t` (dying of the danger is at `t` or above)
and the permission leaves some position below `t` (the one sacrificed, used as a means), the permission is not
superior to the prohibition, and the prohibition is justified within the pair. The rule then never overrides the
contract: at most it settles a split between choosers (Lex.Defences, models SO and SI). -/
theorem prohibition_never_beaten {lB lP : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare lB s b)
    (hdeep : ∃ s b, C.welfare lP s b < t) :
    ¬ C.Superior lP lB ∧ (lB ∈ C.feasible → C.JustifiedWithin {lB, lP} lB) :=
  ⟨not_superior_of_floor hfl hdeep, fun hB => justifiedWithin_pair hB (not_superior_of_floor hfl hdeep)⟩

/-- **The stationary reading of premise T.** Per emergency that would kill `k` beings under the ban: under the
permission one is sacrificed and the `k` are saved when the judgment is right (share `1 − e`); when it is wrong, one is
killed and the `k` die all the same; abuse of the power kills `a` and avoidance (beings shunning the places where one
may be sacrificed) `v` per emergency. The permission's toll is at least the ban's exactly when
`(1 − e) k − 1 ≤ a + v`: the net lives a right judgment saves are at most the lives the power costs otherwise. -/
theorem toll_stationary {k e a v : ℝ} :
    k ≤ (1 - e) * 1 + e * (1 + k) + a + v ↔ (1 - e) * k - 1 ≤ a + v := by
  constructor <;> intro h <;> linarith

/-- **Whatever the numbers? No.** For any error share `e < 1` and any fixed abuse and avoidance costs `a`, `v`, some
number `k` of beings to be saved breaks premise T (stationary reading): the rule cannot be derived "whatever the
numbers" from fixed costs. Only costs that grow with the numbers the permission claims to save, or the means-loss of
`prohibition_never_beaten`, or a priority rule, carry it there. -/
theorem numbers_defeat_fixed_costs {e a v : ℝ} (he : e < 1) :
    ∃ k : ℝ, ¬ (k ≤ (1 - e) * 1 + e * (1 + k) + a + v) := by
  refine ⟨(a + v + 2) / (1 - e), fun h => ?_⟩
  rw [toll_stationary] at h
  have h1 : (1 - e) * ((a + v + 2) / (1 - e)) = a + v + 2 := mul_div_cancel₀ _ (by linarith)
  linarith

end Killing

/-! ## 3. Hard paternalism (Article 13(1) and (5)) -/

section Paternalism

variable {W : World} {C : Contract W}

/-- **Self-knowledge** (premises about the world). The curtailing law `lC` takes options away from the being `b`
(`sub`: its menu under `lC` is part of its menu under the lift `lL`). Under the lift, `b`, knowing its own state (it
can judge its own good: capacity, and the private information the state lacks), picks an option best for it (`best`).
`b`'s welfare is what its pick gives it (`own`). Nobody else is worse off under the lift (`others`: no externality,
or one compensated). In some state some option `lC` removes is better for `b` than what `lC` leaves it (`worth`). -/
structure SelfKnowledge (C : Contract W) (lC lL : C.Law) (b : W.Being) where
  Opt : Type
  menu : C.Law → Set Opt
  pick : C.Law → C.State → Opt
  val : C.State → Opt → ℝ
  pick_mem : ∀ s, pick lC s ∈ menu lC
  sub : menu lC ⊆ menu lL
  best : ∀ s, ∀ o ∈ menu lL, val s o ≤ val s (pick lL s)
  ownC : ∀ s, C.welfare lC s b = val s (pick lC s)
  ownL : ∀ s, C.welfare lL s b = val s (pick lL s)
  others : ∀ s c, c ≠ b → C.welfare lC s c ≤ C.welfare lL s c
  worth : ∃ s, ∃ o ∈ menu lL, val s (pick lC s) < val s o

/-- **No hard paternalism, derived from self-knowledge (every chooser).** The being is never worse off for the
liberty in any state (it could always pick what the curtailment leaves it), nobody else is, and it is better off in
some state: the curtailment is rejected by every chooser, is not justified, and the lift is justified within the pair
(and over all feasible laws wherever the pair covers them). -/
theorem SelfKnowledge.lift_verdict {lC lL : C.Law} {b : W.Being} (M : SelfKnowledge C lC lL b) :
    Verdict C lL lC := by
  have hb : ∀ s, C.welfare lC s b ≤ C.welfare lL s b := fun s => by
    rw [M.ownC, M.ownL]
    exact M.best s _ (M.sub (M.pick_mem s))
  refine verdict_of_pareto (fun s c => ?_) ?_
  · by_cases hc : c = b
    · subst hc; exact hb s
    · exact M.others s c hc
  · obtain ⟨s, o, ho, hlt⟩ := M.worth
    refine ⟨s, b, ?_⟩
    rw [M.ownC, M.ownL]
    exact lt_of_lt_of_le hlt (M.best s o ho)

/-- **An agreement surrendering a liberty, and the exit** (premises about the world). Under `lE` the agreement is
enforced irreversibly: the being `b` (its later self) must perform, and gets `stay s`. Under `lN` it is not: the later
self may leave on paying damages `dmg s`, getting `exit s − dmg s`, and, judging its own good at the time (capacity),
it leaves exactly when that is better for it (`welfare_N_b`: the larger of the two). Damages make the counterparty
`cp` whole (`whole`); nobody else is affected (`third`); in some state the later self would leave (`leaves`: its
preferences or circumstances changed). -/
structure Exit (C : Contract W) (lE lN : C.Law) (b cp : W.Being) where
  stay : C.State → ℝ
  exit : C.State → ℝ
  dmg : C.State → ℝ
  welfare_E_b : ∀ s, C.welfare lE s b = stay s
  welfare_N_b : ∀ s, C.welfare lN s b = max (stay s) (exit s - dmg s)
  whole : ∀ s, C.welfare lE s cp ≤ C.welfare lN s cp
  third : ∀ s c, c ≠ b → c ≠ cp → C.welfare lE s c ≤ C.welfare lN s c
  leaves : ∃ s, stay s < exit s - dmg s

/-- **No enforced irreversible surrender, derived (every chooser).** With damages that make the counterparty whole and
a later self that leaves only when leaving is better for it, the law that lets it leave is better for the later self in
the states in which it leaves and worse for nobody: every chooser rejects irreversible enforcement. The law with exit
is the reversible commitment that Article 13(5) allows. -/
theorem Exit.lift_verdict {lE lN : C.Law} {b cp : W.Being} (M : Exit C lE lN b cp) : Verdict C lN lE := by
  refine verdict_of_pareto (fun s c => ?_) ?_
  · by_cases hc : c = b
    · subst hc; rw [M.welfare_E_b, M.welfare_N_b]; exact le_max_left _ _
    · by_cases hp : c = cp
      · subst hp; exact M.whole s
      · exact M.third s c hc hp
  · obtain ⟨s, h⟩ := M.leaves
    refine ⟨s, b, ?_⟩
    rw [M.welfare_E_b, M.welfare_N_b]
    exact lt_of_lt_of_le h (le_max_right _ _)

end Paternalism

/-! ## 4. Models: every premise holds, and the boundaries

Three persons (`Worlds.mk3`): every axiom of `Lex.Axioms` holds and bad actors are a minority (G3,
`Worlds.mk3_badMinority`), whatever the persons' kinds. Laws are `Bool` (or `Fin 3`), every one feasible. -/

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-! ### Torture -/

/-- Model U: lawful interrogation (`false`) yields information 1, torture (`true`) 1/2 (false leads); each unit
averts a unit of harm for persons 0 and 1, who start at −2; torture costs its victim, person 2, 3. -/
noncomputable def tuInfo (l : Bool) (_ : Fin 3 × Unit) : ℝ := if l then 1 / 2 else 1
/-- Base levels in model U. -/
noncomputable def tuBase (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if b = 2 then 0 else -2
/-- Harm averted in model U. -/
noncomputable def tuAvert (_ : Fin 3 × Unit) (b : Fin 3) (i : ℝ) : ℝ := if b = 2 then 0 else i
/-- The harm of torture in model U. -/
noncomputable def tuPain (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if b = 2 then 3 else 0
/-- Welfare in model U. -/
noncomputable def wTU (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  tuBase s b + tuAvert s b (tuInfo l s) - (if l then tuPain s b else 0)

/-- **Premise U is consistent and decides (model U; every chooser, G3).** Every field of `Torture` and premise U hold,
with two distinct laws and nonzero effects; the ban is superior, the permission is not justified, the ban is. -/
theorem unreliable_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lT lB : C.Law) (M : Torture C lT lB),
      lT ≠ lB ∧ M.Unreliable ∧ BadMinority C ∧ C.Superior lB lT ∧ ¬ C.Justified lT ∧ C.Justified lB := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wTU (fun _ _ _ => ()) (fun _ _ => True)
  let M : Torture C true false :=
    { info := tuInfo
      base := tuBase
      avert := tuAvert
      avert_mono := fun s b x y h => by simp only [tuAvert]; split_ifs <;> linarith
      pain := tuPain
      pain_nonneg := fun s b => by simp only [tuPain]; split_ifs <;> norm_num
      pain_some := ⟨((0 : Fin 3), ()), 2, by norm_num [tuPain]⟩
      welfare_T := fun s b => by show wTU true s b = _; simp [wTU]
      welfare_B := fun s b => by show wTU false s b = _; simp [wTU] }
  have hU : M.Unreliable := fun s => by show tuInfo true s ≤ tuInfo false s; norm_num [tuInfo]
  have hV := M.ban_verdict hU
  exact ⟨C, true, false, M, fun h => Bool.noConfusion h, hU, mk3_badMinority _ _ _, hV.superior,
    hV.not_justified (Set.mem_univ _), (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hV.superior)⟩

/-- Model R (robust): states `(j, z)`; with `z = true` the suspect knows, and torture (`true`) yields information 1
that saves person 0 from −2; with `z = false` the suspect is innocent and torture yields nothing. Lawful interrogation
(`false`) yields nothing in either. Torture costs person 2, the suspect, 3. -/
noncomputable def rbInfo (l : Bool) (s : Fin 3 × Bool) : ℝ := if l && s.2 then 1 else 0
/-- Base levels in model R. -/
noncomputable def rbBase (_ : Fin 3 × Bool) (b : Fin 3) : ℝ := if b = 0 then -2 else 0
/-- Harm averted in model R. -/
noncomputable def rbAvert (_ : Fin 3 × Bool) (b : Fin 3) (i : ℝ) : ℝ := if b = 0 then 2 * i else 0
/-- The harm of torture in model R. -/
noncomputable def rbPain (_ : Fin 3 × Bool) (b : Fin 3) : ℝ := if b = 2 then 3 else 0
/-- Welfare in model R. -/
noncomputable def wRB (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  rbBase s b + rbAvert s b (rbInfo l s) - (if l then rbPain s b else 0)

/-- **The robust form (model R; every chooser, G3).** The suspect is innocent in half the states, so premise U fails
(torture does yield information where the suspect knows); the losses are deep (banded at `−2, 0`) and the expected harm
(3 per state) exceeds the expected prevention (1 per state): the ban is superior for every chooser, the permission is
not justified, the ban is. -/
theorem robust_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lT lB : C.Law) (M : Torture C lT lB),
      ¬ M.Unreliable ∧ Banded C lT lB (-2) 0 ∧ BadMinority C ∧ C.Superior lB lT ∧ ¬ C.Justified lT ∧
        C.Justified lB := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wRB (fun _ _ _ => ()) (fun _ _ => True)
  let M : Torture C true false :=
    { info := rbInfo
      base := rbBase
      avert := rbAvert
      avert_mono := fun s b x y h => by simp only [rbAvert]; split_ifs <;> linarith
      pain := rbPain
      pain_nonneg := fun s b => by simp only [rbPain]; split_ifs <;> norm_num
      pain_some := ⟨((0 : Fin 3), true), 2, by norm_num [rbPain]⟩
      welfare_T := fun s b => by show wRB true s b = _; simp [wRB]
      welfare_B := fun s b => by show wRB false s b = _; simp [wRB] }
  have hU : ¬ M.Unreliable := fun h => by
    have := h ((0 : Fin 3), true)
    change rbInfo true ((0 : Fin 3), true) ≤ rbInfo false ((0 : Fin 3), true) at this
    norm_num [rbInfo] at this
  have hB : Banded C true false (-2) 0 := by
    intro s b
    show (wRB true s b < wRB false s b → wRB true s b ≤ -2 ∧ wRB false s b ≤ 0) ∧
      (wRB false s b < wRB true s b → -2 ≤ wRB false s b ∧ 0 ≤ wRB true s b)
    rcases s with ⟨j, z⟩
    fin_cases b <;> cases z <;> norm_num [wRB, rbBase, rbAvert, rbInfo, rbPain]
  have hnet : ∀ᶠ T in atTop, netGain C true false T < 0 := Eventually.of_forall fun T => by
    rw [← value_id_sub, mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    norm_num [wRB, rbBase, rbAvert, rbInfo, rbPain]
  have hV := torture_ban_of_deep hB (by norm_num) hnet
  exact ⟨C, true, false, M, hU, hB, mk3_badMinority _ _ _, hV.superior, hV.not_justified (Set.mem_univ _),
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hV.superior)⟩

/-- Model B (the ticking bomb, reliable information, no abuse): torture (`true`) yields information 1, lawful
interrogation (`false`) none; each unit saves persons 0 and 1 from −4; torture costs person 2, who planted the bomb,
3. -/
noncomputable def bmInfo (l : Bool) (_ : Fin 3 × Unit) : ℝ := if l then 1 else 0
/-- Base levels in model B. -/
noncomputable def bmBase (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if b = 2 then 0 else -4
/-- Harm averted in model B. -/
noncomputable def bmAvert (_ : Fin 3 × Unit) (b : Fin 3) (i : ℝ) : ℝ := if b = 2 then 0 else 4 * i
/-- The harm of torture in model B. -/
noncomputable def bmPain (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if b = 2 then 3 else 0
/-- Welfare in model B. -/
noncomputable def wBM (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  bmBase s b + bmAvert s b (bmInfo l s) - (if l then bmPain s b else 0)

/-- **The boundary: the reliable ticking bomb (model B; every chooser, G3).** Premise U fails (torture yields what
lawful interrogation cannot) and nothing else counts against it (no abuse, no error, an equal standing for all): the
permission is superior to the ban for EVERY chooser (two positions rise from −4 to 0, one falls from 0 to −3) and the
ban is not justified. So the absolute rule is not derivable from the veil alone: U, or the abuse bound of
Lex.PersonalRights, or deep losses with expected harm above expected prevention, carries it. -/
theorem bomb_boundary :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lT lB : C.Law) (M : Torture C lT lB),
      ¬ M.Unreliable ∧ BadMinority C ∧ C.Superior lT lB ∧ ¬ C.Justified lB ∧ C.Justified lT := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wBM (fun _ _ _ => ()) (fun _ _ => True)
  let M : Torture C true false :=
    { info := bmInfo
      base := bmBase
      avert := bmAvert
      avert_mono := fun s b x y h => by simp only [bmAvert]; split_ifs <;> linarith
      pain := bmPain
      pain_nonneg := fun s b => by simp only [bmPain]; split_ifs <;> norm_num
      pain_some := ⟨((0 : Fin 3), ()), 2, by norm_num [bmPain]⟩
      welfare_T := fun s b => by show wBM true s b = _; simp [wBM]
      welfare_B := fun s b => by show wBM false s b = _; simp [wBM] }
  have hU : ¬ M.Unreliable := fun h => by
    have := h ((0 : Fin 3), ())
    change bmInfo true ((0 : Fin 3), ()) ≤ bmInfo false ((0 : Fin 3), ()) at this
    norm_num [bmInfo] at this
  have hsup : C.Superior true false := by
    refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
    · rw [mk3_value, mk3_value]
      refine Finset.sum_le_sum fun s _ => ?_
      norm_num [wBM, bmBase, bmAvert, bmInfo, bmPain]
      linarith [hφ.1 (show (-4 : ℝ) ≤ 0 by norm_num), hφ.1 (show (-4 : ℝ) ≤ -3 by norm_num)]
    · rw [mk3_value, mk3_value]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
      norm_num [wBM, bmBase, bmAvert, bmInfo, bmPain]
  exact ⟨C, true, false, M, hU, mk3_badMinority _ _ _, hsup, fun hj => hj.2 true (Set.mem_univ _) hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup)⟩

/-! ### Killing an innocent -/

/-- Model K (the death toll): states `(j, z)`. With `z = true` an emergency: under the prohibition (`false`) persons 0
and 1 die (−3); under the permission (`true`) person 2, an innocent, is killed as a means (−4) and persons 0 and 1
live, at −1 (the insecurity of living where anyone may be sacrificed). With `z = false` there is no emergency: under
the prohibition nobody is harmed; under the permission a wrong judgment (or an abuse of the power) kills person 0 and
the others live at −1. The toll is the same under both laws (two deaths per three states each). -/
noncomputable def wK (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if l then (if s.2 then (if b = 2 then -4 else -1) else (if b = 0 then -3 else -1))
  else (if s.2 then (if b = 2 then 0 else -3) else 0)

/-- Death in model K: welfare at −3 or below. -/
def deadK (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : Prop := wK l s b ≤ -3

open Classical in
/-- The death toll in model K, in closed form. -/
theorem tollK (T : ℕ) (l : Bool) :
    toll (mk3 (kd := kd) (hna := hna) Bool Bool Unit wK (fun _ _ _ => ()) (fun _ _ => True)) deadK l T =
      ∑ s : Fin 3 × Bool, ∑ b : Fin 3, (if wK l s b ≤ -3 then (1 : ℝ) else 0) := by
  unfold toll
  rw [Worlds.upto_pers]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  show (1 : ℝ) * 1 * _ = _
  rw [one_mul, one_mul]
  rfl

/-- **Premise T is consistent and decides (model K; every chooser, G3).** Every field of `DeathToll` holds (the toll is
equal, the insecurity cost strict), with two distinct laws and nonzero effects: the prohibition is superior for every
chooser, the permission is not justified, the prohibition is. The permission saves two lives in each emergency;
it loses them back through wrong judgments and abuse, and costs the living their security. -/
theorem toll_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lB lP : C.Law) (_ : DeathToll C lB lP),
      lB ≠ lP ∧ BadMinority C ∧ C.Superior lB lP ∧ ¬ C.Justified lP ∧ C.Justified lB := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wK (fun _ _ _ => ()) (fun _ _ => True)
  have htoll : ∀ T, toll C deadK false T ≤ toll C deadK true T := fun T => by
    rw [tollK, tollK]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    norm_num [wK]
  let M : DeathToll C false true :=
    { dead := deadK
      lo := -3
      m := 0
      lo_le := by norm_num
      deadP := fun s b h => le_trans (show wK true s b ≤ -3 from h) le_rfl
      deadB := fun s b h => by
        show (-3 : ℝ) ≤ wK false s b
        rcases s with ⟨j, z⟩
        fin_cases b <;> cases z <;> norm_num [wK]
      aliveP := fun s b h => by
        change ¬ wK true s b ≤ -3 at h
        show wK true s b ≤ 0
        revert h
        rcases s with ⟨j, z⟩
        fin_cases b <;> cases z <;> norm_num [wK]
      aliveB := fun s b h => by
        change ¬ wK false s b ≤ -3 at h
        show (0 : ℝ) ≤ wK false s b
        revert h
        rcases s with ⟨j, z⟩
        fin_cases b <;> cases z <;> norm_num [wK]
      toll := Eventually.of_forall htoll
      strict := Or.inr ⟨((0 : Fin 3), true), 0, by
        show ¬ wK true ((0 : Fin 3), true) 0 ≤ -3 ∧ wK true ((0 : Fin 3), true) 0 < 0
        norm_num [wK]⟩ }
  have hV := M.ban_verdict
  exact ⟨C, false, true, M, fun h => Bool.noConfusion h, mk3_badMinority _ _ _, hV.superior,
    hV.not_justified (Set.mem_univ _), (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hV.superior)⟩

/-- Model ML (the means-loss): under the prohibition (`false`) persons 0 and 1 die of the danger (−3); under the
permission (`true`) person 2 is killed as a means to save them, a loss deeper than the death it averts (−4: the dread
of being used, the violation). -/
noncomputable def wML (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 2 then -4 else 0) else (if b = 2 then 0 else -3)

/-- **Where being killed as a means is the deepest loss, the veil does not reject the prohibition (model ML; G3).**
The utilitarian prefers the permission (−4 against −6), the cautious chooser `min (·, −3)` the prohibition; neither is
superior and both are justified. The rule against killing the innocent then picks the prohibition without overriding
the contract (and step 1 of the cascade picks it too where the innocent is outside the pool: Lex.Defences, model SO). -/
theorem meansLoss_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lB lP : C.Law),
      BadMinority C ∧ (∀ s b, (-3 : ℝ) ≤ C.welfare lB s b) ∧ (∃ s b, C.welfare lP s b < -3) ∧
        ¬ C.Superior lP lB ∧ C.Justified lB ∧ C.Justified lP := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wML (fun _ _ _ => ()) (fun _ _ => True)
  have hfl : ∀ s b, (-3 : ℝ) ≤ C.welfare false s b := fun s b => by
    show (-3 : ℝ) ≤ wML false s b
    fin_cases b <;> norm_num [wML]
  have hdeep : ∃ s b, C.welfare true s b < -3 := ⟨((0 : Fin 3), ()), 2, by show wML true ((0 : Fin 3), ()) 2 < -3; norm_num [wML]⟩
  have h1 := (prohibition_never_beaten hfl hdeep).1
  have hU : ∀ T, C.value T id false < C.value T id true := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wML]
  exact ⟨C, false, true, mk3_badMinority _ _ _, hfl, hdeep, h1, (mk3_justified_iff _ _ _ false).2 h1,
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt chooser_id (Eventually.of_forall hU))⟩

/-- **The boundary: the bare trolley (Lex.Defences, model LL; every chooser, G3).** Perfect judgment, no abuse, no
avoidance, no insecurity, and the innocent's loss no deeper than the loss it averts: killing one to save two is
superior to the prohibition for every chooser, and the prohibition is not justified. Premise T fails here (the toll
falls from two to one), and so does the means-loss premise; the rule is not derivable and stays a priority rule. -/
theorem sacrifice_boundary :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lP lK : C.Law),
      BadMinority C ∧ C.Superior lK lP ∧ ¬ C.Justified lP ∧ C.Justified lK :=
  Defences.Models.lives_model

/-! ### Hard paternalism -/

/-- What the gamble in models SK and RK gives person 0: taking it (`true`) gives 2 where it turns out well (`z = true`)
and −1 where it does not; not taking it gives 0. -/
noncomputable def gVal (s : Fin 3 × Bool) (o : Bool) : ℝ := if o then (if s.2 then 2 else -1) else 0

/-- Model SK (self-knowledge, or free reversal): under the lift (`true`) person 0 takes the gamble only where it turns
out well (it knows, or it may undo the choice at no cost once it learns); under the curtailment (`false`) it may not
take it. The others are at 1 either way. -/
noncomputable def wSK (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ := if b = 0 then gVal s (l && s.2) else 1

/-- The liberties in models SK and RK: the curtailment (`false`) curtails person 0's liberty. -/
def frP (l : Bool) (b : Fin 3) : Prop := l = true ∨ b ≠ 0

/-- **Self-knowledge, or reversibility, is consistent and decides (model SK; every chooser, G3).** Every field of
`SelfKnowledge` holds, with two distinct laws and nonzero effects; the curtailment curtails person 0's liberty, is
rejected by every chooser and is not justified; the lift is justified. The gamble is the one of `risk_boundary`: made
with self-knowledge, or with a free way back, it is no longer a risk to the being. -/
theorem reversal_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lC lL : C.Law) (_ : SelfKnowledge C lC lL 0),
      lC ≠ lL ∧ BadMinority C ∧ ¬ C.free lC 0 () ∧ C.Superior lL lC ∧ ¬ C.Justified lC ∧ C.Justified lL := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wSK (fun _ _ _ => ()) frP
  let M : SelfKnowledge C false true 0 :=
    { Opt := Bool
      menu := fun l => if l then Set.univ else {false}
      pick := fun l s => l && s.2
      val := gVal
      pick_mem := fun s => by simp
      sub := fun o _ => by simp
      best := fun s o _ => by
        rcases s with ⟨j, z⟩
        cases o <;> cases z <;> norm_num [gVal]
      ownC := fun s => by show wSK false s 0 = _; simp [wSK]
      ownL := fun s => by show wSK true s 0 = _; simp [wSK]
      others := fun s c hc => by show wSK false s c ≤ wSK true s c; simp [wSK, hc]
      worth := ⟨((0 : Fin 3), true), true, by simp, by norm_num [gVal]⟩ }
  have hV := M.lift_verdict
  exact ⟨C, false, true, M, fun h => Bool.noConfusion h, mk3_badMinority _ _ _, by show ¬ frP false 0; simp [frP],
    hV.superior, hV.not_justified (Set.mem_univ _),
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hV.superior)⟩

/-- Model RK (risk, irreversible): the same gamble, but under the lift (`true`) person 0 must choose before it learns
how the gamble turns out and cannot undo it; it takes it (expected gain 1/2). -/
noncomputable def wRK (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ := if b = 0 then gVal s l else 1

/-- **The boundary: an irreversible risk (model RK; G3).** The utilitarian strictly prefers the liberty, the cautious
chooser `min (·, 0)` strictly prefers the curtailment: both laws are justified, so the veil does not reject hard
paternalism here, and the priority rule (Article 13(1)) is what picks the liberty (cf. `Freedom.Small.risk_rule`). -/
theorem risk_boundary :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lC lL : C.Law),
      BadMinority C ∧ ¬ C.free lC 0 () ∧ (∀ T, C.value T id lC < C.value T id lL) ∧
        (∀ T, C.value T (fun x => min x 0) lL < C.value T (fun x => min x 0) lC) ∧ C.Justified lC ∧
          C.Justified lL := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wRK (fun _ _ _ => ()) frP
  have hU : ∀ T, C.value T id false < C.value T id true := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    norm_num [wRK, gVal]
  have hM : ∀ T, C.value T (fun x => min x 0) true < C.value T (fun x => min x 0) false := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    norm_num [wRK, gVal]
  exact ⟨C, false, true, mk3_badMinority _ _ _, by show ¬ frP false 0; simp [frP], hU, hM,
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min 0) (Eventually.of_forall hM)),
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt chooser_id (Eventually.of_forall hU))⟩

/-- Model IF (misinformation and a soft measure): law `0` bans the gamble; law `1` leaves it to person 0, who,
misinformed, always takes it; law `2` leaves it and informs (Article 13(4)): person 0 then takes it only where it
turns out well. -/
noncomputable def wIF (l : Fin 3) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if b = 0 then (if l = 0 then 0 else if l = 1 then gVal s true else gVal s s.2) else 1

/-- The menus in model IF: the ban leaves only not taking the gamble. -/
def ifMenu (l : Fin 3) : Set Bool := if l = 0 then {false} else Set.univ

/-- Person 0's pick in model IF where it may choose with the information (law `2`); under the ban, not to take it. -/
def ifPick (l : Fin 3) (s : Fin 3 × Bool) : Bool := if l = 0 then false else s.2

/-- **Misinformation: the soft measure beats the ban (model IF; every chooser, G3).** Without information the veil
does not reject the ban (the cautious chooser `min (·, 0)` prefers it to the uninformed liberty); with the informing
law feasible, the informing law is Pareto-better than both, `SelfKnowledge` holds of it against the ban, the ban and
the uninformed liberty are not justified, and the informing law is. -/
theorem inform_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lC lU lI : C.Law) (_ : SelfKnowledge C lC lI 0),
      BadMinority C ∧ ¬ C.Superior lU lC ∧ ¬ C.Justified lC ∧ ¬ C.Justified lU ∧ C.Justified lI := by
  let C := mk3 (kd := kd) (hna := hna) Bool (Fin 3) Unit wIF (fun _ _ _ => ()) (fun l b => l ≠ 0 ∨ b ≠ 0)
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  let M : SelfKnowledge C 0 2 0 :=
    { Opt := Bool
      menu := ifMenu
      pick := ifPick
      val := gVal
      pick_mem := fun s => by show ifPick 0 s ∈ ifMenu 0; simp [ifPick, ifMenu]
      sub := fun o _ => by show o ∈ ifMenu 2; simp [ifMenu, h20]
      best := fun s o _ => by
        show gVal s o ≤ gVal s (ifPick 2 s)
        rcases s with ⟨j, z⟩
        cases o <;> cases z <;> norm_num [gVal, ifPick, h20]
      ownC := fun s => by show wIF 0 s 0 = gVal s (ifPick 0 s); simp [wIF, gVal, ifPick]
      ownL := fun s => by show wIF 2 s 0 = gVal s (ifPick 2 s); simp [wIF, ifPick, h20]
      others := fun s c hc => by show wIF 0 s c ≤ wIF 2 s c; simp [wIF, hc]
      worth := ⟨((0 : Fin 3), true), true, by show true ∈ ifMenu 2; simp [ifMenu, h20],
        by show gVal _ (ifPick 0 _) < gVal _ true; norm_num [gVal, ifPick]⟩ }
  have hle : ∀ l s b, C.welfare l s b ≤ C.welfare 2 s b := fun l s b => by
    show wIF l s b ≤ wIF 2 s b
    rcases s with ⟨j, z⟩
    fin_cases l <;> fin_cases b <;> cases z <;> norm_num [wIF, gVal]
  have hM : ∀ T, C.value T (fun x => min x 0) 1 < C.value T (fun x => min x 0) 0 := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    norm_num [wIF, gVal]
  refine ⟨C, 0, 1, 2, M, mk3_badMinority _ _ _, not_superior_of_lt (chooser_min 0) (Eventually.of_forall hM),
    M.lift_verdict.not_justified (Set.mem_univ _), ?_, ⟨Set.mem_univ _, fun l' _ => not_superior_of_le (hle l')⟩⟩
  refine not_justified_of_better (l' := 2) (Set.mem_univ _) (hle 1) ⟨((0 : Fin 3), false), 0, ?_⟩
  show wIF 1 ((0 : Fin 3), false) 0 < wIF 2 ((0 : Fin 3), false) 0
  norm_num [wIF, gVal]

/-- Model EX (exit with damages): person 0 has surrendered a liberty to person 1. Performing gives person 0 −2 where
its later self regrets it (`z = true`) and 1 otherwise; leaving gives it 2 and 0, less damages of 1 that make person 1
whole (person 1 is at 2 either way). Under enforcement (`false`) person 0 must perform; under the law with exit (`true`)
it takes the better of performing and leaving. Person 2 is not affected. -/
noncomputable def exStay (s : Fin 3 × Bool) : ℝ := if s.2 then -2 else 1
/-- Leaving, gross of damages, in model EX. -/
noncomputable def exExit (s : Fin 3 × Bool) : ℝ := if s.2 then 2 else 0
/-- Welfare in model EX. -/
noncomputable def wEX (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if b = 0 then (if l then max (exStay s) (exExit s - 1) else exStay s) else if b = 1 then 2 else 0

/-- **Exit with damages is consistent and decides (model EX; every chooser, G3).** Every field of `Exit` holds, with
two distinct laws and nonzero effects: irreversible enforcement is rejected by every chooser and not justified; the
reversible commitment (exit with damages) is justified. -/
theorem exit_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lE lN : C.Law) (_ : Exit C lE lN 0 1),
      lE ≠ lN ∧ BadMinority C ∧ C.Superior lN lE ∧ ¬ C.Justified lE ∧ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wEX (fun _ _ _ => ()) (fun _ _ => True)
  let M : Exit C false true 0 1 :=
    { stay := exStay
      exit := exExit
      dmg := fun _ => 1
      welfare_E_b := fun s => by show wEX false s 0 = _; simp [wEX]
      welfare_N_b := fun s => by show wEX true s 0 = _; simp [wEX]
      whole := fun s => by show wEX false s 1 ≤ wEX true s 1; simp [wEX]
      third := fun s c h0 h1 => by show wEX false s c ≤ wEX true s c; simp [wEX, h0, h1]
      leaves := ⟨((0 : Fin 3), true), by norm_num [exStay, exExit]⟩ }
  have hV := M.lift_verdict
  exact ⟨C, false, true, M, fun h => Bool.noConfusion h, mk3_badMinority _ _ _, hV.superior,
    hV.not_justified (Set.mem_univ _), (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hV.superior)⟩

/-- Model JP (a judgment-proof promisor): as in model EX, but person 0 cannot pay damages. Where its later self
regrets the agreement (`z = true`) it leaves under the law with exit (`true`), rising from −2 to 1, and person 1, who
relied on the agreement, falls from 2 to −2. -/
noncomputable def wJP (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if s.2 && l then (if b = 0 then 1 else if b = 1 then -2 else 0)
  else (if b = 0 then (if s.2 then -2 else 1) else if b = 1 then 2 else 0)

/-- **The boundary: a judgment-proof promisor (model JP; every chooser, G3).** Where damages cannot be paid and the
counterparty's loss from the exit is deeper than the promisor's gain, the veil itself prefers enforcement, for EVERY
chooser (the counterparty would end where the promisor started, and the promisor rises less than the counterparty
falls), and the law with exit is not justified. Beyond the premise "damages make the counterparty whole", the rule
"no enforced irreversible surrender" overrides the contract: it stays a priority rule there. -/
theorem judgmentProof_boundary :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lE lN : C.Law),
      BadMinority C ∧ C.Superior lE lN ∧ ¬ C.Justified lN ∧ C.Justified lE := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wJP (fun _ _ _ => ()) (fun _ _ => True)
  have hsup : C.Superior false true := by
    refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
    · rw [mk3_value, mk3_value]
      refine Finset.sum_le_sum fun s _ => ?_
      rcases s with ⟨j, z⟩
      cases z
      · norm_num [wJP]
      · norm_num [wJP]
        linarith [hφ.1 (show (1 : ℝ) ≤ 2 by norm_num)]
    · rw [mk3_value, mk3_value]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
      norm_num [wJP]
  exact ⟨C, false, true, mk3_badMinority _ _ _, hsup, fun hj => hj.2 false (Set.mem_univ _) hsup,
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hsup)⟩

end Models

end Lex.RankedRules
