/-
Lex.VeilChoices: two questions the Codex leaves open, put to the veil's own test. 13 December 2026.

The test is the one of `Lex.Basic`: a chooser is a nondecreasing concave valuation of welfare (`Chooser`); a law is
rejected when another feasible law is weakly preferred by every chooser and strictly by some chooser.

**A. Dignity apart from welfare.** A law permitting a degradation gives the degraders a gain
`g ≥ 0`, the subjects a loss `v` judged by the subject's own values, and observers a concern cost `c ≥ 0`; the ban
leaves every position at its baseline (`Degradation`, positions equally likely, `V`).
* A1 (`ban_every_chooser`). With an equal baseline, if the total gain is at most the total loss (concern included),
  every chooser weakly prefers the ban; if some position's welfare changes at all, every strictly concave chooser
  strictly prefers it, and the ban rejects the permission (`min(w, baseline)` strictly). With unequal baselines the
  same weak verdict holds whenever no position that loses starts above a position that gains
  (`ban_every_chooser_of_losers_lower`, from `sum_le_of_separated`: chord slopes of a concave function fall). Where a
  loser starts above a gainer it fails (`losers_higher_counterexample`: total gain equals total loss, yet `min(w, 1)`
  strictly prefers the permission).
* A2 (`ban_split_when_gain_exceeds`). With an equal baseline, if the total gain exceeds the total loss and some position
  loses on net, the utilitarian strictly prefers the permission and `min(w, baseline)` strictly prefers the ban: the
  veil splits, and neither law is rejected on the two-law menu. (If no position loses on net, the permission is a
  Pareto improvement and the ban is rejected: A3's case.)
* A3 (`consented_ban_rejected`). If no subject's own-value loss is positive (consent: the subject does not object)
  and no one bears a concern cost, the permission is weakly better for every position and strictly for one with a
  positive gain, so every chooser rejects the ban. A dignity ban there needs a rule ranked above the veil: it is hard
  paternalism.
* A4 (`secret_counts`, `secret_counts_model`). Where welfare is a function of the state (what is done to whom), a
  law permitting an undetected degradation and one permitting the same acts detected give the same welfare to every
  position, so the veil gives them the same verdict. The model shows it is not vacuous: the two states differ in the
  subject's belief, the ban rejects both, and under a welfare that reads the belief instead (the subject harmed only
  if it learns) the undetected permission would reject the ban. The verdict rests on that premise of welfare.

So, on the Codex's own premises: there is no dignity apart from welfare to be found by the veil, but a degradation
that lowers the subject's welfare by its own values counts whether or not the subject learns of it (A4), the veil bans
it wherever the degraders' gain does not exceed the losses and no loser starts higher (A1), it splits where the gain
exceeds the losses (A2), and it never bans what the subject consents to (A3).

**B. No incapacitation under criteria made after the act.**
* B1 (`entrenching_abuse_announced`). In the generational model of `Lex.Catastrophe`: under designation after the
  act a position gains `h` over the baseline in each generation until an abuse entrenches itself (removing those who
  would undo it), after which every later position bears the harm `H`; every generation's designator brings a fresh
  chance at least `p > 0`, so `1 - q n ≤ (1 - p)^(n+1)`; announced criteria keep the baseline. If `H > h` and the
  future continues (the horizon's weight grows without bound), then for every `p > 0` every chooser weakly prefers
  announced criteria over every long enough horizon, and every increasing chooser that values the entrenched outcome
  below the baseline (the utilitarian among them) strictly. An instance of `Catastrophe.longrun_shares` and
  `Catastrophe.eventually_strict`.
* B2 (`announced_robust`, `announced_robust_menu`). Over any set of admitted models of `CriminalGaps` (deep losses,
  `A > 0`), one of which is at or above the abuse bound (`honestTotal ≤ pBad · A`; `atOrAbove_of_share` gives it from
  the chance `pBad / mass ≥ h / (h + A)`), announced criteria are rejected in no admitted model while designation
  after the act is rejected in at least one; on the two-law menu, announced criteria are justified in every admitted
  model and designation fails in one. A corollary of `CriminalGaps.announced_never_rejected` and
  `CriminalGaps.announced_superior_iff`.
-/
import Lex.Catastrophe
import Lex.CriminalGaps

open Finset Filter

namespace VeilChoices

open Lex

/-! ## A. Dignity -/

section Dignity

variable {ι : Type*} [Fintype ι]

/-- The value to the chooser `φ` of a welfare profile over equally likely positions (the common factor `1 / n` is
dropped; it changes no comparison). -/
def V (φ : ℝ → ℝ) (w : ι → ℝ) : ℝ := ∑ i, φ (w i)

/-- `w'` rejects `w`: every chooser weakly prefers `w'`, some chooser strictly. -/
def Rejects (w w' : ι → ℝ) : Prop :=
  (∀ φ : ℝ → ℝ, Chooser φ → V φ w ≤ V φ w') ∧ ∃ φ : ℝ → ℝ, Chooser φ ∧ V φ w < V φ w'

/-- **A degradation.** Under the ban every position is at its baseline. Under the permission a position gains `gain`
(as a degrader), loses `loss` (as a subject, judged by its own values, so the loss counts whether or not it learns of
the act; `loss ≤ 0` is a subject who does not object) and bears `concern` (as an observer). A position may hold
several roles. -/
structure Degradation (ι : Type*) where
  base : ι → ℝ
  gain : ι → ℝ
  loss : ι → ℝ
  concern : ι → ℝ
  gain_nonneg : ∀ i, 0 ≤ gain i
  concern_nonneg : ∀ i, 0 ≤ concern i

namespace Degradation

variable (D : Degradation ι)

/-- The net change of a position under the permission. -/
def net (i : ι) : ℝ := D.gain i - D.loss i - D.concern i

/-- Welfare under the ban: the baseline. -/
def ban : ι → ℝ := D.base

/-- Welfare under the permission. -/
def permit (i : ι) : ℝ := D.base i + D.net i

theorem sum_net : ∑ i, D.net i = ∑ i, D.gain i - ∑ i, (D.loss i + D.concern i) := by
  simp only [net, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

end Degradation

/-- **A slope that bounds every gain.** If some position gains (`d i > 0`), there is a slope `s ≥ 0`, the chord slope
of `φ` over some gainer's step, such that every gainer's change of value is at most `s` times its gain. -/
theorem exists_gain_slope {φ : ℝ → ℝ} (hφ : Chooser φ) (b d : ι → ℝ) (hg : ∃ i, 0 < d i) :
    ∃ i0, 0 < d i0 ∧ ∃ s, s = (φ (b i0 + d i0) - φ (b i0)) / d i0 ∧ 0 ≤ s ∧
      ∀ i, 0 < d i → φ (b i + d i) - φ (b i) ≤ s * d i := by
  classical
  set P := univ.filter fun i => 0 < d i with hP
  have hPne : P.Nonempty := by
    obtain ⟨i, hi⟩ := hg
    exact ⟨i, by simp [hP, hi]⟩
  obtain ⟨i0, hi0P, hs⟩ := Finset.exists_mem_eq_sup' hPne (fun i => (φ (b i + d i) - φ (b i)) / d i)
  have hd0 : 0 < d i0 := by simpa [hP] using hi0P
  refine ⟨i0, hd0, _, hs, ?_, fun i hi => ?_⟩
  · rw [hs]
    exact div_nonneg (sub_nonneg.2 (hφ.1 (by linarith))) hd0.le
  · have hle : (φ (b i + d i) - φ (b i)) / d i ≤ P.sup' hPne (fun i => (φ (b i + d i) - φ (b i)) / d i) :=
      Finset.le_sup' (f := fun i => (φ (b i + d i) - φ (b i)) / d i) (by simp [hP, hi])
    calc φ (b i + d i) - φ (b i) = (φ (b i + d i) - φ (b i)) / d i * d i := (div_mul_cancel₀ _ hi.ne').symm
      _ ≤ _ * d i := mul_le_mul_of_nonneg_right hle hi.le

/-- **Gains above, losses below: every chooser prefers no change when the net total is not positive.** Over finitely
many equally weighted positions with baselines `b` and changes `d`, if no position that loses (`d j < 0`) starts above a
position that gains (`d i > 0`), and the changes sum to at most zero, every chooser weakly prefers `b` to `b + d`. -/
theorem sum_le_of_separated {φ : ℝ → ℝ} (hφ : Chooser φ) (b d : ι → ℝ)
    (hsep : ∀ i j, 0 < d i → d j < 0 → b j ≤ b i) (hsum : ∑ i, d i ≤ 0) :
    ∑ i, φ (b i + d i) ≤ ∑ i, φ (b i) := by
  by_cases hg : ∃ i, 0 < d i
  · obtain ⟨i0, hd0, s, hs, hs0, hgain⟩ := exists_gain_slope hφ b d hg
    have e : φ (b i0 + d i0) - φ (b i0) = s * d i0 := by rw [hs]; exact (div_mul_cancel₀ _ hd0.ne').symm
    have key : ∀ i, φ (b i + d i) - φ (b i) ≤ s * d i := by
      intro i
      rcases lt_trichotomy (d i) 0 with hneg | hz | hpos
      · have hsl := Lex.Catastrophe.slope_le hφ.2 (show b i + d i < b i by linarith) (hsep i0 i hd0 hneg)
          (show b i0 ≤ b i0 + d i0 by linarith)
        rw [e] at hsl
        have h1 : d i0 * (s * -d i) ≤ d i0 * (φ (b i) - φ (b i + d i)) := by nlinarith [hsl]
        have := le_of_mul_le_mul_left h1 hd0
        linarith
      · rw [hz]; simp
      · exact hgain i hpos
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => key i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    have h2 : s * ∑ i, d i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 hsum
    linarith
  · push Not at hg
    exact Finset.sum_le_sum fun i _ => hφ.1 (by linarith [hg i])

/-- A strictly concave chooser is strictly increasing. -/
theorem strictMono_of_strictConcave {φ : ℝ → ℝ} (hφ : Chooser φ) (hs : StrictConcaveOn ℝ Set.univ φ) {x y : ℝ}
    (hxy : x < y) : φ x < φ y := by
  rcases (hφ.1 hxy.le).lt_or_eq with h | h
  · exact h
  · exfalso
    have hc := hs.2 (Set.mem_univ x) (Set.mem_univ y) hxy.ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    have hm : φ (1 / 2 * x + 1 / 2 * y) ≤ φ y := hφ.1 (by linarith)
    rw [h] at hc
    linarith

/-- Some position loses when the changes sum to at most zero and are not all zero. -/
theorem exists_loser (d : ι → ℝ) (hsum : ∑ i, d i ≤ 0) (hne : ∃ i, d i ≠ 0) : ∃ j, d j < 0 := by
  by_contra h
  push Not at h
  have h0 : ∑ i, d i = 0 := le_antisymm hsum (Finset.sum_nonneg fun i _ => h i)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => h i] at h0
  obtain ⟨i, hi⟩ := hne
  exact hi (h0 i (mem_univ i))

/-- **Strictly, for a strictly concave chooser, at an equal baseline.** If the changes sum to at most zero and are
not all zero, every strictly concave chooser strictly prefers the equal baseline `β`. -/
theorem sum_lt_of_equal_base {φ : ℝ → ℝ} (hφ : Chooser φ) (hsc : StrictConcaveOn ℝ Set.univ φ) (β : ℝ)
    (d : ι → ℝ) (hsum : ∑ i, d i ≤ 0) (hne : ∃ i, d i ≠ 0) :
    ∑ i, φ (β + d i) < ∑ _i : ι, φ β := by
  obtain ⟨j, hj⟩ := exists_loser d hsum hne
  by_cases hg : ∃ i, 0 < d i
  · obtain ⟨i0, hd0, s, hs, hs0, hgain⟩ := exists_gain_slope hφ (fun _ => β) d hg
    have hle : ∀ i, φ (β + d i) - φ β ≤ s * d i := by
      intro i
      rcases lt_trichotomy (d i) 0 with hneg | hz | hpos
      · have hsl := Lex.Catastrophe.slope_le hφ.2 (show β + d i < β by linarith) le_rfl
          (show β ≤ β + d i0 by linarith)
        have e : φ (β + d i0) - φ β = s * d i0 := by rw [hs]; exact (div_mul_cancel₀ _ hd0.ne').symm
        rw [e] at hsl
        have h1 : d i0 * (s * -d i) ≤ d i0 * (φ β - φ (β + d i)) := by nlinarith [hsl]
        have := le_of_mul_le_mul_left h1 hd0
        linarith
      · rw [hz]; simp
      · exact hgain i hpos
    have hlt : φ (β + d j) - φ β < s * d j := by
      have hsl := hsc.slope_anti_adjacent (Set.mem_univ (β + d j)) (Set.mem_univ (β + d i0))
        (show β + d j < β by linarith) (show β < β + d i0 by linarith)
      have e1 : β + d i0 - β = d i0 := by ring
      have e2 : β - (β + d j) = -d j := by ring
      rw [e1, e2, ← hs, lt_div_iff₀ (by linarith)] at hsl
      linarith
    have h1 := Finset.sum_lt_sum (fun i (_ : i ∈ (univ : Finset ι)) => hle i) ⟨j, mem_univ j, hlt⟩
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    have h2 : s * ∑ i, d i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 hsum
    linarith
  · push Not at hg
    exact Finset.sum_lt_sum (fun i _ => hφ.1 (by linarith [hg i]))
      ⟨j, mem_univ j, strictMono_of_strictConcave hφ hsc (by linarith)⟩

/-- **A1, unequal baselines.** If no position that loses on net starts above a position that gains on net (the
subjects are no better off at baseline than the degraders), and the total gain is at most the total loss (concern
included), every chooser weakly prefers the ban. -/
theorem ban_every_chooser_of_losers_lower (D : Degradation ι)
    (hsep : ∀ i j, 0 < D.net i → D.net j < 0 → D.base j ≤ D.base i)
    (htot : ∑ i, D.gain i ≤ ∑ i, (D.loss i + D.concern i)) :
    ∀ φ : ℝ → ℝ, Chooser φ → V φ D.permit ≤ V φ D.ban := by
  intro φ hφ
  have hsum : ∑ i, D.net i ≤ 0 := by rw [D.sum_net]; linarith
  exact sum_le_of_separated hφ D.base D.net hsep hsum

/-- **A1. With an equal baseline the veil bans a degradation whose gain does not exceed its losses.** If every
position starts at `β` and the total gain is at most the total loss (concern included), every chooser weakly prefers
the ban. If moreover some position's welfare changes, every strictly concave chooser strictly prefers the ban, and the
ban rejects the permission (`min(w, β)` strictly). -/
theorem ban_every_chooser (D : Degradation ι) {β : ℝ} (hb : ∀ i, D.base i = β)
    (htot : ∑ i, D.gain i ≤ ∑ i, (D.loss i + D.concern i)) :
    (∀ φ : ℝ → ℝ, Chooser φ → V φ D.permit ≤ V φ D.ban) ∧
      ((∃ i, D.net i ≠ 0) →
        (∀ φ : ℝ → ℝ, Chooser φ → StrictConcaveOn ℝ Set.univ φ → V φ D.permit < V φ D.ban) ∧
          Rejects D.permit D.ban) := by
  have hweak := ban_every_chooser_of_losers_lower D (fun i j _ _ => by rw [hb i, hb j]) htot
  have hsum : ∑ i, D.net i ≤ 0 := by rw [D.sum_net]; linarith
  have hp : ∀ i, D.permit i = β + D.net i := fun i => by simp [Degradation.permit, hb i]
  have hban : ∀ i, D.ban i = β := hb
  refine ⟨hweak, fun hne => ⟨fun φ hφ hsc => ?_, hweak, fun x => min x β, chooser_min β, ?_⟩⟩
  · simp only [V, hp, hban]
    exact sum_lt_of_equal_base hφ hsc β D.net hsum hne
  · obtain ⟨j, hj⟩ := exists_loser D.net hsum hne
    simp only [V, hp, hban]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, mem_univ j, ?_⟩
    · rw [min_self]; exact min_le_right _ _
    · rw [min_self, min_eq_left (by linarith)]; linarith

/-- **A1, the condition on baselines is needed.** Two positions: the degrader starts at `0` and gains `1`; the subject
starts at `10` and loses `1`. The total gain equals the total loss, yet the chooser `min(w, 1)` strictly prefers the
permission, so not every chooser prefers the ban. -/
theorem losers_higher_counterexample :
    ∃ D : Degradation (Fin 2), ∑ i, D.gain i ≤ ∑ i, (D.loss i + D.concern i) ∧ D.base 0 < D.base 1 ∧
      0 < D.net 0 ∧ D.net 1 < 0 ∧ V (fun x => min x 1) D.ban < V (fun x => min x 1) D.permit := by
  refine ⟨⟨![0, 10], ![1, 0], ![0, 1], fun _ => 0, fun i => by fin_cases i <;> simp, fun _ => le_rfl⟩,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Degradation.net, Degradation.ban, Degradation.permit, V, Fin.sum_univ_two]

/-- **A2. Where the gain exceeds the losses, the veil splits.** With an equal baseline `β`, if the total gain
exceeds the total loss (concern included) and some position loses on net, the utilitarian strictly prefers the
permission, `min(w, β)` strictly prefers the ban, and neither law rejects the other. -/
theorem ban_split_when_gain_exceeds (D : Degradation ι) {β : ℝ} (hb : ∀ i, D.base i = β)
    (htot : ∑ i, (D.loss i + D.concern i) < ∑ i, D.gain i) (hlose : ∃ j, D.net j < 0) :
    V id D.ban < V id D.permit ∧ V (fun x => min x β) D.permit < V (fun x => min x β) D.ban ∧
      ¬ Rejects D.ban D.permit ∧ ¬ Rejects D.permit D.ban := by
  have hsum : 0 < ∑ i, D.net i := by rw [D.sum_net]; linarith
  have hp : ∀ i, D.permit i = β + D.net i := fun i => by simp [Degradation.permit, hb i]
  have hban : ∀ i, D.ban i = β := hb
  have hu : V id D.ban < V id D.permit := by
    simp only [V, hp, hban, id, Finset.sum_add_distrib]
    linarith
  have hm : V (fun x => min x β) D.permit < V (fun x => min x β) D.ban := by
    obtain ⟨j, hj⟩ := hlose
    simp only [V, hp, hban]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, mem_univ j, ?_⟩
    · rw [min_self]; exact min_le_right _ _
    · rw [min_self, min_eq_left (by linarith)]; linarith
  refine ⟨hu, hm, fun h => ?_, fun h => ?_⟩
  · have := h.1 _ (chooser_min β)
    linarith
  · have := h.1 id chooser_id
    linarith

/-- **A3. A ban of what the subject consents to is rejected.** If no subject's own-value loss is positive and no one
bears a concern cost, the permission is weakly better for every position and strictly for one with a positive gain:
every chooser weakly prefers it, every strictly increasing chooser strictly, and the permission rejects the ban. -/
theorem consented_ban_rejected (D : Degradation ι) (hcons : ∀ i, D.loss i ≤ 0) (hnc : ∀ i, D.concern i = 0)
    (hg : ∃ i, 0 < D.gain i) :
    (∀ i, D.ban i ≤ D.permit i) ∧ (∀ φ : ℝ → ℝ, StrictMono φ → V φ D.ban < V φ D.permit) ∧
      Rejects D.ban D.permit := by
  have hle : ∀ i, D.ban i ≤ D.permit i := fun i => by
    simp only [Degradation.ban, Degradation.permit, Degradation.net, hnc i]
    linarith [D.gain_nonneg i, hcons i]
  obtain ⟨j, hj⟩ := hg
  have hlt : D.ban j < D.permit j := by
    simp only [Degradation.ban, Degradation.permit, Degradation.net, hnc j]
    linarith [hcons j]
  have hstrict : ∀ φ : ℝ → ℝ, StrictMono φ → V φ D.ban < V φ D.permit := fun φ hφ =>
    Finset.sum_lt_sum (fun i _ => hφ.monotone (hle i)) ⟨j, mem_univ j, hφ hlt⟩
  exact ⟨hle, hstrict, fun φ hφ => Finset.sum_le_sum fun i _ => hφ.1 (hle i), id, chooser_id,
    hstrict id strictMono_id⟩

/-- Welfare read from the state: what is done to each position (`act`), not what it believes (`bel`). -/
def welfareOf {Act Bel : Type*} (u : ι → Act → ℝ) (o : ι → Act × Bel) : ι → ℝ := fun i => u i (o i).1

/-- **A4. A secret degradation counts as a known one.** Where welfare is a function of the state, two outcomes that
do the same acts to every position, whatever each position believes, give the same welfare profile: the same value to
every chooser, and the same verdicts against every alternative. -/
theorem secret_counts {Act Bel : Type*} (u : ι → Act → ℝ) (o o' : ι → Act × Bel)
    (hact : ∀ i, (o i).1 = (o' i).1) :
    welfareOf u o = welfareOf u o' ∧ (∀ φ : ℝ → ℝ, V φ (welfareOf u o) = V φ (welfareOf u o')) ∧
      ∀ w : ι → ℝ, (Rejects (welfareOf u o) w ↔ Rejects (welfareOf u o') w) ∧
        (Rejects w (welfareOf u o) ↔ Rejects w (welfareOf u o')) := by
  have he : welfareOf u o = welfareOf u o' := funext fun i => by simp only [welfareOf, hact i]
  exact ⟨he, fun φ => by rw [he], fun w => by rw [he]; exact ⟨Iff.rfl, Iff.rfl⟩⟩

/-- Model of A4: position `0` degrades (gain `1`), position `1` is degraded (loss `2` by its own values). The act is
`true` when the degradation is done; the belief is `true` when the subject learns of it. -/
def uM : Fin 2 → Bool → ℝ := fun i a => if a then (if i = 0 then 1 else -2) else 0

/-- The same model with a welfare that reads the belief: the subject is harmed only if it learns. -/
def uHedonic : Fin 2 → Bool × Bool → ℝ := fun i s => if s.1 then (if i = 0 then 1 else if s.2 then -2 else 0) else 0

/-- **A4 is not vacuous.** The undetected and the detected degradation are different states (the subject's belief
differs) with the same welfare profile; the ban rejects both; and under the belief-reading welfare `uHedonic` the
undetected degradation would reject the ban instead. -/
theorem secret_counts_model :
    let secret : Fin 2 → Bool × Bool := fun _ => (true, false)
    let known : Fin 2 → Bool × Bool := fun _ => (true, true)
    let none : Fin 2 → Bool × Bool := fun _ => (false, false)
    secret ≠ known ∧ welfareOf uM secret = welfareOf uM known ∧ Rejects (welfareOf uM secret) (welfareOf uM none) ∧
      Rejects (welfareOf uM known) (welfareOf uM none) ∧
      Rejects (fun i => uHedonic i (none i)) (fun i => uHedonic i (secret i)) := by
  intro secret known none
  have hs : welfareOf uM secret = ![1, -2] := by
    funext i; fin_cases i <;> simp [welfareOf, uM, secret]
  have hk : welfareOf uM known = ![1, -2] := by
    funext i; fin_cases i <;> simp [welfareOf, uM, known]
  have hn : welfareOf uM none = ![0, 0] := by
    funext i; fin_cases i <;> simp [welfareOf, uM, none]
  have hrej : Rejects (![1, -2] : Fin 2 → ℝ) ![0, 0] := by
    let D : Degradation (Fin 2) := ⟨fun _ => 0, ![1, 0], ![0, 2], fun _ => 0,
      fun i => by fin_cases i <;> simp, fun _ => le_rfl⟩
    have h := ban_every_chooser D (β := 0) (fun _ => rfl) (by norm_num [D, Fin.sum_univ_two])
    have hne : ∃ i, D.net i ≠ 0 := ⟨1, by simp [D, Degradation.net]⟩
    have hp : D.permit = ![1, -2] := by
      funext i; fin_cases i <;> simp [D, Degradation.permit, Degradation.net]
    have hb : D.ban = ![0, 0] := by
      funext i; fin_cases i <;> simp [D, Degradation.ban]
    have := (h.2 hne).2
    rwa [hp, hb] at this
  refine ⟨fun h => ?_, hs.trans hk.symm, ?_, ?_, ?_⟩
  · have := congrFun h 0
    simp [secret, known] at this
  · rw [hs, hn]; exact hrej
  · rw [hk, hn]; exact hrej
  · refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · simp only [V, Fin.sum_univ_two, uHedonic, none, secret]
      norm_num
      exact hφ.1 (by norm_num)
    · simp only [V, Fin.sum_univ_two, uHedonic, none, secret, id]
      norm_num

end Dignity

/-! ## B. Retroactivity -/

section Retroactivity

open Lex.Catastrophe

/-- **Designation after the act, over generations `0, …, T`.** A position of generation `n` (weight `c n`) gets the
baseline `β` plus the gain `h` of designation after the act, or, if an entrenching abuse has happened by then (chance
`q n`), `β + h - H`. -/
def desValue (φ : ℝ → ℝ) (c q : ℕ → ℝ) (β h H : ℝ) (T : ℕ) : ℝ :=
  ∑ n ∈ range (T + 1), c n * lv φ (q n) (β + h) (β + h - H)

/-- **Announced criteria, over generations `0, …, T`:** every position keeps the baseline `β`. -/
def annValue (φ : ℝ → ℝ) (c : ℕ → ℝ) (β : ℝ) (T : ℕ) : ℝ := ∑ n ∈ range (T + 1), c n * φ β

/-- **B1. An entrenching abuse makes announced criteria preferred at every chance.** Let generation weights be
nonnegative with a total that grows without bound (the future continues), let every generation's designator bring a
fresh chance at least `p > 0` of an abuse that entrenches itself and stays (`1 - q n ≤ (1 - p)^(n+1)`), and let the
harm `H ≥ 0` it does to every later position exceed the per-generation gain `h` of designation after the act. Then
every chooser weakly prefers announced criteria over every long enough horizon; every increasing chooser that values
the entrenched outcome below the baseline strictly; in particular the utilitarian. -/
theorem entrenching_abuse_announced {c q : ℕ → ℝ} {p β h H : ℝ} (hc : ∀ n, 0 ≤ c n)
    (hW : Tendsto (mass c) atTop atTop) (hp : 0 < p) (hp1 : p ≤ 1) (hq1 : ∀ n, q n ≤ 1)
    (hr : ∀ n, 1 - q n ≤ (1 - p) ^ (n + 1)) (hH : 0 ≤ H) (hhH : h < H) :
    (∀ φ : ℝ → ℝ, Chooser φ → ∀ᶠ T in atTop, desValue φ c q β h H T ≤ annValue φ c β T) ∧
      (∀ φ : ℝ → ℝ, Monotone φ → φ (β + h - H) < φ β →
        ∀ᶠ T in atTop, desValue φ c q β h H T < annValue φ c β T) ∧
      ∀ᶠ T in atTop, desValue id c q β h H T < annValue id c β T := by
  have hann : ∀ φ T, annValue φ c β T = mass c T * φ β + 0 * φ β := fun φ T => by
    simp [annValue, mass, Finset.sum_mul]
  have hstrict : ∀ φ : ℝ → ℝ, Monotone φ → φ (β + h - H) < φ β →
      ∀ᶠ T in atTop, desValue φ c q β h H T < annValue φ c β T := by
    intro φ hφ hδ
    filter_upwards [eventually_strict hφ (Rx := safe c q) (Ex := exposed c q) (Ry := mass c) (Ey := fun _ => 0)
      (safe_add_exposed c q) (fun T => by simp) (mass_nonneg hc) (fun ε hε => safe_small hc hW hp hp1 hr hε)
      (hW.eventually_gt_atTop 0) (show β + h - H ≤ β + h by linarith) le_rfl hδ] with T hT
    rw [hann, desValue, sum_lv]
    exact hT
  refine ⟨fun φ hφ => ?_, hstrict, hstrict id monotone_id (by simp only [id]; linarith)⟩
  filter_upwards [longrun_shares hφ (qy := fun _ => 0) hc hW hp hp1 hq1 hr (fun _ => zero_le_one)
    (show β + h - H ≤ β + h by linarith) (le_refl β) (show β + h - H < β by linarith)] with T hT
  simpa [desValue, annValue, lv] using hT

/-- **An admitted model of incapacitation** (the premises of `CriminalGaps.announced_superior_iff`): a contract in
which designation after the act (`lDes`) differs from announced criteria (`lAnn`) by an exception whose bad use costs
`A > 0`, banded, with the wrongful incapacitations strictly deep losses. -/
structure Admitted where
  W : World
  C : Contract W
  lDes : C.Law
  lAnn : C.Law
  o : W.Being
  G : Finset W.Being
  A : ℝ
  hon : C.State → ℝ
  lo : ℝ
  hi : ℝ
  exc : Contract.Exception C lDes lAnn o G A hon
  banded : Contract.Banded C lDes lAnn lo hi
  lo_lt_hi : lo < hi
  deep : CriminalGaps.DeepLoss C lDes lAnn lo
  abuse_pos : 0 < A

namespace Admitted

/-- The model's chance of a bad designator is at or above the abuse bound: the expected abuse is at least the expected
honest gain. -/
def AtOrAboveBound (M : Admitted) : Prop := Contract.honestTotal M.C M.o M.hon ≤ Contract.pBad M.C M.o * M.A

/-- **The bound as a chance.** If an honest designator gains exactly `h` in every state in which it is good (with
`h + A > 0`), the model is at or above the bound when the chance of a bad designator, as a share of the total weight,
is at least `h / (h + A)`. -/
theorem atOrAbove_of_share (M : Admitted) {h : ℝ} (hc : ∀ s, ¬ M.C.bad s M.o → M.hon s = h) (hhA : 0 < h + M.A)
    (hp : h / (h + M.A) ≤ Contract.pBad M.C M.o / Contract.mass M.C) : M.AtOrAboveBound := by
  have hM := Contract.mass_pos_of_actor (C := M.C) M.exc.official
  unfold AtOrAboveBound
  rw [CriminalGaps.honestTotal_const hc]
  rw [div_le_div_iff₀ hhA hM] at hp
  nlinarith

end Admitted

/-- **B2. Announced criteria are robust to the chance of a bad designator.** Over any set of admitted models, one of
which is at or above the abuse bound, announced criteria are rejected in no admitted model (designation after the act
is never superior to them), while designation after the act is rejected in at least one (announced criteria are
superior there). -/
theorem announced_robust (S : Set Admitted) (hS : ∃ M ∈ S, M.AtOrAboveBound) :
    (∀ M ∈ S, ¬ M.C.Superior M.lDes M.lAnn) ∧ ∃ M ∈ S, M.C.Superior M.lAnn M.lDes := by
  refine ⟨fun M _ => CriminalGaps.announced_never_rejected M.exc
    (CriminalGaps.gainsFrom_of_banded M.banded) M.deep M.abuse_pos, ?_⟩
  obtain ⟨M, hM, hb⟩ := hS
  exact ⟨M, hM, (CriminalGaps.announced_superior_iff M.exc M.banded M.lo_lt_hi M.deep M.abuse_pos).2 hb⟩

/-- **B2 on the two-law menu.** If in every admitted model the feasible laws are exactly designation after the act and
announced criteria, announced criteria are justified in every admitted model, and designation after the act is not
justified in at least one. -/
theorem announced_robust_menu (S : Set Admitted) (hS : ∃ M ∈ S, M.AtOrAboveBound)
    (hmenu : ∀ M ∈ S, M.C.feasible = {M.lDes, M.lAnn}) :
    (∀ M ∈ S, M.C.Justified M.lAnn) ∧ ∃ M ∈ S, ¬ M.C.Justified M.lDes := by
  obtain ⟨hnr, M, hM, hsup⟩ := announced_robust S hS
  refine ⟨fun M' hM' => CriminalGaps.justified_of_pair (l' := M'.lDes) ?_ (hnr M' hM'), M, hM, fun hJ => ?_⟩
  · rw [hmenu M' hM', Set.pair_comm]
  · exact hJ.2 M.lAnn (by rw [hmenu M hM]; exact Set.mem_insert_of_mem _ rfl) hsup

end Retroactivity

end VeilChoices
