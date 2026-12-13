/-
Lex.CriminalGaps: exact verdicts for the open points of Chapter 4 (criminal law) that the general axiom system can
settle. Every result is in the general axiom system (`Contract`, every increasing concave chooser) unless it is
marked clean (arithmetic on the parameters of a clean model). Models show the hypotheses are not vacuous.

1. Exceptions with deep losses (Chapter 4, Articles R19(4), R25(2), R28(4); Constitution, Article 32). For every
   exception premise `Contract.Exception` whose losses are deep (`Contract.Banded`, with every loss strictly below the
   band, `DeepLoss`): the rule "never" is never rejected for the standard, at every chance of being bad
   (`rule_never_rejected`); every chooser weakly prefers the rule exactly when the expected abuse is at least the
   expected honest gain (`rule_prefers_iff`), and the rule is then superior (`rule_superior_iff`). Below the abuse
   bound `h / (h + A)` the utilitarian strictly prefers the standard, so the standard is not rejected either
   (`standard_not_rejected_below_bound`, no deep losses needed): both laws are justified on the two-law menu and the
   choosers split. Read for incapacitation on announced criteria, lethal defence of property and the ban on
   incidental harm in defence; model `below_bound_model`.
2. Never convicting with a fine paid to the victim (Article R2). With the sanction a fine that may reach the victim,
   premises (a)–(c) of Article R2 still make the convicting rule superior to never convicting (`FineDeter.superior`).
3. The fine with a victims' fund and many payers (Article R4(6)–(7)). The top-up shared by any finite set of payers,
   conduct and convictions free to vary by state, convictions of the innocent allowed (`FundN`). A state-by-state
   sufficient condition for every chooser (`FundN.prefers_of_stateOK`, `FundN.raise_prefers_of_fixed`,
   `FundN.raise_superior_of_states`); the utilitarian's exact account (`FundN.util_raise_pos_iff`, so a raise that
   prevents crime is never rejected for the lower fine, `FundN.lower_not_superior_of_deters`); and, for payers in
   equal positions with conduct fixed and every conviction for a committed crime, the exact test: every chooser weakly
   prefers the raise exactly when each payer, after bearing its share of the gap the lower fine leaves, is no better
   off than the offender after the higher fine (`FundN.raise_prefers_iff_equal`). The one-payer inequality is not a
   valid test where the top-up is shared: model `one_payer_test_fails_model` (it holds, yet neither fine is superior).
4. Entity fine against a sanction in person, where both deter (Article R6(4)). Exact conditions for every chooser
   (`EntityCase.personal_prefers_iff`, `EntityCase.entity_prefers_iff`), and the split between them
   (`EntityCase.split`, model `entity_split_model`).
5. Penal labour against a sanction of equal deterrent cost (Constitution, Article 15(2); Article R4): the sanction
   whose yield to others is larger is superior, exactly (`YieldCase.prefers_iff`, `YieldCase.superior_iff`).
6. Solicitation as its own offence (Article R12(3); clean, utilitarian): the threshold of harm above which
   sanctioning an unaccepted solicitation pays (`solicitation_pays_iff`), at least the thresholds for preparation and
   for agreements where the solicitor is no more decided (`solicitation_threshold_ge`), and never reached where the
   sanctions for agreements, preparation and participation already deter every solicitor who would go on
   (`solicitation_idle_of_covered`).
-/
import Lex.BurdensFunds
import Lex.ForceDefence
import Lex.CriminalGeneral

open Finset Filter

namespace Lex.CriminalGaps

/-! ## 0. Two small tools -/

section Tools

variable {W : World} {C : Contract W}

/-- **A two-law menu.** Where the feasible laws are exactly `l` and `l'`, `l` is justified when `l'` is not superior
to it. -/
theorem justified_of_pair {l l' : C.Law} (hmenu : C.feasible = {l, l'}) (h : ¬ C.Superior l' l) :
    C.Justified l := by
  refine ⟨by rw [hmenu]; exact Set.mem_insert _ _, fun l'' hl'' => ?_⟩
  rw [hmenu] at hl''
  rcases hl'' with rfl | rfl
  · exact Contract.superior_irrefl _
  · exact h

/-- **Two positions of equal weight, exactly (clean).** Every chooser weakly prefers the pair `(a, b)` to the pair
`(a', b')` exactly when the total is no lower and the worse-off position is no lower. -/
theorem pair_iff {a b a' b' : ℝ} :
    (∀ φ, Chooser φ → φ a' + φ b' ≤ φ a + φ b) ↔ a' + b' ≤ a + b ∧ min a' b' ≤ min a b := by
  constructor
  · intro h
    refine ⟨by simpa using h id chooser_id, ?_⟩
    by_contra hn
    push Not at hn
    set m := min a' b'
    have h1 := h (fun x => min x m) (chooser_min m)
    have e1 : min a' m = m := min_eq_right (min_le_left _ _)
    have e2 : min b' m = m := min_eq_right (min_le_right _ _)
    simp only [e1, e2] at h1
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab] at hn
      have : min a m = a := min_eq_left hn.le
      have : min b m ≤ m := min_le_right _ _
      linarith
    · rw [min_eq_right hab] at hn
      have : min b m = b := min_eq_left hn.le
      have : min a m ≤ m := min_le_right _ _
      linarith
  · rintro ⟨hs, hm⟩ φ hφ
    exact BurdensFunds.FundCase.pair_le hφ hm hs

end Tools

/-! ## 1. Exceptions with deep losses: exact verdicts (Articles R19(4), R25(2), R28(4); Const. Art. 32) -/

section Exception

variable {W : World} {C : Contract W}

/-- **Losses strictly deep.** Moving from the rule `lR` to the standard `lS`, every being that loses falls strictly
below `lo` (a death, a pretextual incapacitation, a wrongful killing). With `Contract.Banded` this says the band's
lower edge is never reached by a loss from below. -/
def DeepLoss (C : Contract W) (lS lR : C.Law) (lo : ℝ) : Prop :=
  ∀ s b, C.welfare lS s b < C.welfare lR s b → C.welfare lS s b < lo

/-- Every being that gains from the standard starts, under the rule, at `lo` or above (the gain half of
`Contract.Banded`). -/
def GainsFrom (C : Contract W) (lS lR : C.Law) (lo : ℝ) : Prop :=
  ∀ s b, C.welfare lR s b < C.welfare lS s b → lo ≤ C.welfare lR s b

theorem gainsFrom_of_banded {lS lR : C.Law} {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi) :
    GainsFrom C lS lR lo :=
  fun s b h => ((hB s b).2 h).1

/-- The cautious chooser `min (·, lo)` strictly prefers the rule: it counts every deep loss and no gain. -/
theorem rule_delta_pos {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo : ℝ} (hg : GainsFrom C lS lR lo) (hd : DeepLoss C lS lR lo)
    (hA : 0 < A) : 0 < Contract.delta C G (fun x => min x lo) lR lS := by
  unfold Contract.delta
  have hterm : ∀ s b, 0 ≤ C.prob s * C.chance b *
      (min (C.welfare lR s b) lo - min (C.welfare lS s b) lo) := by
    intro s b
    refine mul_nonneg (Contract.weight_pos s b).le (sub_nonneg.2 ?_)
    rcases lt_trichotomy (C.welfare lS s b) (C.welfare lR s b) with h | h | h
    · exact min_le_min_right _ h.le
    · rw [h]
    · have := hg s b h
      rw [min_eq_right this, min_eq_right (this.trans h.le)]
  obtain ⟨s₀, hs₀⟩ := Contract.exists_bad (C := C) hE.official
  have hneg := hE.bad_net s₀ hs₀
  have hex : ∃ b ∈ G, C.welfare lS s₀ b < C.welfare lR s₀ b := by
    by_contra hn
    push Not at hn
    have : 0 ≤ ∑ b ∈ G, C.chance b * (C.welfare lS s₀ b - C.welfare lR s₀ b) :=
      sum_nonneg fun b hb => mul_nonneg (C.chance_pos b).le (sub_nonneg.2 (hn b hb))
    linarith
  obtain ⟨b₀, hb₀, hlt⟩ := hex
  refine sum_pos' (fun s _ => sum_nonneg fun b _ => hterm s b) ⟨s₀, C.mem_states s₀, ?_⟩
  refine sum_pos' (fun b _ => hterm s₀ b) ⟨b₀, hb₀, ?_⟩
  refine mul_pos (Contract.weight_pos s₀ b₀) (sub_pos.2 ?_)
  have h1 := hd s₀ b₀ hlt
  show min (C.welfare lS s₀ b₀) lo < min (C.welfare lR s₀ b₀) lo
  rw [min_eq_left h1.le]
  exact lt_min hlt h1

/-- **The rule "never" is never rejected for the standard, whatever the chance of being bad** (every contract). Where
the standard's losses are strictly deep and its gains start from the band (`GainsFrom`), and its abuse costs something
(`A > 0`), the standard is not superior to the rule: the cautious chooser `min (·, lo)` strictly prefers the rule,
since by G2 the official is bad in some state. -/
theorem rule_never_rejected {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo : ℝ} (hg : GainsFrom C lS lR lo) (hd : DeepLoss C lS lR lo)
    (hA : 0 < A) : ¬ C.Superior lS lR :=
  Contract.not_superior_of_delta G (fun s b hb => (hE.outside s b hb).symm) (chooser_min lo)
    (rule_delta_pos hE hg hd hA)

/-- **Every chooser weakly prefers the rule exactly when the expected abuse is at least the expected honest gain**
(every contract, deep losses). -/
theorem rule_prefers_iff {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi) :
    C.Prefers lR lS ↔ Contract.honestTotal C o hon ≤ Contract.pBad C o * A := by
  constructor
  · intro hp
    obtain ⟨T, h1, h2⟩ := ((hp.apply id chooser_id).and hE.netGain_eq).exists
    have := Contract.value_id_sub (C := C) lS lR T
    linarith
  · intro h
    exact Contract.prefers_of_banded hB hlh (hE.netGain_eq.mono fun T hT => by rw [hT]; linarith)

/-- **The rule is superior exactly when the expected abuse is at least the expected honest gain** (every contract;
losses strictly deep). At equality the utilitarian is indifferent and the cautious chooser decides. -/
theorem rule_superior_iff {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi)
    (hd : DeepLoss C lS lR lo) (hA : 0 < A) :
    C.Superior lR lS ↔ Contract.honestTotal C o hon ≤ Contract.pBad C o * A := by
  refine ⟨fun h => (rule_prefers_iff hE hB hlh).1 h.1, fun h => ⟨(rule_prefers_iff hE hB hlh).2 h, _,
    chooser_min lo, ?_⟩⟩
  have hpos := rule_delta_pos hE (gainsFrom_of_banded hB) hd hA
  exact (Contract.eventually_value_sub G (fun s b hb => (hE.outside s b hb).symm) _).mono fun T hT => by
    linarith

/-- **The standard is justified on the two-law menu exactly when the expected honest gain exceeds the expected
abuse** (every contract; losses strictly deep). -/
theorem standard_not_rejected_iff {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi)
    (hd : DeepLoss C lS lR lo) (hA : 0 < A) :
    ¬ C.Superior lR lS ↔ Contract.pBad C o * A < Contract.honestTotal C o hon := by
  rw [rule_superior_iff hE hB hlh hd hA, not_le]

/-- **Below the bound the expected honest gain exceeds the expected abuse (clean, with G2).** If the honest use brings
at least `h > 0` in every state in which the official is good, and its chance of being bad, as a share of the total
weight, is below `h / (h + A)`, then `pBad · A < honestTotal`. -/
theorem abuse_lt_honest_below_bound {o : W.Being} (ho : W.actor o) {hon : C.State → ℝ} {h A : ℝ}
    (hh : ∀ s, ¬ C.bad s o → h ≤ hon s) (h0 : 0 < h) (hA : 0 < A)
    (hp : Contract.pBad C o / Contract.mass C < h / (h + A)) :
    Contract.pBad C o * A < Contract.honestTotal C o hon := by
  have hM := Contract.mass_pos_of_actor (C := C) ho
  have h1 := ForceDefence.honestTotal_ge (C := C) hh
  rw [div_lt_div_iff₀ hM (by linarith)] at hp
  nlinarith

/-- **Below the bound the standard is not rejected for the rule** (every contract; no deep losses needed). Where the
honest use brings at least `h > 0` in each state in which the official is good and its chance of being bad is below
`h / (h + A)`, the utilitarian strictly prefers the standard. -/
theorem standard_not_rejected_below_bound {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {h : ℝ} (hh : ∀ s, ¬ C.bad s o → h ≤ hon s)
    (h0 : 0 < h) (hA : 0 < A) (hp : Contract.pBad C o / Contract.mass C < h / (h + A)) : ¬ C.Superior lR lS := by
  have hlt := abuse_lt_honest_below_bound hE.official hh h0 hA hp
  refine Contract.not_superior_of_lt chooser_id (hE.netGain_eq.mono fun T hT => ?_)
  have := Contract.value_id_sub (C := C) lS lR T
  linarith

/-- **Below the bound both laws are justified on the two-law menu** (every contract; deep losses): the choosers split,
the utilitarian for the standard, the cautious chooser for the rule. -/
theorem both_justified_below_bound {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) (hmenu : C.feasible = {lS, lR}) {lo : ℝ}
    (hg : GainsFrom C lS lR lo) (hd : DeepLoss C lS lR lo) {h : ℝ} (hh : ∀ s, ¬ C.bad s o → h ≤ hon s)
    (h0 : 0 < h) (hA : 0 < A) (hp : Contract.pBad C o / Contract.mass C < h / (h + A)) :
    C.Justified lS ∧ C.Justified lR := by
  refine ⟨justified_of_pair hmenu (standard_not_rejected_below_bound hE hh h0 hA hp),
    justified_of_pair (l' := lS) ?_ (rule_never_rejected hE hg hd hA)⟩
  rw [hmenu, Set.pair_comm]

/-- If the honest use brings exactly `c` in each state in which the official is good, its total is the good states'
weight times `c`. -/
theorem honestTotal_const {o : W.Being} {hon : C.State → ℝ} {c : ℝ} (hc : ∀ s, ¬ C.bad s o → hon s = c) :
    Contract.honestTotal C o hon = (Contract.mass C - Contract.pBad C o) * c :=
  le_antisymm (Contract.honestTotal_le fun s hs => (hc s hs).le)
    (ForceDefence.honestTotal_ge fun s hs => (hc s hs).ge)

/-! ### Readings for the articles -/

/-- **Incapacitation only on announced criteria is never rejected for designation after the act** (Chapter 4,
Article R19(4); Constitution, Article 32; every contract). Read `Contract.Exception C lDes lAnn o G A hon` as in
`StandardsBurdens.announced_incapacitation_superior`: a bad designator incapacitates for malice. Where the wrongful
incapacitations are strictly deep losses and every being that gains from designation (a would-be victim spared) starts
from the band, announced criteria are justified against designation at every chance of being bad, below the abuse
bound included. -/
theorem announced_never_rejected {lDes lAnn : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lDes lAnn o G A hon) {lo : ℝ} (hg : GainsFrom C lDes lAnn lo)
    (hd : DeepLoss C lDes lAnn lo) (hA : 0 < A) : ¬ C.Superior lDes lAnn :=
  rule_never_rejected hE hg hd hA

/-- **Announced criteria are superior exactly when the expected abuse is at least the expected gain of accurate
designation** (Article R19(4); Const. Art. 32; every contract, deep losses). -/
theorem announced_superior_iff {lDes lAnn : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lDes lAnn o G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lDes lAnn lo hi) (hlh : lo < hi) (hd : DeepLoss C lDes lAnn lo) (hA : 0 < A) :
    C.Superior lAnn lDes ↔ Contract.honestTotal C o hon ≤ Contract.pBad C o * A :=
  rule_superior_iff hE hB hlh hd hA

/-- **Below the bound designation after the act is not rejected either** (Article R19(4); Const. Art. 32; every
contract): where an honest designator gains at least `h` per good state and its chance of being bad is below
`h / (h + A)`, the utilitarian strictly prefers designation. With `announced_never_rejected`, both are justified on the
two-law menu (`both_justified_below_bound`): announced criteria remain among the justified laws, and choosing them is a
choice among justified laws. -/
theorem designation_not_rejected_below_bound {lDes lAnn : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lDes lAnn o G A hon) {h : ℝ}
    (hh : ∀ s, ¬ C.bad s o → h ≤ hon s) (h0 : 0 < h) (hA : 0 < A)
    (hp : Contract.pBad C o / Contract.mass C < h / (h + A)) : ¬ C.Superior lAnn lDes :=
  standard_not_rejected_below_bound hE hh h0 hA hp

/-- **The bar on lethal defence of property is never rejected for lethal force** (Chapter 4, Article R25(2); every
contract). Read `Contract.Exception C lL lM o G A hon` as in `ForceDefence.lethal_property_rule_superior`. Where a
pretextual killing is a strictly deep loss, the owners that lethal force spares start from the band, and abuse costs
something, the bar is justified at every chance of being bad and whatever the deterrence. Model PF
(`ForceDefence.Models.deterred_lethal_model`) has no abuse (`A = 0`), which is why the bar fails there. -/
theorem property_bar_never_rejected {lL lM : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lL lM o G A hon) {lo : ℝ} (hg : GainsFrom C lL lM lo)
    (hd : DeepLoss C lL lM lo) (hA : 0 < A) : ¬ C.Superior lL lM :=
  rule_never_rejected hE hg hd hA

/-- **The bar on lethal defence of property is superior exactly on a condition on the share of thefts deterred**
(Article R25(2); every contract, deep losses). In each state in which the defender is good, lethal force deters the
share `δ` of thefts of goods worth `v` and costs `k` in the deaths of the undeterred (`hon s = δ v - k`). With `M` the
total weight and `p` the defender's chance of being bad, the bar is superior exactly when
`δ · (M - p) · v ≤ p · A + (M - p) · k`. Otherwise lethal force is justified too (`standard_not_rejected_iff`). -/
theorem property_bar_superior_iff_share {lL lM : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lL lM o G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lL lM lo hi) (hlh : lo < hi) (hd : DeepLoss C lL lM lo) (hA : 0 < A) {δ v k : ℝ}
    (hc : ∀ s, ¬ C.bad s o → hon s = δ * v - k) :
    C.Superior lM lL ↔ δ * ((Contract.mass C - Contract.pBad C o) * v) ≤
      Contract.pBad C o * A + (Contract.mass C - Contract.pBad C o) * k := by
  rw [rule_superior_iff hE hB hlh hd hA, honestTotal_const hc]
  constructor <;> intro h <;> nlinarith

/-- **The ban on incidental harm in defence is never rejected for the Hand rule** (Chapter 4, Article R28(4), outside
armed conflict; every contract). Read `Contract.Exception C lS lR o G A hon` as in
`ForceDefence.incidental_defence_ban_not_superior`, without the bound `A ≤ h`. Where the harms a pretextual or
unreviewed use does are strictly deep losses and the beings the defence spares start from the band, the ban is
justified at every chance of being bad. -/
theorem incidental_ban_never_rejected {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {lo : ℝ} (hg : GainsFrom C lS lR lo)
    (hd : DeepLoss C lS lR lo) (hA : 0 < A) : ¬ C.Superior lS lR :=
  rule_never_rejected hE hg hd hA

/-- **The Hand rule is not rejected below the bound, whatever the abuse** (Article R28(4); every contract; no G3 and
no bound `A ≤ h` needed). Where the honest use brings at least `h > 0` per good state and the defender's chance of
being bad is below `h / (h + A)`, the ban is not superior. Where `A > h` that bound is below one half
(`Contract.bound_lt_half_iff`), so under G3 both regions occur: below it both laws are justified
(`both_justified_below_bound`), above it, with deep losses, the ban is superior (`rule_superior_iff`). -/
theorem hand_not_rejected_below_bound {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {h : ℝ}
    (hh : ∀ s, ¬ C.bad s o → h ≤ hon s) (h0 : 0 < h) (hA : 0 < A)
    (hp : Contract.pBad C o / Contract.mass C < h / (h + A)) : ¬ C.Superior lR lS :=
  standard_not_rejected_below_bound hE hh h0 hA hp

end Exception

/-! ### A model below the bound -/

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-- Model BB: person 0 holds the exception. In the state `(0, ·)` it is bad: under the standard (`true`) it harms
person 1 on a pretext (1 falls from 2 to −1); under the rule nothing happens. In the states `(1, ·)` and `(2, ·)` it is
good and person `j` (bad) would harm person `j + 1`: the standard prevents it; under the rule the victim falls from 2
to 0. -/
noncomputable def wBB (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if s.1 = 0 then (if l ∧ b = 1 then -1 else 2) else (if l then 2 else (if b = s.1 + 1 then 0 else 2))

/-- The honest use in model BB: 2 in each state in which person 0 is good. -/
noncomputable def honBB (s : Fin 3 × Unit) : ℝ := if s.1 = 0 then 0 else 2

/-- **Below the bound both laws are justified (model BB; G3).** The exception premise holds with abuse 3 and an honest
gain of 2 per good state (so `A > h`, the case Article R28(4) left open); the losses are strictly deep (band `0, 2`);
the official's chance of being bad, one third, is below the bound `2 / (2 + 3)`. The utilitarian strictly prefers the
standard, the chooser `min (·, 0)` the rule, and both laws are justified. -/
theorem below_bound_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lR : C.Law) (G : Finset (Fin 3)) (hon : C.State → ℝ),
      BadMinority C ∧ Contract.Exception C lS lR 0 G 3 hon ∧ Contract.Banded C lS lR 0 2 ∧ DeepLoss C lS lR 0 ∧
        (∀ s, ¬ C.bad s 0 → 2 ≤ hon s) ∧ Contract.pBad C 0 / Contract.mass C < 2 / (2 + 3) ∧
        (∀ T, C.value T id lR < C.value T id lS) ∧
        (∀ T, C.value T (fun x => min x 0) lS < C.value T (fun x => min x 0) lR) ∧
        C.Justified lS ∧ C.Justified lR := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wBB (fun _ _ _ => ()) (fun _ _ => True)
  have hE : Contract.Exception C true false 0 univ 3 honBB := by
    refine ⟨trivial, fun s b hb => absurd (Finset.mem_univ b) hb, fun s hs => ?_, fun s hs => ?_⟩
    · have h0 : s.1 = 0 := hs.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wBB true s b - wBB false s b) = -3
      norm_num [Fin.sum_univ_three, wBB, h0]
    · have h0 : s.1 ≠ 0 := fun h => hs h.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wBB true s b - wBB false s b) = honBB s
      rcases s with ⟨j, u⟩
      fin_cases j
      · exact absurd rfl h0
      · norm_num [Fin.sum_univ_three, wBB, honBB]
      · norm_num [Fin.sum_univ_three, wBB, honBB]
  have hB : Contract.Banded C true false 0 2 := by
    intro s b
    show (wBB true s b < wBB false s b → wBB true s b ≤ 0 ∧ wBB false s b ≤ 2) ∧
      (wBB false s b < wBB true s b → 0 ≤ wBB false s b ∧ 2 ≤ wBB true s b)
    rcases s with ⟨j, z⟩
    fin_cases j <;> fin_cases b <;> norm_num [wBB]
  have hD : DeepLoss C true false 0 := by
    intro s b
    show wBB true s b < wBB false s b → wBB true s b < 0
    rcases s with ⟨j, z⟩
    fin_cases j <;> fin_cases b <;> norm_num [wBB]
  have hh : ∀ s, ¬ C.bad s 0 → 2 ≤ honBB s := by
    intro s hs
    have h0 : s.1 ≠ 0 := fun h => hs h.symm
    simp [honBB, h0]
  have e2 : Contract.pBad C 0 = 1 := by
    rw [Contract.pBad, Finset.sum_filter]
    simp [C, Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.badJ]
  have e3 : Contract.mass C = 3 := by
    change ∑ _s : Fin 3 × Unit, (1 : ℝ) = 3
    simp
  have hp : Contract.pBad C 0 / Contract.mass C < 2 / (2 + 3) := by rw [e2, e3]; norm_num
  have hU : ∀ T, C.value T id false < C.value T id true := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num [wBB]
  have hM : ∀ T, C.value T (fun x => min x 0) true < C.value T (fun x => min x 0) false := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num [wBB]
  have hmenu : C.feasible = {true, false} := by
    ext l; cases l <;> simp [C]
  obtain ⟨j1, j2⟩ := both_justified_below_bound hE hmenu (gainsFrom_of_banded hB) hD hh (by norm_num)
    (by norm_num) hp
  exact ⟨C, true, false, univ, honBB, mk3_badMinority _ _ _, hE, hB, hD, hh, hp, hU, hM, j1, j2⟩

end Models

/-! ## 2. Never convicting with a fine paid to the victim (Article R2) -/

section FineDeterSec

variable {W : World}

open Classical in
/-- **A deterring rule whose sanction is a fine that may reach the victim** (premise; Chapter 4, Article R2 with
Article R4). As `Criminal.DeterCase`, except that the sanction is a fine `fine` and the victim may receive something
under the rule (`receipt r s ≥ 0`: the fine paid to it on a conviction for the crime, or any other compensation) and
nothing under the rule that never convicts. The fine on a conviction of the innocent may be lost to everyone (it
reaches no being in this premise), which only makes convicting look worse. Only the offender and the victim are
affected by the rule. -/
structure FineDeter (C : Contract W) (R : Type) where
  offender : W.Being
  victim : W.Being
  ne : offender ≠ victim
  law : R → C.Law
  law_feasible : ∀ r, law r ∈ C.feasible
  never : R
  wA : ℝ
  wV : ℝ
  fine : ℝ
  harm : ℝ
  fine_pos : 0 < fine
  harm_pos : 0 < harm
  commits : R → C.State → Prop
  convicted : R → C.State → Prop
  never_convicts : ∀ s, ¬ convicted never s
  receipt : R → C.State → ℝ
  receipt_nonneg : ∀ r s, 0 ≤ receipt r s
  receipt_never : ∀ s, receipt never s = 0
  welfare_offender : ∀ r s, C.welfare (law r) s offender = wA - if convicted r s then fine else 0
  welfare_victim : ∀ r s, C.welfare (law r) s victim = wV - (if commits r s then harm else 0) + receipt r s
  welfare_other : ∀ r s b, b ≠ offender → b ≠ victim → C.welfare (law r) s b = C.welfare (law never) s b

namespace FineDeter

variable {C : Contract W} {R : Type} (D : FineDeter C R)

open Classical in
/-- The chance that the rule `r` convicts (the guilty or the innocent). -/
noncomputable def pConv (r : R) : ℝ := ∑ s ∈ C.states, if D.convicted r s then C.prob s else 0

open Classical in
/-- The chance that the rule `r` prevents the crime. -/
noncomputable def pPrev (r : R) : ℝ :=
  ∑ s ∈ C.states, if D.commits D.never s ∧ ¬ D.commits r s then C.prob s else 0

/-- Premise (a) of Article R2: the rule creates no crime. -/
def Deters (r : R) : Prop := ∀ s, D.commits r s → D.commits D.never s

/-- Premise (b) of Article R2, with the fine as the sanction. -/
structure HarmSevere : Prop where
  start : D.wV ≤ D.wA
  finish : D.wV - D.harm ≤ D.wA - D.fine

/-- Premise (c) of Article R2, with the fine as the sanction. -/
def Pays (r : R) : Prop :=
  C.chance D.offender * D.fine * D.pConv r < C.chance D.victim * D.harm * D.pPrev r

theorem pConv_nonneg (r : R) : 0 ≤ D.pConv r :=
  sum_nonneg fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]

theorem pPrev_nonneg (r : R) : 0 ≤ D.pPrev r :=
  sum_nonneg fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]

open Classical in
theorem outside (r : R) : ∀ s b, b ∉ ({D.offender, D.victim} : Finset W.Being) →
    C.welfare (D.law r) s b = C.welfare (D.law D.never) s b := by
  intro s b hb
  simp only [mem_insert, mem_singleton, not_or] at hb
  exact D.welfare_other r s b hb.1 hb.2

open Classical in
/-- **What a deterring rule is worth at least**, to any chooser: the value of the prevented harm, weighted by the
chance of being the victim, less the value of the fine, weighted by the chance of being the offender. What reaches the
victim only adds to it. -/
theorem delta_ge {φ : ℝ → ℝ} (hφ : Chooser φ) {r : R} (hd : D.Deters r) :
    C.chance D.victim * (φ D.wV - φ (D.wV - D.harm)) * D.pPrev r -
      C.chance D.offender * (φ D.wA - φ (D.wA - D.fine)) * D.pConv r ≤
    Contract.delta C {D.offender, D.victim} φ (D.law r) (D.law D.never) := by
  unfold Contract.delta pPrev pConv
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [sum_pair D.ne, D.welfare_offender, D.welfare_offender, D.welfare_victim, D.welfare_victim,
    D.receipt_never, ite_eq_right_iff.2 (fun h => absurd h (D.never_convicts s)), add_zero, sub_zero]
  have hχO := C.chance_pos D.offender
  have hχV := C.chance_pos D.victim
  have hp := C.prob_pos s
  have hrec := hφ.1 (show D.wV - (if D.commits r s then D.harm else 0) ≤
    D.wV - (if D.commits r s then D.harm else 0) + D.receipt r s by linarith [D.receipt_nonneg r s])
  set X := φ (D.wV - (if D.commits r s then D.harm else 0) + D.receipt r s)
  have hLV : φ (D.wV - D.harm) ≤ φ D.wV := hφ.1 (by linarith [D.harm_pos])
  by_cases hv : D.convicted r s <;> by_cases h1 : D.commits r s <;> by_cases h0 : D.commits D.never s
  all_goals first
    | exact absurd (hd s h1) h0
    | (simp only [hv, h1, h0, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true, and_false,
        sub_zero] at hrec ⊢
       nlinarith [mul_pos hp hχV, mul_pos hp hχO])

/-- **Never convicting is rejected where the sanction is a fine that may reach the victim** (Article R2; every chooser
weakly, the utilitarian strictly). Under premises (a)–(c) of Article R2, with the fine as the sanction, the convicting
rule is superior to never convicting, whatever reaches the victim: a fine paid to the victim only strengthens the
verdict of `Criminal.DeterCase.superior`. -/
theorem superior {r : R} (hd : D.Deters r) (hs : D.HarmSevere) (hp : D.Pays r) :
    C.Superior (D.law r) (D.law D.never) := by
  have hC0 := D.pConv_nonneg r
  have hP0 := D.pPrev_nonneg r
  have hχA := C.chance_pos D.offender
  have hχV := C.chance_pos D.victim
  have hh := D.harm_pos
  unfold Pays at hp
  refine Contract.superior_of_delta _ (D.outside r) (fun φ hφ => ?_) ?_
  · have e := D.delta_ge hφ hd
    have hch := DueProcess.chord_le hφ D.harm_pos D.fine_pos hs.finish hs.start
    have hLV : 0 ≤ φ D.wV - φ (D.wV - D.harm) := sub_nonneg.2 (hφ.1 (by linarith))
    have h1 := mul_le_mul_of_nonneg_left hch (mul_nonneg hχA.le hC0)
    have h2 := mul_nonneg hLV (sub_nonneg.2 hp.le)
    have h3 : 0 ≤ D.harm * (C.chance D.victim * (φ D.wV - φ (D.wV - D.harm)) * D.pPrev r -
        C.chance D.offender * (φ D.wA - φ (D.wA - D.fine)) * D.pConv r) := by
      nlinarith
    have h4 := (mul_nonneg_iff_of_pos_left hh).1 h3
    linarith
  · have e := D.delta_ge chooser_id hd
    simp only [id, sub_sub_cancel] at e
    linarith

/-- **Never convicting is then not justified** (every chooser). -/
theorem never_not_justified {r : R} (hd : D.Deters r) (hs : D.HarmSevere) (hp : D.Pays r) :
    ¬ C.Justified (D.law D.never) :=
  fun h => h.2 _ (D.law_feasible r) (D.superior hd hs hp)

end FineDeter

end FineDeterSec

/-! ## 3. The fine with a victims' fund and many payers (Article R4(6)–(7)) -/

section FundNSec

variable {W : World}

open Classical in
/-- **The fine with a full-compensation fund and a top-up shared by many payers** (premise; Chapter 4, Article
R4(6)–(7)). As `BurdensFunds.FundCase`, but the payer of general revenue is any finite set `payers`, the payer `j`
bearing the share `share j` of the top-up (shares nonnegative, summing to one), every payer of the offender's
standing. Under the fine `F` the crime is committed in the states `commits F s` and the offender convicted in the
states `convicted F s`; both may vary with the fine and by state, and a conviction need not be for a committed crime.
The fund pays the victim the harm where the crime is committed and receives the fine on every conviction; the payers
fund the difference in their shares. The victim, made whole, and every other being are not affected by the fine. -/
structure FundN (C : Contract W) where
  offender : W.Being
  payers : Finset W.Being
  off_not_mem : offender ∉ payers
  fines : Set ℝ
  law : ℝ → C.Law
  law_feasible : ∀ F ∈ fines, law F ∈ C.feasible
  wO : ℝ
  wP : W.Being → ℝ
  share : W.Being → ℝ
  share_nonneg : ∀ j ∈ payers, 0 ≤ share j
  share_sum : ∑ j ∈ payers, share j = 1
  harm : ℝ
  harm_pos : 0 < harm
  commits : ℝ → C.State → Prop
  convicted : ℝ → C.State → Prop
  chance_eq : ∀ j ∈ payers, C.chance j = C.chance offender
  wel_off : ∀ F ∈ fines, ∀ s, C.welfare (law F) s offender = wO - if convicted F s then F else 0
  wel_pay : ∀ F ∈ fines, ∀ s, ∀ j ∈ payers, C.welfare (law F) s j =
    wP j - share j * ((if commits F s then harm else 0) - if convicted F s then F else 0)
  wel_other : ∀ F ∈ fines, ∀ F' ∈ fines, ∀ s b, b ≠ offender → b ∉ payers →
    C.welfare (law F) s b = C.welfare (law F') s b

namespace FundN

variable {C : Contract W} (P : FundN C)

open Classical in
/-- The offender's welfare under the fine `F`. -/
noncomputable def off (F : ℝ) (s : C.State) : ℝ := P.wO - if P.convicted F s then F else 0

open Classical in
/-- The payer `j`'s welfare under the fine `F`. -/
noncomputable def pay (F : ℝ) (s : C.State) (j : W.Being) : ℝ :=
  P.wP j - P.share j * ((if P.commits F s then P.harm else 0) - if P.convicted F s then F else 0)

theorem share_le_one {j : W.Being} (hj : j ∈ P.payers) : P.share j ≤ 1 := by
  rw [← P.share_sum]
  exact single_le_sum (f := P.share) (fun i hi => P.share_nonneg i hi) hj

open Classical in
theorem outside {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) : ∀ s b,
    b ∉ insert P.offender P.payers → C.welfare (P.law F') s b = C.welfare (P.law F) s b := by
  intro s b hb
  rw [mem_insert, not_or] at hb
  exact P.wel_other _ hF' _ hF s b hb.1 hb.2

open Classical in
/-- **What raising the fine from `F` to `F'` is worth** (every chooser): the offender's and the payers' changes of
value, state by state. -/
theorem delta_eq {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) (φ : ℝ → ℝ) :
    Contract.delta C (insert P.offender P.payers) φ (P.law F') (P.law F) = C.chance P.offender *
      ∑ s ∈ C.states, C.prob s * ((φ (P.off F' s) - φ (P.off F s)) +
        ∑ j ∈ P.payers, (φ (P.pay F' s j) - φ (P.pay F s j))) := by
  unfold Contract.delta
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_insert P.off_not_mem, P.wel_off _ hF', P.wel_off _ hF]
  have : ∑ j ∈ P.payers, C.prob s * C.chance j * (φ (C.welfare (P.law F') s j) - φ (C.welfare (P.law F) s j)) =
      C.prob s * C.chance P.offender * ∑ j ∈ P.payers, (φ (P.pay F' s j) - φ (P.pay F s j)) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [P.chance_eq j hj, P.wel_pay _ hF' s j hj, P.wel_pay _ hF s j hj]
    rfl
  rw [this]
  simp only [off]
  ring

/-- **The raise is no worse in the state `s`**: either nobody among the offender and the payers is worse off, or the
raise is a transfer `d ≥ 0` from the offender to the payers in their shares, every payer starting no better off than
the offender ends. -/
def StateOK (F' F : ℝ) (s : C.State) : Prop :=
  (P.off F s ≤ P.off F' s ∧ ∀ j ∈ P.payers, P.pay F s j ≤ P.pay F' s j) ∨
  (∃ d, 0 ≤ d ∧ P.off F' s = P.off F s - d ∧ (∀ j ∈ P.payers, P.pay F' s j = P.pay F s j + P.share j * d) ∧
    ∀ j ∈ P.payers, P.pay F s j ≤ P.off F' s)

/-- **State by state, a no-worse raise is weakly better for every chooser** (Pigou–Dalton with many receivers). -/
theorem state_le {φ : ℝ → ℝ} (hφ : Chooser φ) {F F' : ℝ} {s : C.State} (h : P.StateOK F' F s) :
    0 ≤ (φ (P.off F' s) - φ (P.off F s)) + ∑ j ∈ P.payers, (φ (P.pay F' s j) - φ (P.pay F s j)) := by
  rcases h with ⟨h1, h2⟩ | ⟨d, hd, e1, e2, hpoor⟩
  · exact add_nonneg (sub_nonneg.2 (hφ.1 h1)) (sum_nonneg fun j hj => sub_nonneg.2 (hφ.1 (h2 j hj)))
  · set y := P.off F s
    have key : ∀ j ∈ P.payers, (φ y - φ (y - d)) * (P.share j * d) ≤
        (φ (P.pay F s j + P.share j * d) - φ (P.pay F s j)) * d := by
      intro j hj
      have hθ := P.share_nonneg j hj
      have hθ1 := P.share_le_one hj
      have hx := hpoor j hj
      rw [e1] at hx
      refine Contract.gain_loss hφ (mul_nonneg hθ hd) hd hx ?_
      nlinarith
    have hsum := sum_le_sum key
    rw [← sum_mul, ← mul_sum, ← sum_mul, P.share_sum, one_mul] at hsum
    rw [e1]
    rw [sum_congr rfl fun j hj => by rw [e2 j hj]]
    rcases hd.eq_or_lt with h0 | hpos
    · subst h0
      simp
    · have : φ y - φ (y - d) ≤ ∑ j ∈ P.payers, (φ (P.pay F s j + P.share j * d) - φ (P.pay F s j)) := by
        rw [mul_comm (φ y - φ (y - d))] at hsum
        rw [mul_comm (∑ j ∈ P.payers, _)] at hsum
        exact le_of_mul_le_mul_left (by linarith) hpos
      linarith

/-- **A raise no worse in every state is weakly preferred by every chooser** (Article R4(6)–(7); any number of
payers, conduct varying by state, convictions of the innocent allowed). -/
theorem prefers_of_stateOK {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) (h : ∀ s, P.StateOK F' F s) :
    C.Prefers (P.law F') (P.law F) := by
  refine Contract.prefers_of_delta _ (P.outside hF hF') fun φ hφ => ?_
  rw [P.delta_eq hF hF']
  exact mul_nonneg (C.chance_pos _).le (sum_nonneg fun s _ =>
    mul_nonneg (C.prob_pos s).le (P.state_le hφ (h s)))

open Classical in
/-- **The utilitarian's gain from the raise is the expected harm it prevents** (any number of payers; the fines and
the convictions of the innocent are transfers). -/
theorem delta_id {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) :
    Contract.delta C (insert P.offender P.payers) id (P.law F') (P.law F) = C.chance P.offender *
      ∑ s ∈ C.states, C.prob s * ((if P.commits F s then P.harm else 0) - if P.commits F' s then P.harm else 0) := by
  rw [P.delta_eq hF hF']
  congr 1
  refine sum_congr rfl fun s _ => ?_
  congr 1
  simp only [id, off, pay]
  have : ∀ j ∈ P.payers, P.wP j - P.share j * ((if P.commits F' s then P.harm else 0) -
      if P.convicted F' s then F' else 0) - (P.wP j - P.share j * ((if P.commits F s then P.harm else 0) -
      if P.convicted F s then F else 0)) = P.share j * (((if P.commits F s then P.harm else 0) -
      if P.convicted F s then F else 0) - ((if P.commits F' s then P.harm else 0) -
      if P.convicted F' s then F' else 0)) := fun j _ => by ring
  rw [sum_congr rfl this, ← sum_mul, P.share_sum, one_mul]
  ring

open Classical in
/-- **The utilitarian strictly prefers the raise exactly when it prevents some crime** (deterrence monotone; any
number of payers; convictions of the innocent allowed). -/
theorem util_raise_pos_iff {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines)
    (hdet : ∀ s, P.commits F' s → P.commits F s) :
    0 < Contract.delta C (insert P.offender P.payers) id (P.law F') (P.law F) ↔
      ∃ s, P.commits F s ∧ ¬ P.commits F' s := by
  rw [P.delta_id hF hF']
  have hterm : ∀ s, 0 ≤ C.prob s * ((if P.commits F s then P.harm else 0) - if P.commits F' s then P.harm else 0) := by
    intro s
    refine mul_nonneg (C.prob_pos s).le ?_
    by_cases h1 : P.commits F' s
    · simp [h1, hdet s h1]
    · by_cases h2 : P.commits F s <;> simp [h1, h2, P.harm_pos.le]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have : ∑ s ∈ C.states, C.prob s * ((if P.commits F s then P.harm else 0) -
        if P.commits F' s then P.harm else 0) = 0 := by
      refine sum_eq_zero fun s _ => ?_
      by_cases h1 : P.commits F s
      · simp [h1, hn s h1]
      · have : ¬ P.commits F' s := fun h' => h1 (hdet s h')
        simp [h1, this]
    rw [this, mul_zero] at h
    exact lt_irrefl _ h
  · rintro ⟨s₀, h1, h2⟩
    refine mul_pos (C.chance_pos _) (sum_pos' (fun s _ => hterm s) ⟨s₀, C.mem_states s₀, ?_⟩)
    simp only [h1, h2, ↓reduceIte, sub_zero]
    exact mul_pos (C.prob_pos s₀) P.harm_pos

open Classical in
/-- **A raise that prevents crime is never rejected for the lower fine** (every contract; any number of payers;
convictions of the innocent allowed). -/
theorem lower_not_superior_of_deters {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines)
    (hdet : ∀ s, P.commits F' s → P.commits F s) (hs : ∃ s, P.commits F s ∧ ¬ P.commits F' s) :
    ¬ C.Superior (P.law F) (P.law F') :=
  Contract.not_superior_of_delta _ (P.outside hF hF') chooser_id ((P.util_raise_pos_iff hF hF' hdet).2 hs)

open Classical in
/-- **The raise is superior** (every chooser weakly, the utilitarian strictly; any number of payers, conduct varying
by state, convictions of the innocent allowed) where it is no worse in every state and prevents some crime. -/
theorem raise_superior_of_states {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines)
    (h : ∀ s, P.StateOK F' F s) (hdet : ∀ s, P.commits F' s → P.commits F s)
    (hs : ∃ s, P.commits F s ∧ ¬ P.commits F' s) : C.Superior (P.law F') (P.law F) :=
  ⟨P.prefers_of_stateOK hF hF' h, id, chooser_id,
    (Contract.eventually_value_sub _ (P.outside hF hF') id).mono fun _ hT => by
      linarith [(P.util_raise_pos_iff hF hF' hdet).2 hs]⟩

open Classical in
/-- **The raise with conduct fixed, sufficient, for any number of payers** (every chooser weakly; Article R4(6)). Where
neither conduct nor convictions respond to the fine, and in every state with a conviction each payer, before the
raise, is no better off than the offender after it, every chooser weakly prefers the raise. In a state that convicts an
innocent the payer's position is `wP j + share j · F` (no harm to fund), so wrongful convictions make the condition
harder to meet. -/
theorem raise_prefers_of_fixed {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) (hFF : F ≤ F')
    (hc : ∀ s, P.commits F' s ↔ P.commits F s) (hv : ∀ s, P.convicted F' s ↔ P.convicted F s)
    (hpoor : ∀ s, P.convicted F s → ∀ j ∈ P.payers, P.pay F s j ≤ P.wO - F') :
    C.Prefers (P.law F') (P.law F) := by
  refine P.prefers_of_stateOK hF hF' fun s => ?_
  by_cases h : P.convicted F s
  · refine Or.inr ⟨F' - F, by linarith, ?_, fun j _ => ?_, fun j hj => ?_⟩
    · simp only [off, (hv s).2 h, h, ↓reduceIte]; ring
    · simp only [pay, (hv s).2 h, h, hc s, ↓reduceIte]; ring
    · have := hpoor s h j hj
      simpa only [off, (hv s).2 h, ↓reduceIte] using this
  · have h' : ¬ P.convicted F' s := fun h' => h ((hv s).1 h')
    refine Or.inl ⟨by simp [off, h, h'], fun j _ => by simp [pay, h, h', hc s]⟩

open Classical in
/-- **The raise, conduct fixed, payers in equal positions: exactly** (every chooser; Chapter 4, Article R4(6) with
the top-up shared). Where neither conduct nor convictions respond to the fine, every conviction is for a committed
crime, some conviction happens, and every payer, after bearing its share of the gap the lower fine leaves, stands at
the same position `q` (`wP j - share j · (harm - F) = q`: equal payers with equal shares, `q = wP - (harm - F) / n`),
every chooser weakly prefers raising the fine from `F` to `F'` exactly when `q ≤ wO - F'`. The one-payer inequality
`wP - harm + F ≤ wO - F'` puts the whole gap on one payer: with `n` payers it is weaker than this condition, so it is
not a valid test (`one_payer_test_fails_model`). -/
theorem raise_prefers_iff_equal {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) (hFF : F < F')
    (hc : ∀ s, P.commits F' s ↔ P.commits F s) (hv : ∀ s, P.convicted F' s ↔ P.convicted F s)
    (hguilty : ∀ s, P.convicted F s → P.commits F s) (hsome : ∃ s, P.convicted F s) {q : ℝ}
    (hq : ∀ j ∈ P.payers, P.wP j - P.share j * (P.harm - F) = q) :
    C.Prefers (P.law F') (P.law F) ↔ q ≤ P.wO - F' := by
  have hpq : ∀ s, P.convicted F s → ∀ j ∈ P.payers, P.pay F s j = q := fun s h j hj => by
    rw [← hq j hj]; simp [pay, h, hguilty s h]
  constructor
  · intro hp
    by_contra hn
    push Not at hn
    have hpref := (BurdensFunds.prefers_iff_delta _ (P.outside hF hF')).1 hp _ (chooser_min q)
    rw [P.delta_eq hF hF'] at hpref
    have hterm : ∀ s, C.prob s * ((min (P.off F' s) q - min (P.off F s) q) +
        ∑ j ∈ P.payers, (min (P.pay F' s j) q - min (P.pay F s j) q)) ≤ 0 := by
      intro s
      refine mul_nonpos_of_nonneg_of_nonpos (C.prob_pos s).le ?_
      by_cases h : P.convicted F s
      · have hpay : ∀ j ∈ P.payers, min (P.pay F' s j) q - min (P.pay F s j) q = 0 := by
          intro j hj
          have e := hpq s h j hj
          have e' : P.pay F' s j = q + P.share j * (F' - F) := by
            rw [← e]; simp only [pay, (hv s).2 h, h, hc s, ↓reduceIte]; ring
          rw [e, e', min_self, min_eq_right (by nlinarith [P.share_nonneg j hj])]
          ring
        rw [sum_congr rfl hpay, sum_const_zero, add_zero]
        simp only [off, (hv s).2 h, h, ↓reduceIte]
        rw [min_eq_left hn.le]
        have : P.wO - F' ≤ min (P.wO - F) q := le_min (by linarith) hn.le
        linarith
      · have h' : ¬ P.convicted F' s := fun h' => h ((hv s).1 h')
        have e1 : P.off F' s = P.off F s := by simp [off, h, h']
        have e2 : ∀ j ∈ P.payers, P.pay F' s j = P.pay F s j := fun j _ => by simp [pay, h, h', hc s]
        rw [e1, sum_congr rfl fun j hj => by rw [e2 j hj]]
        simp
    obtain ⟨s₀, h₀⟩ := hsome
    have hlt : C.prob s₀ * ((min (P.off F' s₀) q - min (P.off F s₀) q) +
        ∑ j ∈ P.payers, (min (P.pay F' s₀ j) q - min (P.pay F s₀ j) q)) < 0 := by
      refine mul_neg_of_pos_of_neg (C.prob_pos s₀) ?_
      have hpay : ∀ j ∈ P.payers, min (P.pay F' s₀ j) q - min (P.pay F s₀ j) q = 0 := by
        intro j hj
        have e := hpq s₀ h₀ j hj
        have e' : P.pay F' s₀ j = q + P.share j * (F' - F) := by
          rw [← e]; simp only [pay, (hv s₀).2 h₀, h₀, hc s₀, ↓reduceIte]; ring
        rw [e, e', min_self, min_eq_right (by nlinarith [P.share_nonneg j hj])]
        ring
      rw [sum_congr rfl hpay, sum_const_zero, add_zero]
      simp only [off, (hv s₀).2 h₀, h₀, ↓reduceIte]
      rw [min_eq_left hn.le]
      have : P.wO - F' < min (P.wO - F) q := lt_min (by linarith) hn
      linarith
    have hsum : ∑ s ∈ C.states, C.prob s * ((min (P.off F' s) q - min (P.off F s) q) +
        ∑ j ∈ P.payers, (min (P.pay F' s j) q - min (P.pay F s j) q)) < 0 :=
      sum_neg' (fun s _ => hterm s) ⟨s₀, C.mem_states s₀, hlt⟩
    have := mul_neg_of_pos_of_neg (C.chance_pos P.offender) hsum
    linarith
  · intro h
    refine P.raise_prefers_of_fixed hF hF' hFF.le hc hv fun s hs j hj => ?_
    rw [hpq s hs j hj]
    exact h

end FundN

end FundNSec

/-! ## 4. Entity fine against a sanction in person, where both deter (Article R6(4)) -/

section EntitySec

variable {W : World}

open Classical in
/-- **Entity fine against a sanction in person, where both deter** (premise; Chapter 4, Article R6(4)). `lE` deters
the controller by an entity fine large enough on its own; `lP` by a sanction on the controller in person beside the
entity fine of Article R6(2). Both deter the self-interested controller, so they differ only in the states `active s`
in which the offence is still committed and punished (an impulsive controller, I2). There the controller bears the
same under both (equal deterrence at the margin), a member who did not decide bears `x ≥ 0` more under `lE` (its share
of the larger fine), and the recipient of the fine (the victims' fund, general revenue) receives `y ≥ 0` more. The
member and the recipient have equal standing; nobody else is affected. -/
structure EntityCase (C : Contract W) where
  member : W.Being
  recipient : W.Being
  ne : member ≠ recipient
  chance_eq : C.chance member = C.chance recipient
  lE : C.Law
  lP : C.Law
  active : C.State → Prop
  wm : ℝ
  wr : ℝ
  x : ℝ
  y : ℝ
  x_nonneg : 0 ≤ x
  y_nonneg : 0 ≤ y
  wel_mE : ∀ s, C.welfare lE s member = wm - if active s then x else 0
  wel_mP : ∀ s, C.welfare lP s member = wm
  wel_rE : ∀ s, C.welfare lE s recipient = wr + if active s then y else 0
  wel_rP : ∀ s, C.welfare lP s recipient = wr
  others : ∀ s b, b ≠ member → b ≠ recipient → C.welfare lE s b = C.welfare lP s b

namespace EntityCase

variable {C : Contract W} (E : EntityCase C)

open Classical in
/-- The weight of the states in which the offence is still committed and punished. -/
noncomputable def mass : ℝ := ∑ s ∈ C.states, if E.active s then C.prob s else 0

open Classical in
theorem outside : ∀ s b, b ∉ ({E.member, E.recipient} : Finset W.Being) →
    C.welfare E.lP s b = C.welfare E.lE s b := by
  intro s b hb
  simp only [mem_insert, mem_singleton, not_or] at hb
  exact (E.others s b hb.1 hb.2).symm

open Classical in
/-- The sanction in person against the entity fine, to any chooser: the weight of the active states times the
difference of the pair. -/
theorem delta_eq (φ : ℝ → ℝ) : Contract.delta C {E.member, E.recipient} φ E.lP E.lE =
    C.chance E.member * E.mass * ((φ E.wm + φ E.wr) - (φ (E.wm - E.x) + φ (E.wr + E.y))) := by
  unfold Contract.delta mass
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_pair E.ne, E.wel_mP, E.wel_mE, E.wel_rP, E.wel_rE, ← E.chance_eq]
  by_cases h : E.active s <;> simp only [h, ↓reduceIte, sub_zero, add_zero, mul_zero] <;> ring

open Classical in
open Classical in
theorem mass_pos (h : ∃ s, E.active s) : 0 < E.mass := by
  obtain ⟨s₀, h₀⟩ := h
  refine sum_pos' (fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]) ⟨s₀, C.mem_states s₀, ?_⟩
  simp [h₀, C.prob_pos s₀]

open Classical in
/-- **The sanction in person is weakly preferred by every chooser exactly when no more reaches the recipient than the
member loses, and the worse-off of member and recipient is no lower** (Article R6(4); every chooser), wherever the
offence is still punished with positive chance. -/
theorem personal_prefers_iff (hm : 0 < E.mass) :
    C.Prefers E.lP E.lE ↔ E.y ≤ E.x ∧ min (E.wm - E.x) (E.wr + E.y) ≤ min E.wm E.wr := by
  rw [BurdensFunds.prefers_iff_delta _ E.outside]
  have hk := mul_pos (C.chance_pos E.member) hm
  have h2 : (∀ φ, Chooser φ → 0 ≤ Contract.delta C {E.member, E.recipient} φ E.lP E.lE) ↔
      ∀ φ, Chooser φ → φ (E.wm - E.x) + φ (E.wr + E.y) ≤ φ E.wm + φ E.wr := by
    refine forall_congr' fun φ => imp_congr_right fun _ => ?_
    rw [E.delta_eq]
    constructor
    · intro h; nlinarith
    · intro h; exact mul_nonneg hk.le (by linarith)
  rw [h2, pair_iff]
  constructor
  · rintro ⟨h1, h3⟩; exact ⟨by linarith, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨by linarith, h3⟩

open Classical in
/-- **The entity fine is weakly preferred by every chooser exactly when the recipient receives all the member loses
and the worse-off of the two is no lower** (Article R6(4); every chooser). -/
theorem entity_prefers_iff (hm : 0 < E.mass) :
    C.Prefers E.lE E.lP ↔ E.x ≤ E.y ∧ min E.wm E.wr ≤ min (E.wm - E.x) (E.wr + E.y) := by
  rw [BurdensFunds.prefers_iff_delta _ fun s b hb => (E.outside s b hb).symm]
  have hk := mul_pos (C.chance_pos E.member) hm
  have h2 : (∀ φ, Chooser φ → 0 ≤ Contract.delta C {E.member, E.recipient} φ E.lE E.lP) ↔
      ∀ φ, Chooser φ → φ E.wm + φ E.wr ≤ φ (E.wm - E.x) + φ (E.wr + E.y) := by
    refine forall_congr' fun φ => imp_congr_right fun _ => ?_
    rw [Contract.delta_swap, E.delta_eq]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [h2, pair_iff]
  constructor
  · rintro ⟨h1, h3⟩; exact ⟨by linarith, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨by linarith, h3⟩

open Classical in
/-- **The sanction in person is superior where the larger entity fine is partly lost and falls on a member no better
off than the recipient** (every chooser weakly, the utilitarian strictly). -/
theorem personal_superior (hm : 0 < E.mass) (hlost : E.y < E.x) (hpoor : E.wm - E.x ≤ E.wr) :
    C.Superior E.lP E.lE := by
  refine ⟨(E.personal_prefers_iff hm).2 ⟨hlost.le, ?_⟩, id, chooser_id,
    (Contract.eventually_value_sub _ E.outside id).mono fun _ hT => ?_⟩
  · exact (min_le_left _ _).trans (le_min (by linarith [E.x_nonneg]) hpoor)
  · have := E.delta_eq id
    simp only [id] at this
    have hk := mul_pos (C.chance_pos E.member) hm
    nlinarith

/-- **The choosers split where the larger entity fine is partly lost but reaches a recipient poorer than the member
after its loss** (Article R6(4)): neither law is weakly preferred by every chooser, so on the two-law menu both are
justified and answering in person is a choice among justified laws. -/
theorem split (hm : 0 < E.mass) (hlost : E.y < E.x) (hy : 0 < E.y) (hrich : E.wr < E.wm - E.x) :
    ¬ C.Prefers E.lP E.lE ∧ ¬ C.Prefers E.lE E.lP := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨-, h2⟩ := (E.personal_prefers_iff hm).1 h
    have : E.wr < min (E.wm - E.x) (E.wr + E.y) := lt_min hrich (by linarith)
    have : min E.wm E.wr ≤ E.wr := min_le_right _ _
    linarith
  · obtain ⟨h1, -⟩ := (E.entity_prefers_iff hm).1 h
    linarith

open Classical in
/-- Where both laws deter every controller (no active state), they give every being the same welfare: neither is
superior. -/
theorem tie_of_full_deterrence (h : ∀ s, ¬ E.active s) : ¬ C.Superior E.lP E.lE ∧ ¬ C.Superior E.lE E.lP := by
  have heq : ∀ s b, C.welfare E.lP s b = C.welfare E.lE s b := by
    intro s b
    by_cases hb1 : b = E.member
    · subst hb1; rw [E.wel_mP, E.wel_mE, ite_eq_right_iff.2 (fun h' => absurd h' (h s)), sub_zero]
    · by_cases hb2 : b = E.recipient
      · subst hb2; rw [E.wel_rP, E.wel_rE, ite_eq_right_iff.2 (fun h' => absurd h' (h s)), add_zero]
      · exact (E.others s b hb1 hb2).symm
  exact ⟨Contract.not_superior_of_le fun s b => (heq s b).le, Contract.not_superior_of_le fun s b => (heq s b).ge⟩

end EntityCase

end EntitySec

/-! ## 5. Two sanctions of equal deterrent cost (Const. Art. 15(2); Article R4) -/

section YieldSec

variable {W : World}

open Classical in
/-- **Two sanctions of equal deterrent cost** (premise; Constitution, Article 15(2), Chapter 4, Article R4). Both cost
the offender the same, so under I1 conduct and convictions are the same, and every being but one is as well off under
both. They differ in what reaches the being `recipient` in the states `active s` (a conviction): `y1` under `l1`, `y2`
under `l2`: a fine paid to the victim or the fund yields what the offender pays; penal labour the worth of its product;
imprisonment nothing. -/
structure YieldCase (C : Contract W) where
  recipient : W.Being
  l1 : C.Law
  l2 : C.Law
  active : C.State → Prop
  some_active : ∃ s, active s
  wr : ℝ
  y1 : ℝ
  y2 : ℝ
  wel1 : ∀ s, C.welfare l1 s recipient = wr + if active s then y1 else 0
  wel2 : ∀ s, C.welfare l2 s recipient = wr + if active s then y2 else 0
  others : ∀ s b, b ≠ recipient → C.welfare l1 s b = C.welfare l2 s b

namespace YieldCase

variable {C : Contract W} (Y : YieldCase C)

open Classical in
theorem outside : ∀ s b, b ∉ ({Y.recipient} : Finset W.Being) → C.welfare Y.l1 s b = C.welfare Y.l2 s b :=
  fun s b hb => Y.others s b (by simpa using hb)

open Classical in
theorem delta_eq (φ : ℝ → ℝ) : Contract.delta C {Y.recipient} φ Y.l1 Y.l2 =
    C.chance Y.recipient * (∑ s ∈ C.states, if Y.active s then C.prob s else 0) *
      (φ (Y.wr + Y.y1) - φ (Y.wr + Y.y2)) := by
  unfold Contract.delta
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_singleton, Y.wel1, Y.wel2]
  by_cases h : Y.active s <;> simp only [h, ↓reduceIte, add_zero, sub_self, mul_zero] <;> ring

open Classical in
theorem mass_pos : 0 < ∑ s ∈ C.states, if Y.active s then C.prob s else 0 := by
  obtain ⟨s₀, h₀⟩ := Y.some_active
  refine sum_pos' (fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]) ⟨s₀, C.mem_states s₀, ?_⟩
  simp [h₀, C.prob_pos s₀]

/-- **Of two sanctions of equal deterrent cost, every chooser weakly prefers the one that yields others no less,
exactly** (Const. Art. 15(2); every chooser). -/
theorem prefers_iff : C.Prefers Y.l1 Y.l2 ↔ Y.y2 ≤ Y.y1 := by
  have hk := mul_pos (C.chance_pos Y.recipient) Y.mass_pos
  rw [BurdensFunds.prefers_iff_delta _ Y.outside]
  constructor
  · intro h
    have := h id chooser_id
    rw [Y.delta_eq] at this
    simp only [id] at this
    nlinarith
  · intro h φ hφ
    rw [Y.delta_eq]
    exact mul_nonneg hk.le (sub_nonneg.2 (hφ.1 (by linarith)))

/-- **... and it is superior exactly when it yields strictly more** (every chooser weakly, the utilitarian strictly).
A fine of the offender's deterrent cost paid to others is superior to penal labour whose product is worth less than
what the labour costs the offender, which is then not justified where the fine is feasible; penal labour whose product
is worth anything is superior to imprisonment of equal deterrent cost. -/
theorem superior_iff : C.Superior Y.l1 Y.l2 ↔ Y.y2 < Y.y1 := by
  have hk := mul_pos (C.chance_pos Y.recipient) Y.mass_pos
  constructor
  · intro h
    rcases (Y.prefers_iff.1 h.1).eq_or_lt with he | hlt
    · exfalso
      obtain ⟨φ, hφ, hev⟩ := h.2
      obtain ⟨T, h1, h2⟩ := (hev.and (Contract.eventually_value_sub _ Y.outside φ)).exists
      rw [Y.delta_eq, he] at h2
      linarith
    · exact hlt
  · intro h
    refine ⟨Y.prefers_iff.2 h.le, id, chooser_id, (Contract.eventually_value_sub _ Y.outside id).mono
      fun _ hT => ?_⟩
    rw [Y.delta_eq] at hT
    simp only [id] at hT
    nlinarith

end YieldCase

end YieldSec

/-! ## 6. Solicitation as its own offence (Article R12(3); clean, utilitarian) -/

section Solicitation

/-- **When sanctioning an unaccepted solicitation pays (clean, utilitarian).** Of those caught soliciting without
acceptance, a share `u` would not have gone on (no taker, a change of mind); the rest would have found a taker and done
the harm `h`, of which the sanctions for agreements, preparation and participation (Articles R12(1), R11(3), R13)
already deter the share `m`. Sanctioning the solicitation by `S` (a loss of welfare) prevents `(1 - u)(1 - m) h` and
burdens the rest with `u S`. Where `(1 - u)(1 - m) > 0`, it pays exactly when the harm exceeds
`u S / ((1 - u)(1 - m))`: a threshold, as for preparation. -/
theorem solicitation_pays_iff {u m h S : ℝ} (hk : 0 < (1 - u) * (1 - m)) :
    0 < (1 - u) * (1 - m) * h - u * S ↔ u * S / ((1 - u) * (1 - m)) < h := by
  rw [div_lt_iff₀ hk]
  constructor <;> intro h <;> linarith

/-- **The solicitation threshold is at least the preparation and agreement thresholds** (clean) where no later
sanction already deters (`m = 0`) and an unaccepted solicitor is no more decided than one preparing alone or one that
has agreed (`u' ≤ u`): it is `CriminalGeneral.preparation_pays_iff`'s threshold at a larger share of the undecided. -/
theorem solicitation_threshold_ge {u u' S : ℝ} (hS : 0 ≤ S) (huu : u' ≤ u) (hu : u < 1) :
    u' * S / (1 - u') ≤ u * S / ((1 - u) * (1 - 0)) := by
  rw [sub_zero, mul_one]
  exact CriminalGeneral.preparation_threshold_mono hS huu hu

/-- **Where the later sanctions already deter every solicitor who would go on, sanctioning the solicitation never pays**
(clean, utilitarian): with `m = 1` it prevents nothing and burdens the undecided. -/
theorem solicitation_idle_of_covered {u h S : ℝ} (hu : 0 ≤ u) (hS : 0 ≤ S) :
    ¬ 0 < (1 - u) * (1 - 1) * h - u * S := by
  rw [sub_self, mul_zero, zero_mul, zero_sub, not_lt, neg_nonpos]
  exact mul_nonneg hu hS

end Solicitation

/-! ## 7. Models for the fund and the entity -/

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-- Model FN: the offender (person 0) starts at 100 and is convicted of the crime in every state; persons 1 and 2 are
the payers, each at 100 with half the top-up; the harm is 100. Under the fine 10 (`false`) the offender ends at 90 and
each payer at `100 - (100 - 10) / 2 = 55`; under the fine 60 (`true`) the offender ends at 40 and each payer at 80. -/
noncomputable def wFN (l : Bool) (_s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 0 then 40 else 80) else (if b = 0 then 90 else 55)

/-- **The one-payer inequality is not a valid test where the top-up is shared (model FN; G3).** The premise `FundN`
holds with two payers sharing the top-up equally; the one-payer inequality of Article R4(6),
`wP - harm + F ≤ wO - F'` (here `100 - 100 + 10 ≤ 100 - 60`), holds for each payer; yet the raise is not weakly
preferred by every chooser (the chooser `min (·, 55)` prefers the fine of 10, as `FundN.raise_prefers_iff_equal`
predicts, since `55 > 40`), the lower fine is not either (`min (·, 80)` prefers the raise), and both fines are
justified. -/
theorem one_payer_test_fails_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (P : FundN C) (F F' : ℝ), F ∈ P.fines ∧ F' ∈ P.fines ∧ F < F' ∧
      (∀ j ∈ P.payers, P.wP j - P.harm + F ≤ P.wO - F') ∧
      ¬ C.Prefers (P.law F') (P.law F) ∧ ¬ C.Prefers (P.law F) (P.law F') ∧
      C.Justified (P.law F) ∧ C.Justified (P.law F') := by
  classical
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wFN (fun _ _ _ => ()) (fun _ _ => True)
  let lawF : ℝ → Bool := fun F => decide (30 < F)
  have hw : ∀ l s b, C.welfare l s b = wFN l s b := fun _ _ _ => rfl
  let P : FundN C :=
    { offender := 0
      payers := {1, 2}
      off_not_mem := show (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) by decide
      fines := {10, 60}
      law := lawF
      law_feasible := fun _ _ => Set.mem_univ _
      wO := 100
      wP := fun _ => 100
      share := fun _ => 1 / 2
      share_nonneg := fun _ _ => by norm_num
      share_sum := by rw [sum_pair (show (1 : Fin 3) ≠ 2 by decide)]; norm_num
      harm := 100
      harm_pos := by norm_num
      commits := fun _ _ => True
      convicted := fun _ _ => True
      chance_eq := fun _ _ => rfl
      wel_off := by
        intro F hF s
        rw [hw]
        rcases hF with rfl | rfl <;> norm_num [lawF, wFN]
      wel_pay := by
        intro F hF s j hj
        rw [hw]
        have hj0 : j ≠ 0 := by
          intro h; subst h; exact absurd hj (show (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) by decide)
        rcases hF with rfl | rfl <;> norm_num [lawF, wFN, hj0]
      wel_other := by
        intro F _ F' _ s b h0 hb
        exfalso
        fin_cases b
        · exact h0 rfl
        · exact hb (show (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) by decide)
        · exact hb (show (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) by decide) }
  have hF : (10 : ℝ) ∈ P.fines := Or.inl rfl
  have hF' : (60 : ℝ) ∈ P.fines := Or.inr rfl
  have l10 : P.law 10 = false := by show decide ((30 : ℝ) < 10) = false; norm_num
  have l60 : P.law 60 = true := by show decide ((30 : ℝ) < 60) = true; norm_num
  have hA : ∀ T, C.value T (fun x => min x 55) true < C.value T (fun x => min x 55) false := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num [wFN]
  have hB : ∀ T, C.value T (fun x => min x 80) false < C.value T (fun x => min x 80) true := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num [wFN]
  have n1 : ¬ C.Prefers true false := fun hp => by
    obtain ⟨T, hT⟩ := (hp.apply _ (chooser_min 55)).exists
    linarith [hA T]
  have n2 : ¬ C.Prefers false true := fun hp => by
    obtain ⟨T, hT⟩ := (hp.apply _ (chooser_min 80)).exists
    linarith [hB T]
  refine ⟨C, P, 10, 60, hF, hF', by norm_num, fun j _ => by norm_num [P], ?_, ?_, ?_, ?_⟩
  · rw [l60, l10]; exact n1
  · rw [l60, l10]; exact n2
  · rw [l10]
    exact (mk3_justified_iff _ _ _ false).2 fun h => n1 h.1
  · rw [l60]
    exact (mk3_justified_iff _ _ _ true).2 fun h => n2 h.1

/-- Model EN: person 0 is the controller (the same under both laws), person 1 a member who did not decide, person 2
the recipient of the fine. In every state the offence is still committed and punished. Under the sanction in person
(`false`) the member is at 10 and the recipient at 2; under the larger entity fine (`true`) the member bears 4 more and
the recipient receives 3 of it. -/
noncomputable def wEN (l : Bool) (_s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 0 then 5 else if b = 1 then (if l then 6 else 10) else (if l then 5 else 2)

/-- **Entity fine and sanction in person split the choosers (model EN; G3).** The premise `EntityCase` holds with
`x = 4`, `y = 3`, the member at 10 and the recipient at 2; neither law is weakly preferred by every chooser, and both
are justified. -/
theorem entity_split_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (E : EntityCase C), BadMinority C ∧
      ¬ C.Prefers E.lP E.lE ∧ ¬ C.Prefers E.lE E.lP ∧ C.Justified E.lP ∧ C.Justified E.lE := by
  classical
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wEN (fun _ _ _ => ()) (fun _ _ => True)
  have hw : ∀ l s b, C.welfare l s b = wEN l s b := fun _ _ _ => rfl
  let E : EntityCase C :=
    { member := 1
      recipient := 2
      ne := show (1 : Fin 3) ≠ 2 by decide
      chance_eq := rfl
      lE := true
      lP := false
      active := fun _ => True
      wm := 10
      wr := 2
      x := 4
      y := 3
      x_nonneg := by norm_num
      y_nonneg := by norm_num
      wel_mE := fun s => by rw [hw]; norm_num [wEN]
      wel_mP := fun s => by rw [hw]; norm_num [wEN]
      wel_rE := fun s => by rw [hw]; norm_num [wEN]
      wel_rP := fun s => by rw [hw]; norm_num [wEN]
      others := fun s b h1 h2 => by
        rw [hw, hw]
        fin_cases b
        · simp [wEN]
        · exact absurd rfl h1
        · exact absurd rfl h2 }
  have hm : 0 < E.mass := E.mass_pos ⟨((0 : Fin 3), ()), trivial⟩
  obtain ⟨n1, n2⟩ := E.split hm (by norm_num [E]) (by norm_num [E]) (by norm_num [E])
  exact ⟨C, E, mk3_badMinority _ _ _, n1, n2, (mk3_justified_iff _ _ _ false).2 fun h => n2 h.1,
    (mk3_justified_iff _ _ _ true).2 fun h => n1 h.1⟩

end Models

end Lex.CriminalGaps
