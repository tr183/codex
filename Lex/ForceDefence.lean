/-
Lex.ForceDefence: force in defence, three questions the code left open. Imports Lex.WarLaw (which brings Lex.Defences
and the core).

"Every chooser" means every increasing concave valuation (Rawls and Harsanyi at once); where a result holds for fewer
choosers it says so. Every model is a `Contract` over three persons of any kinds but animals (`Worlds.mk3`), one bad
actor per state, so bad actors are a minority (G3).

WHAT IS DERIVED
1. Lethal force for property where deterrence is strong (Chapter 4, Article R25(2)).
   (a) Without abuse the rule is not derived: where the threat of lethal force deters every theft, the law that
       allows it is better for some being and worse for none, so it is superior to the law of R25(2) for every chooser
       (`Models.deterred_lethal_model`). What rules lethal force for property out is G's abuse term, not the veil.
   (b) With abuse, the rule holds whatever the strength of deterrence. Lethal force can at most save the goods at
       stake, `v` per state in which the defender is good (`honest_le_goods`: a deterred share of the thefts, at most
       all, less the deaths of the undeterred). So the abuse bound is `v / (v + A)`, `A` the loss from pretextual
       killings by a bad defender, and above it the law of R25(2) is superior for every chooser
       (`lethal_property_rule_superior`; deep losses). The bound is below one half, within G3's reach, exactly when the
       abuse exceeds the goods at stake (`lethal_property_bound_lt_half_iff`). Model: `Models.abused_lethal_model`
       (full deterrence, goods 2, a pretextual killing 6: the rule superior and justified).
2. A duty to retreat (Chapter 4, Article R25; Chapter 7, Article I17). In each state of an attack the defender either
   stands, and the least sufficient force costs the attacker `f`, or retreats in safety, at a cost `c` to itself
   (premise `Retreat`). Where the duty changes no attacker's conduct, the duty is superior exactly when `c < f`
   (`retreat_superior`, `stand_superior`, `retreat_superior_iff`; every chooser weakly, the utilitarian strictly).
   Where the duty lets attacks through that the threat of force deterred, and `f ≤ c`, standing is superior
   (`stand_superior`). Where `c < f` and attacks are let through, the choosers split: both laws are justified
   (`Models.retreat_split_model`). The pair argument does not name a polity, so the same theorems read for an attacked
   polity (Article I17).
3. Harm to a bystander in defence, outside armed conflict (Chapter 4, Article R28(4)), and targeting by status (Chapter
   7, Article I53).
   (a) Harm used as a means by a domestic defender: the rule "never" is superior above the abuse bound
       (`means_defence_rule_superior`, the reading of `Defences.sacrifice_rule_superior` and
       `WarLaw.means_rule_superior` for a being that is no combatant).
   (b) Harm incidental to force directed at a verified attacker: under G3, where review keeps the abuse at most the
       honest gain per good state, a ban on all incidental harm is never superior to the Hand rule
       (`incidental_defence_ban_not_superior`, a general theorem, every contract; WarLaw had only model IN for war).
   (c) Targeting a member of a force engaged in an attack, by its status: superior where the pair argument holds with
       the member as the attacker (`status_targeting_superior`), a reading of the premise, not of the facts.

NOT DERIVED HERE
- Whether lethal force for property deters strongly, and the sizes of `v` and `A`: facts, not mathematics.
- The duty to retreat in the band `c < f` with attacks let through: the choosers split (model above); a DEFAULT.
- "Unwilling or unable" (force in a third polity that does not stop beings acting for no polity): the harm to the host
  polity is not a pair shift; not modelled.
- Whether a member of an armed force is "the attacker" in the sense of the pair argument: the reading of the least-force rule at
  the level of the force is a premise (`status_targeting_superior` takes it as a hypothesis).
-/
import Lex.WarLaw

open Finset Filter

namespace Lex.ForceDefence

open Contract (superior_irrefl superior_asymm not_superior_of_lt superior_of_paretoBetter PairShift)

/-! ## 1. Lethal force for property (Article R25(2)) -/

section Property

/-- **The honest gain of lethal force for property is at most the goods at stake (clean).** In a state in which the
defender is good, lethal force deters a share `δ ≤ 1` of the thefts that non-lethal force does not, sparing the goods
`v ≥ 0`, and kills the undeterred thieves, a loss `u D ≥ 0`. However strong the deterrence, the net is at most `v`. -/
theorem honest_le_goods {δ v u D : ℝ} (hδ1 : δ ≤ 1) (hv : 0 ≤ v) (huD : 0 ≤ u * D) : δ * v - u * D ≤ v := by
  nlinarith

variable {W : World} {C : Contract W}

/-- **Lethal force for property is rejected above the abuse bound, whatever the strength of deterrence (every
chooser, deep losses).** Read `Contract.Exception C lL lM o G A hon`: `lL` lets the defender `o` use lethal force when
it judges that a theft is under way, `lM` allows only non-lethal force (Article R25(2)). Where `o` is bad, it kills
on the pretext of a theft, the loss `A`; where it is good, the honest use brings at most the goods at stake `v`
(`honest_le_goods`, deterrence included). If the losses are deep (`Contract.Banded`) and the chance that the defender
is bad exceeds `v / (v + A)`, the law of R25(2) is superior. -/
theorem lethal_property_rule_superior {lL lM : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lL lM o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lL lM lo hi)
    (hlh : lo < hi) {v : ℝ} (hv : ∀ s, ¬ C.bad s o → hon s ≤ v) (hv0 : 0 ≤ v) (hA : 0 < A)
    (hp : v / (v + A) < Contract.pBad C o / Contract.mass C) : C.Superior lM lL :=
  hE.rule_superior_above_bound hB hlh hv hv0 hA hp

/-- **... and lethal force for property is then not justified** (every chooser), where non-lethal force is
feasible. -/
theorem lethal_property_not_justified {lL lM : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lL lM o G A hon) (hM : lM ∈ C.feasible) {lo hi : ℝ}
    (hB : Contract.Banded C lL lM lo hi) (hlh : lo < hi) {v : ℝ} (hv : ∀ s, ¬ C.bad s o → hon s ≤ v) (hv0 : 0 ≤ v)
    (hA : 0 < A) (hp : v / (v + A) < Contract.pBad C o / Contract.mass C) : ¬ C.Justified lL :=
  fun hj => hj.2 lM hM (lethal_property_rule_superior hE hB hlh hv hv0 hA hp)

/-- **The bound is within G3's reach exactly when the abuse exceeds the goods at stake (clean).** -/
theorem lethal_property_bound_lt_half_iff {v A : ℝ} (hv : 0 ≤ v) (hA : 0 < A) :
    v / (v + A) < 1 / 2 ↔ v < A :=
  Contract.bound_lt_half_iff hv hA

/-- **The utilitarian's exact account** of lethal force for property under G: it prefers the law of R25(2) exactly
when the expected pretextual killings outweigh the honest use, deterrence included. -/
theorem lethal_property_util_iff {lL lM : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lL lM o G A hon) :
    (∀ᶠ T in atTop, C.value T id lL < C.value T id lM) ↔ Contract.honestTotal C o hon < Contract.pBad C o * A :=
  hE.util_iff

end Property

/-! ## 2. A duty to retreat (Articles R25 and I17) -/

section Retreat

variable {W : World} {C : Contract W}

/-- In the state `s` the attack is fought under `lS` (the defender stands; the least sufficient force costs the
attacker `f`) and avoided under `lR` (the defender retreats in safety, at the cost `c`). The two start level: `w`. -/
def Fought (C : Contract W) (lS lR : C.Law) (att vic : C.State → W.Being) (c f : ℝ) (s : C.State) : Prop :=
  ∃ w, C.welfare lS s (att s) = w - f ∧ C.welfare lS s (vic s) = w ∧ C.welfare lR s (att s) = w ∧
    C.welfare lR s (vic s) = w - c

/-- In the state `s` the threat of force deters the attack under `lS`, while under `lR` the attacker, expecting the
defender to retreat, attacks, and the defender retreats at the cost `c`. The attacker's gain is malice, not counted. -/
def LetThrough (C : Contract W) (lS lR : C.Law) (att vic : C.State → W.Being) (c : ℝ) (s : C.State) : Prop :=
  ∃ w, C.welfare lS s (att s) = w ∧ C.welfare lS s (vic s) = w ∧ C.welfare lR s (att s) = w ∧
    C.welfare lR s (vic s) = w - c

/-- **Premise (a duty to retreat).** `lS` lets a being attacked stand and use the least sufficient force; `lR` requires
it to retreat where it can do so in safety. In each state the pair of attacker and defender, of equal standing, is
untouched (no attack, or an attack that goes the same under both laws), or the attack is fought under `lS` and avoided
under `lR`, or it is let through by `lR` only; no other being is affected. -/
structure Retreat (C : Contract W) (lS lR : C.Law) (att vic : C.State → W.Being) (c f : ℝ) : Prop where
  ne : ∀ s, att s ≠ vic s
  alike : ∀ s, C.chance (att s) = C.chance (vic s)
  others : ∀ s b, b ≠ att s → b ≠ vic s → C.welfare lS s b = C.welfare lR s b
  cases : ∀ s, (C.welfare lS s (att s) = C.welfare lR s (att s) ∧ C.welfare lS s (vic s) = C.welfare lR s (vic s))
    ∨ Fought C lS lR att vic c f s ∨ LetThrough C lS lR att vic c s

/-- **The duty to retreat is superior where retreat costs less than the force, and it lets no attack through (every
chooser weakly, the utilitarian strictly; Articles R25 and I17).** If `0 ≤ c < f`, no state lets an attack through, and
some attack is fought, the duty is superior: the pair shift with the defender's cost in place of the attacker's. -/
theorem retreat_superior {lS lR : C.Law} {att vic : C.State → W.Being} {c f : ℝ} (h : Retreat C lS lR att vic c f)
    (hc : 0 ≤ c) (hcf : c < f) (hno : ∀ s, ¬ LetThrough C lS lR att vic c s) (hf : ∃ s, Fought C lS lR att vic c f s) :
    C.Superior lR lS := by
  refine Contract.PairShift.superior (x := vic) (y := att) ⟨fun s => (h.ne s).symm, fun s => (h.alike s).symm, fun s => ?_,
    fun s b h1 h2 => (h.others s b h2 h1).le, ?_⟩
  · rcases h.cases s with ⟨e1, e2⟩ | ⟨w, e1, e2, e3, e4⟩ | hl
    · exact Or.inl ⟨e2.le, e1.le⟩
    · refine Or.inr ⟨?_, ?_, ?_⟩ <;> linarith
    · exact absurd hl (hno s)
  · obtain ⟨s, w, e1, e2, e3, e4⟩ := hf
    exact ⟨s, Or.inl (by linarith)⟩

/-- **Standing is superior where the force costs no more than retreat, or where the duty lets attacks through (every
chooser weakly, the utilitarian strictly; Articles R25 and I17).** If `0 ≤ f ≤ c` and somewhere either an attack is
fought with `f < c` or the duty lets an attack through at a cost `c > 0`, the law that lets the defender stand is
superior to the duty to retreat. -/
theorem stand_superior {lS lR : C.Law} {att vic : C.State → W.Being} {c f : ℝ} (h : Retreat C lS lR att vic c f)
    (hf : 0 ≤ f) (hfc : f ≤ c)
    (hgain : ∃ s, (Fought C lS lR att vic c f s ∧ f < c) ∨ (LetThrough C lS lR att vic c s ∧ 0 < c)) :
    C.Superior lS lR := by
  refine Contract.PairShift.superior (x := att) (y := vic) ⟨h.ne, h.alike, fun s => ?_,
    fun s b h1 h2 => (h.others s b h1 h2).ge, ?_⟩
  · rcases h.cases s with ⟨e1, e2⟩ | ⟨w, e1, e2, e3, e4⟩ | ⟨w, e1, e2, e3, e4⟩
    · exact Or.inl ⟨e1.ge, e2.ge⟩
    · refine Or.inr ⟨?_, ?_, ?_⟩ <;> linarith
    · refine Or.inl ⟨?_, ?_⟩ <;> linarith
  · obtain ⟨s, ⟨⟨w, e1, e2, e3, e4⟩, hlt⟩ | ⟨⟨w, e1, e2, e3, e4⟩, hlt⟩⟩ := hgain
    · exact ⟨s, Or.inl (by linarith)⟩
    · exact ⟨s, Or.inl (by linarith)⟩

/-- **The duty to retreat, exactly (Articles R25 and I17).** Where the duty lets no attack through, some attack is
fought, and the costs differ, the duty is superior to standing exactly when retreat costs less than the force; when it
costs more, standing is superior. -/
theorem retreat_superior_iff {lS lR : C.Law} {att vic : C.State → W.Being} {c f : ℝ} (h : Retreat C lS lR att vic c f)
    (hc : 0 ≤ c) (hf0 : 0 ≤ f) (hne : c ≠ f) (hno : ∀ s, ¬ LetThrough C lS lR att vic c s)
    (hf : ∃ s, Fought C lS lR att vic c f s) : C.Superior lR lS ↔ c < f := by
  refine ⟨fun hs => ?_, fun hcf => retreat_superior h hc hcf hno hf⟩
  by_contra hcf
  have hfc : f < c := lt_of_le_of_ne (not_lt.1 hcf) (Ne.symm hne)
  obtain ⟨s, hs'⟩ := hf
  exact superior_asymm (stand_superior h hf0 hfc.le ⟨s, Or.inl ⟨hs', hfc⟩⟩) hs

end Retreat

/-! ## 3. Harm to a bystander in defence (Article R28(4)) and targeting by status (Article I53) -/

section Bystanders

variable {W : World} {C : Contract W}

/-- **Harm to a bystander used as a means, outside armed conflict (every chooser, deep losses; Article R28(4)).**
Read `Contract.Exception C lS lR o G A hon` for a defender that is no combatant: `lS` lets `o` harm a being that is
neither the attacker nor the source of the danger as the means of its defence (a shield, a hostage, harm through which
the defence works) when it judges this saves more; `lR` never lets it. The claim is unverifiable, so a bad `o` uses it
for malice. Above the bound `PersonalRights.tortureBound` the rule is superior for every chooser: the reading of
`WarLaw.means_rule_superior` for a domestic actor. -/
theorem means_defence_rule_superior {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi)
    (hlh : lo < hi) {q e k S D : ℝ}
    (hrel : Contract.honestTotal C o hon ≤
      (Contract.mass C - Contract.pBad C o) * PersonalRights.useGain q e (k * S) D)
    (hu : 0 ≤ PersonalRights.useGain q e (k * S) D) (hA : 0 < A)
    (hp : PersonalRights.tortureBound q e (k * S) D A < Contract.pBad C o / Contract.mass C) : C.Superior lR lS :=
  WarLaw.means_rule_superior hE hB hlh hrel hu hA hp

/-- If the honest use brings at least `h` in every state in which the official is good, its total is at least the good
states' weight times `h`. -/
theorem honestTotal_ge {o : W.Being} {hon : C.State → ℝ} {h : ℝ} (hh : ∀ s, ¬ C.bad s o → h ≤ hon s) :
    (Contract.mass C - Contract.pBad C o) * h ≤ Contract.honestTotal C o hon := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not C.states (fun s => C.bad s o) C.prob
  have hg : ∑ s ∈ C.states.filter (fun s => ¬ C.bad s o), C.prob s = Contract.mass C - Contract.pBad C o := by
    unfold Contract.mass Contract.pBad
    linarith
  unfold Contract.honestTotal
  rw [← hg, Finset.sum_mul]
  exact Finset.sum_le_sum fun s hs =>
    mul_le_mul_of_nonneg_left (hh s (Finset.mem_filter.1 hs).2) (C.prob_pos s).le

/-- **Harm incidental to force against a verified attacker, outside armed conflict: a ban is never superior under G3
(every contract; Article R28(4)).** Read `Contract.Exception C lS lR o G A hon`: `lS` lets the defender `o` use force
against an attacker under the Hand rule of Article R26, at the risk of incidental harm to bystanders, the use reviewed
afterwards on the evidence; `lR` bans every defence with any risk to a bystander. Where `o` is good the honest use
brings at least `h` per state (lives and bodies spared net of the incidental harm); where it is bad, the pretextual
uses that slip through review cost `A`, with `0 < A ≤ h`. Then, where bad actors are a minority (G3), the ban is not
superior to the Hand rule: the utilitarian strictly prefers the Hand rule. The literal reading of R28(1), which would
bar every defence with any risk to a bystander, is not derived. -/
theorem incidental_defence_ban_not_superior (hG : BadMinority C) {lS lR : C.Law} {o : W.Being}
    {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {h : ℝ}
    (hh : ∀ s, ¬ C.bad s o → h ≤ hon s) (hA : 0 < A) (hAh : A ≤ h) : ¬ C.Superior lR lS := by
  refine WarLaw.hand_not_beaten hE ?_
  have h1 := honestTotal_ge (C := C) hh
  have h2 := hG.lt_half o hE.official
  have h3 := Contract.pBad_nonneg (C := C) o
  have hm : Contract.mass C = ∑ s ∈ C.states, C.prob s := rfl
  have h4 : Contract.pBad C o * A ≤ Contract.pBad C o * h := mul_le_mul_of_nonneg_left hAh h3
  have h5 : Contract.pBad C o * h < (Contract.mass C - Contract.pBad C o) * h := by
    have : Contract.pBad C o < Contract.mass C - Contract.pBad C o := by rw [hm]; linarith
    exact mul_lt_mul_of_pos_right this (by linarith)
  linarith

/-- **Targeting a member of an attacking force by its status (every chooser weakly, the utilitarian strictly;
Article I53).** Read `Contract.PairShift C lN lT mem vic`: `lT` lets force be used against `mem s`, a member of an armed
force engaged in an attack, whether or not it is itself an imminent threat; `lN` only against members that are. The
premise is the reading of the least-force rule at the level of the force: the force engaged in the attack is the
attacker, so harm to its member is no greater than the harm its attack does to `vic s`, and nothing else changes.
Under that premise targeting by status is superior, and the narrower law is not justified. The premise is the open
part: it is a claim about how armed forces fight, not a theorem. -/
theorem status_targeting_superior {lN lT : C.Law} {mem vic : C.State → W.Being} (h : PairShift C lN lT mem vic)
    (hT : lT ∈ C.feasible) : C.Superior lT lN ∧ ¬ C.Justified lN :=
  ⟨h.superior, h.not_justified hT⟩

end Bystanders

/-! ## Models -/

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff fin3_succ_ne)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-- Model PF (full deterrence, no abuse): person `j` (bad) would steal from person `j + 1`. Everyone starts at 2. Where
only non-lethal force is allowed (`false`) the theft succeeds and the owner falls to 0; where lethal force is allowed
(`true`) every thief is deterred and nobody loses anything. -/
noncomputable def wPF (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then 2 else (if b = s.1 + 1 then 0 else 2)

/-- **Without abuse, the rule of R25(2) is not derived (model PF; every chooser, G3).** Where the threat of lethal
force deters every theft, allowing it is better for some being and worse for none: it is superior to allowing only
non-lethal force, which is not justified. So the rule rests on G's abuse term. -/
theorem deterred_lethal_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lL lM : C.Law),
      BadMinority C ∧ C.Superior lL lM ∧ ¬ C.Justified lM ∧ C.Justified lL := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wPF (fun _ _ _ => ()) (fun _ _ => True)
  have hP : C.ParetoBetter true false := by
    refine ⟨fun s b => ?_, ⟨((0 : Fin 3), ()), 1, ?_⟩⟩
    · show wPF false s b ≤ wPF true s b
      simp only [wPF, ite_true, Bool.false_eq_true, ite_false]
      split_ifs <;> norm_num
    · show wPF false ((0 : Fin 3), ()) 1 < wPF true ((0 : Fin 3), ()) 1
      norm_num [wPF]
  have hs : C.Superior true false := superior_of_paretoBetter hP
  exact ⟨C, true, false, mk3_badMinority _ _ _, hs, fun hj => hj.2 true (Set.mem_univ _) hs,
    (mk3_justified_iff _ _ _ true).2 (superior_asymm hs)⟩

/-- Model PA (full deterrence, abuse): person 0 is the defender. In state 0 it is bad: under lethal force (`true`) it
kills person 1 on the pretext of a theft (1 falls from 2 to −4); under non-lethal force nothing happens. In states 1
and 2 person 0 is good and person `j` (bad) would steal from person `j + 1`: under lethal force it is deterred; under
non-lethal force the owner falls from 2 to 0. -/
noncomputable def wPA (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if s.1 = 0 then (if l ∧ b = 1 then -4 else 2) else (if l then 2 else (if b = s.1 + 1 then 0 else 2))

/-- The honest use of lethal force in model PA: the goods saved, 2, in each state in which person 0 is good. -/
noncomputable def honPA (s : Fin 3 × Unit) : ℝ := if s.1 = 0 then 0 else 2

/-- **With abuse the rule of R25(2) is derived, deterrence full (model PA; every chooser, G3).** The exception premise
holds with abuse 6 and the goods at stake 2; the losses are deep (banded at `0, 2`); the defender's chance of being bad,
one third, exceeds the bound `2 / (2 + 6)`; so allowing only non-lethal force is superior for every chooser and
justified, and lethal force is not justified, though it deters every theft. -/
theorem abused_lethal_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lL lM : C.Law) (G : Finset (Fin 3)) (hon : C.State → ℝ),
      BadMinority C ∧ Contract.Exception C lL lM 0 G 6 hon ∧ Contract.Banded C lL lM 0 2 ∧
        (∀ s, ¬ C.bad s 0 → hon s ≤ 2) ∧ C.Superior lM lL ∧ ¬ C.Justified lL ∧ C.Justified lM := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wPA (fun _ _ _ => ()) (fun _ _ => True)
  have hE : Contract.Exception C true false 0 univ 6 honPA := by
    refine ⟨trivial, fun s b hb => absurd (Finset.mem_univ b) hb, fun s hs => ?_, fun s hs => ?_⟩
    · have h0 : s.1 = 0 := hs.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wPA true s b - wPA false s b) = -6
      norm_num [Fin.sum_univ_three, wPA, h0]
    · have h0 : s.1 ≠ 0 := fun h => hs h.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wPA true s b - wPA false s b) = honPA s
      rcases s with ⟨j, u⟩
      fin_cases j
      · exact absurd rfl h0
      · norm_num [Fin.sum_univ_three, wPA, honPA]
      · norm_num [Fin.sum_univ_three, wPA, honPA]
  have hB : Contract.Banded C true false 0 2 := by
    intro s b
    show (wPA true s b < wPA false s b → wPA true s b ≤ 0 ∧ wPA false s b ≤ 2) ∧
      (wPA false s b < wPA true s b → 0 ≤ wPA false s b ∧ 2 ≤ wPA true s b)
    rcases s with ⟨j, z⟩
    fin_cases j <;> fin_cases b <;> norm_num [wPA]
  have hv : ∀ s, ¬ C.bad s 0 → honPA s ≤ 2 := fun s _ => by unfold honPA; split_ifs <;> norm_num
  have e2 : Contract.pBad C 0 = 1 := by
    rw [Contract.pBad, Finset.sum_filter]
    simp [C, Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.badJ]
  have e3 : Contract.mass C = 3 := by
    change ∑ _s : Fin 3 × Unit, (1 : ℝ) = 3
    simp
  have hsup : C.Superior false true :=
    lethal_property_rule_superior hE hB (by norm_num) hv (by norm_num) (by norm_num)
      (by rw [e2, e3]; norm_num)
  exact ⟨C, true, false, univ, honPA, mk3_badMinority _ _ _, hE, hB, hv, hsup,
    fun hj => hj.2 false (Set.mem_univ _) hsup, (mk3_justified_iff _ _ _ false).2 (superior_asymm hsup)⟩

/-- Model RT (retreat cheaper than force, no attack let through): person `j` (bad) attacks person `j + 1`. Standing
(`false`), the least sufficient force costs the attacker 2; under the duty to retreat (`true`) the defender retreats at
a cost of 1. -/
noncomputable def wRT (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = s.1 + 1 then -1 else 0) else (if b = s.1 then -2 else 0)

/-- **Premise `Retreat` is consistent, and the duty is then derived (model RT; every chooser, G3).** -/
theorem retreat_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lR : C.Law) (att vic : C.State → Fin 3),
      BadMinority C ∧ Retreat C lS lR att vic 1 2 ∧ C.Superior lR lS ∧ C.Justified lR ∧ ¬ C.Justified lS := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wRT (fun _ _ _ => ()) (fun _ _ => True)
  have hR : Retreat C false true (fun s => s.1) (fun s => s.1 + 1) 1 2 := by
    refine ⟨fun s => (fin3_succ_ne s.1).symm, fun _ => rfl, fun s b h1 h2 => ?_, fun s => Or.inr (Or.inl ⟨0, ?_⟩)⟩
    · show wRT false s b = wRT true s b
      rcases s with ⟨j, z⟩
      fin_cases j <;> fin_cases b <;> simp_all [wRT]
    · show wRT false s s.1 = 0 - 2 ∧ wRT false s (s.1 + 1) = 0 ∧ wRT true s s.1 = 0 ∧ wRT true s (s.1 + 1) = 0 - 1
      rcases s with ⟨j, z⟩
      fin_cases j <;> norm_num [wRT]
  have hno : ∀ s, ¬ LetThrough C false true (fun s => s.1) (fun s => s.1 + 1) 1 s := by
    rintro s ⟨w, e1, e2, e3, e4⟩
    change wRT false s s.1 = w at e1
    change wRT true s s.1 = w at e3
    rcases s with ⟨j, z⟩
    fin_cases j <;> norm_num [wRT] at e1 e3 <;> linarith
  have hf : ∃ s, Fought C false true (fun s => s.1) (fun s => s.1 + 1) 1 2 s := by
    refine ⟨((0 : Fin 3), ()), 0, ?_⟩
    show wRT false ((0 : Fin 3), ()) 0 = 0 - 2 ∧ wRT false ((0 : Fin 3), ()) (0 + 1) = 0 ∧
      wRT true ((0 : Fin 3), ()) 0 = 0 ∧ wRT true ((0 : Fin 3), ()) (0 + 1) = 0 - 1
    norm_num [wRT]
  have hs := retreat_superior hR (by norm_num) (by norm_num) hno hf
  exact ⟨C, false, true, _, _, mk3_badMinority _ _ _, hR, hs,
    (mk3_justified_iff _ _ _ true).2 (superior_asymm hs), fun hj => hj.2 true (Set.mem_univ _) hs⟩

/-- Model RS (retreat cheaper than force, but attacks let through): person `j` (bad) attacks person `j + 1`. In the
states `(j, 0)` the attacker is impulsive: standing (`false`) the force costs it 2; under the duty to retreat (`true`)
the defender retreats at a cost of 1. In the states `(j, 1)` and `(j, 2)` the attacker is self-interested: the threat of
force deters it, while under the duty it attacks and the defender retreats at a cost of 1. -/
noncomputable def wRS (l : Bool) (s : Fin 3 × Fin 3) (b : Fin 3) : ℝ :=
  if l then (if b = s.1 + 1 then -1 else 0) else (if s.2 = 0 ∧ b = s.1 then -2 else 0)

/-- **Where retreat is cheaper but lets attacks through, the choosers split (model RS; G3).** The premise holds with
`c = 1 < f = 2`; the utilitarian strictly prefers standing (three uses of force at 2 against nine retreats at 1), the
chooser `min (·, −1)` strictly prefers the duty (the deeper loss is the force); both laws are justified. -/
theorem retreat_split_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lR : C.Law) (att vic : C.State → Fin 3),
      BadMinority C ∧ Retreat C lS lR att vic 1 2 ∧
      (∀ T, C.value T id lR < C.value T id lS) ∧
      (∀ T, C.value T (fun x => min x (-1)) lS < C.value T (fun x => min x (-1)) lR) ∧
      C.Justified lS ∧ C.Justified lR := by
  let C := mk3 (kd := kd) (hna := hna) (Fin 3) Bool Unit wRS (fun _ _ _ => ()) (fun _ _ => True)
  have hR : Retreat C false true (fun s => s.1) (fun s => s.1 + 1) 1 2 := by
    refine ⟨fun s => (fin3_succ_ne s.1).symm, fun _ => rfl, fun s b h1 h2 => ?_, fun s => Or.inr ?_⟩
    · show wRS false s b = wRS true s b
      rcases s with ⟨j, z⟩
      fin_cases j <;> fin_cases b <;> fin_cases z <;> simp_all [wRS]
    · have hw : ∀ l s b, C.welfare l s b = wRS l s b := fun _ _ _ => rfl
      rcases s with ⟨j, z⟩
      simp only [Fought, LetThrough, hw]
      fin_cases z
      · refine Or.inl ⟨0, ?_⟩
        fin_cases j <;> norm_num [wRS]
      · refine Or.inr ⟨0, ?_⟩
        fin_cases j <;> norm_num [wRS]
      · refine Or.inr ⟨0, ?_⟩
        fin_cases j <;> norm_num [wRS]
  have hU : ∀ T, C.value T id true < C.value T id false := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num [wRS]
  have hM : ∀ T, C.value T (fun x => min x (-1)) false < C.value T (fun x => min x (-1)) true := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num [wRS]
  exact ⟨C, false, true, _, _, mk3_badMinority _ _ _, hR, hU, hM,
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hU)),
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt (chooser_min (-1)) (Filter.Eventually.of_forall hM))⟩

end Models

end Lex.ForceDefence
