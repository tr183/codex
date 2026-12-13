/-
Lex.DueProcess: the rule of law and criminal procedure, derived from the veil.

The first module of laws rather than principles. From the one normative axiom (`Contract.Justified`), with premise G
(good and bad actors, indistinguishable ex ante, an equal chance of being bad; laws fixed ex ante) and premise I
(self-interest), it derives four parts of the rule of law and of criminal procedure. "Every chooser" means every
increasing concave valuation (Rawls and Harsanyi at once); where a result holds for fewer, it says so.

(a) Generality. The core already gives it, with no premise added. A law's provisions (`holds`, `free`, ...) are
functions of the law alone, so they are the same in every state, and by G2 every actor is bad in some state and good
in another. Hence every provision misjudges every actor in some state (`provision_misjudges`), and no right or
liberty is withheld from exactly the bad actors (`no_right_names_bad`, `no_liberty_names_bad`). A sanction that
responds to observations (conduct, evidence) errs whenever they fail to tell the states apart (`observed_errs`,
`exact_needs_revealing`). The core has no vocabulary of sanctions or evidence; this module adds it as premises: in
`Trial` a verdict depends only on the evidence the court sees, and in `Sanctions` what the announced rules prescribe
depends only on them and on conduct. The announced rules themselves are the core's `Announcements` (part of
`Institutions`), which `Sanctions` extends.

(b) The standard of proof. Premise `Trial`: the court sees evidence from a finite set; the accused (an actor) is
guilty exactly when it is bad; the laws compared differ only in the evidence on which they convict; a conviction
costs the accused the sanction `pen`, guilty or not; a guilty accused who is acquitted does the victim the harm
`harm`; nothing else depends on the rule. Derived:
- every chooser (indeed every valuation): its best rule convicts exactly on the evidence where convicting gains for
  it, and every other rule is strictly worse (`Trial.best`, `Trial.best_iff`, `Trial.strictly_worse`). With positive
  costs this is a threshold on the posterior chance of guilt, `tOf φ = c₁ / (c₁ + c₂)` in the chooser's own costs
  (`ruleAt_best`), and every other threshold is strictly worse wherever evidence lies between the two
  (`lower_threshold_worse`, `higher_threshold_worse`);
- utilitarian: `t* = c₁ / (c₁ + c₂)`, where `c₁` is the weighted sanction and `c₂` the weighted harm less the
  sanction the guilty escapes (a bad actor's own welfare counts). It comes to (chance of being the accused × sanction)
  / (chance of being the victim × harm) (`tOf_id`). Blackstone's 10:1 gives 10/11 (`blackstone`); with equal
  chances that means a harm of 11/10 of the sanction (`tOf_id_eq_blackstone`);
- every chooser: its own threshold rule is justified (`threshold_justified`). The veil fixes the form of the rule,
  not the number;
- every chooser, under premise `Severe` (a wrongful conviction is the more severe loss: the accused starts and ends no
  better off than an unprotected victim): its threshold is at least `t*` (`thr_subset`, `severe_raises`), and a
  justified law never convicts below `t*` (`floor`, `floor_post`). Here risk aversion raises the standard of proof;
- every chooser, under the opposite premise `VictimSevere`: its threshold is at most `t*` (`victimSevere_lowers`),
  and a justified law convicts on all evidence above `t*` (`ceiling`). So "risk aversion raises the threshold" holds
  exactly when the wrongful conviction is the more severe loss; it is not a theorem in general.

(c) The presumption of innocence. The prior chance of guilt is the same whoever is accused, of whatever kind
(`prior_eq`, from G2). Under `Severe`, with the prior below `t*`, a justified law convicts only on evidence that is
more likely under guilt than under innocence (`needs_evidence`), and where no evidence tells cases apart it acquits
(`acquits_without_evidence`). Every chooser.

(d) No punishment without prior law. Premises: `Announced` (premise I: incentives act only through rules
known in advance) and `CostOnly` (a sanction is a cost to the sanctioned and nothing else). A retroactive sanction
deters nothing (`deters_nothing`); the law without it is superior (`prosp_superior`); and a justified law imposes no
sanction beyond what its announced rules prescribe (`nulla_poena`). Every chooser.

Each premise shown needed (a model in which every axiom holds and a justified law violates the target): `Severe`
(`severe_needed`, model M1); the prior below `t*` (`prior_needed`, M2); `Announced` (`announced_needed`, R1:
anticipated retroactive sanctions deter); `CostOnly` (`costOnly_needed`, R2: incapacitation). Each shown consistent:
`trial_consistent` (M3), `retro_consistent` (R0). The premise of (a) is the core's typing, not a hypothesis.

Not derivable: a unique standard of proof. The veil (every chooser) admits each chooser's threshold rule; in M3 it
admits exactly two rules, convicting on the incriminating evidence and never convicting (`T3_justified_iff`).
Suggested priority rule, below the veil as a tie-break: among the justified rules, the one the utilitarian chooser
ranks first, which is the posterior threshold `t*` (under `Severe`, the floor every chooser respects). The model
leaves deterrence out of the standard of proof: under premise I, acquitting the guilty also weakens deterrence,
which raises `c₂` and lowers `t*`.

**Shared tools.** `not_superior_of_lt` is the core's (`Contract.not_superior_of_lt`); the world of
individuals (`humans`, `upto_humans`, `fin2_ne_succ`, `fin2_succ_ne`) is `Lex.Worlds`'s. The model builder `mk` stays here.
-/
import Lex.Axioms
import Lex.Worlds

open Finset

namespace Lex.DueProcess

/- The strict-preference lemma is the core's (`Contract.not_superior_of_lt`: a law some
chooser strictly prefers to another, over every long enough horizon, is not beaten by it), and the world of
individuals with its small facts is `Lex.Worlds`'s (`humans`, `upto_humans`, `fin2_ne_succ`, `fin2_succ_ne`). -/
open Contract (superior_irrefl not_superior_of_lt)
open Worlds (humans upto_humans fin2_ne_succ fin2_succ_ne)

variable {W : World} {C : Contract W}

/-! ## (a) Generality -/

/-- **Generality: every provision misjudges every actor in some state** (the core gives this). A law's provisions
are fixed before the state is known (G), so whatever predicate `P` a law uses to single beings out, it is the same
in every state; by G2 every actor is bad in some state and good in another. So `P` picks the actor out in a state
where it is good, or passes it over in a state where it is bad. -/
theorem provision_misjudges (P : W.Being → Prop) {b : W.Being} (hb : W.actor b) :
    ∃ s, (P b ∧ ¬ C.bad s b) ∨ (¬ P b ∧ C.bad s b) := by
  obtain ⟨⟨s, hs⟩, s', hs'⟩ := C.bad_possible b hb
  by_cases hP : P b
  · exact ⟨s', Or.inl ⟨hP, hs'⟩⟩
  · exact ⟨s, Or.inr ⟨hP, hs⟩⟩

/-- **No provision names the bad actors.** No predicate on beings fixed in advance coincides, for an actor, with
being bad in every state. -/
theorem no_provision_names_bad (P : W.Being → Prop) {b : W.Being} (hb : W.actor b) :
    ¬ ∀ s, P b ↔ C.bad s b := by
  intro h
  obtain ⟨s, h1 | h1⟩ := provision_misjudges (C := C) P hb
  · exact h1.2 ((h s).1 h1.1)
  · exact h1.1 ((h s).2 h1.2)

/-- **No right is withheld from exactly the bad actors**: a law cannot deny a right to an actor in just the states
where it is bad. -/
theorem no_right_names_bad (l : C.Law) (r : W.Right) {b : W.Being} (hb : W.actor b) :
    ¬ ∀ s, ¬ C.holds l b r ↔ C.bad s b :=
  no_provision_names_bad (fun b => ¬ C.holds l b r) hb

/-- **No liberty is curtailed for exactly the bad actors.** -/
theorem no_liberty_names_bad (l : C.Law) (x : W.Liberty) {b : W.Being} (hb : W.actor b) :
    ¬ ∀ s, ¬ C.free l b x ↔ C.bad s b :=
  no_provision_names_bad (fun b => ¬ C.free l b x) hb

/-- **A sanction can respond only to what is observed, and so it errs.** If a law sanctions an actor according to
an observation `obs` of the state (its conduct, the evidence), and two states look the same while the actor is bad
in one and good in the other, the sanction either spares the bad actor or sanctions the good one. -/
theorem observed_errs {E : Type} (obs : C.State → E) (convict : E → Prop) {b : W.Being} {s s' : C.State}
    (he : obs s = obs s') (hs : C.bad s b) (hs' : ¬ C.bad s' b) :
    (¬ convict (obs s) ∧ C.bad s b) ∨ (convict (obs s') ∧ ¬ C.bad s' b) := by
  by_cases h : convict (obs s)
  · exact Or.inr ⟨he ▸ h, hs'⟩
  · exact Or.inl ⟨h, hs⟩

/-- **Only revealing evidence allows exact sanctions.** A rule on observations sanctions exactly the states in which
the actor is bad only if the observations tell those states apart. -/
theorem exact_needs_revealing {E : Type} (obs : C.State → E) (convict : E → Prop) {b : W.Being}
    (h : ∀ s, convict (obs s) ↔ C.bad s b) {s s' : C.State} (he : obs s = obs s') :
    C.bad s b ↔ C.bad s' b := by
  rw [← h s, ← h s', he]

/-! ## (b) The standard of proof: the arithmetic -/

section Arithmetic

variable {E : Type} [Fintype E]

/-- Convicting exactly where it gains is best: over a finite set of evidence, the sum of `f` over any set of
evidence is at most its sum over the evidence where `f` is positive. -/
theorem sum_le_sum_pos (f : E → ℝ) (r : Finset E) :
    ∑ e ∈ r, f e ≤ ∑ e ∈ univ.filter (fun e => 0 < f e), f e := by
  rw [← sum_filter_add_sum_filter_not r (fun e => 0 < f e)]
  have h1 : ∑ e ∈ r.filter (fun e => ¬ 0 < f e), f e ≤ 0 :=
    sum_nonpos fun e he => not_lt.1 (mem_filter.1 he).2
  have h2 : ∑ e ∈ r.filter (fun e => 0 < f e), f e ≤ ∑ e ∈ univ.filter (fun e => 0 < f e), f e :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ r))
      fun e he _ => (mem_filter.1 he).2.le
  linarith

/-- Any other choice is strictly worse: a set of evidence that contains some evidence where `f` is negative, or
misses some where it is positive, sums to strictly less. -/
theorem sum_lt_sum_pos (f : E → ℝ) (r : Finset E)
    (h : (∃ e ∈ r, f e < 0) ∨ ∃ e, e ∉ r ∧ 0 < f e) :
    ∑ e ∈ r, f e < ∑ e ∈ univ.filter (fun e => 0 < f e), f e := by
  rw [← sum_filter_add_sum_filter_not r (fun e => 0 < f e)]
  have h1 : ∑ e ∈ r.filter (fun e => ¬ 0 < f e), f e ≤ 0 :=
    sum_nonpos fun e he => not_lt.1 (mem_filter.1 he).2
  have h2 : ∑ e ∈ r.filter (fun e => 0 < f e), f e ≤ ∑ e ∈ univ.filter (fun e => 0 < f e), f e :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ r))
      fun e he _ => (mem_filter.1 he).2.le
  rcases h with ⟨e, he, hf⟩ | ⟨e, he, hf⟩
  · have h3 : ∑ x ∈ r.filter (fun e => ¬ 0 < f e), f x < ∑ x ∈ r.filter (fun e => ¬ 0 < f e), (0 : ℝ) :=
      sum_lt_sum (fun x hx => not_lt.1 (mem_filter.1 hx).2) ⟨e, mem_filter.2 ⟨he, not_lt.2 hf.le⟩, hf⟩
    rw [sum_const_zero] at h3
    linarith
  · have h3 : ∑ e ∈ r.filter (fun e => 0 < f e), f e < ∑ e ∈ univ.filter (fun e => 0 < f e), f e :=
      sum_lt_sum_of_subset (filter_subset_filter _ (subset_univ r)) (mem_filter.2 ⟨mem_univ e, hf⟩)
        (fun hm => he (mem_filter.1 hm).1) hf fun j hj _ => (mem_filter.1 hj).2.le
    linarith

/-- The best sets of evidence are exactly those that contain every piece of evidence where `f` is positive and none
where it is negative. -/
theorem optimal_iff (f : E → ℝ) (r : Finset E) :
    (∀ r' : Finset E, ∑ e ∈ r', f e ≤ ∑ e ∈ r, f e) ↔
      (∀ e, 0 < f e → e ∈ r) ∧ ∀ e, f e < 0 → e ∉ r := by
  constructor
  · intro h
    refine ⟨fun e he => ?_, fun e he her => ?_⟩
    · by_contra her
      exact absurd (h _) (not_le.2 (sum_lt_sum_pos f r (Or.inr ⟨e, her, he⟩)))
    · exact absurd (h _) (not_le.2 (sum_lt_sum_pos f r (Or.inl ⟨e, her, he⟩)))
  · rintro ⟨h1, h2⟩ r'
    calc ∑ e ∈ r', f e ≤ ∑ e ∈ univ.filter (fun e => 0 < f e), f e := sum_le_sum_pos f r'
      _ ≤ ∑ e ∈ r, f e := sum_le_sum_of_subset_of_nonneg (fun e he => h1 e (mem_filter.1 he).2)
          fun e he _ => not_lt.1 fun h => h2 e h he

end Arithmetic

/-- **The threshold is on the posterior.** With positive costs `c₁` (of a wrongful conviction) and `c₂` (of a
wrongful acquittal), convicting on possible evidence, seen with the accused guilty with chance `g` and innocent with
chance `i`, gains exactly when the posterior chance of guilt `g / (g + i)` exceeds `c₁ / (c₁ + c₂)`. -/
theorem post_iff {c₁ c₂ g i : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) (hp : 0 < g + i) :
    0 < c₂ * g - c₁ * i ↔ c₁ / (c₁ + c₂) < g / (g + i) := by
  rw [div_lt_div_iff₀ (by linarith) hp]
  constructor <;> intro h <;> nlinarith

/-- Convicting loses exactly when the posterior chance of guilt is below `c₁ / (c₁ + c₂)`. -/
theorem post_iff_neg {c₁ c₂ g i : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) (hp : 0 < g + i) :
    c₂ * g - c₁ * i < 0 ↔ g / (g + i) < c₁ / (c₁ + c₂) := by
  rw [div_lt_div_iff₀ hp (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- **Blackstone's ratio.** "Better that ten guilty persons escape than that one innocent suffer": when a wrongful
conviction costs ten times what a wrongful acquittal costs, the threshold is 10/11. -/
theorem blackstone {c₁ c₂ : ℝ} (h₂ : 0 < c₂) (h : c₁ = 10 * c₂) : c₁ / (c₁ + c₂) = 10 / 11 := by
  rw [h, show 10 * c₂ + c₂ = 11 * c₂ by ring, mul_div_mul_right _ _ h₂.ne']

/-- **Concavity compares losses.** For every chooser, a loss of `c` from `a` weighs at least as much per unit as a
loss of `h` from `v`, when it starts no higher (`a ≤ v`) and ends no higher (`a - c ≤ v - h`). -/
theorem chord_le {φ : ℝ → ℝ} (hφ : Chooser φ) {a c v h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (h1 : a - c ≤ v - h) (h2 : a ≤ v) : c * (φ v - φ (v - h)) ≤ h * (φ a - φ (a - c)) := by
  have hψ : ConvexOn ℝ Set.univ (-φ) := hφ.2.neg
  have s1 := hψ.secant_mono (a := a - c) (x := a) (y := v) (Set.mem_univ _) (Set.mem_univ _)
    (Set.mem_univ _) (by intro h; linarith) (by intro h; linarith) h2
  have s2 := hψ.secant_mono (a := v) (x := a - c) (y := v - h) (Set.mem_univ _) (Set.mem_univ _)
    (Set.mem_univ _) (by intro h; linarith) (by intro h; linarith) h1
  have e1 : ((-φ) (a - c) - (-φ) v) / (a - c - v) = ((-φ) v - (-φ) (a - c)) / (v - (a - c)) := by
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  have e2 : ((-φ) (v - h) - (-φ) v) / (v - h - v) = ((-φ) v - (-φ) (v - h)) / h := by
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  have e3 : a - (a - c) = c := by ring
  rw [e1, e2] at s2
  rw [e3] at s1
  have s := s1.trans s2
  rw [div_le_div_iff₀ hc hh] at s
  simp only [Pi.neg_apply] at s
  linarith

/-! ## (b), (c) The standard of proof and the presumption of innocence in the contract -/

open Classical in
/-- **A trial** (the premise of the standard of proof). The court sees evidence `ev s` (from a finite set) in each
state; the accused is an actor, guilty in exactly the states in which it is bad (G). The laws compared differ only
in their rule of decision: `law r` convicts exactly on the evidence in `r` (a provision: it depends on the law and
on what the court sees, never on the state itself). A conviction costs the accused the sanction `pen`, guilty or
not (malice is not counted, so the accused's welfare `wA` does not depend on guilt); an accused that is guilty and
acquitted does the victim the harm `harm`; no other being is affected by the rule. -/
structure Trial (C : Contract W) (E : Type) [DecidableEq E] where
  /-- What the court sees in each state. -/
  ev : C.State → E
  accused : W.Being
  victim : W.Being
  accused_actor : W.actor accused
  accused_ne_victim : accused ≠ victim
  /-- The legal order that convicts exactly on the evidence in `r`, all else equal. -/
  law : Finset E → C.Law
  law_feasible : ∀ r, law r ∈ C.feasible
  /-- The accused's welfare, the sanction, the victim's welfare, and the harm an unpunished offender does. -/
  wA : ℝ
  pen : ℝ
  wV : ℝ
  harm : ℝ
  pen_pos : 0 < pen
  harm_pos : 0 < harm
  welfare_accused : ∀ r s, C.welfare (law r) s accused = wA - if ev s ∈ r then pen else 0
  welfare_victim : ∀ r s, C.welfare (law r) s victim =
    wV - if C.bad s accused ∧ ev s ∉ r then harm else 0
  welfare_other : ∀ r s b, b ≠ accused → b ≠ victim → C.welfare (law r) s b = C.welfare (law ∅) s b

namespace Trial

variable {E : Type} [DecidableEq E] (T : Trial C E)

open Classical in
/-- The chance that the accused is guilty (a bad actor) and the court sees `e`. -/
noncomputable def pG (e : E) : ℝ :=
  ∑ s ∈ C.states, if T.ev s = e ∧ C.bad s T.accused then C.prob s else 0

open Classical in
/-- The chance that the accused is innocent and the court sees `e`. -/
noncomputable def pI (e : E) : ℝ :=
  ∑ s ∈ C.states, if T.ev s = e ∧ ¬ C.bad s T.accused then C.prob s else 0

/-- The chance of guilt with given evidence is never negative. -/
theorem pG_nonneg (e : E) : 0 ≤ T.pG e :=
  sum_nonneg fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]

/-- The chance of innocence with given evidence is never negative. -/
theorem pI_nonneg (e : E) : 0 ≤ T.pI e :=
  sum_nonneg fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]

/-- For the chooser `φ`, the cost of a wrongful conviction: the accused's loss of value from the sanction, weighted
by the chance of being the accused. -/
noncomputable def cost₁ (φ : ℝ → ℝ) : ℝ := C.chance T.accused * (φ T.wA - φ (T.wA - T.pen))

/-- For the chooser `φ`, the cost of a wrongful acquittal: the victim's loss of value from the harm, less the loss
of value the sanction would have cost the guilty accused (a bad actor's own welfare counts). -/
noncomputable def cost₂ (φ : ℝ → ℝ) : ℝ := C.chance T.victim * (φ T.wV - φ (T.wV - T.harm)) - T.cost₁ φ

/-- For `φ`, the net gain of convicting on the evidence `e`. -/
noncomputable def net (φ : ℝ → ℝ) (e : E) : ℝ := T.cost₂ φ * T.pG e - T.cost₁ φ * T.pI e

/-- For `φ`, what the rule `r` gains over acquitting always. -/
noncomputable def gain (φ : ℝ → ℝ) (r : Finset E) : ℝ := ∑ e ∈ r, T.net φ e

/-- The threshold rule of `φ`: convict exactly on the evidence where convicting gains. -/
noncomputable def thr [Fintype E] (φ : ℝ → ℝ) : Finset E := univ.filter fun e => 0 < T.net φ e

/-- The posterior chance of guilt given the evidence `e`. -/
noncomputable def post (e : E) : ℝ := T.pG e / (T.pG e + T.pI e)

/-- The threshold of `φ`: `c₁ / (c₁ + c₂)` in its own costs. -/
noncomputable def tOf (φ : ℝ → ℝ) : ℝ := T.cost₁ φ / (T.cost₁ φ + T.cost₂ φ)

/-- The rule that convicts exactly when the posterior chance of guilt exceeds `t`. -/
noncomputable def ruleAt [Fintype E] (t : ℝ) : Finset E := univ.filter fun e => t < T.post e

/-- **What a rule is worth.** Over any horizon that includes the accused and the victim, the value of the law with
the rule `r`, to any chooser `φ`, is the value of acquitting always plus the gain of `r`. -/
theorem value_eq (φ : ℝ → ℝ) {n : ℕ} (hA : W.gen T.accused ≤ n) (hV : W.gen T.victim ≤ n)
    (r : Finset E) : C.value n φ (T.law r) = C.value n φ (T.law ∅) + T.gain φ r := by
  classical
  have hAm : T.accused ∈ W.upto n := W.mem_upto.2 hA
  have hVm : T.victim ∈ W.upto n := W.mem_upto.2 hV
  set X : C.State → ℝ := fun s =>
    if C.bad s T.accused then T.cost₂ φ * C.prob s else -(T.cost₁ φ * C.prob s) with hX
  have key : ∀ s, (∑ b ∈ W.upto n, C.prob s * C.chance b * φ (C.welfare (T.law r) s b)) -
      ∑ b ∈ W.upto n, C.prob s * C.chance b * φ (C.welfare (T.law ∅) s b) =
      if T.ev s ∈ r then X s else 0 := by
    intro s
    rw [← sum_sub_distrib, sum_eq_add_of_mem T.accused T.victim hAm hVm T.accused_ne_victim]
    · simp only [T.welfare_accused, T.welfare_victim]
      by_cases he : T.ev s ∈ r <;> by_cases hb : C.bad s T.accused <;>
        simp [he, hb, hX, cost₁, cost₂] <;> ring
    · intro b _ hb
      simp only [T.welfare_other r s b hb.1 hb.2, sub_self]
  have hnet : ∀ e, T.net φ e = ∑ s ∈ C.states, if T.ev s = e then X s else 0 := by
    intro e
    simp only [net, pG, pI, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases h1 : T.ev s = e <;> by_cases h2 : C.bad s T.accused <;> simp [h1, h2, hX]
  have hgain : T.gain φ r = ∑ s ∈ C.states, if T.ev s ∈ r then X s else 0 := by
    simp only [gain, hnet]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_ite_eq r (T.ev s) fun _ => X s
  have hdiff : C.value n φ (T.law r) - C.value n φ (T.law ∅) = T.gain φ r := by
    rw [hgain]
    unfold Contract.value
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun s _ => key s
  linarith

/-- Over every long enough horizon, the value of every rule is the value of acquitting always plus the rule's gain. -/
theorem eventually_value_eq (φ : ℝ → ℝ) :
    ∀ᶠ n in Filter.atTop, ∀ r, C.value n φ (T.law r) = C.value n φ (T.law ∅) + T.gain φ r :=
  Filter.eventually_atTop.2 ⟨max (W.gen T.accused) (W.gen T.victim), fun _ hn r =>
    T.value_eq φ (le_of_max_le_left hn) (le_of_max_le_right hn) r⟩

/-- The chooser `φ` weakly prefers the rule `r` to `r'` over every long enough horizon exactly when `r` gains at
least as much. -/
theorem eventually_le_iff (φ : ℝ → ℝ) (r r' : Finset E) :
    (∀ᶠ n in Filter.atTop, C.value n φ (T.law r') ≤ C.value n φ (T.law r)) ↔
      T.gain φ r' ≤ T.gain φ r := by
  constructor
  · intro h
    obtain ⟨n, h1, h2⟩ := (h.and (T.eventually_value_eq φ)).exists
    rw [h2 r, h2 r'] at h1
    linarith
  · intro h
    filter_upwards [T.eventually_value_eq φ] with n hn
    rw [hn r, hn r']
    linarith

/-- The strict version. -/
theorem eventually_lt_iff (φ : ℝ → ℝ) (r r' : Finset E) :
    (∀ᶠ n in Filter.atTop, C.value n φ (T.law r') < C.value n φ (T.law r)) ↔ T.gain φ r' < T.gain φ r := by
  constructor
  · intro h
    obtain ⟨n, h1, h2⟩ := (h.and (T.eventually_value_eq φ)).exists
    rw [h2 r, h2 r'] at h1
    linarith
  · intro h
    filter_upwards [T.eventually_value_eq φ] with n hn
    rw [hn r, hn r']
    linarith

/-- **Superiority between rules is a comparison of gains**: every chooser's gain at least as large, some chooser's
strictly larger. -/
theorem superior_iff (r r' : Finset E) :
    C.Superior (T.law r) (T.law r') ↔
      (∀ φ, Chooser φ → T.gain φ r' ≤ T.gain φ r) ∧ ∃ φ, Chooser φ ∧ T.gain φ r' < T.gain φ r := by
  have hp : C.Prefers (T.law r) (T.law r') ↔ ∀ φ, Chooser φ → T.gain φ r' ≤ T.gain φ r := by
    constructor
    · intro h φ hφ
      exact (T.eventually_le_iff φ r r').1 (h.apply φ hφ)
    · intro h
      refine Contract.Prefers.of_ge (max (W.gen T.accused) (W.gen T.victim)) fun n hn φ hφ => ?_
      rw [T.value_eq φ (le_of_max_le_left hn) (le_of_max_le_right hn) r,
        T.value_eq φ (le_of_max_le_left hn) (le_of_max_le_right hn) r']
      linarith [h φ hφ]
  simp only [Contract.Superior, hp, T.eventually_lt_iff]

/-- **For every chooser, its threshold rule is the best rule** (every chooser; indeed every valuation `φ`): no rule
is worth more to `φ`, over any long enough horizon, than convicting exactly where convicting gains for `φ`. -/
theorem best [Fintype E] (φ : ℝ → ℝ) (r : Finset E) :
    ∀ᶠ n in Filter.atTop, C.value n φ (T.law r) ≤ C.value n φ (T.law (T.thr φ)) :=
  (T.eventually_le_iff φ _ r).2 (sum_le_sum_pos _ r)

/-- **The best rules for a chooser are exactly the threshold rules** (every chooser): a rule is best for `φ` if and
only if it convicts on all evidence where convicting gains for `φ` and on none where it loses. -/
theorem best_iff [Fintype E] (φ : ℝ → ℝ) (r : Finset E) :
    (∀ r', ∀ᶠ n in Filter.atTop, C.value n φ (T.law r') ≤ C.value n φ (T.law r)) ↔
      (∀ e, 0 < T.net φ e → e ∈ r) ∧ ∀ e, T.net φ e < 0 → e ∉ r := by
  simp only [T.eventually_le_iff]
  exact optimal_iff (T.net φ) r

/-- **Every other rule is strictly worse** (every chooser): a rule that convicts on some evidence where convicting
loses for `φ`, or acquits on some where it gains, is worth strictly less to `φ` than the threshold rule. -/
theorem strictly_worse [Fintype E] (φ : ℝ → ℝ) (r : Finset E)
    (h : (∃ e ∈ r, T.net φ e < 0) ∨ ∃ e, e ∉ r ∧ 0 < T.net φ e) :
    ∀ᶠ n in Filter.atTop, C.value n φ (T.law r) < C.value n φ (T.law (T.thr φ)) :=
  (T.eventually_lt_iff φ _ r).2 (sum_lt_sum_pos _ r h)

/-- **Each chooser's threshold rule is justified** (every chooser), when the contract chooses among the rules and no
evidence sits exactly on that chooser's threshold. So the veil does not fix one threshold: it admits each chooser's
own (see `T3_justified_iff`). -/
theorem threshold_justified [Fintype E] (hall : ∀ l ∈ C.feasible, ∃ r, l = T.law r) {φ : ℝ → ℝ}
    (hφ : Chooser φ) (hties : ∀ e, T.net φ e ≠ 0) : C.Justified (T.law (T.thr φ)) := by
  refine ⟨T.law_feasible _, fun l hl hsup => ?_⟩
  obtain ⟨r', rfl⟩ := hall l hl
  by_cases hr : r' = T.thr φ
  · subst hr
    exact superior_irrefl _ hsup
  · have hle := ((T.superior_iff _ _).1 hsup).1 φ hφ
    have hlt : T.gain φ r' < T.gain φ (T.thr φ) := by
      apply sum_lt_sum_pos
      obtain ⟨e, he⟩ : ∃ e, ¬ (e ∈ r' ↔ e ∈ T.thr φ) := by
        by_contra hc
        push Not at hc
        exact hr (Finset.ext hc)
      by_cases her : e ∈ r'
      · left
        refine ⟨e, her, ?_⟩
        have hn : e ∉ T.thr φ := fun h => he ⟨fun _ => h, fun _ => her⟩
        have hnp : ¬ 0 < T.net φ e := fun h => hn (mem_filter.2 ⟨mem_univ e, h⟩)
        exact lt_of_le_of_ne (not_lt.1 hnp) (hties e)
      · right
        refine ⟨e, her, ?_⟩
        have hm : e ∈ T.thr φ := by
          by_contra h
          exact he ⟨fun h' => absurd h' her, fun h' => absurd h' h⟩
        exact (mem_filter.1 hm).2
    linarith

/-! ### The utilitarian threshold `t*` -/

/-- For the utilitarian, the cost of a wrongful conviction is the sanction weighted by the chance of being the
accused. -/
theorem cost₁_id : T.cost₁ id = C.chance T.accused * T.pen := by
  simp only [cost₁, id]
  ring

/-- For the utilitarian, the cost of a wrongful acquittal is the weighted harm less the weighted sanction the guilty
escapes. -/
theorem cost₂_id : T.cost₂ id = C.chance T.victim * T.harm - C.chance T.accused * T.pen := by
  simp only [cost₂, cost₁, id]
  ring

/-- For the utilitarian, a wrongful conviction has a positive cost. -/
theorem cost₁_id_pos : 0 < T.cost₁ id := by
  rw [cost₁_id]
  exact mul_pos (C.chance_pos _) T.pen_pos

/-- **The utilitarian threshold.** `t* = c₁ / (c₁ + c₂)`, with `c₁` the expected cost of a wrongful conviction
(the sanction, weighted by the chance of being the accused) and `c₂` that of a wrongful acquittal (the harm, weighted
by the chance of being the victim, less the sanction the guilty escapes), comes to the weighted sanction over the
weighted harm. -/
theorem tOf_id : T.tOf id = C.chance T.accused * T.pen / (C.chance T.victim * T.harm) := by
  rw [tOf, cost₁_id, cost₂_id]
  congr 1
  ring

/-- **Blackstone's ratio in a trial.** Where the accused and the victim have equal chances behind the veil, the
utilitarian threshold is Blackstone's 10/11 exactly when the harm averted by convicting the guilty is 11/10 of the
sanction. -/
theorem tOf_id_eq_blackstone (hχ : C.chance T.accused = C.chance T.victim) :
    T.tOf id = 10 / 11 ↔ 10 * T.harm = 11 * T.pen := by
  rw [tOf_id, hχ, mul_div_mul_left _ _ (C.chance_pos _).ne',
    div_eq_div_iff T.harm_pos.ne' (by norm_num)]
  constructor <;> intro h <;> linarith

/-- On evidence where convicting gains, the evidence is possible. -/
theorem possible_of_pos {φ : ℝ → ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) {e : E}
    (he : 0 < T.net φ e) : 0 < T.pG e + T.pI e := by
  have := T.pG_nonneg e
  have := T.pI_nonneg e
  unfold net at he
  nlinarith

/-- On evidence where convicting loses, the evidence is possible. -/
theorem possible_of_neg {φ : ℝ → ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) {e : E}
    (he : T.net φ e < 0) : 0 < T.pG e + T.pI e := by
  have := T.pG_nonneg e
  have := T.pI_nonneg e
  unfold net at he
  nlinarith

/-- The posterior rule at `φ`'s threshold convicts wherever convicting gains for `φ` and nowhere it loses. -/
theorem ruleAt_spec [Fintype E] {φ : ℝ → ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) :
    (∀ e, 0 < T.net φ e → e ∈ T.ruleAt (T.tOf φ)) ∧ ∀ e, T.net φ e < 0 → e ∉ T.ruleAt (T.tOf φ) := by
  refine ⟨fun e he => ?_, fun e he hmem => ?_⟩
  · exact mem_filter.2 ⟨mem_univ e, (post_iff h₁ h₂ (T.possible_of_pos h₁ h₂ he)).1 he⟩
  · exact absurd (mem_filter.1 hmem).2
      (not_lt.2 ((post_iff_neg h₁ h₂ (T.possible_of_neg h₁ h₂ he)).1 he).le)

/-- Convicting above `φ`'s own threshold gains exactly as much, for `φ`, as its threshold rule. -/
theorem gain_ruleAt [Fintype E] {φ : ℝ → ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) :
    T.gain φ (T.ruleAt (T.tOf φ)) = T.gain φ (T.thr φ) :=
  le_antisymm (sum_le_sum_pos _ _) ((optimal_iff _ _).2 (T.ruleAt_spec h₁ h₂) _)

/-- **The best rule convicts exactly when the posterior chance of guilt exceeds the threshold** (every chooser with
positive costs; for the utilitarian chooser the threshold is `t* = c₁ / (c₁ + c₂)`): convicting exactly when the
posterior exceeds `tOf φ` is worth at least as much to `φ` as any other rule. -/
theorem ruleAt_best [Fintype E] {φ : ℝ → ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) (r : Finset E) :
    ∀ᶠ n in Filter.atTop, C.value n φ (T.law r) ≤ C.value n φ (T.law (T.ruleAt (T.tOf φ))) :=
  (T.best_iff φ _).2 (T.ruleAt_spec h₁ h₂) r

/-- **A lower threshold is worse** (every chooser with positive costs, so the utilitarian at `t*`): if some possible
evidence has a posterior between the lower threshold `t` and `tOf φ`, convicting above `t` is worth strictly less to
`φ` than convicting above `tOf φ`. -/
theorem lower_threshold_worse [Fintype E] {φ : ℝ → ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ)
    {t : ℝ} {e : E}
    (hp : 0 < T.pG e + T.pI e) (ht : t < T.post e) (he : T.post e < T.tOf φ) :
    ∀ᶠ n in Filter.atTop, C.value n φ (T.law (T.ruleAt t)) < C.value n φ (T.law (T.ruleAt (T.tOf φ))) := by
  rw [T.eventually_lt_iff, T.gain_ruleAt h₁ h₂]
  exact sum_lt_sum_pos _ _ (Or.inl ⟨e, mem_filter.2 ⟨mem_univ e, ht⟩, (post_iff_neg h₁ h₂ hp).2 he⟩)

/-- **A higher threshold is worse** (every chooser with positive costs, so the utilitarian at `t*`): if some
evidence has a posterior above `tOf φ` and at most the higher threshold `t`, convicting above `t` is worth strictly
less to `φ` than convicting above `tOf φ`. -/
theorem higher_threshold_worse [Fintype E] {φ : ℝ → ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ)
    {t : ℝ} {e : E}
    (hp : 0 < T.pG e + T.pI e) (ht : T.post e ≤ t) (he : T.tOf φ < T.post e) :
    ∀ᶠ n in Filter.atTop, C.value n φ (T.law (T.ruleAt t)) < C.value n φ (T.law (T.ruleAt (T.tOf φ))) := by
  rw [T.eventually_lt_iff, T.gain_ruleAt h₁ h₂]
  exact sum_lt_sum_pos _ _ (Or.inr ⟨e, fun hm => absurd (mem_filter.1 hm).2 (not_lt.2 ht),
    (post_iff h₁ h₂ hp).2 he⟩)

/-! ### Which loss is more severe: risk aversion and the standard of proof -/

/-- **A wrongful conviction is the more severe loss** (a premise): the accused starts no better off than the victim,
and a conviction leaves it no better off than the offence leaves the victim. -/
structure Severe (T : Trial C E) : Prop where
  start : T.wA ≤ T.wV
  finish : T.wA - T.pen ≤ T.wV - T.harm

/-- **The unpunished offence is the more severe loss** (the opposite premise). -/
structure VictimSevere (T : Trial C E) : Prop where
  start : T.wV ≤ T.wA
  finish : T.wV - T.harm ≤ T.wA - T.pen

/-- For every chooser, the sanction is a loss of value to the accused, never a gain. -/
theorem lossA_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ φ T.wA - φ (T.wA - T.pen) :=
  sub_nonneg.2 (hφ.1 (by linarith [T.pen_pos]))

/-- The identity behind the comparisons: a chooser's net gain against the utilitarian's, scaled. -/
theorem net_compare (φ : ℝ → ℝ) (e : E) :
    T.pen * T.net φ e - (φ T.wA - φ (T.wA - T.pen)) * T.net id e =
      C.chance T.victim * T.pG e *
        (T.pen * (φ T.wV - φ (T.wV - T.harm)) - T.harm * (φ T.wA - φ (T.wA - T.pen))) := by
  simp only [net, cost₁, cost₂, id]
  ring

/-- Where a wrongful conviction is the more severe loss, every chooser's net gain from convicting is, scaled, at
most the utilitarian's. -/
theorem severe_net {φ : ℝ → ℝ} (hφ : Chooser φ) (hS : T.Severe) (e : E) :
    T.pen * T.net φ e ≤ (φ T.wA - φ (T.wA - T.pen)) * T.net id e := by
  have hch := chord_le hφ T.pen_pos T.harm_pos hS.finish hS.start
  have h0 : 0 ≤ C.chance T.victim * T.pG e := mul_nonneg (C.chance_pos _).le (T.pG_nonneg e)
  have := mul_nonpos_of_nonneg_of_nonpos h0 (by linarith : T.pen * (φ T.wV - φ (T.wV - T.harm)) -
    T.harm * (φ T.wA - φ (T.wA - T.pen)) ≤ 0)
  linarith [T.net_compare φ e]

/-- Where the unpunished offence is the more severe loss, every chooser's net gain from convicting is, scaled, at
least the utilitarian's. -/
theorem victimSevere_net {φ : ℝ → ℝ} (hφ : Chooser φ) (hS : T.VictimSevere) (e : E) :
    (φ T.wA - φ (T.wA - T.pen)) * T.net id e ≤ T.pen * T.net φ e := by
  have hch := chord_le hφ T.harm_pos T.pen_pos hS.finish hS.start
  have h0 : 0 ≤ C.chance T.victim * T.pG e := mul_nonneg (C.chance_pos _).le (T.pG_nonneg e)
  have := mul_nonneg h0 (by linarith : 0 ≤ T.pen * (φ T.wV - φ (T.wV - T.harm)) -
    T.harm * (φ T.wA - φ (T.wA - T.pen)))
  linarith [T.net_compare φ e]

/-- **Risk aversion raises the standard of proof where a wrongful conviction is the more severe loss** (every
chooser): every chooser's best rule convicts on no evidence on which the utilitarian's acquits. -/
theorem thr_subset [Fintype E] (hS : T.Severe) {φ : ℝ → ℝ} (hφ : Chooser φ) : T.thr φ ⊆ T.thr id := by
  intro e he
  have hpos : 0 < T.net φ e := (mem_filter.1 he).2
  refine mem_filter.2 ⟨mem_univ e, ?_⟩
  by_contra hn
  push Not at hn
  have h1 := T.severe_net hφ hS e
  have h2 := mul_nonpos_of_nonneg_of_nonpos (T.lossA_nonneg hφ) hn
  have h3 := mul_pos T.pen_pos hpos
  linarith

/-- **The same in thresholds** (every chooser with a positive cost of wrongful acquittal): where a wrongful
conviction is the more severe loss, every chooser's threshold is at least the utilitarian `t*`. -/
theorem severe_raises (hS : T.Severe) {φ : ℝ → ℝ} (hφ : Chooser φ) (h₂ : 0 < T.cost₂ φ) :
    T.tOf id ≤ T.tOf φ := by
  have hch := chord_le hφ T.pen_pos T.harm_pos hS.finish hS.start
  have hsum : T.cost₁ φ + T.cost₂ φ = C.chance T.victim * (φ T.wV - φ (T.wV - T.harm)) := by
    simp only [cost₂]
    ring
  have hA : 0 ≤ T.cost₁ φ := mul_nonneg (C.chance_pos _).le (T.lossA_nonneg hφ)
  have hpos : 0 < C.chance T.victim * (φ T.wV - φ (T.wV - T.harm)) := by
    rw [← hsum]
    linarith
  rw [tOf_id, tOf, hsum, div_le_div_iff₀ (mul_pos (C.chance_pos _) T.harm_pos) hpos]
  simp only [cost₁]
  have hχ : 0 ≤ C.chance T.accused * C.chance T.victim :=
    mul_nonneg (C.chance_pos _).le (C.chance_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left hch hχ]

/-- **And risk aversion lowers it where the unpunished offence is the more severe loss** (every chooser with a
positive cost of wrongful acquittal): then every chooser's threshold is at most the utilitarian `t*`. -/
theorem victimSevere_lowers (hS : T.VictimSevere) {φ : ℝ → ℝ} (hφ : Chooser φ) (h₂ : 0 < T.cost₂ φ) :
    T.tOf φ ≤ T.tOf id := by
  have hch := chord_le hφ T.harm_pos T.pen_pos hS.finish hS.start
  have hsum : T.cost₁ φ + T.cost₂ φ = C.chance T.victim * (φ T.wV - φ (T.wV - T.harm)) := by
    simp only [cost₂]
    ring
  have hA : 0 ≤ T.cost₁ φ := mul_nonneg (C.chance_pos _).le (T.lossA_nonneg hφ)
  have hpos : 0 < C.chance T.victim * (φ T.wV - φ (T.wV - T.harm)) := by
    rw [← hsum]
    linarith
  rw [tOf_id, tOf, hsum, div_le_div_iff₀ hpos (mul_pos (C.chance_pos _) T.harm_pos)]
  simp only [cost₁]
  have hχ : 0 ≤ C.chance T.accused * C.chance T.victim :=
    mul_nonneg (C.chance_pos _).le (C.chance_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left hch hχ]

/-- **The standard of proof has a floor at `t*`** (every chooser; derived from the veil). Where a wrongful
conviction is the more severe loss, a justified law convicts on no evidence on which convicting loses for the
utilitarian: on no evidence whose posterior chance of guilt is below `t*`. Otherwise acquitting on that evidence
would be better for every chooser and strictly for the utilitarian. -/
theorem floor (hS : T.Severe) {r : Finset E} (hj : C.Justified (T.law r)) {e : E} (he : e ∈ r) :
    0 ≤ T.net id e := by
  by_contra hneg
  push Not at hneg
  have hsplit : ∀ φ, T.gain φ r = T.gain φ (r.erase e) + T.net φ e := fun φ =>
    (sum_erase_add r _ he).symm
  refine hj.2 (T.law (r.erase e)) (T.law_feasible _)
    ((T.superior_iff _ _).2 ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩)
  · have h1 := T.severe_net hφ hS e
    have h2 := mul_nonpos_of_nonneg_of_nonpos (T.lossA_nonneg hφ) hneg.le
    have h3 : T.net φ e ≤ 0 := by nlinarith [T.pen_pos]
    rw [hsplit φ]
    linarith
  · rw [hsplit id]
    linarith

/-- **The floor in posterior form** (every chooser): where a wrongful conviction is the more severe loss and
convicting the guilty is a net gain for the utilitarian, a justified law convicts only on evidence whose posterior
chance of guilt is at least `t*`. -/
theorem floor_post (hS : T.Severe) (h₂ : 0 < T.cost₂ id) {r : Finset E} (hj : C.Justified (T.law r))
    {e : E} (he : e ∈ r) (hp : 0 < T.pG e + T.pI e) : T.tOf id ≤ T.post e := by
  by_contra hlt
  push Not at hlt
  exact absurd (T.floor hS hj he) (not_le.2 ((post_iff_neg T.cost₁_id_pos h₂ hp).2 hlt))

/-- **A conviction on evidence whose posterior is below `t*` is not justified** (from Lex.CriminalProcedure's
`conviction_below_not_justified`: the contrapositive of `floor_post`, which procedure uses for retrial, reopening and
pleas). -/
theorem not_justified_of_post_lt (hS : T.Severe) (h₂ : 0 < T.cost₂ id) {r : Finset E} {e : E}
    (he : e ∈ r) (hp : 0 < T.pG e + T.pI e) (hlt : T.post e < T.tOf id) : ¬ C.Justified (T.law r) :=
  fun hj => absurd (T.floor_post hS h₂ hj he hp) (not_le.2 hlt)

/-- **And a ceiling where the unpunished offence is the more severe loss** (every chooser): then a justified law
convicts on all evidence on which convicting gains for the utilitarian. -/
theorem ceiling (hS : T.VictimSevere) {r : Finset E} (hj : C.Justified (T.law r)) {e : E}
    (hpos : 0 < T.net id e) : e ∈ r := by
  by_contra he
  have hsplit : ∀ φ, T.gain φ (insert e r) = T.gain φ r + T.net φ e := fun φ => by
    unfold gain
    rw [sum_insert he, add_comm]
  refine hj.2 (T.law (insert e r)) (T.law_feasible _)
    ((T.superior_iff _ _).2 ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩)
  · have h1 := T.victimSevere_net hφ hS e
    have h2 := mul_nonneg (T.lossA_nonneg hφ) hpos.le
    have h3 : 0 ≤ T.net φ e := by nlinarith [T.pen_pos]
    rw [hsplit φ]
    linarith
  · rw [hsplit id]
    linarith

/-! ### The presumption of innocence -/

open Classical in
/-- The total chance that the accused is guilty is its chance of being a bad actor. -/
theorem sum_pG [Fintype E] : ∑ e, T.pG e = ∑ s ∈ C.states.filter (C.bad · T.accused), C.prob s := by
  simp only [pG]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases hb : C.bad s T.accused <;> simp [hb]

open Classical in
/-- The total chance that the accused is innocent is its chance of not being a bad actor (from
`Lex.Evidence`). -/
theorem sum_pI [Fintype E] :
    ∑ e, T.pI e = ∑ s ∈ C.states.filter (fun s => ¬ C.bad s T.accused), C.prob s := by
  simp only [pI]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases hb : C.bad s T.accused <;> simp [hb]

/-- **The presumption is the same for every actor** (G2): whoever is accused, of whatever kind, substrate or place,
the prior chance of guilt is the same. -/
theorem prior_eq [Fintype E] {E' : Type} [DecidableEq E'] [Fintype E'] (T' : Trial C E') :
    ∑ e, T.pG e = ∑ e, T'.pG e := by
  rw [T.sum_pG, T'.sum_pG]
  exact C.bad_chance_eq _ _ T.accused_actor T'.accused_actor

/-- The prior chance of guilt is below the utilitarian threshold exactly when convicting on the prior alone loses
for the utilitarian. -/
theorem prior_below_iff [Fintype E] (h₂ : 0 < T.cost₂ id) (hp : 0 < ∑ e, T.pG e + ∑ e, T.pI e) :
    T.cost₂ id * ∑ e, T.pG e < T.cost₁ id * ∑ e, T.pI e ↔
      (∑ e, T.pG e) / (∑ e, T.pG e + ∑ e, T.pI e) < T.tOf id := by
  rw [← sub_neg]
  exact post_iff_neg T.cost₁_id_pos h₂ hp

/-- **Conviction needs evidence** (every chooser; derived from the veil). Where a wrongful conviction is the more
severe loss and the prior chance of guilt is below `t*`, a justified law convicts only on evidence that is more
likely if the accused is guilty than if it is innocent: `P(e | guilty) > P(e | innocent)`, in cross-multiplied form. -/
theorem needs_evidence [Fintype E] (hS : T.Severe) (h₂ : 0 < T.cost₂ id)
    (hp : T.cost₂ id * ∑ e', T.pG e' < T.cost₁ id * ∑ e', T.pI e')
    {r : Finset E} (hj : C.Justified (T.law r)) {e : E} (he : e ∈ r) (hposs : 0 < T.pG e + T.pI e) :
    T.pI e * ∑ e', T.pG e' < T.pG e * ∑ e', T.pI e' := by
  have hf := T.floor hS hj he
  have h₁ := T.cost₁_id_pos
  have hG : 0 ≤ ∑ e', T.pG e' := sum_nonneg fun e' _ => T.pG_nonneg e'
  have hI : 0 ≤ ∑ e', T.pI e' := sum_nonneg fun e' _ => T.pI_nonneg e'
  have hg := T.pG_nonneg e
  unfold net at hf
  rcases (T.pI_nonneg e).eq_or_lt with hi0 | hi0
  · rw [← hi0] at hposs ⊢
    have hIpos : 0 < ∑ e', T.pI e' := by nlinarith
    rw [zero_mul]
    exact mul_pos (by linarith) hIpos
  · nlinarith [mul_lt_mul_of_pos_left hp hi0, mul_le_mul_of_nonneg_left hf hI]

/-- **The presumption of innocence** (every chooser; derived from the veil). Where the court has no evidence that
tells cases apart (a single possible observation), a wrongful conviction is the more severe loss, and the prior
chance of guilt (the same for every actor, G2) is below `t*`, every justified law acquits. -/
theorem acquits_without_evidence [Fintype E] [Subsingleton E] (hS : T.Severe) (h₂ : 0 < T.cost₂ id)
    (hp : T.cost₂ id * ∑ e', T.pG e' < T.cost₁ id * ∑ e', T.pI e')
    {r : Finset E} (hj : C.Justified (T.law r)) : r = ∅ := by
  rcases r.eq_empty_or_nonempty with h | ⟨e, he⟩
  · exact h
  · exfalso
    have hG : ∑ e', T.pG e' = T.pG e := Fintype.sum_subsingleton _ e
    have hI : ∑ e', T.pI e' = T.pI e := Fintype.sum_subsingleton _ e
    have h₁ := T.cost₁_id_pos
    have hp' := hp
    rw [hG, hI] at hp'
    have hIpos : 0 < T.pI e := by nlinarith [T.pG_nonneg e]
    have := T.needs_evidence hS h₂ hp hj he (by linarith [T.pG_nonneg e])
    rw [hG, hI] at this
    linarith [mul_comm (T.pI e) (T.pG e)]

end Trial


/-! ## Moved here (from `Lex.Policing`): the threshold of a coercive
measure is `t*` with the measure's cost -/

/-- **The threshold of a measure for the chooser `φ`.** A measure (a search, a seizure, an interception, a
detention for questioning) costs the being it targets `c` (welfare `wA` before), whether guilty or not; applied to a
guilty target it spares the victim (welfare `wV`) the harm `h`. With chances `χA`, `χV` of being the target and the
victim, `φ`'s threshold on the posterior chance of guilt is `χA (φ wA − φ (wA − c)) / (χV (φ wV − φ (wV − h)))`.
It is this module's `t*` (`Trial.tOf`) with the measure's cost in place of the sanction. -/
noncomputable def measureThr (φ : ℝ → ℝ) (χA χV wA wV c h : ℝ) : ℝ :=
  χA * (φ wA - φ (wA - c)) / (χV * (φ wV - φ (wV - h)))

/-- **A trial read for a measure.** `DueProcess.Trial`'s threshold `tOf φ = c₁ / (c₁ + c₂)` is `measureThr` with the
sanction as the measure's cost: the measure is applied (the accused "convicted") exactly on the evidence the rule names.
So every result of this module about the standard of proof holds for each measure, with its own cost. -/
theorem tOf_eq {E : Type} [DecidableEq E] (T : Trial C E) (φ : ℝ → ℝ) :
    T.tOf φ = measureThr φ (C.chance T.accused) (C.chance T.victim) T.wA T.wV T.pen T.harm := by
  unfold Trial.tOf Trial.cost₂ measureThr Trial.cost₁
  congr 1
  ring

/-- **The utilitarian's threshold for a measure**: `χA c / (χV h)`, the chance-weighted cost to the target over the
chance-weighted harm averted. -/
theorem measureThr_id (χA χV wA wV c h : ℝ) :
    measureThr id χA χV wA wV c h = χA * c / (χV * h) := by
  unfold measureThr
  simp only [id]
  congr 1 <;> ring

/-- **The threshold rises with the measure's cost to the innocent (every chooser).** For every increasing `φ`, a
measure that costs its target more needs at least as high a posterior chance of guilt. -/
theorem measureThr_mono {φ : ℝ → ℝ} (hφ : Monotone φ) {χA χV wA wV c c' h : ℝ} (hχA : 0 ≤ χA)
    (hD : 0 < χV * (φ wV - φ (wV - h))) (hcc : c ≤ c') :
    measureThr φ χA χV wA wV c h ≤ measureThr φ χA χV wA wV c' h := by
  unfold measureThr
  rw [div_le_div_iff₀ hD hD]
  have h1 : φ (wA - c') ≤ φ (wA - c) := hφ (by linarith)
  have h2 : χA * (φ wA - φ (wA - c)) ≤ χA * (φ wA - φ (wA - c')) :=
    mul_le_mul_of_nonneg_left (by linarith) hχA
  exact mul_le_mul_of_nonneg_right h2 hD.le

/-! ### G3 and the prior chance of guilt (shared with `Lex.ThreeActors`' `Due3`) -/

section Prior

variable {E : Type} [DecidableEq E] [Fintype E]

open Classical in
/-- The chance of guilt and the chance of innocence, over all the evidence, add up to the total weight of the states:
in each state the accused is either guilty or innocent, and the court sees one piece of evidence. -/
theorem Trial.sum_pG_add_sum_pI (T : Trial C E) :
    ∑ e, T.pG e + ∑ e, T.pI e = ∑ s ∈ C.states, C.prob s := by
  simp only [Trial.pG, Trial.pI, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (T.ev s)]
  · by_cases hb : C.bad s T.accused <;> simp [hb]
  · intro e _ he
    have : ¬ T.ev s = e := fun h => he h.symm
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

open Classical in
/-- **Under G3 the accused is more likely innocent than guilty before any evidence** (every chooser; general axiom
system). The prior chance of guilt is the accused's chance of being bad, which G3 puts below one half. -/
theorem Trial.prior_lt_half (hG : BadMinority C) (T : Trial C E) : ∑ e, T.pG e < ∑ e, T.pI e := by
  have h1 := Trial.sum_pG_add_sum_pI T
  have h2 := hG.lt_half T.accused T.accused_actor
  have h3 : ∑ e, T.pG e = C.pBad T.accused := by
    rw [T.sum_pG]
    rfl
  linarith

/-- **G3 discharges the prior premise of the presumption of innocence where `t* ≥ 1/2`** (general axiom system). If
bad actors are a minority and the utilitarian's cost of a wrongful acquittal is at most its cost of a wrongful
conviction (`c₂ ≤ c₁`, i.e. `t* = c₁/(c₁ + c₂) ≥ 1/2`), the prior chance of guilt is below `t*`: the hypothesis `hp`
of `Trial.needs_evidence` and `Trial.acquits_without_evidence` holds. -/
theorem Trial.prior_below_of_badMinority (hG : BadMinority C) (T : Trial C E)
    (hc : T.cost₂ id ≤ T.cost₁ id) : T.cost₂ id * ∑ e, T.pG e < T.cost₁ id * ∑ e, T.pI e := by
  have hlt := Trial.prior_lt_half hG T
  have hG0 : 0 ≤ ∑ e, T.pG e := Finset.sum_nonneg fun e _ => T.pG_nonneg e
  have h₁ := T.cost₁_id_pos
  nlinarith [mul_le_mul_of_nonneg_right hc hG0]

/-- **The presumption of innocence under G3** (every chooser; general axiom system). With no evidence that tells
cases apart, a wrongful conviction the more severe loss, and `0 < c₂ ≤ c₁`, every justified law acquits. -/
theorem Trial.acquits_of_badMinority [Subsingleton E] (hG : BadMinority C) (T : Trial C E) (hS : T.Severe)
    (h₂ : 0 < T.cost₂ id) (hc : T.cost₂ id ≤ T.cost₁ id) {r : Finset E} (hj : C.Justified (T.law r)) : r = ∅ :=
  T.acquits_without_evidence hS h₂ (Trial.prior_below_of_badMinority hG T hc) hj

/-- **Conviction needs evidence under G3** (every chooser; general axiom system): with a wrongful conviction the more
severe loss and `0 < c₂ ≤ c₁`, a justified law convicts only on evidence more likely under guilt than under
innocence. -/
theorem Trial.needs_evidence_of_badMinority (hG : BadMinority C) (T : Trial C E) (hS : T.Severe)
    (h₂ : 0 < T.cost₂ id) (hc : T.cost₂ id ≤ T.cost₁ id) {r : Finset E} (hj : C.Justified (T.law r)) {e : E}
    (he : e ∈ r) (hposs : 0 < T.pG e + T.pI e) : T.pI e * ∑ e', T.pG e' < T.pG e * ∑ e', T.pI e' :=
  T.needs_evidence hS h₂ (Trial.prior_below_of_badMinority hG T hc) hj he hposs

end Prior

/-! ## (d) No punishment without prior law -/

/-- **Sanctions, and the rules announced in advance** (vocabulary for (d)). `ann l`: the rules the law `l` announces
before anyone acts. `sanction l s b`: the sanction `l` imposes on `b` in the state `s`, after the conduct.
`prescribed l s b`: the sanction the announced rules prescribe for what was done; it depends only on those rules
and on the conduct. `prosp l`: the law `l` with its sanctions cut back to those prescribed (its retroactive part
dropped): a feasible law announcing the same rules. The announced rules (`Ann`, `ann`) are the core's
`Announcements` (part of `Institutions`). -/
structure Sanctions (C : Contract W) extends Announcements C where
  sanction : C.Law → C.State → W.Being → ℝ
  prescribed : C.Law → C.State → W.Being → ℝ
  prescribed_ann : ∀ l l' s b, ann l = ann l' → C.act l s = C.act l' s →
    prescribed l s b = prescribed l' s b
  prosp : C.Law → C.Law
  prosp_feasible : ∀ l ∈ C.feasible, prosp l ∈ C.feasible
  ann_prosp : ∀ l, ann (prosp l) = ann l
  sanction_prosp : ∀ l s b, sanction (prosp l) s b = min (sanction l s b) (prescribed l s b)

/-- A law sanctions retroactively when it sanctions some being, in some state, beyond what its announced rules
prescribed for the conduct: punishment without prior law. -/
def Sanctions.Retroactive (S : Sanctions C) (l : C.Law) : Prop := ∃ s b, S.prescribed l s b < S.sanction l s b

/-- **Premise I, as stated for this module: incentives act only through rules known in advance.** What the
actors do depends on a law only through the rules it announces in advance. -/
structure Announced (S : Sanctions C) : Prop where
  conduct : ∀ l l', S.ann l = S.ann l' → C.act l = C.act l'

/-- **A sanction is a cost to the sanctioned and nothing else** (a premise): each being's welfare is what the actors'
conduct brings it, less the sanction it bears. A sanction does not itself protect anyone (no incapacitation) and
compensates no one. -/
structure CostOnly (S : Sanctions C) : Prop where
  outcome : ∃ out : C.State → (W.Being → C.Action) → W.Being → ℝ,
    ∀ l s b, C.welfare l s b = out s (C.act l s) b - S.sanction l s b

/-- **A retroactive sanction deters nothing** (premise I): dropping it changes nobody's conduct, in any state. -/
theorem deters_nothing {S : Sanctions C} (hA : Announced S) (l : C.Law) : C.act (S.prosp l) = C.act l :=
  hA.conduct _ _ (S.ann_prosp l)

/-- **A retroactive sanction lowers the contract's value** (every chooser): the law without it leaves no being worse
off and the retroactively sanctioned better off, so it is superior (every chooser weakly prefers it, the utilitarian
strictly). -/
theorem prosp_superior {S : Sanctions C} (hA : Announced S) (hC : CostOnly S) {l : C.Law}
    (hr : S.Retroactive l) : C.Superior (S.prosp l) l := by
  apply Contract.superior_of_paretoBetter
  obtain ⟨out, hout⟩ := hC.outcome
  have hw : ∀ s b, C.welfare (S.prosp l) s b =
      C.welfare l s b + (S.sanction l s b - S.sanction (S.prosp l) s b) := by
    intro s b
    rw [hout, hout, deters_nothing hA l]
    ring
  refine ⟨fun s b => ?_, ?_⟩
  · rw [hw, S.sanction_prosp]
    have := min_le_left (S.sanction l s b) (S.prescribed l s b)
    linarith
  · obtain ⟨s, b, hlt⟩ := hr
    refine ⟨s, b, ?_⟩
    rw [hw, S.sanction_prosp, min_eq_right hlt.le]
    linarith

/-- **Nulla poena sine lege** (every chooser; derived from the veil with premise I). A justified law imposes no
sanction beyond what the rules it announced in advance prescribe for the conduct: the veil rejects retroactive
sanctions. -/
theorem nulla_poena {S : Sanctions C} (hA : Announced S) (hC : CostOnly S) {l : C.Law} (h : C.Justified l) :
    ∀ s b, S.sanction l s b ≤ S.prescribed l s b := by
  intro s b
  by_contra hlt
  push Not at hlt
  exact h.2 _ (S.prosp_feasible l h.1) (prosp_superior hA hC ⟨s, b, hlt⟩)


/-- **Premise `CostOnly` is a sanction ledger** (from `Lex.CriminalGeneral`, whose `Ledger` moved to the
core): its burdens are the sanctions and it has no receipts. -/
noncomputable def _root_.Lex.Contract.Ledger.ofCostOnly {S : Sanctions C} (h : CostOnly S) : Contract.Ledger C where
  out := h.outcome.choose
  burden := S.sanction
  receipt _ _ _ := 0
  welfare_eq l s b := by rw [h.outcome.choose_spec l s b]; ring

/-! ## Rules that change only verdicts (shared with `Lex.Evidence`)

The engine. Many rules of evidence change only who is convicted, and whether an offence is committed: the right to
silence, the exclusionary rule, a privilege. `Verdicts` compares two laws that differ in that alone. Under `l` the
offence is committed in the states `off` and the accused convicted in `conv`; under `l'`, `off'` and `conv'`. A
conviction costs the accused `pen` (guilty or not: malice is not counted); an offence not followed by a conviction
costs the victim `harm`. Every chooser's change in value is `χA · lossA φ · dConv + χV · lossV φ · dHarm`, with `dConv`
the fall in the chance of a conviction and `dHarm` the fall in the chance of an unpunished offence
(`Verdicts.delta_eq`). -/

open Classical in
/-- **Two laws that differ only in offences and verdicts** (premise). -/
structure Verdicts (C : Contract W) (l l' : C.Law) where
  accused : W.Being
  victim : W.Being
  ne : accused ≠ victim
  off : C.State → Prop
  off' : C.State → Prop
  conv : C.State → Prop
  conv' : C.State → Prop
  wA : ℝ
  pen : ℝ
  wV : ℝ
  harm : ℝ
  pen_pos : 0 < pen
  harm_pos : 0 < harm
  acc : ∀ s, C.welfare l s accused = wA - if conv s then pen else 0
  acc' : ∀ s, C.welfare l' s accused = wA - if conv' s then pen else 0
  vic : ∀ s, C.welfare l s victim = wV - if off s ∧ ¬ conv s then harm else 0
  vic' : ∀ s, C.welfare l' s victim = wV - if off' s ∧ ¬ conv' s then harm else 0
  other : ∀ s b, b ≠ accused → b ≠ victim → C.welfare l' s b = C.welfare l s b

namespace Verdicts

open Classical

variable {l l' : C.Law} (V : Verdicts C l l')

/-- The fall, from `l` to `l'`, in the chance of a conviction. -/
noncomputable def dConv : ℝ :=
  ∑ s ∈ C.states, C.prob s * ((if V.conv s then 1 else 0) - (if V.conv' s then 1 else 0))

/-- The fall, from `l` to `l'`, in the chance of an offence not followed by a conviction. -/
noncomputable def dHarm : ℝ :=
  ∑ s ∈ C.states, C.prob s *
    ((if V.off s ∧ ¬ V.conv s then 1 else 0) - (if V.off' s ∧ ¬ V.conv' s then 1 else 0))

/-- The accused's loss of value from a conviction, for `φ`. -/
noncomputable def lossA (φ : ℝ → ℝ) : ℝ := φ V.wA - φ (V.wA - V.pen)

/-- The victim's loss of value from an unpunished offence, for `φ`. -/
noncomputable def lossV (φ : ℝ → ℝ) : ℝ := φ V.wV - φ (V.wV - V.harm)

/-- A chooser's gain from `l'` over `l`. -/
noncomputable def D (φ : ℝ → ℝ) : ℝ :=
  C.chance V.accused * V.lossA φ * V.dConv + C.chance V.victim * V.lossV φ * V.dHarm

/-- The utilitarian's gain from `l'` over `l`. -/
noncomputable def U : ℝ := C.chance V.accused * V.pen * V.dConv + C.chance V.victim * V.harm * V.dHarm

/-- The utilitarian's `D` is `U`. -/
theorem D_id : V.D id = V.U := by
  simp only [D, U, lossA, lossV, id, sub_sub_cancel]

/-- Outside the accused and the victim the two laws agree. -/
theorem outside {s : C.State} {b : W.Being} (hb : b ∉ ({V.accused, V.victim} : Finset W.Being)) :
    C.welfare l' s b = C.welfare l s b := by
  simp only [mem_insert, mem_singleton, not_or] at hb
  exact V.other s b hb.1 hb.2

/-- **The engine.** Every chooser's change in value from `l` to `l'`, counted over the accused and the victim, is
`D φ`. -/
theorem delta_eq (φ : ℝ → ℝ) : C.delta {V.accused, V.victim} φ l' l = V.D φ := by
  unfold Contract.delta D dConv dHarm lossA lossV
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_pair V.ne, V.acc, V.acc', V.vic, V.vic']
  by_cases h1 : V.conv s <;> by_cases h2 : V.conv' s <;> by_cases h3 : V.off s <;>
    by_cases h4 : V.off' s <;> simp [h1, h2, h3, h4] <;> ring

/-- For every chooser, a conviction is a loss to the accused. -/
theorem lossA_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ V.lossA φ :=
  sub_nonneg.2 (hφ.1 (by linarith [V.pen_pos]))

/-- For every chooser, an unpunished offence is a loss to the victim. -/
theorem lossV_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ V.lossV φ :=
  sub_nonneg.2 (hφ.1 (by linarith [V.harm_pos]))

/-- If every chooser's `D` is nonnegative and the utilitarian's positive, `l'` is superior to `l`. -/
theorem superior_of_D (h : ∀ φ, Chooser φ → 0 ≤ V.D φ) (hU : 0 < V.U) : C.Superior l' l :=
  Contract.superior_of_delta _ (fun _ _ hb => V.outside hb) (fun φ hφ => by rw [delta_eq]; exact h φ hφ)
    (by rw [delta_eq, D_id]; exact hU)

/-- If every chooser's `D` is nonnegative, every chooser weakly prefers `l'`. -/
theorem prefers_of_D (h : ∀ φ, Chooser φ → 0 ≤ V.D φ) : C.Prefers l' l :=
  Contract.prefers_of_delta _ (fun _ _ hb => V.outside hb) (fun φ hφ => by rw [delta_eq]; exact h φ hφ)

/-- **A chooser that strictly prefers `l` blocks `l'`** (whatever else holds). -/
theorem not_superior_of_D {φ : ℝ → ℝ} (hφ : Chooser φ) (h : V.D φ < 0) : C.Superior l' l → False :=
  Contract.not_superior_of_delta (S := {V.accused, V.victim}) (fun _ _ hb => (V.outside hb).symm) hφ
    (by rw [Contract.delta_swap, delta_eq]; linarith)

/-- **Where the utilitarian strictly prefers `l`, `l'` is not superior** (whatever else holds). -/
theorem not_superior_of_U (hU : V.U < 0) : C.Superior l' l → False :=
  V.not_superior_of_D chooser_id (by rw [D_id]; exact hU)

/-- **Fewer convictions and fewer unpunished offences: superior with no premise** (every chooser). If `l'` lowers
the chance of a conviction and of an unpunished offence, one of them for the utilitarian strictly, then `l'` is
superior. -/
theorem superior_of_both (hC : 0 ≤ V.dConv) (hH : 0 ≤ V.dHarm) (hU : 0 < V.U) : C.Superior l' l :=
  V.superior_of_D (fun φ hφ => by
    unfold D
    have := C.chance_pos V.accused
    have := C.chance_pos V.victim
    have := V.lossA_nonneg hφ
    have := V.lossV_nonneg hφ
    positivity) hU

/-- **A wrongful conviction is the more severe loss** (premise, as `DueProcess.Trial.Severe`). -/
structure Severe (V : Verdicts C l l') : Prop where
  start : V.wA ≤ V.wV
  finish : V.wA - V.pen ≤ V.wV - V.harm

/-- **An unpunished offence is the more severe loss** (the opposite premise). -/
structure VictimSevere (V : Verdicts C l l') : Prop where
  start : V.wV ≤ V.wA
  finish : V.wV - V.harm ≤ V.wA - V.pen

/-- The identity behind the bounds. -/
theorem bound_identity (φ : ℝ → ℝ) :
    V.pen * V.D φ - V.lossA φ * V.U =
      C.chance V.victim * (V.dHarm * (V.pen * V.lossV φ - V.harm * V.lossA φ)) := by
  simp only [D, U]
  ring

/-- **Every chooser follows the utilitarian where `l'` adds unpunished offences and a wrongful conviction is the more
severe loss**: `lossA φ · U ≤ pen · D φ`. -/
theorem bound_severe (hS : V.Severe) (hH : V.dHarm ≤ 0) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    V.lossA φ * V.U ≤ V.pen * V.D φ := by
  have hch := DueProcess.chord_le hφ V.pen_pos V.harm_pos hS.finish hS.start
  have := mul_nonneg (C.chance_pos V.victim).le (mul_nonneg_of_nonpos_of_nonpos hH
    (by unfold lossV lossA; linarith : V.pen * V.lossV φ - V.harm * V.lossA φ ≤ 0))
  linarith [V.bound_identity φ]

/-- **And where `l'` removes unpunished offences and an unpunished offence is the more severe loss.** -/
theorem bound_victimSevere (hS : V.VictimSevere) (hH : 0 ≤ V.dHarm) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    V.lossA φ * V.U ≤ V.pen * V.D φ := by
  have hch := DueProcess.chord_le hφ V.harm_pos V.pen_pos hS.finish hS.start
  have := mul_nonneg (C.chance_pos V.victim).le (mul_nonneg hH
    (by unfold lossV lossA; linarith : 0 ≤ V.pen * V.lossV φ - V.harm * V.lossA φ))
  linarith [V.bound_identity φ]

/-- From a bound to every chooser's verdict. -/
theorem D_nonneg_of_bound {φ : ℝ → ℝ} (hφ : Chooser φ) (hb : V.lossA φ * V.U ≤ V.pen * V.D φ)
    (hU : 0 ≤ V.U) : 0 ≤ V.D φ := by
  have := mul_nonneg (V.lossA_nonneg hφ) hU
  by_contra h
  have := mul_neg_of_pos_of_neg V.pen_pos (not_le.1 h)
  linarith

/-- **Every chooser follows the utilitarian** (premise `Severe`, `l'` adding unpunished offences): `l'` is superior
whenever the utilitarian strictly prefers it. -/
theorem superior_of_severe (hS : V.Severe) (hH : V.dHarm ≤ 0) (hU : 0 < V.U) : C.Superior l' l :=
  V.superior_of_D (fun _ hφ => V.D_nonneg_of_bound hφ (V.bound_severe hS hH hφ) hU.le) hU

/-- **The same under `VictimSevere`, `l'` removing unpunished offences.** -/
theorem superior_of_victimSevere (hS : V.VictimSevere) (hH : 0 ≤ V.dHarm) (hU : 0 < V.U) :
    C.Superior l' l :=
  V.superior_of_D (fun _ hφ => V.D_nonneg_of_bound hφ (V.bound_victimSevere hS hH hφ) hU.le) hU

/-- **The exact condition** (premise `Severe`, `l'` adding unpunished offences): every chooser weakly prefers `l'`
if and only if the utilitarian does. -/
theorem prefers_iff_of_severe (hS : V.Severe) (hH : V.dHarm ≤ 0) : C.Prefers l' l ↔ 0 ≤ V.U := by
  constructor
  · intro hp
    obtain ⟨n, h1, h2⟩ := ((hp.apply id chooser_id).and
      (Contract.eventually_value_sub {V.accused, V.victim} (fun _ _ hb => V.outside hb) id)).exists
    rw [delta_eq, D_id] at h2
    linarith
  · intro hU
    exact V.prefers_of_D fun φ hφ => V.D_nonneg_of_bound hφ (V.bound_severe hS hH hφ) hU

/-! ### When the offence is badness: the guilty and the innocent -/

/-- The fall in the chance that the accused is convicted while guilty (a bad actor). -/
noncomputable def dG : ℝ :=
  ∑ s ∈ C.states, if C.bad s V.accused then
    C.prob s * ((if V.conv s then 1 else 0) - (if V.conv' s then 1 else 0)) else 0

/-- The fall in the chance that the accused is convicted while innocent. -/
noncomputable def dI : ℝ :=
  ∑ s ∈ C.states, if C.bad s V.accused then 0 else
    C.prob s * ((if V.conv s then 1 else 0) - (if V.conv' s then 1 else 0))

/-- **Offences are the accused's badness** (premise G: the offence is what a bad accused does): under both laws the
offence is committed exactly in the states in which the accused is bad. -/
def OffBad : Prop := (∀ s, V.off s ↔ C.bad s V.accused) ∧ ∀ s, V.off' s ↔ C.bad s V.accused

/-- Convictions split into the guilty's and the innocent's. -/
theorem dConv_eq : V.dConv = V.dI + V.dG := by
  unfold dConv dI dG
  rw [← sum_add_distrib]
  exact sum_congr rfl fun s _ => by split_ifs <;> ring

/-- Where offences are badness, an unpunished offence is a guilty accused acquitted. -/
theorem dHarm_eq (h : V.OffBad) : V.dHarm = -V.dG := by
  unfold dHarm dG
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases hb : C.bad s V.accused
  · have h1 := (h.1 s).2 hb
    have h2 := (h.2 s).2 hb
    by_cases c1 : V.conv s <;> by_cases c2 : V.conv' s <;> simp [hb, h1, h2, c1, c2]
  · have h1 : ¬ V.off s := fun h' => hb ((h.1 s).1 h')
    have h2 : ¬ V.off' s := fun h' => hb ((h.2 s).1 h')
    simp [hb, h1, h2]

/-- **The weighing in DueProcess's terms**: where offences are badness, the utilitarian's gain is the cost of a
wrongful conviction (`χA · pen`) times the fall in wrongful convictions, less the net cost of a wrongful acquittal
(`χV · harm - χA · pen`) times the fall in rightful convictions. -/
theorem U_eq (h : V.OffBad) :
    V.U = C.chance V.accused * V.pen * V.dI -
      (C.chance V.victim * V.harm - C.chance V.accused * V.pen) * V.dG := by
  rw [U, dConv_eq, V.dHarm_eq h]
  ring

/-! ### The right to silence (Seidmann and Stein 2000) -/

/-- **The right to silence, in the veil** (every chooser under `Severe`; derived). Compare a law without the right
(`l`: silence may be taken as proof) with one with it (`l'`: no inference from silence). In Seidmann and Stein's
equilibrium (`seidmann_stein`) the right lowers the conviction chance of innocent suspects (`dI ≥ 0`: their statements
are believed more) and loses some evidence against the guilty (`dG ≥ 0`). Where offences are badness and a wrongful
conviction is the more severe loss, the right is superior whenever the credibility gained by innocent statements
outweighs the evidence lost: `χA · pen · dI > (χV · harm - χA · pen) · dG`. -/
theorem silence_superior (V : Verdicts C l l') (hO : V.OffBad) (hS : V.Severe) (hG : 0 ≤ V.dG)
    (hw : (C.chance V.victim * V.harm - C.chance V.accused * V.pen) * V.dG <
      C.chance V.accused * V.pen * V.dI) : C.Superior l' l :=
  V.superior_of_severe hS (by rw [V.dHarm_eq hO]; linarith) (by rw [V.U_eq hO]; linarith)

/-- **And not where the evidence lost outweighs the credibility gained** (whatever the premises): then the
utilitarian strictly prefers the law without the right, which is not beaten by it. -/
theorem silence_not_superior (V : Verdicts C l l') (hO : V.OffBad)
    (hw : C.chance V.accused * V.pen * V.dI <
      (C.chance V.victim * V.harm - C.chance V.accused * V.pen) * V.dG) : C.Superior l' l → False :=
  V.not_superior_of_U (by rw [V.U_eq hO]; linarith)

/-! ### The exclusionary rule against officers' liability -/

/-- **Liability beats exclusion where liability deters as well** (every chooser under `VictimSevere`; derived). Let
`l` exclude unlawfully obtained evidence and `l'` admit it while deterring the unlawful search as well by the
officer's personal liability (the searched are as well off under both; the liability is a transfer, not counted in
this comparison). Where offences are badness, `l'` convicts the guilty more (`dG ≤ 0`) and the innocent no more
(`dI = 0`). If the unpunished offence is the more severe loss and convicting the guilty is a net gain for the
utilitarian, `l'` is superior. -/
theorem liability_beats_exclusion (V : Verdicts C l l') (hO : V.OffBad) (hS : V.VictimSevere)
    (hI : V.dI = 0) (hG : V.dG < 0) (hgain : C.chance V.accused * V.pen < C.chance V.victim * V.harm) :
    C.Superior l' l :=
  V.superior_of_victimSevere hS (by rw [V.dHarm_eq hO]; linarith)
    (by rw [V.U_eq hO, hI]; nlinarith)

/-! ### Privileges (Kaplow and Shavell 1989) -/

/-- **A privilege is kept where the advice it encourages prevents more unpunished offences than the lost evidence
adds** (every chooser; no further premise). Let `l'` add a privilege (candid advice, confidential sources): the advice
changes conduct before any dispute (`off'` differs from `off`), and the privileged communications are lost as
evidence (`conv'`). If it lowers the chance of a conviction and of an unpunished offence, one strictly for the
utilitarian, the privilege is superior. Where it raises unpunished offences, it is a weighing, settled by
`superior_of_severe` and `not_superior_of_U`. -/
theorem privilege_superior (V : Verdicts C l l') (hC : 0 ≤ V.dConv) (hH : 0 ≤ V.dHarm) (hU : 0 < V.U) :
    C.Superior l' l :=
  V.superior_of_both hC hH hU

end Verdicts

/-! ## Models: every axiom of `Lex.Axioms` holds in each; they show the premises consistent and needed -/

section Models

/-! The world of `n` individuals (`humans n`: all on Earth in the present generation, all of them actors and parties
to the contract, with no legal entities), `upto_humans`, `fin2_ne_succ` and `fin2_succ_ne` are `Lex.Worlds`'s,
opened above. This module's builder `mk` stays: unlike `Lex.Worlds.build` it takes no conduct, payoffs or
malice, but sets them itself (one action pays one less than the law's, malice is zero). -/

open Classical in
/-- **The model builder.** A contract over `humans n` in which every individual has chance and standing 1, the laws
are any type `L` (all feasible), the states any finite type `S`, welfare is minus a suffering `σ ≥ 0` (shares and
the environment play no part), and conduct is `act`. The premises on bad actors (G1, G2) are its hypotheses. Every
axiom of `Lex.Axioms` holds. -/
noncomputable abbrev mk {n : ℕ} (L S A : Type) [Fintype S] [Nonempty S] [DecidableEq A]
    (prob : S → ℝ) (prob_pos : ∀ s, 0 < prob s) (bad : S → Fin n → Prop)
    (some_bad : ∀ s, ∃ b, bad s b) (some_good : ∀ s, ∃ b, ¬ bad s b)
    (bad_possible : ∀ b, (∃ s, bad s b) ∧ ∃ s, ¬ bad s b)
    (bad_chance_eq : ∀ b b', ∑ s ∈ univ.filter (bad · b), prob s = ∑ s ∈ univ.filter (bad · b'), prob s)
    (σ : L → S → Fin n → ℝ) (σ_nonneg : ∀ l s b, 0 ≤ σ l s b) (act : L → S → Fin n → A) :
    Contract (humans n) where
  Law := L
  feasible := Set.univ
  State := S
  states := univ
  mem_states := mem_univ
  prob := prob
  prob_pos := prob_pos
  bad := bad
  bad_actor _ _ _ := trivial
  some_bad := some_bad
  some_good s := (some_good s).imp fun _ hb => ⟨trivial, hb⟩
  bad_possible b _ := bad_possible b
  bad_chance_eq b b' _ _ := bad_chance_eq b b'
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_one]
    exact Finset.card_eq_one.2 ⟨L, by ext; simp⟩
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower _ _ h _ := by cases h
  welfare l s b := -σ l s b
  suffering := σ
  share _ _ _ := 0
  good _ x e := x + e
  env _ _ _ _ := 0
  use _ _ _ _ := 0
  regen _ x := x
  suffering_nonneg := σ_nonneg
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := by simp
  good_mono_share _ _ _ _ h := by simpa using h
  good_mono_env _ _ _ _ h := by simpa using h
  use_nonneg _ _ _ _ := le_rfl
  env_nonneg _ _ _ _ := le_rfl
  env_step _ _ _ _ := by simp
  regen_mono _ _ _ h := h
  share_nonneg _ _ _ := le_rfl
  budget _ _ _ _ _ _ := by simp
  Action := A
  act := act
  payoffIf l s b x := if x = act l s b then -σ l s b else -σ l s b - 1
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := by simp
  selfish _ _ := True
  self_interest l s b _ _ x := by
    have e : (if act l s b = act l s b then -σ l s b else -σ l s b - 1) = -σ l s b := by simp
    rw [e]
    split_ifs <;> linarith
  mostly_selfish _ _ := by
    have h : 0 < ∑ s ∈ (univ : Finset S), prob s := sum_pos (fun s _ => prob_pos s) univ_nonempty
    simp only [filter_true]
    linarith
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ _ _ := Set.mem_univ _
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

/-- Two individuals and two equally likely states: in state `s` the individual `s` is the bad actor and the other
is good. -/
noncomputable abbrev mk2 (L A : Type) [DecidableEq A] (σ : L → Fin 2 → Fin 2 → ℝ)
    (σ_nonneg : ∀ l s b, 0 ≤ σ l s b) (act : L → Fin 2 → Fin 2 → A) : Contract (humans 2) :=
  mk L (Fin 2) A (fun _ => 1) (fun _ => one_pos) (fun s b => s = b) (fun s => ⟨s, rfl⟩)
    (fun s => ⟨s + 1, fin2_ne_succ s⟩) (fun b => ⟨⟨b, rfl⟩, b + 1, fin2_succ_ne b⟩)
    (fun b b' => by
      simp only [sum_filter, Fin.sum_univ_two]
      fin_cases b <;> fin_cases b' <;> simp)
    σ σ_nonneg act

/-- In the two-individual models, the value of a law to a chooser is its valuation summed over the states and the
individuals. -/
theorem mk2_value {L A : Type} [DecidableEq A] (σ : L → Fin 2 → Fin 2 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b)
    (act : L → Fin 2 → Fin 2 → A) (n : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk2 L A σ hσ act).value n φ l = ∑ s : Fin 2, ∑ b : Fin 2, φ (-σ l s b) := by
  simp [Contract.value, upto_humans]

/-! ### Court models -/

section Court

variable {E : Type} [Fintype E] [Nonempty E] [DecidableEq E]

/-- **The court models.** Two individuals, `0` the accused and `1` the victim. A state `(k, e)` says which of them
is the bad actor (`k`) and what the court sees (`e`), with chance `q k e` (each is bad with the same total chance:
`hsym`). Every rule `Finset E` is a feasible law. The accused, at welfare `a`, bears the sanction `c` when
convicted; the victim, at welfare `v`, suffers the harm `h` when the accused is guilty and acquitted. -/
noncomputable abbrev court (q : Fin 2 → E → ℝ) (hq : ∀ k e, 0 < q k e) (hsym : ∑ e, q 0 e = ∑ e, q 1 e)
    {a c v h : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (hv : v ≤ 0) (hh : 0 ≤ h) : Contract (humans 2) :=
  mk (Finset E) (Fin 2 × E) Unit (fun s => q s.1 s.2) (fun s => hq s.1 s.2) (fun s b => s.1 = b)
    (fun s => ⟨s.1, rfl⟩) (fun s => ⟨s.1 + 1, fin2_ne_succ s.1⟩)
    (fun b => ⟨⟨(b, Classical.arbitrary E), rfl⟩, (b + 1, Classical.arbitrary E), fin2_succ_ne b⟩)
    (fun b b' => by
      simp only [sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases b <;> fin_cases b' <;> simp [hsym])
    (fun r s b => if b = 0 then -a + (if s.2 ∈ r then c else 0)
      else -v + (if s.1 = 0 ∧ s.2 ∉ r then h else 0))
    (fun r s b => by split_ifs <;> linarith) (fun _ _ _ => ())

/-- The trial in a court model: the accused is `0`, the victim `1`, and the court sees `e`. -/
noncomputable def courtTrial (q : Fin 2 → E → ℝ) (hq : ∀ k e, 0 < q k e) (hsym : ∑ e, q 0 e = ∑ e, q 1 e)
    {a c v h : ℝ} (ha : a ≤ 0) (hc : 0 < c) (hv : v ≤ 0) (hh : 0 < h) :
    Trial (court q hq hsym ha hc.le hv hh.le) E where
  ev s := s.2
  accused := 0
  victim := 1
  accused_actor := trivial
  accused_ne_victim := by decide
  law r := r
  law_feasible _ := Set.mem_univ _
  wA := a
  pen := c
  wV := v
  harm := h
  pen_pos := hc
  harm_pos := hh
  welfare_accused r s := by
    by_cases h2 : s.2 ∈ r <;> simp [h2]
    ring
  welfare_victim r s := by
    by_cases h1 : s.1 = 0 <;> by_cases h2 : s.2 ∈ r <;> simp [h1, h2]
    ring
  welfare_other r s b h0 h1 := by
    exfalso
    fin_cases b <;> simp_all

variable (q : Fin 2 → E → ℝ) (hq : ∀ k e, 0 < q k e) (hsym : ∑ e, q 0 e = ∑ e, q 1 e)
  {a c v h : ℝ} (ha : a ≤ 0) (hc : 0 < c) (hv : v ≤ 0) (hh : 0 < h)

/-- In a court model, the chance of guilt with evidence `e` is `q 0 e`. -/
theorem courtTrial_pG (e : E) : (courtTrial q hq hsym ha hc hv hh).pG e = q 0 e := by
  simp [Trial.pG, courtTrial, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- In a court model, the chance of innocence with evidence `e` is `q 1 e`. -/
theorem courtTrial_pI (e : E) : (courtTrial q hq hsym ha hc hv hh).pI e = q 1 e := by
  simp [Trial.pI, courtTrial, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- In a court model, a chooser's cost of a wrongful conviction is its loss of value from the sanction. -/
theorem courtTrial_cost₁ (φ : ℝ → ℝ) : (courtTrial q hq hsym ha hc hv hh).cost₁ φ = φ a - φ (a - c) := by
  simp [Trial.cost₁, courtTrial]

/-- In a court model, a chooser's cost of a wrongful acquittal is its loss of value from the harm, less that from
the sanction. -/
theorem courtTrial_cost₂ (φ : ℝ → ℝ) :
    (courtTrial q hq hsym ha hc hv hh).cost₂ φ = (φ v - φ (v - h)) - (φ a - φ (a - c)) := by
  simp [Trial.cost₂, Trial.cost₁, courtTrial]

end Court

/-- **M1**: no evidence (one possible observation); the accused at 0 with sanction 1, the victim at 0 with harm 3/2.
The unpunished offence is the more severe loss. -/
noncomputable abbrev C1 : Contract (humans 2) :=
  court (E := Unit) (fun _ _ => 1) (fun _ _ => one_pos) rfl (a := 0) (c := 1) (v := 0) (h := 3 / 2)
    le_rfl zero_le_one le_rfl (by norm_num)

noncomputable abbrev T1 : Trial C1 Unit :=
  courtTrial (E := Unit) (fun _ _ => 1) (fun _ _ => one_pos) rfl (a := 0) (c := 1) (v := 0) (h := 3 / 2)
    le_rfl one_pos le_rfl (by norm_num)

/-- In M1, a chooser's net gain from convicting without evidence. -/
theorem T1_net (φ : ℝ → ℝ) : T1.net φ () = (φ 0 - φ (0 - 3 / 2)) - 2 * (φ 0 - φ (0 - 1)) := by
  simp only [Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂]
  ring

/-- In M1 convicting without evidence is a loss for the utilitarian (prior 1/2 below `t* = 2/3`), but a gain for the
chooser `min (·) (-1)`, who cares only about outcomes below `-1`: the victim's harm. -/
theorem T1_justified : C1.Justified (T1.law univ) := by
  refine ⟨T1.law_feasible _, fun l _ hsup => ?_⟩
  rcases Finset.eq_empty_or_nonempty l with h | ⟨u, hu⟩
  · subst h
    have := ((T1.superior_iff ∅ univ).1 hsup).1 _ (chooser_min (-1))
    simp only [Trial.gain, sum_empty, univ_unique, sum_singleton] at this
    rw [T1_net] at this
    norm_num [min_def] at this
  · have : l = univ := eq_univ_of_forall fun x => by cases x; cases u; exact hu
    subst this
    exact superior_irrefl _ hsup

/-- **The premise `Severe` is needed** for the floor on the standard of proof and for the presumption of innocence.
In M1, where the unpunished offence is the more severe loss, every axiom holds, convicting the guilty is a net gain,
and the prior chance of guilt is below `t*`; yet a justified law convicts without any evidence, on evidence where
convicting loses for the utilitarian. -/
theorem severe_needed : ∃ (C : Contract (humans 2)) (T : Trial C Unit) (r : Finset Unit),
    T.VictimSevere ∧ ¬ T.Severe ∧ 0 < T.cost₂ id ∧
    T.cost₂ id * ∑ e, T.pG e < T.cost₁ id * ∑ e, T.pI e ∧
    C.Justified (T.law r) ∧ r ≠ ∅ ∧ ∃ e ∈ r, T.net id e < 0 := by
  refine ⟨C1, T1, univ, ⟨le_rfl, by norm_num [courtTrial]⟩, fun h => ?_, ?_, ?_, T1_justified,
    univ_nonempty.ne_empty, (), mem_univ _, ?_⟩
  · have := h.finish
    norm_num [courtTrial] at this
  · rw [courtTrial_cost₂]
    norm_num
  · simp only [univ_unique, sum_singleton, courtTrial_pG, courtTrial_pI, courtTrial_cost₁,
      courtTrial_cost₂]
    norm_num
  · rw [T1_net]
    norm_num

/-- **M2**: no evidence; the accused at -2 with sanction 1, the victim at 0 with harm 3. A wrongful conviction is the
more severe loss, but the prior chance of guilt (1/2) is above `t* = 1/3`. -/
noncomputable abbrev C2 : Contract (humans 2) :=
  court (E := Unit) (fun _ _ => 1) (fun _ _ => one_pos) rfl (a := -2) (c := 1) (v := 0) (h := 3)
    (by norm_num) zero_le_one le_rfl (by norm_num)

noncomputable abbrev T2 : Trial C2 Unit :=
  courtTrial (E := Unit) (fun _ _ => 1) (fun _ _ => one_pos) rfl (a := -2) (c := 1) (v := 0) (h := 3)
    (by norm_num) one_pos le_rfl (by norm_num)

/-- In M2, convicting without evidence is a net gain of 1 for the utilitarian. -/
theorem T2_net : T2.net id () = 1 := by
  simp only [Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, id]
  norm_num

/-- **The premise that the prior is below `t*` is needed** for the presumption of innocence. In M2 every axiom
holds and a wrongful conviction is the more severe loss, but the prior chance of guilt is above `t*`; a justified
law then convicts without any evidence. -/
theorem prior_needed : ∃ (C : Contract (humans 2)) (T : Trial C Unit) (r : Finset Unit),
    T.Severe ∧ 0 < T.cost₂ id ∧ ¬ T.cost₂ id * ∑ e, T.pG e < T.cost₁ id * ∑ e, T.pI e ∧
    C.Justified (T.law r) ∧ r ≠ ∅ := by
  have hthr : T2.thr id = univ := eq_univ_of_forall fun e => by
    cases e
    exact mem_filter.2 ⟨mem_univ _, by rw [T2_net]; norm_num⟩
  refine ⟨C2, T2, univ, ⟨by norm_num [courtTrial], by norm_num [courtTrial]⟩, ?_, ?_, ?_,
    univ_nonempty.ne_empty⟩
  · rw [courtTrial_cost₂]
    norm_num
  · simp only [univ_unique, sum_singleton, courtTrial_pG, courtTrial_pI, courtTrial_cost₁,
      courtTrial_cost₂, id]
    norm_num
  · rw [← hthr]
    exact T2.threshold_justified (fun l _ => ⟨l, rfl⟩) chooser_id fun e => by
      cases e
      rw [T2_net]
      norm_num

/-- The evidence of M3: if the accused is guilty, the court sees incriminating evidence (`true`) with chance 9/10;
if innocent, with chance 1/10. -/
noncomputable def q3 (k : Fin 2) (e : Bool) : ℝ := if k = 0 then (if e then 9 else 1) else (if e then 1 else 9)

/-- Every state of M3 has a positive chance. -/
theorem q3_pos (k : Fin 2) (e : Bool) : 0 < q3 k e := by
  unfold q3
  split_ifs <;> norm_num

/-- In M3 each individual is the bad actor with the same chance (G2). -/
theorem q3_sym : ∑ e, q3 0 e = ∑ e, q3 1 e := by
  simp [q3]
  norm_num

/-- **M3**: informative evidence; the accused at -3 with sanction 2, the victim at 0 with harm 3. A wrongful
conviction is the more severe loss, and the prior chance of guilt (1/2) is below `t* = 2/3`. -/
noncomputable abbrev C3 : Contract (humans 2) :=
  court q3 q3_pos q3_sym (a := -3) (c := 2) (v := 0) (h := 3) (by norm_num) (by norm_num) le_rfl
    (by norm_num)

noncomputable abbrev T3 : Trial C3 Bool :=
  courtTrial q3 q3_pos q3_sym (a := -3) (c := 2) (v := 0) (h := 3) (by norm_num) (by norm_num) le_rfl
    (by norm_num)

/-- In M3, convicting on the incriminating evidence is a net gain of 7 for the utilitarian. -/
theorem T3_net_true : T3.net id true = 7 := by
  simp only [Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, id, q3]
  norm_num

/-- In M3, convicting on the exculpatory evidence is a net loss of 17 for the utilitarian. -/
theorem T3_net_false : T3.net id false = -17 := by
  simp only [Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, id, q3]
  norm_num

/-- In M3, the utilitarian's rule convicts exactly on the incriminating evidence. -/
theorem T3_thr : T3.thr id = {true} := by
  ext e
  cases e <;> simp [Trial.thr, T3_net_true, T3_net_false]

/-- In M3, the utilitarian threshold `t*` is 2/3. -/
theorem T3_tOf : T3.tOf id = 2 / 3 := by
  simp only [Trial.tOf, courtTrial_cost₁, courtTrial_cost₂, id]
  norm_num

/-- In M3, the incriminating evidence makes guilt 9/10 likely. -/
theorem T3_post_true : T3.post true = 9 / 10 := by
  simp only [Trial.post, courtTrial_pG, courtTrial_pI, q3]
  norm_num

/-- In M3, the exculpatory evidence makes guilt 1/10 likely. -/
theorem T3_post_false : T3.post false = 1 / 10 := by
  simp only [Trial.post, courtTrial_pG, courtTrial_pI, q3]
  norm_num

/-- In M3 a wrongful conviction (to -5) is the more severe loss: the victim's harm leaves it at -3. -/
theorem T3_severe : T3.Severe := ⟨by norm_num [courtTrial], by norm_num [courtTrial]⟩

/-- In M3 the utilitarian's rule, convicting on the incriminating evidence, is justified. -/
theorem T3_justified : C3.Justified (T3.law {true}) := by
  rw [← T3_thr]
  exact T3.threshold_justified (fun l _ => ⟨l, rfl⟩) chooser_id fun e => by
    cases e
    · rw [T3_net_false]; norm_num
    · rw [T3_net_true]; norm_num

/-- **The premises of (b) and (c) are consistent.** In M3 every axiom holds, a wrongful conviction is the more
severe loss, convicting the guilty is a net gain, and the prior chance of guilt (1/2) is below `t* = 2/3`; the
utilitarian's rule, which is justified, convicts exactly on the incriminating evidence (posterior 9/10) and acquits
otherwise (posterior 1/10). -/
theorem trial_consistent : ∃ (C : Contract (humans 2)) (T : Trial C Bool) (r : Finset Bool),
    T.Severe ∧ 0 < T.cost₂ id ∧ T.cost₂ id * ∑ e, T.pG e < T.cost₁ id * ∑ e, T.pI e ∧
    C.Justified (T.law r) ∧ r = {true} ∧ T.tOf id = 2 / 3 ∧ T.post true = 9 / 10 ∧
    T.post false = 1 / 10 := by
  refine ⟨C3, T3, {true}, T3_severe, ?_, ?_, T3_justified, rfl, T3_tOf, T3_post_true, T3_post_false⟩
  · rw [courtTrial_cost₂]
    norm_num
  · simp only [Fintype.sum_bool, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, id, q3]
    norm_num

/-- In M3 the chooser `min (·) (-4)`, who weighs only outcomes below -4 (the wrongful conviction, at -5, is the only
one), loses from convicting on any evidence. -/
theorem T3_net_min (e : Bool) : T3.net (fun x => min x (-4)) e < 0 := by
  cases e <;>
    simp only [Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, q3] <;>
    norm_num [min_def]

/-- In M3, never convicting is the threshold rule of the chooser `min (·) (-4)`, and so it is justified. -/
theorem T3_acquit_justified : C3.Justified (T3.law ∅) := by
  have h : T3.thr (fun x => min x (-4)) = ∅ := filter_false_of_mem fun e _ => not_lt.2 (T3_net_min e).le
  rw [← h]
  exact T3.threshold_justified (fun l _ => ⟨l, rfl⟩) (chooser_min (-4)) fun e => (T3_net_min e).ne

/-- **The veil does not fix one standard of proof** (what is not derivable). In M3, where every premise of (b) and
(c) holds, the justified rules are exactly two: convict on the incriminating evidence (the utilitarian's threshold
`t* = 2/3`), or never convict (the threshold rule of a chooser who weighs only the worst outcome, here the wrongful
conviction). Convicting on the exculpatory evidence (posterior 1/10, below `t*`) is rejected, as the floor says. -/
theorem T3_justified_iff (r : Finset Bool) : C3.Justified (T3.law r) ↔ r = ∅ ∨ r = {true} := by
  constructor
  · intro hj
    have hf : false ∉ r := fun he => by
      have := T3.floor T3_severe hj he
      rw [T3_net_false] at this
      norm_num at this
    refine subset_singleton_iff.1 fun e he => ?_
    cases e
    · exact absurd he hf
    · exact mem_singleton_self _
  · rintro (rfl | rfl)
    · exact T3_acquit_justified
    · exact T3_justified

/-! ### Retroactivity models: two individuals; in state `s` the individual `s` is the bad actor -/

/-- R0 (consistency). A law is a pair: whether it announces a sanction for harming, and whether it adds a sanction
afterwards (retroactively) on whoever harmed. An announced sanction deters; harm costs the other individual 4; the
retroactive sanction costs 1. -/
def actR0 (l : Bool × Bool) (s b : Fin 2) : Bool := decide (b = s ∧ l.1 = false)

noncomputable def sanR0 (l : Bool × Bool) (s b : Fin 2) : ℝ :=
  if l.2 = true ∧ l.1 = false ∧ b = s then 1 else 0

noncomputable def σR0 (l : Bool × Bool) (s b : Fin 2) : ℝ :=
  (if b ≠ s ∧ l.1 = false then 4 else 0) + sanR0 l s b

/-- The sanctions of R0 are never negative. -/
theorem sanR0_nonneg (l : Bool × Bool) (s b : Fin 2) : 0 ≤ sanR0 l s b := by
  unfold sanR0
  split_ifs <;> norm_num

/-- The suffering in R0 is never negative. -/
theorem σR0_nonneg (l : Bool × Bool) (s b : Fin 2) : 0 ≤ σR0 l s b := by
  have := sanR0_nonneg l s b
  unfold σR0
  split_ifs <;> linarith

noncomputable abbrev CR0 : Contract (humans 2) := mk2 (Bool × Bool) Bool σR0 σR0_nonneg actR0

noncomputable def SR0 : Sanctions CR0 where
  Ann := Bool
  ann l := l.1
  sanction := sanR0
  prescribed _ _ _ := 0
  prescribed_ann _ _ _ _ _ _ := rfl
  prosp l := (l.1, false)
  prosp_feasible _ _ := Set.mem_univ _
  ann_prosp _ := rfl
  sanction_prosp l s b := by
    rw [min_eq_right (sanR0_nonneg l s b)]
    simp [sanR0]

/-- The outcome of conduct in the retroactivity models: an individual loses 4 when the other one harms. -/
noncomputable def outR (_ : Fin 2) (f : Fin 2 → Bool) (b : Fin 2) : ℝ := if f (b + 1) = true then -4 else 0

/-- **The premises of (d) are consistent and the theorem is not vacuous.** In R0 every axiom holds, conduct depends
only on the announced rules, and sanctions are only costs; the law that announces a sanction (and so deters) is
justified, and the law that sanctions retroactively instead is not. -/
theorem retro_consistent : ∃ (C : Contract (humans 2)) (S : Sanctions C), Announced S ∧ CostOnly S ∧
    (∃ l, C.Justified l ∧ ∀ s b, S.sanction l s b ≤ S.prescribed l s b) ∧
    ∃ l, S.Retroactive l ∧ ¬ C.Justified l := by
  have hA : Announced SR0 := ⟨fun l l' h => by
    change l.1 = l'.1 at h
    funext s b
    change actR0 l s b = actR0 l' s b
    simp only [actR0, h]⟩
  have hC : CostOnly SR0 := ⟨⟨outR, fun l s b => by
    change -σR0 l s b = outR s (actR0 l s) b - sanR0 l s b
    rcases l with ⟨x, y⟩
    fin_cases s <;> fin_cases b <;> cases x <;> cases y <;> simp [σR0, sanR0, actR0, outR]⟩⟩
  refine ⟨CR0, SR0, hA, hC, ⟨(true, false), ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le
    fun s b => ?_⟩, fun s b => ?_⟩, (false, true), ⟨0, 0, ?_⟩, fun hj => ?_⟩
  · change -σR0 l' s b ≤ -σR0 (true, false) s b
    have h1 : σR0 (true, false) s b = 0 := by simp [σR0, sanR0]
    have h2 := σR0_nonneg l' s b
    linarith
  · change sanR0 (true, false) s b ≤ 0
    simp [sanR0]
  · change (0 : ℝ) < sanR0 (false, true) 0 0
    simp [sanR0]
  · have := nulla_poena hA hC hj 0 0
    change sanR0 (false, true) 0 0 ≤ 0 at this
    norm_num [sanR0] at this

/-- R1: a sanction not announced in advance, which the bad actor of state 1 nevertheless anticipates and is deterred
by; the bad actor of state 0 is not deterred, harms, and is sanctioned. -/
def actR1 (l : Bool) (s b : Fin 2) : Bool := decide (b = s ∧ (l = false ∨ s = 0))

noncomputable def sanR1 (l : Bool) (s b : Fin 2) : ℝ := if l = true ∧ s = 0 ∧ b = 0 then 1 else 0

noncomputable def σR1 (l : Bool) (s b : Fin 2) : ℝ :=
  (if b ≠ s ∧ (l = false ∨ s = 0) then 4 else 0) + sanR1 l s b

/-- The sanctions of R1 are never negative. -/
theorem sanR1_nonneg (l : Bool) (s b : Fin 2) : 0 ≤ sanR1 l s b := by
  unfold sanR1
  split_ifs <;> norm_num

/-- The suffering in R1 is never negative. -/
theorem σR1_nonneg (l : Bool) (s b : Fin 2) : 0 ≤ σR1 l s b := by
  have := sanR1_nonneg l s b
  unfold σR1
  split_ifs <;> linarith

noncomputable abbrev CR1 : Contract (humans 2) := mk2 Bool Bool σR1 σR1_nonneg actR1

noncomputable def SR1 : Sanctions CR1 where
  Ann := Unit
  ann _ := ()
  sanction := sanR1
  prescribed _ _ _ := 0
  prescribed_ann _ _ _ _ _ _ := rfl
  prosp _ := false
  prosp_feasible _ _ := Set.mem_univ _
  ann_prosp _ := rfl
  sanction_prosp l s b := by
    rw [min_eq_right (sanR1_nonneg l s b)]
    simp [sanR1]

/-- **Premise I (incentives only through rules known in advance) is needed.** In R1 every axiom holds and sanctions
are only costs, but conduct responds to a sanction that was never announced (it is anticipated); the law with that
retroactive sanction deters, and it is justified. -/
theorem announced_needed : ∃ (C : Contract (humans 2)) (S : Sanctions C) (l : C.Law),
    CostOnly S ∧ ¬ Announced S ∧ C.Justified l ∧ S.Retroactive l := by
  refine ⟨CR1, SR1, true, ⟨⟨outR, fun l s b => ?_⟩⟩, fun h => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    0, 0, ?_⟩
  · change -σR1 l s b = outR s (actR1 l s) b - sanR1 l s b
    fin_cases s <;> fin_cases b <;> cases l <;> simp [σR1, sanR1, actR1, outR]
  · have := congrFun (congrFun (h.conduct true false rfl) 1) 1
    change actR1 true 1 1 = actR1 false 1 1 at this
    exact absurd this (by decide)
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun n => ?_)
      rw [mk2_value, mk2_value]
      norm_num [Fin.sum_univ_two, σR1, sanR1]
    · exact superior_irrefl _
  · change (0 : ℝ) < sanR1 true 0 0
    simp [sanR1]

/-- R2: the bad actor harms whatever the law; a retroactive sanction also incapacitates it, sparing its victim a
second harm (8 without the sanction, 4 with it). -/
def actR2 (_ : Bool) (s b : Fin 2) : Bool := decide (b = s)

noncomputable def sanR2 (l : Bool) (s b : Fin 2) : ℝ := if l = true ∧ b = s then 1 else 0

noncomputable def σR2 (l : Bool) (s b : Fin 2) : ℝ :=
  (if b ≠ s then (if l = true then 4 else 8) else 0) + sanR2 l s b

/-- The sanctions of R2 are never negative. -/
theorem sanR2_nonneg (l : Bool) (s b : Fin 2) : 0 ≤ sanR2 l s b := by
  unfold sanR2
  split_ifs <;> norm_num

/-- The suffering in R2 is never negative. -/
theorem σR2_nonneg (l : Bool) (s b : Fin 2) : 0 ≤ σR2 l s b := by
  have := sanR2_nonneg l s b
  unfold σR2
  split_ifs <;> linarith

noncomputable abbrev CR2 : Contract (humans 2) := mk2 Bool Bool σR2 σR2_nonneg actR2

noncomputable def SR2 : Sanctions CR2 where
  Ann := Unit
  ann _ := ()
  sanction := sanR2
  prescribed _ _ _ := 0
  prescribed_ann _ _ _ _ _ _ := rfl
  prosp _ := false
  prosp_feasible _ _ := Set.mem_univ _
  ann_prosp _ := rfl
  sanction_prosp l s b := by
    rw [min_eq_right (sanR2_nonneg l s b)]
    simp [sanR2]

/-- **The premise that a sanction is only a cost is needed.** In R2 every axiom holds and conduct depends only on
the announced rules, but the retroactive sanction also incapacitates the offender; the law with it is justified. -/
theorem costOnly_needed : ∃ (C : Contract (humans 2)) (S : Sanctions C) (l : C.Law),
    Announced S ∧ ¬ CostOnly S ∧ C.Justified l ∧ S.Retroactive l := by
  refine ⟨CR2, SR2, true, ⟨fun _ _ _ => rfl⟩, ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, 0, 0, ?_⟩
  · rintro ⟨⟨out, hout⟩⟩
    have h1 := hout true 0 1
    have h2 := hout false 0 1
    change -σR2 true 0 1 = out 0 (actR2 true 0) 1 - sanR2 true 0 1 at h1
    change -σR2 false 0 1 = out 0 (actR2 true 0) 1 - sanR2 false 0 1 at h2
    simp [σR2, sanR2] at h1 h2
    linarith
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun n => ?_)
      rw [mk2_value, mk2_value]
      simp [Fin.sum_univ_two, σR2, sanR2]
      norm_num
    · exact superior_irrefl _
  · change (0 : ℝ) < sanR2 true 0 0
    simp [sanR2]

end Models

end Lex.DueProcess
