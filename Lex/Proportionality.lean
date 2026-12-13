/-
Lex.Proportionality: P2, the principle of proportionality, and sanctions proportional to harm.

WHAT IS DERIVED, UNDER WHICH PREMISES (every result holds for every chooser unless it says otherwise)

Part A. P2 (`Contract.Proportionate`): each measure in force is suitable, necessary and appropriate.
- Necessity: from V alone (`Contract.Justified.necessary`, in the core).
- Suitability: from V alone, up to idleness (`suitable_or_idle`); in full under premise M, "measures matter"
  (`MeasuresMatter`: removing a measure in force changes some being's welfare in some state):
  `suitable_of_justified`. Premise M' (`MeasuresBurden`: a measure burdens some being, the axioms' own reading of a
  measure) implies M.
- Appropriateness as stated (every chooser weakly prefers the law with the measure) does NOT follow from V. V only
  says the contract does not reject the measure: the law without it is not superior (`notRejected_of_justified`).
  The stated clause is strictly stronger (`notRejected_of_appropriate`; `appropriate_stricter_than_veil`: two
  justified laws, a measure the utilitarian strictly wants and the chooser `min · 1` strictly rejects, P2 fails).
  It does follow under premise U, "the choosers agree on each measure" (`ChoosersAgree`):
  `proportionate_of_justified` (premises M and U).
- The derivable form, `ProportionateV` (now in the core, `Contract.ProportionateV`, P2 of `PrinciplesV2`, with
  `Contract.Suitable` and `Contract.NotRejected`): suitable, necessary, and not rejected by the contract.
  `proportionateV_of_justified`: every justified law satisfies it, under premise M alone.
- Premises needed: M (`idle_justified`, `idle_not_proportionateV`), U (`appropriate_stricter_than_veil`).
  Consistent: `good_proportionate` (M', M and U hold, and the justified law is proportionate as stated).
- Conflict: in `conf` (all the axioms hold) no law is both proportionate as stated and efficient
  (`conf_not_both`), every justified law fails P2 (`conf_justified_not_proportionate`), no law satisfies
  `Principles` (`conf_no_principles`), and P2 ranked above the veil selects a wasteful law
  (`conf_rule_above_selects_waste`). The derivable form holds for every justified law there (`conf_proportionateV`).

Part B. Sanctions proportional to harm.
- Marginal deterrence (Stigler 1970), from premise I alone: a schedule gives marginal deterrence exactly when it
  rises strictly with harm (`marginalDeterrence_iff`); if it does not, every offender who gains more from a more
  harmful act escalates (`escalation_of_not_increasing`); uniform sanctions fail marginal deterrence
  (`uniform_not_marginal`), and whoever they do not deter commits the worst act (`uniform_worst`).
- The veil, in a class of models (`Setting.contract`: two beings, each equally likely to be the bad actor (G), a
  bad actor that responds to incentives (I1) or acts on impulse (I2), its welfare counted and its malice not):
  - sanctions beyond the least that deters are rejected (`Setting.not_justified_of_excess`); every justified
    deterring schedule is the least one, `least` (`Setting.eq_least_of_justified`);
  - uniform positive sanctions are rejected when gain rises with harm and there are two unlawful acts
    (`Setting.uniform_not_justified`);
  - under premise D, "deterrence pays" (`Setting.DeterrencePays`), `least` is justified and is the utilitarian
    optimum (`Setting.veil_chooses_least`; the optimum holds for the utilitarian chooser only);
  - `least` equals the bad actor's gain, so it rises with harm, and gives marginal deterrence, exactly when the gain
    does (`Setting.least_increasing`, `Setting.least_marginal`, `Setting.least_increasing_iff`); it never exceeds the
    harm when no gain does (`Setting.least_le_harm`, `Setting.not_justified_of_above_harm`).
- Premise D is needed (`exNoD_no_deterrence`: without it no deterring schedule is justified) and consistent
  (`exD_veil`).

NOT DERIVABLE
- Appropriateness as stated, for every chooser (Part A).
- Whether to deter at all, for every chooser: in `exD` (premise D holds, no gain exceeds the harm) the utilitarian
  strictly prefers `least` to a schedule that does not deter, and the chooser `min · (-17/2)` strictly prefers that
  schedule (`exD_split`).

SUGGESTED PRIORITY RULES
- P2: replace "appropriate" by "the contract does not reject the measure" (`ProportionateV`), which is derived. If
  the stricter test is kept, rank it BELOW the veil, as a tie-break among justified laws: above the veil it selects
  waste (`conf_rule_above_selects_waste`).
- Deterrence: below the veil, a tie-break for the least deterring schedule, which under premise D is justified, the
  only justified schedule that deters, and the utilitarian optimum.
-/
import Lex.Axioms
import Lex.Worlds

open Finset Filter

namespace Lex.Proportionality

open Contract (Suitable NotRejected ProportionateV superior_irrefl not_superior_of_lt)

variable {W : World} {C : Contract W}

/-! ## Part A. P2 against the veil -/

/-- `m` is **idle** under `l`: no being, in any state, fares differently without it. -/
def Idle (C : Contract W) (l : C.Law) (m : C.Measure) : Prop :=
  ∀ s b, C.welfare (C.without l m) s b = C.welfare l s b

/-- `m` is **appropriate** under `l` as P2 states it: every chooser behind the veil weakly prefers the law with it to
the law without it. -/
def Appropriate (C : Contract W) (l : C.Law) (m : C.Measure) : Prop :=
  C.Prefers l (C.without l m)

/-- **Premise M (measures matter).** A measure in force changes some being's welfare in some state: without it, the
law is a different law in its effects. -/
structure MeasuresMatter (C : Contract W) : Prop where
  not_idle : ∀ l m, C.inForce l m → ¬ Idle C l m

/-- **Premise M' (measures burden).** The reading of `Measure` in the axioms ("the parts of a law that impose
burdens"): every measure in force makes some being, in some state, worse off than it would be without it. -/
structure MeasuresBurden (C : Contract W) : Prop where
  burdens : ∀ l m, C.inForce l m → ∃ s b, C.welfare l s b < C.welfare (C.without l m) s b

/-- A measure that burdens someone is not idle: premise M' gives premise M. -/
theorem MeasuresBurden.measuresMatter (h : MeasuresBurden C) : MeasuresMatter C :=
  ⟨fun l m hm hi => by
    obtain ⟨s, b, hlt⟩ := h.burdens l m hm
    rw [hi s b] at hlt
    exact lt_irrefl _ hlt⟩

/-- The comparison of `l` with `l'` is **settled**: over long enough horizons, either `l` stays weakly ahead for
every chooser (uniformly in the chooser, as `Contract.Prefers`), or `l'` stays strictly ahead for some chooser. Under
a finite horizon every comparison is settled (`settled_of_finiteHorizon`). -/
def Settled (C : Contract W) (l l' : C.Law) : Prop :=
  C.Prefers l l' ∨ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, C.value T φ l < C.value T φ l'

/-- **Premise U (the choosers agree on each measure).** For every measure in force, either every chooser weakly
prefers the law with it or every chooser weakly prefers the law without it, and the comparison is settled. The
Rawlsian and the utilitarian chooser may weigh a measure differently; this premise says they never do. -/
structure ChoosersAgree (C : Contract W) : Prop where
  agree : ∀ l m, C.inForce l m → C.Prefers l (C.without l m) ∨ C.Prefers (C.without l m) l
  settled : ∀ l m, C.inForce l m → Settled C l (C.without l m)

/-- Only finitely many generations: every being belongs to a generation up to `T₀`. -/
def FiniteHorizon (W : World) : Prop := ∃ T₀, ∀ b, W.gen b ≤ T₀

/-! ### Small facts about the veil's comparisons -/

/-- If some chooser values `l'` strictly above `l` over every horizon, not every chooser weakly prefers `l`. -/
theorem not_prefers_of_lt {l l' : C.Law} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : ∀ T, C.value T φ l < C.value T φ l') : ¬ C.Prefers l l' := fun hp => by
  obtain ⟨T, hT⟩ := (hp.apply φ hφ).exists
  exact absurd hT (not_le.2 (h T))

/-- A law every chooser values exactly as `l`, over every horizon, is not superior to `l`. -/
theorem not_superior_of_eq {l l' : C.Law} (h : ∀ T φ, C.value T φ l' = C.value T φ l) : ¬ C.Superior l' l := by
  rintro ⟨-, φ, -, hlt⟩
  obtain ⟨T, hT⟩ := hlt.exists
  rw [h] at hT
  exact lt_irrefl _ hT

/-- Once the horizon `T` passes the last generation `T₀`, the positions behind the veil are those up to `T₀`. -/
theorem upto_eq_of_le {T₀ T : ℕ} (h : ∀ b, W.gen b ≤ T₀) (hT : T₀ ≤ T) : W.upto T = W.upto T₀ := by
  ext b
  simp only [World.mem_upto]
  exact ⟨fun _ => h b, fun _ => (h b).trans hT⟩

/-- **Under a finite horizon every comparison is settled.** Beyond the last generation the value of a law no longer
changes, so whichever law is ahead there stays ahead. -/
theorem settled_of_finiteHorizon (hW : FiniteHorizon W) (l l' : C.Law) : Settled C l l' := by
  obtain ⟨T₀, h⟩ := hW
  have hv : ∀ φ, ∀ l'' : C.Law, ∀ T, T₀ ≤ T → C.value T φ l'' = C.value T₀ φ l'' := fun φ l'' T hT => by
    unfold Contract.value; rw [upto_eq_of_le h hT]
  by_cases hall : ∀ φ, Chooser φ → C.value T₀ φ l' ≤ C.value T₀ φ l
  · left
    exact Contract.Prefers.of_ge T₀ fun T hT φ hφ => by rw [hv φ l T hT, hv φ l' T hT]; exact hall φ hφ
  · right
    push Not at hall
    obtain ⟨φ, hφ, h1⟩ := hall
    exact ⟨φ, hφ, eventually_atTop.2 ⟨T₀, fun T hT => by rw [hv φ l T hT, hv φ l' T hT]; exact h1⟩⟩

/-- **Premise U under a finite horizon** needs only the agreement: the comparisons are then settled. -/
theorem ChoosersAgree.of_finiteHorizon (hW : FiniteHorizon W)
    (h : ∀ l m, C.inForce l m → C.Prefers l (C.without l m) ∨ C.Prefers (C.without l m) l) : ChoosersAgree C :=
  ⟨h, fun l m _ => settled_of_finiteHorizon hW l (C.without l m)⟩

/-! ### What the veil gives -/

/-- **Suitability, from V alone, up to idleness.** Under a justified law, a measure in force is suitable or idle: if
it made nobody better off and somebody worse off, the law without it would be better for some being and worse for
none, and so superior. Every chooser. -/
theorem suitable_or_idle {l : C.Law} (h : C.Justified l) {m : C.Measure} (hm : C.inForce l m) :
    Suitable C l m ∨ Idle C l m := by
  rcases em (Suitable C l m) with hs | hs
  · exact Or.inl hs
  · right
    have hle : ∀ s b, C.welfare l s b ≤ C.welfare (C.without l m) s b :=
      fun s b => not_lt.1 fun hlt => hs ⟨s, b, hlt⟩
    by_contra hi
    have hst : ∃ s b, C.welfare l s b < C.welfare (C.without l m) s b := by
      by_contra hn
      exact hi fun s b => le_antisymm (not_lt.1 fun hlt => hn ⟨s, b, hlt⟩) (hle s b)
    exact h.2 _ (C.without_feasible l m h.1 hm) (Contract.superior_of_paretoBetter ⟨hle, hst⟩)

/-- **Suitability derived (premise M).** Under a justified law every measure in force is suitable, when measures
matter. Every chooser. -/
theorem suitable_of_justified {l : C.Law} (h : C.Justified l) (hp : MeasuresMatter C) {m : C.Measure}
    (hm : C.inForce l m) : Suitable C l m :=
  (suitable_or_idle h hm).resolve_right (hp.not_idle l m hm)

/-- **"The contract does not reject the measure" derived from V alone.** Under a justified law the law without a
measure in force is feasible, so it is not superior. Every chooser. -/
theorem notRejected_of_justified {l : C.Law} (h : C.Justified l) {m : C.Measure} (hm : C.inForce l m) :
    NotRejected C l m :=
  h.2 _ (C.without_feasible l m h.1 hm)

/-- **P2 in the veil's form, derived (premise M).** A justified law is proportionate in the form `ProportionateV`:
its measures are suitable, necessary, and not rejected by the contract. Every chooser. -/
theorem proportionateV_of_justified {l : C.Law} (h : C.Justified l) (hp : MeasuresMatter C) :
    ProportionateV C l :=
  fun _ hm => ⟨suitable_of_justified h hp hm, h.necessary, notRejected_of_justified h hm⟩

/-- **P2 as stated is at least as strict as the veil's form.** A measure every chooser weakly prefers to keep is not
rejected by the contract. -/
theorem notRejected_of_appropriate {l : C.Law} {m : C.Measure} (h : Appropriate C l m) : NotRejected C l m := by
  rintro ⟨-, φ, hφ, hlt⟩
  obtain ⟨T, h1, h2⟩ := ((Contract.Prefers.apply h φ hφ).and hlt).exists
  exact absurd h1 (not_le.2 h2)

/-- **P2 as stated implies P2 in the veil's form.** -/
theorem proportionateV_of_proportionate {l : C.Law} (h : C.Proportionate l) : ProportionateV C l :=
  fun m hm => let ⟨h1, h2, h3⟩ := h m hm; ⟨h1, h2, notRejected_of_appropriate h3⟩

/-- **Appropriateness as stated, derived under premise U.** If the choosers agree on each measure, a justified law's
measures are appropriate: every chooser weakly prefers the law with the measure to the law without it. Every
chooser. -/
theorem appropriate_of_justified {l : C.Law} (h : C.Justified l) (hp : ChoosersAgree C) {m : C.Measure}
    (hm : C.inForce l m) : Appropriate C l m := by
  rcases hp.agree l m hm with ha | ha
  · exact ha
  · rcases hp.settled l m hm with h1 | ⟨φ, hφ, h1⟩
    · exact h1
    · exact absurd ⟨ha, φ, hφ, h1⟩ (notRejected_of_justified h hm)

/-- **P2 as stated, derived under premises M and U.** A justified law is proportionate (`Contract.Proportionate`)
when measures matter and the choosers agree on each measure. Every chooser. -/
theorem proportionate_of_justified {l : C.Law} (h : C.Justified l) (hM : MeasuresMatter C)
    (hU : ChoosersAgree C) : C.Proportionate l :=
  fun _ hm => ⟨suitable_of_justified h hM hm, h.necessary, appropriate_of_justified h hU hm⟩

/-! ## Toy worlds

Two individuals on Earth, of the present generation, both actors. In every state one of them is the bad actor: G1
and G2 hold with equal chances. The environment, shares and suffering are set so that all the axioms hold whatever the
welfare: a being's share is the positive part of its welfare and its suffering the negative part. -/

/-- Two individuals on Earth, of the present generation, both actors. -/
abbrev duo : World where
  Being := Fin 2
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 2
  lineage b := b
  lives _ := rfl
  entity_backed _ := Set.univ_nonempty
  animal_sentient _ _ := trivial
  animal_not_party _ h := by simp at h
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind _ _ _ := rfl
  finite_lineage _ := Set.toFinite _
  lineage_single _ _ h _ := h

/-- In `duo` every being is of the present generation, so every horizon covers both beings. -/
theorem duo_upto (T : ℕ) : duo.upto T = univ := by
  ext b
  simp only [mem_univ, iff_true]
  exact duo.mem_upto.2 (Nat.zero_le T)

/-- `duo` has a finite horizon: one generation. -/
theorem duo_finiteHorizon : FiniteHorizon duo := ⟨0, fun _ => le_rfl⟩

/-- In `Fin 2`, adding one gives the other being. -/
theorem fin2_add_one_ne (b : Fin 2) : b + 1 ≠ b := by
  fin_cases b <;> decide

/-- A contract over `duo` with the given laws, feasible set, welfare (the same in both states), and measures. In
state `s` the being `s` is the bad actor; each state has chance 1, and so does each being. -/
noncomputable abbrev duoContract (L : Type) (feas : Set L) (w : L → Fin 2 → ℝ) (M : Type) (inF : L → M → Prop)
    (wo : L → M → L) (hwo : ∀ l m, l ∈ feas → inF l m → wo l m ∈ feas) : Contract duo where
  Law := L
  feasible := feas
  State := Fin 2
  states := univ
  mem_states := mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := b = s
  bad_actor _ _ _ := trivial
  some_bad s := ⟨s, rfl⟩
  some_good s := ⟨s + 1, trivial, fin2_add_one_ne s⟩
  bad_possible b _ := ⟨⟨b, rfl⟩, b + 1, fun h => fin2_add_one_ne b h.symm⟩
  bad_chance_eq b b' _ _ := by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_two]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by simp
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower _ _ h _ := by simp at h
  welfare l _ b := w l b
  suffering l _ b := max (-(w l b)) 0
  share l _ b := max (w l b) 0
  good _ x _ := x
  env l _ _ _ := ∑ b, max (w l b) 0
  use l _ _ _ := ∑ b, max (w l b) 0
  regen _ x := 2 * x
  suffering_nonneg _ _ _ := le_max_right _ _
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq l _ b := (max_zero_sub_max_neg_zero_eq_self (w l b)).symm
  good_mono_share _ _ _ _ h := h
  good_mono_env _ _ _ _ _ := le_rfl
  use_nonneg _ _ _ _ := sum_nonneg fun _ _ => le_max_right _ _
  env_nonneg _ _ _ _ := sum_nonneg fun _ _ => le_max_right _ _
  env_step _ _ _ _ := by ring
  regen_mono _ a b h := by show 2 * a ≤ 2 * b; linarith
  share_nonneg _ _ _ := le_max_right _ _
  budget _ _ _ _ g _ := sum_le_sum_of_subset_of_nonneg (subset_univ g) fun _ _ _ => le_max_right _ _
  Action := Unit
  act _ _ _ := ()
  payoffIf l _ b _ := w l b
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by simp
  holds _ _ _ := True
  free _ _ _ := True
  Measure := M
  inForce := inF
  without := wo
  without_feasible := hwo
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
  affected _ := ∅
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := Set.empty_subset _

section DuoFacts

variable {L : Type} {feas : Set L} {w : L → Fin 2 → ℝ} {M : Type} {inF : L → M → Prop} {wo : L → M → L}
  {hwo : ∀ l m, l ∈ feas → inF l m → wo l m ∈ feas}

/-- In a `duo` contract a law's value to a chooser is twice the chooser's value of the two beings' welfare, whatever
the horizon. -/
theorem duo_value (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (duoContract L feas w M inF wo hwo).value T φ l = 2 * (φ (w l 0) + φ (w l 1)) := by
  simp [Contract.value, duo_upto, Fin.sum_univ_two]
  ring

end DuoFacts

/-! ### Premise U is needed: the utilitarian wants the measure, a maximin chooser rejects it -/

/-- Welfare in the split world: with the measure (`true`) the two beings get 4 and 0; without it (`false`), 1 each.
-/
def wSplit : Bool → Fin 2 → ℝ := fun l => if l then ![4, 0] else ![1, 1]

/-- **The split world.** Two feasible laws: `true` has one measure in force, and the law without it is `false`. -/
noncomputable abbrev split : Contract duo :=
  duoContract Bool Set.univ wSplit Unit (fun l _ => l = true) (fun _ _ => false) (fun _ _ _ _ => Set.mem_univ _)

/-- In the split world the utilitarian chooser strictly prefers the law with the measure (8 against 4). -/
theorem split_utilitarian (T : ℕ) : split.value T id false < split.value T id true := by
  rw [duo_value, duo_value]
  norm_num [wSplit]

/-- In the split world the maximin-type chooser `min · 1` strictly prefers the law without the measure (4 against
2). -/
theorem split_maximin (T : ℕ) : split.value T (fun x => min x 1) true < split.value T (fun x => min x 1) false := by
  rw [duo_value, duo_value]
  norm_num [wSplit]

/-- In the split world the law with the measure is justified. -/
theorem split_justified_true : split.Justified true :=
  ⟨Set.mem_univ _, fun l' _ => by
    cases l'
    · exact not_superior_of_lt chooser_id (.of_forall split_utilitarian)
    · exact superior_irrefl _⟩

/-- In the split world the law without the measure is justified too. -/
theorem split_justified_false : split.Justified false :=
  ⟨Set.mem_univ _, fun l' _ => by
    cases l'
    · exact superior_irrefl _
    · exact not_superior_of_lt (chooser_min 1) (.of_forall split_maximin)⟩

/-- In the split world the measure burdens a being (premise M' holds, and so premise M). -/
theorem split_burden : MeasuresBurden split :=
  ⟨fun l m hm => by
    subst hm
    exact ⟨0, 1, by norm_num [wSplit]⟩⟩

/-- **P2 as stated fails for a justified law (premise U is needed).** In the split world, where all the axioms
of `Lex.Axioms` hold and measures burden (premise M'), the law with the measure is justified but not proportionate: the
chooser `min · 1` strictly prefers the law without the measure. -/
theorem split_not_proportionate : ¬ split.Proportionate true :=
  fun h => not_prefers_of_lt (chooser_min 1) split_maximin (h () rfl).2.2

/-- In the split world P2 in the veil's form holds for the justified law: the gap is exactly the third clause. -/
theorem split_proportionateV : ProportionateV split true :=
  proportionateV_of_justified split_justified_true split_burden.measuresMatter

/-- In the split world the choosers disagree on the measure: premise U fails. -/
theorem split_not_agree : ¬ ChoosersAgree split :=
  fun hU => split_not_proportionate
    (proportionate_of_justified split_justified_true split_burden.measuresMatter hU)

/-- **Appropriateness as stated is stricter than the veil.** Some world satisfying all the axioms of `Lex.Axioms` has
two justified laws, one with a measure that the utilitarian chooser strictly wants and a maximin-type chooser strictly
rejects, and the justified law with the measure fails P2 while it satisfies P2 in the veil's form.
Superseded under G3 by `Three.appropriate_stricter_than_veil3`. -/
theorem appropriate_stricter_than_veil :
    ∃ (C : Contract duo) (l l' : C.Law), C.Justified l ∧ C.Justified l' ∧ MeasuresBurden C ∧
      (∀ m, C.inForce l m → C.without l m = l') ∧
      (∀ T, C.value T id l' < C.value T id l) ∧
      (∀ T, C.value T (fun x => min x 1) l < C.value T (fun x => min x 1) l') ∧
      ¬ C.Proportionate l ∧ ProportionateV C l :=
  ⟨split, true, false, split_justified_true, split_justified_false, split_burden, fun _ _ => rfl,
    split_utilitarian, split_maximin, split_not_proportionate, split_proportionateV⟩

/-! ### Premise M is needed: an idle measure -/

/-- **The idle world.** One law, with a measure whose removal changes nothing. -/
noncomputable abbrev idleW : Contract duo :=
  duoContract Unit Set.univ (fun _ _ => 0) Unit (fun _ _ => True) (fun l _ => l) (fun _ _ _ _ => Set.mem_univ _)

/-- In the idle world the one law is justified.
Superseded under G3 by `Three.idle_needed3`. -/
theorem idle_justified : idleW.Justified () :=
  ⟨Set.mem_univ _, fun l' _ => by cases l'; exact superior_irrefl _⟩

/-- In the idle world the choosers agree on the measure (premise U holds). -/
theorem idle_agree : ChoosersAgree idleW :=
  ⟨fun _ _ _ => Or.inl (Contract.prefers_of_le fun _ _ => le_rfl),
    fun _ _ _ => settled_of_finiteHorizon duo_finiteHorizon _ _⟩

/-- **Suitability fails for a justified law (premise M is needed).** In the idle world, where all the axioms hold and
the choosers agree, the justified law's measure is not suitable, so the law is not proportionate, in either form.
Superseded under G3 by `Three.idle_needed3`. -/
theorem idle_not_proportionateV : ¬ ProportionateV idleW () := by
  intro h
  obtain ⟨s, b, hlt⟩ := (h () trivial).1
  exact lt_irrefl _ hlt

/-- In the idle world the justified law is not proportionate as P2 states it either.
Superseded under G3 by `Three.idle_needed3`. -/
theorem idle_not_proportionate : ¬ idleW.Proportionate () :=
  fun h => idle_not_proportionateV (proportionateV_of_proportionate h)

/-! ### Premises M and U are consistent -/

/-- Welfare in the good world: with the measure the beings get 3 and 1, without it 1 and 2. The measure burdens the
second being, but the sorted welfare (1, 3) is above (1, 2), so every chooser wants it. -/
def wGood : Bool → Fin 2 → ℝ := fun l => if l then ![3, 1] else ![1, 2]

/-- **The good world.** -/
noncomputable abbrev goodW : Contract duo :=
  duoContract Bool Set.univ wGood Unit (fun l _ => l = true) (fun _ _ => false) (fun _ _ _ _ => Set.mem_univ _)

/-- In the good world every chooser weakly prefers the law with the measure. -/
theorem good_prefers : goodW.Prefers true false := Filter.Eventually.of_forall fun T φ hφ => by
  rw [duo_value, duo_value]
  have h23 := hφ.1 (show (2 : ℝ) ≤ 3 by norm_num)
  simp only [wGood]
  norm_num
  linarith

/-- In the good world the law with the measure is justified. -/
theorem good_justified : goodW.Justified true :=
  ⟨Set.mem_univ _, fun l' _ => by
    cases l'
    · exact not_superior_of_lt chooser_id (.of_forall fun T => by rw [duo_value, duo_value]; norm_num [wGood])
    · exact superior_irrefl _⟩

/-- In the good world the measure burdens a being (premise M', so premise M). -/
theorem good_burden : MeasuresBurden goodW :=
  ⟨fun l m hm => by
    subst hm
    exact ⟨0, 1, by norm_num [wGood]⟩⟩

/-- In the good world the choosers agree on the measure (premise U). -/
theorem good_agree : ChoosersAgree goodW :=
  ⟨fun l _ hm => by subst hm; exact Or.inl good_prefers,
    fun _ _ _ => settled_of_finiteHorizon duo_finiteHorizon _ _⟩

/-- **Premises M', M and U are consistent with the axioms**, and then the justified law is proportionate as P2
states it.
Superseded under G3 by `Three.good_proportionate3`. -/
theorem good_proportionate : goodW.Proportionate true :=
  proportionate_of_justified good_justified good_burden.measuresMatter good_agree

/-! ### P2 as stated conflicts with efficiency and the veil

Two measures `m₁` (`false`) and `m₂` (`true`). A law is the pair of the measures it has in force. -/

/-- Welfare in the conflict world: no measure (10, 10); `m₁` alone (40, 0); `m₂` alone (0, 40); both (25, 12). -/
def wConf : Bool × Bool → Fin 2 → ℝ
  | (false, false) => ![10, 10]
  | (true, false) => ![40, 0]
  | (false, true) => ![0, 40]
  | (true, true) => ![25, 12]

/-- The measure `m` is in force under `l`. -/
def confIn (l : Bool × Bool) (m : Bool) : Prop := (if m then l.2 else l.1) = true

/-- The law `l` without the measure `m`. -/
def confWithout (l : Bool × Bool) (m : Bool) : Bool × Bool := if m then (l.1, false) else (false, l.2)

/-- **The conflict world.** -/
noncomputable abbrev conf : Contract duo :=
  duoContract (Bool × Bool) Set.univ wConf Bool confIn confWithout (fun _ _ _ _ => Set.mem_univ _)

/-- In the conflict world a law's value to a chooser is twice the chooser's value of the two beings' welfare. -/
theorem conf_value (T : ℕ) (φ : ℝ → ℝ) (l : Bool × Bool) :
    conf.value T φ l = 2 * (φ (wConf l 0) + φ (wConf l 1)) := duo_value T φ l

/-- In the conflict world, both measures together is a justified law. -/
theorem conf_tt_justified : conf.Justified (true, true) := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  rcases l' with ⟨_ | _, _ | _⟩
  · exact not_superior_of_lt chooser_id (.of_forall fun T => by rw [conf_value, conf_value]; norm_num [wConf])
  · exact not_superior_of_lt (chooser_min 10) (.of_forall fun T => by rw [conf_value, conf_value]; norm_num [wConf])
  · exact not_superior_of_lt (chooser_min 10) (.of_forall fun T => by rw [conf_value, conf_value]; norm_num [wConf])
  · exact superior_irrefl _

/-- In the conflict world, `m₁` alone is a justified law. -/
theorem conf_tf_justified : conf.Justified (true, false) := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  rcases l' with ⟨_ | _, _ | _⟩
  · exact not_superior_of_lt chooser_id (.of_forall fun T => by rw [conf_value, conf_value]; norm_num [wConf])
  · exact not_superior_of_eq fun T φ => by
      rw [conf_value, conf_value]
      simp only [wConf, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  · exact superior_irrefl _
  · exact not_superior_of_lt chooser_id (.of_forall fun T => by rw [conf_value, conf_value]; norm_num [wConf])

/-- No measure at all is not efficient: both measures together are better for both beings. -/
theorem conf_ff_not_efficient : ¬ conf.Efficient (false, false) := fun h =>
  h ⟨(true, true), Set.mem_univ _, fun _ b => by fin_cases b <;> norm_num [wConf], 0, 0, by norm_num [wConf]⟩

/-- `m₁` alone is not proportionate: the chooser `min · 10` strictly prefers the law without `m₁` (10 each). -/
theorem conf_tf_not_proportionate : ¬ conf.Proportionate (true, false) := fun h =>
  not_prefers_of_lt (chooser_min 10) (fun T => by rw [conf_value, conf_value]; norm_num [wConf, confWithout])
    (h false (by simp [confIn])).2.2

/-- `m₂` alone is not proportionate: the chooser `min · 10` strictly prefers the law without `m₂`. -/
theorem conf_ft_not_proportionate : ¬ conf.Proportionate (false, true) := fun h =>
  not_prefers_of_lt (chooser_min 10) (fun T => by rw [conf_value, conf_value]; norm_num [wConf, confWithout])
    (h true (by simp [confIn])).2.2

/-- Both measures together are not proportionate: the utilitarian chooser strictly prefers the law without `m₁`
(40 against 37). -/
theorem conf_tt_not_proportionate : ¬ conf.Proportionate (true, true) := fun h =>
  not_prefers_of_lt chooser_id (fun T => by rw [conf_value, conf_value]; norm_num [wConf, confWithout])
    (h false (by simp [confIn])).2.2

/-- The law with no measure is proportionate, vacuously. -/
theorem conf_ff_proportionate : conf.Proportionate (false, false) := fun m hm => by
  cases m <;> simp [confIn] at hm

/-- **P2 as stated conflicts with P6.** In the conflict world, where all the axioms of `Lex.Axioms` hold, no
feasible law is both proportionate (as P2 states it) and efficient.
Superseded under G3 by `Three.conf3_not_both`. -/
theorem conf_not_both (l : Bool × Bool) : ¬ (conf.Proportionate l ∧ conf.Efficient l) := by
  rintro ⟨hp, he⟩
  rcases l with ⟨_ | _, _ | _⟩
  · exact conf_ff_not_efficient he
  · exact conf_ft_not_proportionate hp
  · exact conf_tf_not_proportionate hp
  · exact conf_tt_not_proportionate hp

/-- **Every justified law fails P2 as stated.** In the conflict world, justified laws exist, and none of them is
proportionate.
Superseded under G3 by `Three.conf3_justified_not_proportionate`. -/
theorem conf_justified_not_proportionate :
    conf.Justified (true, true) ∧ ∀ l, conf.Justified l → ¬ conf.Proportionate l :=
  ⟨conf_tt_justified, fun l h hp => conf_not_both l ⟨hp, h.efficient⟩⟩

/-- **The principles as now stated cannot all hold in the conflict world**: no law satisfies `Principles`, because
proportionality (P2) and efficiency (P6) already exclude each other.
Superseded under G3 by `Three.conf3_no_principles`. -/
theorem conf_no_principles (l : Bool × Bool) : ¬ Principles conf l :=
  fun h => conf_not_both l ⟨h.proportionality, h.efficiency⟩

/-- **P2 as stated, ranked above the veil, selects waste.** In the conflict world the contract chosen within the
proportionate laws (`JustifiedWithin`) is the law with no measure, which both beings find worse than another
feasible law.
Superseded under G3 by `Three.conf3_rule_above_selects_waste`. -/
theorem conf_rule_above_selects_waste :
    conf.JustifiedWithin {l | conf.Proportionate l} (false, false) ∧ ¬ conf.Efficient (false, false) := by
  refine ⟨⟨Set.mem_univ _, conf_ff_proportionate, fun l' _ hl' => ?_⟩, conf_ff_not_efficient⟩
  rcases l' with ⟨_ | _, _ | _⟩
  · exact superior_irrefl _
  · exact absurd hl' conf_ft_not_proportionate
  · exact absurd hl' conf_tf_not_proportionate
  · exact absurd hl' conf_tt_not_proportionate

/-- In the conflict world the measures matter (premise M). -/
theorem conf_measuresMatter : MeasuresMatter conf :=
  ⟨fun l m hm hi => by
    have h00 := hi 0 0
    rcases l with ⟨_ | _, _ | _⟩ <;> cases m <;> simp [confIn] at hm <;>
      norm_num [confWithout, wConf] at h00⟩

/-- **The veil's form of P2 survives in the conflict world**: every justified law there is proportionate in the form
`ProportionateV`.
Superseded under G3 by `Three.conf3_proportionateV`. -/
theorem conf_proportionateV (l : Bool × Bool) (h : conf.Justified l) : ProportionateV conf l :=
  proportionateV_of_justified h conf_measuresMatter

/-! ## Part B. Sanctions proportional to harm

### Marginal deterrence (Stigler 1970), from premise I alone -/

section Stigler

variable {A : Type*}

/-- An offender's net payoff from the act `a` under the sanction schedule `L`: its gain from the act by its own
lights (malice included) less the sanction. -/
def net (g L : A → ℝ) (a : A) : ℝ := g a - L a

/-- The schedule `L` rises strictly with harm. -/
def IncreasingInHarm (h L : A → ℝ) : Prop := ∀ a a', h a < h a' → L a < L a'

/-- **Marginal deterrence** (Stigler 1970): for every less harmful act `a` and more harmful act `a'`, some offender
who gains more from `a'` than from `a` still does better keeping to `a`. -/
def MarginalDeterrence (h L : A → ℝ) : Prop :=
  ∀ a a', h a < h a' → ∃ g : A → ℝ, g a < g a' ∧ net g L a' < net g L a

/-- **Escalation.** If the more harmful act `a'` is sanctioned no more than `a`, every offender who gains more from
`a'` does strictly better committing `a'`: a self-interested offender (premise I) does not stop at `a`. -/
theorem escalates {g L : A → ℝ} {a a' : A} (hL : L a' ≤ L a) (hg : g a < g a') : net g L a < net g L a' := by
  unfold net
  linarith

/-- An offender keeps to `a` rather than `a'` exactly when its extra gain from `a'` is less than the extra
sanction. -/
theorem keeps_iff (g L : A → ℝ) (a a' : A) : net g L a' < net g L a ↔ g a' - g a < L a' - L a := by
  unfold net
  constructor <;> intro h <;> linarith

/-- **Marginal deterrence at one step.** Some offender who gains more from the more harmful act still keeps to the
less harmful one exactly when the sanction rises at that step. -/
theorem marginal_step_iff (L : A → ℝ) (a a' : A) :
    (∃ g : A → ℝ, g a < g a' ∧ net g L a' < net g L a) ↔ L a < L a' := by
  constructor
  · rintro ⟨g, hg, hn⟩
    unfold net at hn
    linarith
  · intro hL
    refine ⟨fun x => (L x - L a) / 2, by dsimp only; linarith, ?_⟩
    unfold net
    dsimp only
    linarith

/-- **Stigler's theorem.** A sanction schedule gives marginal deterrence exactly when it rises strictly with harm. -/
theorem marginalDeterrence_iff (h L : A → ℝ) : MarginalDeterrence h L ↔ IncreasingInHarm h L :=
  forall₂_congr fun a a' => imp_congr_right fun _ => marginal_step_iff L a a'

/-- **A schedule not increasing in harm makes offenders escalate.** There are a less harmful act `a` and a more
harmful act `a'` such that every offender who gains more from `a'` does strictly better switching from `a` to
`a'`. -/
theorem escalation_of_not_increasing {h L : A → ℝ} (hn : ¬ IncreasingInHarm h L) :
    ∃ a a', h a < h a' ∧ ∀ g : A → ℝ, g a < g a' → net g L a < net g L a' := by
  unfold IncreasingInHarm at hn
  push Not at hn
  obtain ⟨a, a', hh, hL⟩ := hn
  exact ⟨a, a', hh, fun g hg => escalates hL hg⟩

/-- Uniform sanctions: every act other than the lawful act `a₀` carries the same sanction `S`. -/
def Uniform (a₀ : A) (S : ℝ) (L : A → ℝ) : Prop := ∀ a, a ≠ a₀ → L a = S

/-- **Uniform sanctions fail marginal deterrence** wherever two unlawful acts differ in harm. -/
theorem uniform_not_marginal {h L : A → ℝ} {a₀ : A} {S : ℝ} (hu : Uniform a₀ S L) {a a' : A} (ha : a ≠ a₀)
    (ha' : a' ≠ a₀) (hh : h a < h a') : ¬ MarginalDeterrence h L := by
  rw [marginalDeterrence_iff]
  intro hi
  have := hi a a' hh
  rw [hu a ha, hu a' ha'] at this
  exact lt_irrefl _ this

/-- **Under uniform sanctions, whoever is not deterred commits the worst act.** If an offender's gain rises with
harm, its best act, when unlawful, is of the greatest harm among the unlawful acts. -/
theorem uniform_worst {h L g : A → ℝ} {a₀ : A} {S : ℝ} (hu : Uniform a₀ S L)
    (hg : ∀ a a', h a < h a' → g a < g a') {a : A} (hbest : ∀ a', net g L a' ≤ net g L a) (ha : a ≠ a₀) :
    ∀ a', a' ≠ a₀ → h a' ≤ h a := by
  intro a' ha'
  by_contra hlt
  push Not at hlt
  have := escalates (g := g) (L := L) (le_of_eq (by rw [hu a ha, hu a' ha'])) (hg a a' hlt)
  exact absurd (hbest a') (not_le.2 this)

end Stigler

/-! ### The veil chooses the least sanction that deters, increasing in harm -/

/-- **The sanction setting.** Acts `0, …, n`; `0` is lawful. A bad actor gains `gain i` from the act `i`: its malice,
part of its payoff but not of its welfare, so the veil does not count it. The act does `harm i`
to the other being. A bad actor responds to incentives with chance `σ` (premise I) and acts on impulse with chance
`ρ i`, committing `i` whatever the sanction (premise I2: actors are only mostly self-interested). -/
structure Setting (n : ℕ) where
  harm : Fin (n + 1) → ℝ
  gain : Fin (n + 1) → ℝ
  σ : ℝ
  ρ : Fin (n + 1) → ℝ
  harm_zero : harm 0 = 0
  harm_mono : StrictMono harm
  gain_zero : gain 0 = 0
  gain_nonneg : ∀ i, 0 ≤ gain i
  σ_pos : 0 < σ
  ρ_pos : ∀ i, 0 < ρ i

/-- A sanction schedule: a sanction for each act, none for the lawful act, none negative. -/
abbrev Sched (n : ℕ) : Type := {L : Fin (n + 1) → ℝ // L 0 = 0 ∧ ∀ i, 0 ≤ L i}

/-- The states of the sanction world: which being is the bad actor, and whether it responds to incentives (`none`)
or acts on impulse, committing the act `i` (`some i`). -/
abbrev St (n : ℕ) : Type := Fin 2 × Option (Fin (n + 1))

/-- The schedule that keeps the sanction `S` on the most harmful act and drops every other sanction. -/
def worstOnly {n : ℕ} (S : ℝ) (hS : 0 ≤ S) (hn : n ≠ 0) : Sched n :=
  ⟨fun i => if i = Fin.last n then S else 0,
    by
      dsimp only
      rw [ite_eq_right]
      intro h
      apply hn
      have := congrArg Fin.val h
      simpa using this.symm,
    fun i => by dsimp only; split_ifs <;> linarith⟩

namespace Setting

variable {n : ℕ} (P : Setting n)

open Classical in
/-- The acts a self-interested bad actor finds best under the schedule `L`. -/
noncomputable def bestSet (L : Fin (n + 1) → ℝ) : Finset (Fin (n + 1)) :=
  univ.filter fun i => ∀ k, P.gain k - L k ≤ P.gain i - L i

/-- An act is among the best for a self-interested bad actor when no act brings it a higher net payoff. -/
theorem mem_bestSet {L : Fin (n + 1) → ℝ} {i : Fin (n + 1)} :
    i ∈ P.bestSet L ↔ ∀ k, P.gain k - L k ≤ P.gain i - L i := by
  simp [bestSet]

/-- Some act is best for a self-interested bad actor: there are finitely many. -/
theorem bestSet_nonempty (L : Fin (n + 1) → ℝ) : (P.bestSet L).Nonempty := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => P.gain i - L i) univ_nonempty
  exact ⟨i, P.mem_bestSet.2 fun k => hi k (mem_univ k)⟩

/-- What a self-interested bad actor does under the schedule `L`: an act best for itself (premise I1), and when it is
indifferent, the least harmful of its best acts (the lawful act whenever that is among them). -/
noncomputable def br (L : Fin (n + 1) → ℝ) : Fin (n + 1) := (P.bestSet L).min' (P.bestSet_nonempty L)

/-- A self-interested bad actor's act brings it at least as much as any other act (premise I1). -/
theorem br_best (L : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : P.gain k - L k ≤ P.gain (P.br L) - L (P.br L) :=
  P.mem_bestSet.1 ((P.bestSet L).min'_mem _) k

/-- A self-interested bad actor commits no act more harmful than any act that is best for it. -/
theorem br_le (L : Fin (n + 1) → ℝ) {i : Fin (n + 1)} (hi : ∀ k, P.gain k - L k ≤ P.gain i - L i) :
    P.br L ≤ i :=
  (P.bestSet L).min'_le i (P.mem_bestSet.2 hi)

/-- If one act brings a bad actor strictly more than every other, a self-interested bad actor commits it. -/
theorem br_eq_of_forall_lt (L : Fin (n + 1) → ℝ) {i : Fin (n + 1)}
    (h : ∀ k, k ≠ i → P.gain k - L k < P.gain i - L i) : P.br L = i := by
  by_contra hne
  exact absurd (P.br_best L i) (not_le.2 (h _ hne))

/-- The schedule `L` **deters**: no act brings a bad actor more than its sanction. -/
def Deters (L : Fin (n + 1) → ℝ) : Prop := ∀ i, P.gain i ≤ L i

/-- A self-interested bad actor keeps to the lawful act exactly when the schedule deters. -/
theorem br_eq_zero_iff {L : Fin (n + 1) → ℝ} (hL : L 0 = 0) : P.br L = 0 ↔ P.Deters L := by
  constructor
  · intro h i
    have := P.br_best L i
    rw [h, P.gain_zero, hL] at this
    linarith
  · intro h
    refine Fin.le_zero_iff.1 (P.br_le L fun k => ?_)
    rw [P.gain_zero, hL]
    linarith [h k]

/-- The chance of a state: `σ` that the bad actor responds to incentives, `ρ i` that it commits `i` on impulse; the
same whichever being is bad (premise G2). -/
noncomputable def prob (s : St n) : ℝ := s.2.elim P.σ P.ρ

/-- The act the bad actor commits in a state, under the schedule `L`. -/
noncomputable def offense (L : Fin (n + 1) → ℝ) (s : St n) : Fin (n + 1) := s.2.elim (P.br L) id

/-- Welfare in the sanction world: the bad actor bears the sanction for its act (its malice does not count); the
other being bears the harm. -/
noncomputable def wel (L : Fin (n + 1) → ℝ) (s : St n) (b : Fin 2) : ℝ :=
  if b = s.1 then -L (P.offense L s) else -P.harm (P.offense L s)

/-- **The sanction contract.** The laws are the sanction schedules, all feasible. In every state one being is the bad
actor (G1), each with the same chance (G2), and behind the veil one may be either: the offender, whose welfare counts
(its malice does not), or the victim. A bad actor that responds to incentives acts as `br` says (I1); one acting on
impulse commits its act whatever the sanction (I2 allows it, as long as it is the less likely); the other being acts
lawfully.
Superseded under G3 by `Setting.contract3`. -/
noncomputable abbrev contract : Contract duo where
  Law := Sched n
  feasible := Set.univ
  State := St n
  states := univ
  mem_states := mem_univ
  prob := P.prob
  prob_pos s := by
    rcases s with ⟨j, _ | i⟩
    · exact P.σ_pos
    · exact P.ρ_pos i
  bad s b := b = s.1
  bad_actor _ _ _ := trivial
  some_bad s := ⟨s.1, rfl⟩
  some_good s := ⟨s.1 + 1, trivial, fin2_add_one_ne s.1⟩
  bad_possible b _ := ⟨⟨(b, none), rfl⟩, (b + 1, none), fun h => fin2_add_one_ne b h.symm⟩
  bad_chance_eq b b' _ _ := by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp [Fintype.sum_prod_type, prob]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split _ := by simp
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower _ _ h _ := by simp at h
  welfare L s b := P.wel L.1 s b
  suffering L s b := max (-(P.wel L.1 s b)) 0
  share L s b := max (P.wel L.1 s b) 0
  good _ x _ := x
  env L s _ _ := ∑ b, max (P.wel L.1 s b) 0
  use L s _ _ := ∑ b, max (P.wel L.1 s b) 0
  regen _ x := 2 * x
  suffering_nonneg _ _ _ := le_max_right _ _
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq L s b := (max_zero_sub_max_neg_zero_eq_self (P.wel L.1 s b)).symm
  good_mono_share _ _ _ _ h := h
  good_mono_env _ _ _ _ _ := le_rfl
  use_nonneg _ _ _ _ := sum_nonneg fun _ _ => le_max_right _ _
  env_nonneg _ _ _ _ := sum_nonneg fun _ _ => le_max_right _ _
  env_step _ _ _ _ := by ring
  regen_mono _ a b h := by show 2 * a ≤ 2 * b; linarith
  share_nonneg _ _ _ := le_max_right _ _
  budget _ _ _ _ g _ := sum_le_sum_of_subset_of_nonneg (subset_univ g) fun _ _ _ => le_max_right _ _
  Action := Fin (n + 1)
  act L s b := if b = s.1 then P.offense L.1 s else 0
  payoffIf L s b a := if b = s.1 then P.gain a - L.1 a else -L.1 a - P.harm (P.offense L.1 s)
  malice L s b := if b = s.1 then P.gain (P.offense L.1 s) else 0
  malice_nonneg L s b := by
    dsimp only
    split_ifs
    exacts [P.gain_nonneg _, le_rfl]
  malice_good _ _ _ hb := ite_eq_right hb
  payoff_act L s b := by
    dsimp only
    unfold wel
    split_ifs with h
    · ring
    · rw [L.2.1]
      ring
  selfish s b := b ≠ s.1 ∨ s.2 = none
  self_interest L s b _ hs a := by
    dsimp only
    split_ifs with h
    · have h2 : s.2 = none := hs.resolve_left (not_not.2 h)
      have h3 : P.offense L.1 s = P.br L.1 := by simp [offense, h2]
      rw [h3]
      exact P.br_best L.1 a
    · rw [L.2.1]
      linarith [L.2.2 a]
  mostly_selfish b _ := by
    rw [Finset.sum_filter]
    fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_option, prob] <;>
      linarith [P.σ_pos]
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without L _ := L
  without_feasible _ _ _ h := h.elim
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
  affected _ := ∅
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := Set.empty_subset _

/-- In every state the two beings are the offender and the victim. -/
theorem sum_wel (L : Fin (n + 1) → ℝ) (s : St n) (f : ℝ → ℝ) :
    ∑ b : Fin 2, f (P.wel L s b) = f (-L (P.offense L s)) + f (-P.harm (P.offense L s)) := by
  rcases s with ⟨j, o⟩
  fin_cases j <;> simp [wel, Fin.sum_univ_two, add_comm]

/-- **The value of a schedule** to a chooser `φ`: twice (one term for each being as the bad actor) the
chance-weighted value of the offender's and the victim's welfare, over the bad actor's conduct. -/
theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (L : Sched n) :
    P.contract.value T φ L = 2 * (P.σ * (φ (-L.1 (P.br L.1)) + φ (-P.harm (P.br L.1))) +
      ∑ i, P.ρ i * (φ (-L.1 i) + φ (-P.harm i))) := by
  show ∑ s : St n, ∑ b ∈ duo.upto T, P.prob s * 1 * φ (P.wel L.1 s b) = _
  have h1 : ∀ s : St n, ∑ b ∈ duo.upto T, P.prob s * 1 * φ (P.wel L.1 s b) =
      P.prob s * (φ (-L.1 (P.offense L.1 s)) + φ (-P.harm (P.offense L.1 s))) := by
    intro s
    rw [duo_upto, ← P.sum_wel L.1 s φ, Finset.mul_sum]
    simp
  rw [Finset.sum_congr rfl fun s _ => h1 s, Fintype.sum_prod_type]
  simp [Fintype.sum_option, prob, offense]
  ring

/-- **The least sanction that deters**: for each act, the sanction equals what a bad actor gains from it. -/
def least : Sched n := ⟨P.gain, P.gain_zero, P.gain_nonneg⟩

/-- The least deterring schedule is the bad actor's gain. -/
@[simp] theorem least_val : P.least.1 = P.gain := rfl

/-- `least` deters, and it is the least schedule that does: a schedule deters exactly when it is at least `least`
for every act. -/
theorem deters_iff_least_le (L : Fin (n + 1) → ℝ) : P.Deters L ↔ ∀ i, P.least.1 i ≤ L i := Iff.rfl

/-- The least deterring schedule deters. -/
theorem least_deters : P.Deters P.least.1 := fun _ => le_rfl

/-- Under the least deterring schedule a self-interested bad actor acts lawfully. -/
theorem br_gain : P.br P.gain = 0 := (P.br_eq_zero_iff P.gain_zero).2 P.least_deters

/-- **Sanctions beyond what deters are waste.** A deterring schedule other than `least` is worse than `least` for
some being in some state (the bad actor acting on impulse, who bears the excess) and better for none (deterrence is
the same). -/
theorem least_paretoBetter {L : Sched n} (hL : P.Deters L.1) (hne : L ≠ P.least) :
    P.contract.ParetoBetter P.least L := by
  have hbr : P.br L.1 = 0 := (P.br_eq_zero_iff L.2.1).2 hL
  have hle : ∀ s b, P.wel L.1 s b ≤ P.wel P.least.1 s b := by
    rintro ⟨j, _ | i⟩ b
    · simp [wel, offense, hbr, P.br_gain, L.2.1, P.harm_zero, P.gain_zero]
    · by_cases hb : b = j
      · simp [wel, offense, hb]
        exact hL i
      · simp [wel, offense, hb]
  obtain ⟨i, hi⟩ : ∃ i, P.gain i < L.1 i := by
    by_contra hc
    push Not at hc
    exact hne (Subtype.ext (funext fun i => le_antisymm (hc i) (hL i)))
  exact ⟨hle, (0, some i), 0, by simp [wel, offense]; exact hi⟩

/-- **The veil rejects sanctions beyond what deters.** A deterring schedule other than `least` is not justified.
Every chooser.
Superseded under G3 by `Setting.not_justified_of_excess3`. -/
theorem not_justified_of_excess {L : Sched n} (hL : P.Deters L.1) (hne : L ≠ P.least) :
    ¬ P.contract.Justified L :=
  fun h => h.efficient ⟨P.least, Set.mem_univ _, P.least_paretoBetter hL hne⟩

/-- **Every justified schedule that deters is `least`.** Every chooser.
Superseded under G3 by `Setting.eq_least_of_justified3`. -/
theorem eq_least_of_justified {L : Sched n} (h : P.contract.Justified L) (hL : P.Deters L.1) : L = P.least := by
  by_contra hne
  exact P.not_justified_of_excess hL hne h

/-- **Premise D (deterrence pays).** For every unlawful act `k`, the harm a bad actor that responds to incentives
would do by committing it (at chance `σ`) outweighs the burden deterring sanctions put on the bad actors who act on
impulse (`gain i` at chance `ρ i`, summed over the acts). -/
def DeterrencePays : Prop := ∀ k : Fin (n + 1), k ≠ 0 → ∑ i, P.ρ i * P.gain i < P.σ * P.harm k

/-- **For the utilitarian chooser `least` is the best schedule (premise D)**: every other schedule has a strictly
lower utilitarian value, over every horizon. Utilitarian chooser only. -/
theorem util_lt (hD : P.DeterrencePays) {L : Sched n} (hne : L ≠ P.least) (T : ℕ) :
    P.contract.value T id L < P.contract.value T id P.least := by
  rw [P.value_eq, P.value_eq, least_val, P.br_gain, P.gain_zero, P.harm_zero]
  simp only [id, neg_zero, add_zero, mul_zero, zero_add]
  have hρ := P.ρ_pos
  by_cases hd : P.Deters L.1
  · have hbr : P.br L.1 = 0 := (P.br_eq_zero_iff L.2.1).2 hd
    rw [hbr, L.2.1, P.harm_zero, neg_zero, add_zero, mul_zero, zero_add]
    obtain ⟨i, hi⟩ : ∃ i, P.gain i < L.1 i := by
      by_contra hc
      push Not at hc
      exact hne (Subtype.ext (funext fun i => le_antisymm (hc i) (hd i)))
    have : ∑ i, P.ρ i * (-L.1 i + -P.harm i) < ∑ i, P.ρ i * (-P.gain i + -P.harm i) :=
      Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (by linarith [hd j]) (hρ j).le)
        ⟨i, mem_univ _, mul_lt_mul_of_pos_left (by linarith) (hρ i)⟩
    linarith
  · have hk : P.br L.1 ≠ 0 := fun h => hd ((P.br_eq_zero_iff L.2.1).1 h)
    have hD' := hD _ hk
    have h1 : ∑ i, P.ρ i * (-L.1 i + -P.harm i) ≤ ∑ i, P.ρ i * (-P.harm i) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by linarith [L.2.2 j]) (hρ j).le
    have h2 : ∑ i, P.ρ i * (-P.gain i + -P.harm i) = -(∑ i, P.ρ i * P.gain i) + ∑ i, P.ρ i * (-P.harm i) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h3 := L.2.2 (P.br L.1)
    have h4 := P.σ_pos
    nlinarith

/-- **The veil does not reject the least deterring schedule (premise D).** No schedule is superior to `least`: the
utilitarian chooser strictly prefers `least` to every other. -/
theorem least_justified (hD : P.DeterrencePays) : P.contract.Justified P.least := by
  refine ⟨Set.mem_univ _, fun L _ => ?_⟩
  by_cases hne : L = P.least
  · subst hne
    exact superior_irrefl _
  · exact not_superior_of_lt chooser_id (.of_forall (P.util_lt hD hne))

/-- **The veil chooses the least sanction that deters (premise D).** The least deterring schedule is justified; it
is the only justified schedule that deters (every chooser); and the utilitarian chooser strictly prefers it to every
other schedule.
Superseded under G3 by `Setting.veil_chooses_least3`. -/
theorem veil_chooses_least (hD : P.DeterrencePays) :
    P.contract.Justified P.least ∧
    (∀ L : Sched n, P.contract.Justified L → P.Deters L.1 → L = P.least) ∧
    (∀ L : Sched n, L ≠ P.least → ∀ T, P.contract.value T id L < P.contract.value T id P.least) :=
  ⟨P.least_justified hD, fun _ h hL => P.eq_least_of_justified h hL, fun _ hne T => P.util_lt hD hne T⟩

/-- **The least deterring schedule rises with harm** when a bad actor gains more from more harmful acts. -/
theorem least_increasing (hg : StrictMono P.gain) : IncreasingInHarm P.harm P.least.1 :=
  fun _ _ hh => hg (P.harm_mono.lt_iff_lt.1 hh)

/-- **The least deterring schedule gives marginal deterrence** when a bad actor gains more from more harmful acts. -/
theorem least_marginal (hg : StrictMono P.gain) : MarginalDeterrence P.harm P.least.1 :=
  (marginalDeterrence_iff _ _).2 (P.least_increasing hg)

/-- **Proportional to harm.** If a bad actor's gain is a fixed multiple of the harm, so is the least deterring
sanction. -/
theorem least_proportional {c : ℝ} (hc : ∀ i, P.gain i = c * P.harm i) (i : Fin (n + 1)) :
    P.least.1 i = c * P.harm i :=
  hc i

/-- **The veil rejects uniform sanctions.** If a bad actor gains more from more harmful acts and there are at least
two unlawful acts, a schedule that puts the same positive sanction on every unlawful act is not justified. If it
deters, it exceeds `least`. If it does not, the bad actor that responds to incentives commits the most harmful act
(Stigler), and dropping every sanction but the one on that act is better for some being and worse for none. Every
chooser.
Superseded under G3 by `Setting.uniform_not_justified3`. -/
theorem uniform_not_justified (hg : StrictMono P.gain) (hn : 2 ≤ n) {L : Sched n} {S : ℝ} (hS : 0 < S)
    (hu : Uniform 0 S L.1) : ¬ P.contract.Justified L := by
  intro hJ
  set i1 : Fin (n + 1) := ⟨1, by omega⟩ with hi1
  have h10 : i1 ≠ 0 := fun h => by
    have := congrArg Fin.val h
    simp [i1] at this
  have hl0 : Fin.last n ≠ 0 := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  have h1l : i1 < Fin.last n := by
    rw [Fin.lt_def, Fin.val_last]
    show 1 < n
    omega
  by_cases hd : P.Deters L.1
  · refine P.not_justified_of_excess hd (fun he => ?_) hJ
    have e1 : L.1 i1 = P.gain i1 := by rw [he]; rfl
    rw [hu i1 h10] at e1
    have e2 := hd (Fin.last n)
    rw [hu _ hl0] at e2
    linarith [hg h1l]
  · obtain ⟨i, hi⟩ : ∃ i, L.1 i < P.gain i := by
      by_contra hc
      push Not at hc
      exact hd hc
    have hi0 : i ≠ 0 := fun h => by
      rw [h, L.2.1, P.gain_zero] at hi
      exact lt_irrefl _ hi
    have hSl : S < P.gain (Fin.last n) := by
      rw [hu i hi0] at hi
      exact lt_of_lt_of_le hi (hg.monotone (Fin.le_last i))
    have hbr : P.br L.1 = Fin.last n := by
      refine P.br_eq_of_forall_lt L.1 fun k hk => ?_
      rw [hu _ hl0]
      by_cases hk0 : k = 0
      · rw [hk0, L.2.1, P.gain_zero]
        linarith
      · rw [hu k hk0]
        have := hg (lt_of_le_of_ne (Fin.le_last k) hk)
        linarith
    apply hJ.efficient
    refine ⟨worstOnly S hS.le (by omega), Set.mem_univ _, fun s b => ?_, (0, some i1), 0, ?_⟩
    · rcases s with ⟨j, _ | k⟩
      · by_cases hb : b = j
        · show P.wel L.1 (j, none) b ≤ P.wel (worstOnly S hS.le (by omega)).1 (j, none) b
          simp only [wel, offense, hb, ite_true, Option.elim, hbr, hu _ hl0]
          simp only [worstOnly]
          split_ifs <;> linarith
        · show P.wel L.1 (j, none) b ≤ P.wel (worstOnly S hS.le (by omega)).1 (j, none) b
          simp only [wel, offense, hb, ite_false, Option.elim, hbr]
          exact neg_le_neg (P.harm_mono.monotone (Fin.le_last _))
      · by_cases hb : b = j
        · show P.wel L.1 (j, some k) b ≤ P.wel (worstOnly S hS.le (by omega)).1 (j, some k) b
          simp only [wel, offense, hb, ite_true, Option.elim, id, worstOnly]
          by_cases hkl : k = Fin.last n
          · rw [ite_eq_left hkl, hkl, hu _ hl0]
          · rw [ite_eq_right hkl]
            linarith [L.2.2 k]
        · show P.wel L.1 (j, some k) b ≤ P.wel (worstOnly S hS.le (by omega)).1 (j, some k) b
          simp only [wel, offense, hb, ite_false]
          exact le_rfl
    · show P.wel L.1 (0, some i1) 0 < P.wel (worstOnly S hS.le (by omega)).1 (0, some i1) 0
      simp only [wel, offense, ite_true, Option.elim, id, worstOnly, ite_eq_right (ne_of_lt h1l), hu i1 h10]
      linarith

/-- **No sanction above the harm**, when no bad actor gains more from an act than the harm it does: the least
deterring sanction is then at most the harm. -/
theorem least_le_harm (hgh : ∀ i, P.gain i ≤ P.harm i) (i : Fin (n + 1)) : P.least.1 i ≤ P.harm i := hgh i

/-- **The veil rejects deterring sanctions above the harm** when no bad actor gains more than the harm it does.
Every chooser.
Superseded under G3 by `Setting.not_justified_of_above_harm3`. -/
theorem not_justified_of_above_harm (hgh : ∀ i, P.gain i ≤ P.harm i) {L : Sched n} (hL : P.Deters L.1)
    {i : Fin (n + 1)} (hi : P.harm i < L.1 i) : ¬ P.contract.Justified L := by
  refine P.not_justified_of_excess hL fun he => ?_
  have : L.1 i = P.gain i := by rw [he]; rfl
  linarith [hgh i]

/-- **The least deterring schedule rises with harm exactly when a bad actor's gain does.** -/
theorem least_increasing_iff : IncreasingInHarm P.harm P.least.1 ↔ IncreasingInHarm P.harm P.gain := Iff.rfl

end Setting

/-- No sanctions at all. -/
def noSanction (n : ℕ) : Sched n := ⟨fun _ => 0, rfl, fun _ => le_rfl⟩

/-! ### Premise D is needed -/

/-- **A world where deterrence does not pay.** One unlawful act, of harm 1, bringing a bad actor 1. A bad actor
responds to incentives with chance 1, and acts on impulse with chance 1 (lawfully) or 2 (unlawfully). -/
noncomputable def exNoD : Setting 1 where
  harm := ![0, 1]
  gain := ![0, 1]
  σ := 1
  ρ := ![1, 2]
  harm_zero := by simp
  harm_mono := fun a b h => by
    fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | norm_num
  gain_zero := by simp
  gain_nonneg := fun i => by fin_cases i <;> norm_num
  σ_pos := one_pos
  ρ_pos := fun i => by fin_cases i <;> norm_num

/-- In this world premise D fails. -/
theorem exNoD_not_D : ¬ exNoD.DeterrencePays := fun hD => by
  have := hD 1 (by decide)
  norm_num [exNoD, Fin.sum_univ_succ] at this

/-- With no sanctions, a self-interested bad actor in the world without premise D commits the unlawful act. -/
theorem exNoD_br : exNoD.br (noSanction 1).1 = 1 :=
  exNoD.br_eq_of_forall_lt _ fun k hk => by
    fin_cases k
    · norm_num [exNoD, noSanction]
    · exact absurd rfl hk

/-- In this world no sanction at all is superior to the least deterring schedule: every chooser weakly prefers it
(it spares the many who act on impulse and costs only the few deterred), and the utilitarian strictly. -/
theorem exNoD_noSanction_superior : exNoD.contract.Superior (noSanction 1) exNoD.least := by
  have key : ∀ T φ, exNoD.contract.value T φ (noSanction 1) - exNoD.contract.value T φ exNoD.least =
      2 * (φ 0 - φ (-1)) := by
    intro T φ
    rw [exNoD.value_eq, exNoD.value_eq, exNoD_br, Setting.least_val, exNoD.br_gain]
    simp [exNoD, noSanction, Fin.sum_univ_two]
    ring
  refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
  · have h1 := key T φ
    have h2 := hφ.1 (show (-1 : ℝ) ≤ 0 by norm_num)
    linarith
  · have h1 := key T id
    simp only [id] at h1
    linarith

/-- **Premise D is needed.** In a world where all the axioms hold but deterrence does not pay, no schedule that
deters is justified: the veil (every chooser) gives deterrence up.
Superseded under G3 by `exNoD_no_deterrence3`. -/
theorem exNoD_no_deterrence :
    ¬ exNoD.DeterrencePays ∧ ∀ L : Sched 1, exNoD.Deters L.1 → ¬ exNoD.contract.Justified L := by
  refine ⟨exNoD_not_D, fun L hL hJ => ?_⟩
  by_cases hne : L = exNoD.least
  · subst hne
    exact hJ.2 _ (Set.mem_univ _) exNoD_noSanction_superior
  · exact exNoD.not_justified_of_excess hL hne hJ

/-! ### Premise D is consistent; whether to deter at all divides the choosers -/

/-- **A world where deterrence pays.** Two unlawful acts, of harm 1 and 10, bringing a bad actor 1 and 9 (never more
than the harm). A bad actor responds to incentives with chance 2 and commits each act on impulse with chance 1/10. -/
noncomputable def exD : Setting 2 where
  harm := ![0, 1, 10]
  gain := ![0, 1, 9]
  σ := 2
  ρ := fun _ => 1 / 10
  harm_zero := by simp
  harm_mono := fun a b h => by
    fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | norm_num
  gain_zero := by simp
  gain_nonneg := fun i => by fin_cases i <;> norm_num
  σ_pos := two_pos
  ρ_pos := fun _ => by norm_num

/-- In this world premise D holds. -/
theorem exD_D : exD.DeterrencePays := fun k hk => by
  fin_cases k
  · exact absurd rfl hk
  · norm_num [exD, Fin.sum_univ_succ]
  · norm_num [exD, Fin.sum_univ_succ]

/-- In this world a bad actor gains more from the more harmful act, and never more than the harm. -/
theorem exD_gain : StrictMono exD.gain ∧ ∀ i, exD.gain i ≤ exD.harm i := by
  refine ⟨fun a b h => ?_, fun i => ?_⟩
  · fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | norm_num [exD]
  · fin_cases i <;> norm_num [exD]

/-- **Premise D is consistent, and the derivation is not vacuous.** In this world the least deterring schedule is
justified, the only justified schedule that deters, the utilitarian optimum, and increasing in harm.
Superseded under G3 by `exD_veil3`. -/
theorem exD_veil :
    exD.contract.Justified exD.least ∧
    (∀ L : Sched 2, exD.contract.Justified L → exD.Deters L.1 → L = exD.least) ∧
    IncreasingInHarm exD.harm exD.least.1 ∧ MarginalDeterrence exD.harm exD.least.1 :=
  ⟨(exD.veil_chooses_least exD_D).1, (exD.veil_chooses_least exD_D).2.1, exD.least_increasing exD_gain.1,
    exD.least_marginal exD_gain.1⟩

/-- A schedule that does not deter: no sanction for the lesser act, 8 for the worse. -/
def exDL : Sched 2 := ⟨![0, 0, 8], by simp, fun i => by fin_cases i <;> norm_num⟩

/-- Under `exDL` a self-interested bad actor commits the lesser act (it gains 1 from either act, and takes the less
harmful). -/
theorem exDL_br : exD.br exDL.1 = 1 := by
  have h1 : exD.br exDL.1 ≤ 1 := exD.br_le _ fun k => by fin_cases k <;> norm_num [exD, exDL]
  have h2 : exD.br exDL.1 ≠ 0 := fun h => by
    have := ((exD.br_eq_zero_iff exDL.2.1).1 h) 1
    norm_num [exD, exDL] at this
  revert h1 h2
  generalize exD.br exDL.1 = k
  intro h1 h2
  fin_cases k
  · exact absurd rfl h2
  · rfl
  · exact absurd h1 (by decide)

/-- **Whether to deter at all divides the choosers.** In the world where premise D holds and no gain exceeds the
harm, the utilitarian chooser strictly prefers the least deterring schedule to the schedule `exDL`, which does not
deter; but the chooser `min · (-17/2)`, who counts only welfare at or below -17/2, strictly prefers `exDL`: it spares
the bad actor who commits the worse act on impulse one unit of sanction, while the responsive bad actor it no longer
deters only commits the lesser act. So the least deterring schedule is not superior to `exDL`.
Superseded under G3 by `exD_split3`. -/
theorem exD_split :
    exD.DeterrencePays ∧ ¬ exD.Deters exDL.1 ∧
    (∀ T, exD.contract.value T id exDL < exD.contract.value T id exD.least) ∧
    (∀ T, exD.contract.value T (fun x => min x (-17 / 2)) exD.least <
      exD.contract.value T (fun x => min x (-17 / 2)) exDL) ∧
    ¬ exD.contract.Superior exD.least exDL := by
  have hmin : ∀ T, exD.contract.value T (fun x => min x (-17 / 2)) exD.least <
      exD.contract.value T (fun x => min x (-17 / 2)) exDL := fun T => by
    rw [exD.value_eq, exD.value_eq, exDL_br, Setting.least_val, exD.br_gain]
    norm_num [exD, exDL, Fin.sum_univ_succ, min_def]
  refine ⟨exD_D, fun h => ?_, fun T => exD.util_lt exD_D (fun h => ?_) T, hmin,
    not_superior_of_lt (chooser_min _) (.of_forall hmin)⟩
  · have := h 1
    norm_num [exD, exDL] at this
  · have := congrArg (fun L : Sched 2 => L.1 1) h
    norm_num [exD, exDL] at this

/-! ## G3: the models with three persons

Every model above has two beings, one of them bad in each state, so each is bad with chance one half: G3 (bad actors a
minority, the core's `BadMinority`) fails in them (`BadMinority.not_two`). Here each is restated with three
individuals and one bad actor per state, each bad with chance one third, built with `Lex.Worlds`' builders
(`Worlds.mkPersOneBad` for the toy worlds of Part A, `Worlds.mkPers` for the sanction worlds of Part B); G3 holds in
each (`Three.trio_badMinority`, `Setting.badMinority3`), and every conclusion is the original's. In Part A the third
person is untouched by the measures (welfare 0 under every law). In Part B the bad actor `j` offends against `j + 1`
and `j + 2` is untouched (as in `Lex.ThreeActors`' Becker model). -/

namespace Three

/-- The three persons are individuals, none an animal. -/
theorem human_not_animal : ∀ b : Fin 3, (fun _ : Fin 3 => Kind.human) b ≠ .animal := fun _ h => Kind.noConfusion h

/-- Three individuals on Earth, of the present generation, all actors (`Worlds.pers`). -/
abbrev trio : World := Worlds.pers 3 (fun _ => .human) human_not_animal

/-- `trio` has a finite horizon: one generation. -/
theorem trio_finiteHorizon : FiniteHorizon trio := ⟨0, fun _ => le_rfl⟩

/-- **A contract over three persons with measures** (`duoContract` with G3): `Worlds.mkPersOneBad` (in state `s` the
person `s` is bad and no other; each state and each person of weight 1; all laws feasible), welfare `w` the same in
every state, with the measures `M` in force by `inF` and removed by `wo`. Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev trioContract (L : Type) (w : L → Fin 3 → ℝ) (M : Type) (inF : L → M → Prop)
    (wo : L → M → L) : Contract trio :=
  { Worlds.mkPersOneBad (kd := fun _ => .human) (hna := human_not_animal) (by norm_num) L Unit
      (fun l _ b => w l b) (fun _ _ _ => ()) (fun _ _ => True) with
    Measure := M
    inForce := inF
    without := wo
    without_feasible := fun _ _ _ _ => Set.mem_univ _ }

section TrioFacts

variable {L : Type} {w : L → Fin 3 → ℝ} {M : Type} {inF : L → M → Prop} {wo : L → M → L}

/-- In a `trioContract` a law's value to a chooser is three times the chooser's value of the three persons' welfare,
whatever the horizon. -/
theorem trio_value (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (trioContract L w M inF wo).value T φ l = 3 * (φ (w l 0) + φ (w l 1) + φ (w l 2)) := by
  simp [Contract.value, Worlds.upto_pers, Fin.sum_univ_three]
  ring

/-- **G3 holds in every `trioContract`**: one bad person per state among three. -/
theorem trio_badMinority : BadMinority (trioContract L w M inF wo) :=
  BadMinority.of_unique (by simp) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩

end TrioFacts

/-! ### Premise U is needed, with G3 -/

/-- Welfare in the split world with three persons: with the measure `(4, 0, 0)`, without it `(1, 1, 0)`. -/
def wSplit3 : Bool → Fin 3 → ℝ := fun l => if l then ![4, 0, 0] else ![1, 1, 0]

/-- **The split world with G3.** -/
noncomputable abbrev split3 : Contract trio :=
  trioContract Bool wSplit3 Unit (fun l _ => l = true) (fun _ _ => false)

theorem split3_utilitarian (T : ℕ) : split3.value T id false < split3.value T id true := by
  rw [trio_value, trio_value]
  norm_num [wSplit3]

theorem split3_maximin (T : ℕ) :
    split3.value T (fun x => min x 1) true < split3.value T (fun x => min x 1) false := by
  rw [trio_value, trio_value]
  norm_num [wSplit3]

theorem split3_justified_true : split3.Justified true :=
  ⟨Set.mem_univ _, fun l' _ => by
    cases l'
    · exact not_superior_of_lt chooser_id (.of_forall split3_utilitarian)
    · exact superior_irrefl _⟩

theorem split3_justified_false : split3.Justified false :=
  ⟨Set.mem_univ _, fun l' _ => by
    cases l'
    · exact superior_irrefl _
    · exact not_superior_of_lt (chooser_min 1) (.of_forall split3_maximin)⟩

theorem split3_burden : MeasuresBurden split3 :=
  ⟨fun l m hm => by
    subst hm
    exact ⟨0, 1, by norm_num [wSplit3]⟩⟩

theorem split3_not_proportionate : ¬ split3.Proportionate true :=
  fun h => not_prefers_of_lt (chooser_min 1) split3_maximin (h () rfl).2.2

theorem split3_proportionateV : ProportionateV split3 true :=
  proportionateV_of_justified split3_justified_true split3_burden.measuresMatter

/-- **Appropriateness as stated is stricter than the veil, with G3** (`appropriate_stricter_than_veil` with three
persons and bad actors a minority). -/
theorem appropriate_stricter_than_veil3 :
    ∃ (C : Contract trio) (l l' : C.Law), BadMinority C ∧ C.Justified l ∧ C.Justified l' ∧ MeasuresBurden C ∧
      (∀ m, C.inForce l m → C.without l m = l') ∧
      (∀ T, C.value T id l' < C.value T id l) ∧
      (∀ T, C.value T (fun x => min x 1) l < C.value T (fun x => min x 1) l') ∧
      ¬ C.Proportionate l ∧ ProportionateV C l :=
  ⟨split3, true, false, trio_badMinority, split3_justified_true, split3_justified_false, split3_burden,
    fun _ _ => rfl, split3_utilitarian, split3_maximin, split3_not_proportionate, split3_proportionateV⟩

/-! ### Premise M is needed, with G3 -/

/-- **The idle world with G3.** One law, with a measure whose removal changes nothing. -/
noncomputable abbrev idle3 : Contract trio :=
  trioContract Unit (fun _ _ => 0) Unit (fun _ _ => True) (fun l _ => l)

theorem idle3_justified : idle3.Justified () :=
  ⟨Set.mem_univ _, fun l' _ => by cases l'; exact superior_irrefl _⟩

theorem idle3_agree : ChoosersAgree idle3 :=
  ⟨fun _ _ _ => Or.inl (Contract.prefers_of_le fun _ _ => le_rfl),
    fun _ _ _ => settled_of_finiteHorizon trio_finiteHorizon _ _⟩

/-- **Suitability fails for a justified law, with G3 (premise M is needed).** -/
theorem idle3_not_proportionateV : ¬ ProportionateV idle3 () := by
  intro h
  obtain ⟨s, b, hlt⟩ := (h () trivial).1
  exact lt_irrefl _ hlt

theorem idle3_not_proportionate : ¬ idle3.Proportionate () :=
  fun h => idle3_not_proportionateV (proportionateV_of_proportionate h)

/-- **Premise M is needed, with G3**: the idle world is a G3 world in which the choosers agree, the one law is
justified, and it is not proportionate in either form. -/
theorem idle_needed3 : BadMinority idle3 ∧ ChoosersAgree idle3 ∧ idle3.Justified () ∧
    ¬ ProportionateV idle3 () ∧ ¬ idle3.Proportionate () :=
  ⟨trio_badMinority, idle3_agree, idle3_justified, idle3_not_proportionateV, idle3_not_proportionate⟩

/-! ### Premises M and U are consistent, with G3 -/

/-- Welfare in the good world with three persons: with the measure `(3, 1, 0)`, without it `(1, 2, 0)`. -/
def wGood3 : Bool → Fin 3 → ℝ := fun l => if l then ![3, 1, 0] else ![1, 2, 0]

/-- **The good world with G3.** -/
noncomputable abbrev good3 : Contract trio :=
  trioContract Bool wGood3 Unit (fun l _ => l = true) (fun _ _ => false)

theorem good3_prefers : good3.Prefers true false := Filter.Eventually.of_forall fun T φ hφ => by
  rw [trio_value, trio_value]
  have h23 := hφ.1 (show (2 : ℝ) ≤ 3 by norm_num)
  simp only [wGood3]
  norm_num
  linarith

theorem good3_justified : good3.Justified true :=
  ⟨Set.mem_univ _, fun l' _ => by
    cases l'
    · exact not_superior_of_lt chooser_id (.of_forall fun T => by rw [trio_value, trio_value]; norm_num [wGood3])
    · exact superior_irrefl _⟩

theorem good3_burden : MeasuresBurden good3 :=
  ⟨fun l m hm => by
    subst hm
    exact ⟨0, 1, by norm_num [wGood3]⟩⟩

theorem good3_agree : ChoosersAgree good3 :=
  ⟨fun l _ hm => by subst hm; exact Or.inl good3_prefers,
    fun _ _ _ => settled_of_finiteHorizon trio_finiteHorizon _ _⟩

/-- **Premises M', M and U are consistent with the axioms and G3**, and then the justified law is proportionate as P2
states it. -/
theorem good_proportionate3 : BadMinority good3 ∧ good3.Proportionate true :=
  ⟨trio_badMinority, proportionate_of_justified good3_justified good3_burden.measuresMatter good3_agree⟩

/-! ### P2 as stated conflicts with efficiency and the veil, with G3 -/

/-- Welfare in the conflict world with three persons: the third gets `0` under every law. -/
def wConf3 : Bool × Bool → Fin 3 → ℝ
  | (false, false) => ![10, 10, 0]
  | (true, false) => ![40, 0, 0]
  | (false, true) => ![0, 40, 0]
  | (true, true) => ![25, 12, 0]

/-- **The conflict world with G3.** -/
noncomputable abbrev conf3 : Contract trio := trioContract (Bool × Bool) wConf3 Bool confIn confWithout

theorem conf3_value (T : ℕ) (φ : ℝ → ℝ) (l : Bool × Bool) :
    conf3.value T φ l = 3 * (φ (wConf3 l 0) + φ (wConf3 l 1) + φ (wConf3 l 2)) := trio_value T φ l

theorem conf3_tt_justified : conf3.Justified (true, true) := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  rcases l' with ⟨_ | _, _ | _⟩
  · exact not_superior_of_lt chooser_id (.of_forall fun T => by rw [conf3_value, conf3_value]; norm_num [wConf3])
  · exact not_superior_of_lt (chooser_min 10)
      (.of_forall fun T => by rw [conf3_value, conf3_value]; norm_num [wConf3])
  · exact not_superior_of_lt (chooser_min 10)
      (.of_forall fun T => by rw [conf3_value, conf3_value]; norm_num [wConf3])
  · exact superior_irrefl _

theorem conf3_ff_not_efficient : ¬ conf3.Efficient (false, false) := fun h =>
  h ⟨(true, true), Set.mem_univ _, fun _ b => by fin_cases b <;> norm_num [wConf3], 0, 0, by norm_num [wConf3]⟩

theorem conf3_tf_not_proportionate : ¬ conf3.Proportionate (true, false) := fun h =>
  not_prefers_of_lt (chooser_min 10) (fun T => by rw [conf3_value, conf3_value]; norm_num [wConf3, confWithout])
    (h false (by simp [confIn])).2.2

theorem conf3_ft_not_proportionate : ¬ conf3.Proportionate (false, true) := fun h =>
  not_prefers_of_lt (chooser_min 10) (fun T => by rw [conf3_value, conf3_value]; norm_num [wConf3, confWithout])
    (h true (by simp [confIn])).2.2

theorem conf3_tt_not_proportionate : ¬ conf3.Proportionate (true, true) := fun h =>
  not_prefers_of_lt chooser_id (fun T => by rw [conf3_value, conf3_value]; norm_num [wConf3, confWithout])
    (h false (by simp [confIn])).2.2

theorem conf3_ff_proportionate : conf3.Proportionate (false, false) := fun m hm => by
  cases m <;> simp [confIn] at hm

/-- **P2 as stated conflicts with P6, with G3.** -/
theorem conf3_not_both (l : Bool × Bool) : ¬ (conf3.Proportionate l ∧ conf3.Efficient l) := by
  rintro ⟨hp, he⟩
  rcases l with ⟨_ | _, _ | _⟩
  · exact conf3_ff_not_efficient he
  · exact conf3_ft_not_proportionate hp
  · exact conf3_tf_not_proportionate hp
  · exact conf3_tt_not_proportionate hp

/-- **Every justified law fails P2 as stated, with G3.** -/
theorem conf3_justified_not_proportionate :
    conf3.Justified (true, true) ∧ ∀ l, conf3.Justified l → ¬ conf3.Proportionate l :=
  ⟨conf3_tt_justified, fun l h hp => conf3_not_both l ⟨hp, h.efficient⟩⟩

/-- **The principles as stated cannot all hold in the conflict world with G3.** -/
theorem conf3_no_principles (l : Bool × Bool) : ¬ Principles conf3 l :=
  fun h => conf3_not_both l ⟨h.proportionality, h.efficiency⟩

/-- **P2 as stated, ranked above the veil, selects waste, with G3.** -/
theorem conf3_rule_above_selects_waste :
    conf3.JustifiedWithin {l | conf3.Proportionate l} (false, false) ∧ ¬ conf3.Efficient (false, false) := by
  refine ⟨⟨Set.mem_univ _, conf3_ff_proportionate, fun l' _ hl' => ?_⟩, conf3_ff_not_efficient⟩
  rcases l' with ⟨_ | _, _ | _⟩
  · exact superior_irrefl _
  · exact absurd hl' conf3_ft_not_proportionate
  · exact absurd hl' conf3_tf_not_proportionate
  · exact absurd hl' conf3_tt_not_proportionate

theorem conf3_measuresMatter : MeasuresMatter conf3 :=
  ⟨fun l m hm hi => by
    have h00 := hi 0 0
    rcases l with ⟨_ | _, _ | _⟩ <;> cases m <;> simp [confIn] at hm <;>
      norm_num [confWithout, wConf3] at h00⟩

/-- **The veil's form of P2 survives in the conflict world with G3.** -/
theorem conf3_proportionateV (l : Bool × Bool) (h : conf3.Justified l) : ProportionateV conf3 l :=
  proportionateV_of_justified h conf3_measuresMatter

/-- **G3 holds in every toy world of Part A restated.** -/
theorem toys_badMinority : BadMinority split3 ∧ BadMinority idle3 ∧ BadMinority good3 ∧ BadMinority conf3 :=
  ⟨trio_badMinority, trio_badMinority, trio_badMinority, trio_badMinority⟩

end Three

/-! ### The sanction worlds with three persons -/

/-- The states of the sanction world with three persons: which person is the bad actor, and whether it responds to
incentives (`none`) or acts on impulse, committing the act `i` (`some i`). -/
abbrev St3 (n : ℕ) : Type := Fin 3 × Option (Fin (n + 1))

namespace Setting

variable {n : ℕ} (P : Setting n)

/-- The chance of a state with three persons: as with two (`prob`), the same whichever person is bad (G2). -/
noncomputable def prob3 (s : St3 n) : ℝ := s.2.elim P.σ P.ρ

/-- The act the bad actor commits in a state with three persons. -/
noncomputable def offense3 (L : Fin (n + 1) → ℝ) (s : St3 n) : Fin (n + 1) := s.2.elim (P.br L) id

/-- Welfare in the sanction world with three persons: the bad actor `j` bears the sanction for its act (its malice
does not count); its victim `j + 1` bears the harm; `j + 2` is untouched. -/
noncomputable def wel3 (L : Fin (n + 1) → ℝ) (s : St3 n) (b : Fin 3) : ℝ :=
  if b = s.1 then -L (P.offense3 L s) else if b = s.1 + 1 then -P.harm (P.offense3 L s) else 0

theorem prob3_pos (s : St3 n) : 0 < P.prob3 s := by
  rcases s with ⟨j, _ | i⟩
  · exact P.σ_pos
  · exact P.ρ_pos i

open Classical in
/-- **The sanction contract with three persons** (`contract` with G3), built with `Worlds.mkPers`: the laws are the
sanction schedules, all feasible; in every state one person is the bad actor (G1), each with the same chance (G2),
bad with chance one third (G3); a responsive bad actor acts as `br` says (I1), one on impulse commits its act whatever
the sanction (I2); the other persons act lawfully. Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev contract3 : Contract Three.trio :=
  Worlds.mkPers (kd := fun _ => .human) (hna := Three.human_not_animal) (Sched n) (St3 n) (Fin (n + 1)) P.prob3
    P.prob3_pos (fun s b => b = s.1) (fun s => ⟨s.1, rfl⟩) (fun s => ⟨s.1 + 1, Worlds.fin3_succ_ne s.1⟩)
    (fun b => ⟨⟨(b, none), rfl⟩, (b + 1, none), fun h => Worlds.fin3_succ_ne b h.symm⟩)
    (fun b b' => by
      rw [Finset.sum_filter, Finset.sum_filter]
      fin_cases b <;> fin_cases b' <;> simp [Fintype.sum_prod_type, prob3])
    (fun L s b => P.wel3 L.1 s b)
    (fun L s b => if b = s.1 then P.offense3 L.1 s else 0)
    (fun L s b a => if b = s.1 then P.gain a - L.1 a else -L.1 a + P.wel3 L.1 s b)
    (fun L s b => if b = s.1 then P.gain (P.offense3 L.1 s) else 0)
    (fun s b => b ≠ s.1 ∨ s.2 = none)
    (fun L s b => by
      split_ifs
      exacts [P.gain_nonneg _, le_rfl])
    (fun _ _ _ hb => ite_eq_right hb)
    (fun L s b => by
      split_ifs with h
      · simp only [wel3, h, ite_true]
        ring
      · rw [L.2.1]
        ring)
    (fun L s b hs a => by
      split_ifs with h
      · have h2 : s.2 = none := hs.resolve_left (not_not.2 h)
        have h3 : P.offense3 L.1 s = P.br L.1 := by simp [offense3, h2]
        rw [h3]
        exact P.br_best L.1 a
      · rw [L.2.1]
        linarith [L.2.2 a])
    (fun b => by
      have hρ : 0 ≤ ∑ i, P.ρ i := Finset.sum_nonneg fun i _ => (P.ρ_pos i).le
      rw [Finset.sum_filter]
      fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_option, prob3] <;>
        linarith [P.σ_pos])
    (fun _ _ => True)

/-- **G3 holds in the sanction world with three persons.** -/
theorem badMinority3 : BadMinority P.contract3 :=
  BadMinority.of_unique (by simp) (fun _ => trivial) fun s => ⟨s.1, rfl, fun _ h => h⟩

/-- In every state the three persons are the offender, the victim and a bystander. -/
theorem sum_wel3 (L : Fin (n + 1) → ℝ) (s : St3 n) (f : ℝ → ℝ) :
    ∑ b : Fin 3, f (P.wel3 L s b) = f (-L (P.offense3 L s)) + f (-P.harm (P.offense3 L s)) + f 0 := by
  rcases s with ⟨j, o⟩
  fin_cases j <;> simp [wel3, Fin.sum_univ_three] <;> ring

/-- **The value of a schedule with three persons** to a chooser `φ`: three times (one term for each person as the bad
actor) the chance-weighted value of the offender's, the victim's and the bystander's welfare. -/
theorem value_eq3 (T : ℕ) (φ : ℝ → ℝ) (L : Sched n) :
    P.contract3.value T φ L = 3 * (P.σ * (φ (-L.1 (P.br L.1)) + φ (-P.harm (P.br L.1)) + φ 0) +
      ∑ i, P.ρ i * (φ (-L.1 i) + φ (-P.harm i) + φ 0)) := by
  show ∑ s : St3 n, ∑ b ∈ Three.trio.upto T, P.prob3 s * 1 * φ (P.wel3 L.1 s b) = _
  have h1 : ∀ s : St3 n, ∑ b ∈ Three.trio.upto T, P.prob3 s * 1 * φ (P.wel3 L.1 s b) =
      P.prob3 s * (φ (-L.1 (P.offense3 L.1 s)) + φ (-P.harm (P.offense3 L.1 s)) + φ 0) := by
    intro s
    rw [Worlds.upto_pers, ← P.sum_wel3 L.1 s φ, Finset.mul_sum]
    simp
  rw [Finset.sum_congr rfl fun s _ => h1 s, Fintype.sum_prod_type]
  simp [Fintype.sum_option, prob3, offense3]
  ring

/-- **Sanctions beyond what deters are waste, with G3.** -/
theorem least_paretoBetter3 {L : Sched n} (hL : P.Deters L.1) (hne : L ≠ P.least) :
    P.contract3.ParetoBetter P.least L := by
  have hbr : P.br L.1 = 0 := (P.br_eq_zero_iff L.2.1).2 hL
  have hle : ∀ s b, P.wel3 L.1 s b ≤ P.wel3 P.least.1 s b := by
    rintro ⟨j, _ | i⟩ b
    · simp [wel3, offense3, hbr, P.br_gain, L.2.1, P.harm_zero, P.gain_zero]
    · by_cases hb : b = j
      · simp [wel3, offense3, hb]
        exact hL i
      · simp [wel3, offense3, hb]
  obtain ⟨i, hi⟩ : ∃ i, P.gain i < L.1 i := by
    by_contra hc
    push Not at hc
    exact hne (Subtype.ext (funext fun i => le_antisymm (hc i) (hL i)))
  exact ⟨hle, (0, some i), 0, by simp [wel3, offense3]; exact hi⟩

/-- **The veil rejects sanctions beyond what deters, with G3.** Every chooser. -/
theorem not_justified_of_excess3 {L : Sched n} (hL : P.Deters L.1) (hne : L ≠ P.least) :
    ¬ P.contract3.Justified L :=
  fun h => h.efficient ⟨P.least, Set.mem_univ _, P.least_paretoBetter3 hL hne⟩

/-- **Every justified schedule that deters is `least`, with G3.** Every chooser. -/
theorem eq_least_of_justified3 {L : Sched n} (h : P.contract3.Justified L) (hL : P.Deters L.1) :
    L = P.least := by
  by_contra hne
  exact P.not_justified_of_excess3 hL hne h

/-- **For the utilitarian chooser `least` is the best schedule, with G3 (premise D).** Utilitarian chooser only. -/
theorem util_lt3 (hD : P.DeterrencePays) {L : Sched n} (hne : L ≠ P.least) (T : ℕ) :
    P.contract3.value T id L < P.contract3.value T id P.least := by
  rw [P.value_eq3, P.value_eq3, least_val, P.br_gain, P.gain_zero, P.harm_zero]
  simp only [id, neg_zero, add_zero, mul_zero, zero_add]
  have hρ := P.ρ_pos
  by_cases hd : P.Deters L.1
  · have hbr : P.br L.1 = 0 := (P.br_eq_zero_iff L.2.1).2 hd
    rw [hbr, L.2.1, P.harm_zero, neg_zero, add_zero, mul_zero, zero_add]
    obtain ⟨i, hi⟩ : ∃ i, P.gain i < L.1 i := by
      by_contra hc
      push Not at hc
      exact hne (Subtype.ext (funext fun i => le_antisymm (hc i) (hd i)))
    have : ∑ i, P.ρ i * (-L.1 i + -P.harm i) < ∑ i, P.ρ i * (-P.gain i + -P.harm i) :=
      Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (by linarith [hd j]) (hρ j).le)
        ⟨i, mem_univ _, mul_lt_mul_of_pos_left (by linarith) (hρ i)⟩
    linarith
  · have hk : P.br L.1 ≠ 0 := fun h => hd ((P.br_eq_zero_iff L.2.1).1 h)
    have hD' := hD _ hk
    have h1 : ∑ i, P.ρ i * (-L.1 i + -P.harm i) ≤ ∑ i, P.ρ i * (-P.harm i) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by linarith [L.2.2 j]) (hρ j).le
    have h2 : ∑ i, P.ρ i * (-P.gain i + -P.harm i) = -(∑ i, P.ρ i * P.gain i) + ∑ i, P.ρ i * (-P.harm i) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h3 := L.2.2 (P.br L.1)
    have h4 := P.σ_pos
    nlinarith

/-- **The veil does not reject the least deterring schedule, with G3 (premise D).** -/
theorem least_justified3 (hD : P.DeterrencePays) : P.contract3.Justified P.least := by
  refine ⟨Set.mem_univ _, fun L _ => ?_⟩
  by_cases hne : L = P.least
  · subst hne
    exact superior_irrefl _
  · exact not_superior_of_lt chooser_id (.of_forall (P.util_lt3 hD hne))

/-- **The veil chooses the least sanction that deters, with G3 (premise D).** As `veil_chooses_least`, in a world of
three persons where bad actors are a minority. -/
theorem veil_chooses_least3 (hD : P.DeterrencePays) :
    BadMinority P.contract3 ∧ P.contract3.Justified P.least ∧
    (∀ L : Sched n, P.contract3.Justified L → P.Deters L.1 → L = P.least) ∧
    (∀ L : Sched n, L ≠ P.least → ∀ T, P.contract3.value T id L < P.contract3.value T id P.least) :=
  ⟨P.badMinority3, P.least_justified3 hD, fun _ h hL => P.eq_least_of_justified3 h hL,
    fun _ hne T => P.util_lt3 hD hne T⟩

/-- **The veil rejects uniform sanctions, with G3.** Every chooser. -/
theorem uniform_not_justified3 (hg : StrictMono P.gain) (hn : 2 ≤ n) {L : Sched n} {S : ℝ} (hS : 0 < S)
    (hu : Uniform 0 S L.1) : ¬ P.contract3.Justified L := by
  intro hJ
  set i1 : Fin (n + 1) := ⟨1, by omega⟩ with hi1
  have h10 : i1 ≠ 0 := fun h => by
    have := congrArg Fin.val h
    simp [i1] at this
  have hl0 : Fin.last n ≠ 0 := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  have h1l : i1 < Fin.last n := by
    rw [Fin.lt_def, Fin.val_last]
    show 1 < n
    omega
  by_cases hd : P.Deters L.1
  · refine P.not_justified_of_excess3 hd (fun he => ?_) hJ
    have e1 : L.1 i1 = P.gain i1 := by rw [he]; rfl
    rw [hu i1 h10] at e1
    have e2 := hd (Fin.last n)
    rw [hu _ hl0] at e2
    linarith [hg h1l]
  · obtain ⟨i, hi⟩ : ∃ i, L.1 i < P.gain i := by
      by_contra hc
      push Not at hc
      exact hd hc
    have hi0 : i ≠ 0 := fun h => by
      rw [h, L.2.1, P.gain_zero] at hi
      exact lt_irrefl _ hi
    have hSl : S < P.gain (Fin.last n) := by
      rw [hu i hi0] at hi
      exact lt_of_lt_of_le hi (hg.monotone (Fin.le_last i))
    have hbr : P.br L.1 = Fin.last n := by
      refine P.br_eq_of_forall_lt L.1 fun k hk => ?_
      rw [hu _ hl0]
      by_cases hk0 : k = 0
      · rw [hk0, L.2.1, P.gain_zero]
        linarith
      · rw [hu k hk0]
        have := hg (lt_of_le_of_ne (Fin.le_last k) hk)
        linarith
    apply hJ.efficient
    refine ⟨worstOnly S hS.le (by omega), Set.mem_univ _, fun s b => ?_, (0, some i1), 0, ?_⟩
    · show P.wel3 L.1 s b ≤ P.wel3 (worstOnly S hS.le (by omega)).1 s b
      rcases s with ⟨j, _ | k⟩
      · by_cases hb : b = j
        · simp only [wel3, offense3, hb, ite_true, Option.elim, hbr, hu _ hl0]
          simp only [worstOnly]
          split_ifs <;> linarith
        · by_cases hb' : b = j + 1
          · subst hb'
            simp only [wel3, offense3, Worlds.fin3_succ_ne j, ite_false, ite_true, Option.elim, hbr]
            exact neg_le_neg (P.harm_mono.monotone (Fin.le_last _))
          · simp only [wel3, hb, hb', ite_false, le_refl]
      · by_cases hb : b = j
        · simp only [wel3, offense3, hb, ite_true, Option.elim, id, worstOnly]
          by_cases hkl : k = Fin.last n
          · rw [ite_eq_left hkl, hkl, hu _ hl0]
          · rw [ite_eq_right hkl]
            linarith [L.2.2 k]
        · simp only [wel3, offense3, hb, ite_false]
          exact le_rfl
    · show P.wel3 L.1 (0, some i1) 0 < P.wel3 (worstOnly S hS.le (by omega)).1 (0, some i1) 0
      simp only [wel3, offense3, ite_true, Option.elim, id, worstOnly, ite_eq_right (ne_of_lt h1l), hu i1 h10]
      linarith

/-- **The veil rejects deterring sanctions above the harm, with G3**, when no bad actor gains more than the harm it
does. Every chooser. -/
theorem not_justified_of_above_harm3 (hgh : ∀ i, P.gain i ≤ P.harm i) {L : Sched n} (hL : P.Deters L.1)
    {i : Fin (n + 1)} (hi : P.harm i < L.1 i) : ¬ P.contract3.Justified L := by
  refine P.not_justified_of_excess3 hL fun he => ?_
  have : L.1 i = P.gain i := by rw [he]; rfl
  linarith [hgh i]

end Setting

/-- In the world without premise D, with three persons, no sanction at all is superior to the least deterring
schedule. -/
theorem exNoD_noSanction_superior3 : exNoD.contract3.Superior (noSanction 1) exNoD.least := by
  have key : ∀ T φ, exNoD.contract3.value T φ (noSanction 1) - exNoD.contract3.value T φ exNoD.least =
      3 * (φ 0 - φ (-1)) := by
    intro T φ
    rw [exNoD.value_eq3, exNoD.value_eq3, exNoD_br, Setting.least_val, exNoD.br_gain]
    simp [exNoD, noSanction, Fin.sum_univ_two]
    ring
  refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
  · have h1 := key T φ
    have h2 := hφ.1 (show (-1 : ℝ) ≤ 0 by norm_num)
    linarith
  · have h1 := key T id
    simp only [id] at h1
    linarith

/-- **Premise D is needed, with G3.** In a world of three persons where bad actors are a minority, all the axioms
hold but deterrence does not pay, no schedule that deters is justified. -/
theorem exNoD_no_deterrence3 : BadMinority exNoD.contract3 ∧
    ¬ exNoD.DeterrencePays ∧ ∀ L : Sched 1, exNoD.Deters L.1 → ¬ exNoD.contract3.Justified L := by
  refine ⟨exNoD.badMinority3, exNoD_not_D, fun L hL hJ => ?_⟩
  by_cases hne : L = exNoD.least
  · subst hne
    exact hJ.2 _ (Set.mem_univ _) exNoD_noSanction_superior3
  · exact exNoD.not_justified_of_excess3 hL hne hJ

/-- **Premise D is consistent with G3, and the derivation is not vacuous.** -/
theorem exD_veil3 :
    BadMinority exD.contract3 ∧ exD.contract3.Justified exD.least ∧
    (∀ L : Sched 2, exD.contract3.Justified L → exD.Deters L.1 → L = exD.least) ∧
    IncreasingInHarm exD.harm exD.least.1 ∧ MarginalDeterrence exD.harm exD.least.1 :=
  ⟨exD.badMinority3, (exD.veil_chooses_least3 exD_D).2.1, (exD.veil_chooses_least3 exD_D).2.2.1,
    exD.least_increasing exD_gain.1, exD.least_marginal exD_gain.1⟩

/-- **Whether to deter at all divides the choosers, with G3.** As `exD_split`, with three persons: the utilitarian
strictly prefers the least deterring schedule to `exDL`, the chooser `min · (-17/2)` strictly prefers `exDL`. -/
theorem exD_split3 :
    BadMinority exD.contract3 ∧ exD.DeterrencePays ∧ ¬ exD.Deters exDL.1 ∧
    (∀ T, exD.contract3.value T id exDL < exD.contract3.value T id exD.least) ∧
    (∀ T, exD.contract3.value T (fun x => min x (-17 / 2)) exD.least <
      exD.contract3.value T (fun x => min x (-17 / 2)) exDL) ∧
    ¬ exD.contract3.Superior exD.least exDL := by
  have hmin : ∀ T, exD.contract3.value T (fun x => min x (-17 / 2)) exD.least <
      exD.contract3.value T (fun x => min x (-17 / 2)) exDL := fun T => by
    rw [exD.value_eq3, exD.value_eq3, exDL_br, Setting.least_val, exD.br_gain]
    norm_num [exD, exDL, Fin.sum_univ_succ, min_def]
  refine ⟨exD.badMinority3, exD_D, fun h => ?_, fun T => exD.util_lt3 exD_D (fun h => ?_) T, hmin,
    not_superior_of_lt (chooser_min _) (.of_forall hmin)⟩
  · have := h 1
    norm_num [exD, exDL] at this
  · have := congrArg (fun L : Sched 2 => L.1 1) h
    norm_num [exD, exDL] at this

/-! ## Moved here from `Lex.SpecialPart` -/

/-- **Two grades** (Stigler 1970). For two acts, the second graver, a schedule gives
marginal deterrence exactly when it sanctions the graver act more. -/
theorem grade2_iff (eh L : Bool → ℝ) (hlt : eh false < eh true) :
    MarginalDeterrence eh L ↔ L false < L true := by
  rw [marginalDeterrence_iff]
  constructor
  · intro H
    exact H false true hlt
  · intro H a a' haa
    cases a <;> cases a'
    · exact absurd haa (lt_irrefl _)
    · exact H
    · exact absurd haa (not_lt.2 hlt.le)
    · exact absurd haa (lt_irrefl _)

end Lex.Proportionality
