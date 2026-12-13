/-
Lex.Animals: what animals with standing are owed beyond freedom from suffering. `Relieves` and its lemmas,
`reweigh`, `mass_pos`, the habitat lemmas (`Dependent`, `floor_protects_habitat`) and the quasi-option value are in
the core (`Contract.*`, `Lex.option_gt`, `Lex.option_value_iff`; `option_ge` is `Lex.qov_nonneg` read with the
arguments of `max` swapped), the model builder of section 10 is `Worlds.Animal3`; the old names remain as deprecated
aliases at the end of this file.

Articles 002.34, 004.31 (the animal part), 004.40, 005.43, 006.25, 006.30, 008.12 (part (c), the animal part) and
008.15, and the animal part of 004.01. Imports Lex.Lineages (for premise H), Lex.Torts,
Lex.Suffering, Lex.Freedom, Lex.MarketFailures and Lex.Environment.

The code's position on animals and suffering:
protection from suffering does not rank above the veil; it is step 1 of the cascade below the veil, placed
first, and a being's lower standing does not discount its suffering there. Animals hold positions behind the veil at
a lower standing than persons; which animals have standing, and how much, is a parameter of the code. Every result below
therefore holds for every positive weighting: the general theorems hold in every `Contract`, whatever its `chance`,
and every model is stated for every chance `α` of the dolphin with `0 < α < 1`.

**What is derived** (general axiom system unless a model is named; "every chooser" = every increasing concave φ).
1. Step 1 and animals (§1). `Relieves C l' l a`: a feasible law spares the animal `a` some of `l`'s suffering, leaves
   it better off ex ante, and gives no being as much expected suffering as `a` bears under `l`. Then `l` fails step 1
   (`Relieves.not_protectsExAnte`), is never admitted by the cascade when some justified law protects ex ante
   (`Relieves.not_mem_cascade`), nor by the whole order of decision (`Relieves.not_mem_order`). Gains in goods to
   others never enter. A sufficient condition: `Relieves.of_spare`. The step-0 verdict is blind to standing
   (`protectsExAnte_reweigh`, `relieves_reweigh`: reweighing every position leaves it unchanged); the veil's own
   verdict is not (model M2).
2. Not things (004.01; model M1). For every α, the "thing" law (a keeper may impose suffering on the animal for its own
   gain in goods) and the "being" law are both justified, the utilitarian strictly prefers the thing law, and the
   cascade admits the being law alone (`thing_model`). The veil alone does not make an animal more than a thing;
   step 1 does.
3. Life at its standing (§2, 002.34). Harm for no counted gain is rejected (`harm_without_gain_rejected`, every
   chooser): needless killing, killing for malice (`killing_for_malice_rejected`, premise H of Lex.Lineages), and any
   sanction on the animal itself. Killing for a gain is weighed at the animal's standing: when the gainers start no
   lower than the spared animal, the sparing law is superior exactly when the gain, weighted by the gainers' chances,
   is at most the loss of life weighted by the animal's chance (`killing_net`, `killing_weighed_at_standing`; every
   chooser, exact). Painless killing is not suffering: step 1 does not reach it. Model M2: the sparing law beats the
   killing law exactly when α ≥ 1/2 (`life_model`). Model M4: without the ordering (a subsistence hunt by the
   worst-off) the veil does not reject the hunt even when the standing-weighted loss exceeds the gain
   (`hunt_model`).
4. Habitat (§3, 002.34, 006.25(b,c), 008.12(c)). Under the sustainability floor (cascade step 5), the environment of
   the place where an animal lives cannot fall below what its goods need (`floor_habitat`, `floor_habitat_level`); if
   beings depending on it live there in every generation, never in any generation (`floor_protects_habitat`), and every
   law the cascade admits keeps it so when the floor can be met (`cascade_protects_habitat`). Read with any being with
   standing that depends on a habitat, the same theorems protect the habitats of species without standing. The
   premise is consistent in Lex.Environment's animal world (`habitat_consistent`) and, with G3, in M7
   (`habitat_model`).
5. Trustees and damages (§4, 004.31(b)). Damages that leave the animal's suffering unrelieved (paid to the keeper)
   fail step 1 against the same damages paid for its relief (`damages_to_keeper_fail_step0`). Higher damages never
   raise the expected harm the injurer chooses (`care_mono_damages`), so damages discounted by the animal's standing
   fail step 1 against undiscounted damages wherever they lead to strictly more expected suffering.
6. Keepers (§5, 004.40). Under negligence the keeper keeps at least as many animals as is efficient, strictly more
   where activity matters (`keeper_negligence_excess`, `keeper_negligence_strict`, from Lex.Torts); under strict
   liability its payoff is the social surplus (`keeper_strict_efficient`). The animal is never liable: a sanction on a
   being whose conduct it cannot change is rejected (`animal_sanction_rejected`, every chooser). The keeper is the
   animal's guardian: the freedom clause for a being that cannot judge its own good is the veil's own verdict
   (`keeper_guardian`, from Lex.Freedom).
7. Cruelty offences (§6, 005.43). A law permitting cruelty is rejected by the veil where the cruel gain is malice
   (`cruelty_permit_rejected`, every chooser), and at step 1 whatever the gain (`cruelty_fails_step0`). Damages
   claimed with chance `p` deter a gain `m` exactly when `m ≤ p D`; with nobody able to sue they deter nothing; the
   least deterring sanction is `m / p`, above the harm when the cruel gain exceeds the expected damages
   (`cruelty_sanction`). For animals WITHOUT standing a ban whose only benefit is others' disapproval is not superior
   (`ban_not_superior_of_disapproval`, every chooser; disapproval is not counted).
8. Biodiversity (§7, 006.25(a)). The quasi-option value of keeping a species while its value is learned is never
   negative (`option_ge`) and is positive when the value may lie on either side of the gain from destroying it
   (`option_gt`); waiting beats irreversible destruction exactly when the expected excess value exceeds the cost of
   waiting (`option_value_iff`), and comparing means can destroy what is worth keeping (`option_reverses_naive`). With
   a budget, funding follows Weitzman's ranking (1998): moving funds to a project with a higher ratio of
   (distinctiveness + utility) × survival gain to cost raises the worth (`weitzman_exchange`), so an optimum funds a
   project only when every project of a higher ratio is fully funded (`weitzman_ranking`; utilitarian, linear).
9. Production and research (§8, 006.30). Suffering imposed for gains in goods fails step 1 (§1; model M1 read as
   intensive farming). Harms that are not suffering (a painless death, a lost habitat) are priced: the charge that
   aligns the producer with the utilitarian veil is the loss weighted by the ratio of standings (`standing_charge`,
   with Lex.MarketFailures' `pigou_charge`). Research (model M3, every α): step 1 keeps exactly the refined method
   (the 3Rs) when the research spares human suffering at least equal to what the refined method imposes, and exactly
   no research otherwise, though the crude method is justified by the veil (`research_model_worth`,
   `research_model_not_worth`).
10. Migratory species and wildlife trade (§9, 008.15). A level that does not reach every being a task affects is not
    able to handle it (`not_able_of_unreached`); for a species ranging over two polities neither alone is able
    (`migratory_neither`), and a subsidiary law assigns its protection to a level reaching the whole range
    (`subsidiary_reaches_range`, `subsidiaryCapable_reaches_range`). A range polity acting alone protects only if its
    own share of the benefit covers the cost (`range_state_underprotects`). Trade that imposes suffering in capture or
    transport fails step 1 (§1).
11. Models (§10). Three individuals and a dolphin; one bad individual per state, so bad actors are a minority (G3,
    `badMinority`, `models_badMinority`); the dolphin's chance any `α ∈ (0, 1)`. Every axiom of `Lex.Axioms` holds.
    M1 (thing, or intensive farming), M2 (life), M3 (research, two cases), M4 (subsistence hunt), M5 (veterinary
    care), M6 (subsistence), M7 (habitat).

**Premises introduced, each consistent and needed.**
- `Relieves` (a description of the alternative law, not a world fact). Consistent: M1, M3. Its clauses are needed:
  `better` (M5, `vet_model`: suffering imposed for the animal's own greater good passes step 1, as a guardian's
  treatment should) and `below` (M6, `subsistence_model`: suffering imposed to spare a person at least equal
  suffering passes step 1, P5's qualified form).
- The ordering in `killing_weighed_at_standing` (the gainers start no lower than the spared animal). Consistent: M2.
  Needed: M4 (`hunt_model`).
- Habitat dependence (`Dependent`). Consistent: Lex.Environment's animal world and M7. Needed in the sense that the
  floor speaks only of welfare, and only this premise ties welfare to the environment.
- No deterrence of the animal (`animal_sanction_rejected`: the sanction changes no other being's welfare). Its
  instances are Pareto comparisons; consistent in every model.
- Clean models (option value, the Ark, care, activity, charges): hypotheses on real functions, stated inline.

**Not derivable, and the suggested rank.**
- A ban on painless killing of an animal with standing for a gain above its standing-weighted loss: the veil
  justifies the killing (M2 with α < 1/2) and step 1 does not reach it. Suggested rank: no new rule; the veil's
  weighing at standing stands, and the code's parameter (how much standing) decides it.
- Cruelty to animals without standing, where the only harm is others' disapproval
  (`ban_not_superior_of_disapproval`). Suggested remedy: the code's parameter (extend standing to every sentient animal),
  not counting disapproval, which is excluded.
- Extinction as a loss to a species' later generations needs variable populations (Lex.Population); here
  irreversibility enters through the option value and the floor.
- Weitzman's ranking and the exact size of a charge are utilitarian results (linear valuation).

**Choices made**.
- D1. Step 1 is lexical over goods: suffering imposed on an animal with standing for others' gains in goods is
  removed by the cascade wherever a justified law protects ex ante; it is not charged.
- D2. Harms to animals that are not suffering (painless death, habitat) are weighed by the veil at the animal's
  standing; where priced, the charge is the loss times the ratio of standings.
- D3. Research only under P5's qualified form, by the method of least suffering (the 3Rs).
- D4. Damages for harm to an animal with standing go to its trustee for its relief, undiscounted by standing for
  suffering; on its death, to a fund for animals of its kind (DEFAULT).
- D5. The keeper is strictly liable for every animal kept, and is its guardian; the animal is never liable.
- D6. Cruelty to animals with standing is an offence (trustees may complain); for animals without standing only real
  effects on beings with standing ground an offence, and extending standing is left to the code's parameter.
- D7. Biodiversity: option value in the cost-benefit test; Weitzman's ranking for budgets; the floor for habitats.
- D8. Migratory species: protection at the level reaching the whole range (a treaty among range polities).
-/
import Lex.Lineages
import Lex.Torts
import Lex.Suffering
import Lex.Freedom
import Lex.MarketFailures
import Lex.Environment

open Finset Filter

namespace Lex.Animals

open Contract (Relieves reweigh protectsExAnte_reweigh relieves_reweigh mass_pos floor_habitat floor_habitat_level
  Dependent floor_protects_habitat HarmInBadHands)

/-! ## 1. Step 1 and animals: relief from suffering, blind to standing (002.34, 004.01) -/

section StepZero

variable {W : World} {C : Contract W}

/-- **A sufficient condition for relief.** If a feasible law gives the animal the same goods in every state, never
more suffering and in some state less, and imposes no suffering on any other being, it relieves the animal. -/
theorem Relieves.of_spare {l l' : C.Law} {a : W.Being} (hf : l' ∈ C.feasible)
    (hgoods : ∀ s, Suffering.goods C l' s a = Suffering.goods C l s a)
    (hle : ∀ s, C.suffering l' s a ≤ C.suffering l s a) (hlt : ∃ s, C.suffering l' s a < C.suffering l s a)
    (hothers : ∀ s b, b ≠ a → C.suffering l' s b = 0) : Relieves C l' l a := by
  obtain ⟨s₀, hs₀⟩ := hlt
  have hexp : Contract.expSuffering C l' a < Contract.expSuffering C l a :=
    Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hle s) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left hs₀ (C.prob_pos s₀)⟩
  refine ⟨hf, ⟨s₀, hs₀⟩, ?_, fun b => ?_⟩
  · unfold Contract.expWelfare
    refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
    · rw [Suffering.welfare_eq_goods, Suffering.welfare_eq_goods, hgoods s]
      linarith [hle s]
    · rw [Suffering.welfare_eq_goods, Suffering.welfare_eq_goods, hgoods s₀]
      linarith
  · by_cases hb : b = a
    · rw [hb]; exact hexp
    · have h0 : Contract.expSuffering C l' b = 0 := by
        unfold Contract.expSuffering
        exact Finset.sum_eq_zero fun s _ => by rw [hothers s b hb, mul_zero]
      rw [h0]
      exact lt_of_le_of_lt (Finset.sum_nonneg fun s _ =>
        mul_nonneg (C.prob_pos s).le (C.suffering_nonneg l' s a)) hexp

end StepZero

/-! ## 2. Life at its standing; harm for no counted gain (002.34, 002.12 at standing) -/

section Life

variable {W : World} {C : Contract W}

/-- **Harm for no counted gain is rejected (every chooser, every weighting).** If a feasible law leaves the being `a`
never worse off and in some state better off than `l`, and no other being is better off under `l`, then `l` is not
justified. Readings: needless killing of an animal with standing (nobody gains what the veil counts); a sanction on an
animal, which changes no one's conduct (§6); a law that lets an animal be harmed for a gain that is malice. -/
theorem harm_without_gain_rejected {l l' : C.Law} {a : W.Being} (hl' : l' ∈ C.feasible)
    (hothers : ∀ s b, b ≠ a → C.welfare l s b ≤ C.welfare l' s b)
    (ha : ∀ s, C.welfare l s a ≤ C.welfare l' s a) (hlt : ∃ s, C.welfare l s a < C.welfare l' s a) :
    ¬ C.Justified l := by
  refine Contract.not_justified_of_better hl' (fun s b => ?_) ?_
  · by_cases hb : b = a
    · rw [hb]; exact ha s
    · exact hothers s b hb
  · obtain ⟨s, hs⟩ := hlt
    exact ⟨s, a, hs⟩

/-- **Killing for malice is rejected (every chooser).** Under Lex.Lineages' premise H (the killer, when bad, harms the
animal, and nothing the veil counts is gained by it), the law that permits the killing is not justified. -/
theorem killing_for_malice_rejected {lK lS : C.Law} {k a : W.Being} (h : HarmInBadHands C lK lS k a)
    (hS : lS ∈ C.feasible) : ¬ C.Justified lK :=
  h.not_justified hS

/-- **What a killing is worth behind the veil.** The killing law `lK` gives each being of the group `G` a gain `g` and
takes `D` from the animal `a` (its life, on the common scale of welfare: the cross-kind premise), and changes nothing
else. Over every long enough horizon its veil-weighted net gain over the sparing law `lS` is the mass of the states
times `g` times `G`'s total chance less `D` times `a`'s chance: the animal's life counts at its standing. -/
theorem killing_net {lK lS : C.Law} {a : W.Being} {G : Finset W.Being} (haG : a ∉ G) {g D : ℝ}
    (hgain : ∀ s b, b ∈ G → C.welfare lK s b = C.welfare lS s b + g)
    (hloss : ∀ s, C.welfare lK s a = C.welfare lS s a - D)
    (hrest : ∀ s b, b ∉ G → b ≠ a → C.welfare lK s b = C.welfare lS s b) :
    ∀ᶠ T in atTop, Contract.netGain C lK lS T =
      Contract.mass C * (g * ∑ b ∈ G, C.chance b - D * C.chance a) := by
  classical
  refine (Contract.eventually_value_sub (C := C) (l := lK) (l' := lS) (insert a G)
    (fun s b hb => ?_) id).mono fun T hT => ?_
  · rw [Finset.mem_insert, not_or] at hb
    exact hrest s b hb.2 hb.1
  · rw [← Contract.value_id_sub, hT, Contract.delta]
    unfold Contract.mass
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_insert haG, hloss s]
    have e : ∀ b ∈ G, C.prob s * C.chance b * (id (C.welfare lK s b) - id (C.welfare lS s b)) =
        C.prob s * g * C.chance b := by
      intro b hb
      rw [hgain s b hb]
      simp only [id]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    simp only [id]
    ring

/-- **Life at its standing (every chooser, exact).** Let the killing law give each being of `G` a gain `g ≥ 0` and take
`D > 0` from the animal `a`, and let the gainers start, under the sparing law, no lower than some level `m` at or above
which the spared animal does not rise (the move is regressive). Then the sparing law is superior to the killing law
exactly when `g` times the gainers' total chance is at most `D` times the animal's chance. "⇐" holds for every
chooser (with `min (·, m)` strict), "⇒" is the utilitarian's. The animal's life is weighed at its standing, through
the cross-kind premise that puts `D` and `g` on one scale. -/
theorem killing_weighed_at_standing [Nonempty C.State] {lK lS : C.Law} {a : W.Being} {G : Finset W.Being}
    (haG : a ∉ G) {g D m : ℝ} (hg : 0 ≤ g) (hD : 0 < D)
    (hgain : ∀ s b, b ∈ G → C.welfare lK s b = C.welfare lS s b + g)
    (hloss : ∀ s, C.welfare lK s a = C.welfare lS s a - D)
    (hrest : ∀ s b, b ∉ G → b ≠ a → C.welfare lK s b = C.welfare lS s b)
    (hmg : ∀ s b, b ∈ G → m ≤ C.welfare lS s b) (hma : ∀ s, C.welfare lS s a ≤ m) :
    C.Superior lS lK ↔ g * ∑ b ∈ G, C.chance b ≤ D * C.chance a := by
  have hR : Contract.Regressive C lK lS m := by
    intro s b
    by_cases hba : b = a
    · subst hba
      rw [hloss s]
      exact ⟨fun h => absurd h (by linarith), fun _ => hma s⟩
    · by_cases hbG : b ∈ G
      · rw [hgain s b hbG]
        exact ⟨fun _ => hmg s b hbG, fun h => absurd h (by linarith)⟩
      · rw [hrest s b hbG hba]
        exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  have hl : ∃ s b, C.welfare lK s b < C.welfare lS s b :=
    ⟨Classical.arbitrary _, a, by rw [hloss]; linarith⟩
  rw [Contract.superior_iff_of_regressive hR hl]
  have hev := killing_net haG hgain hloss hrest
  have hM := mass_pos (C := C)
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and hev).exists
    rw [h2] at h1
    by_contra hc
    have : 0 < Contract.mass C * (g * ∑ b ∈ G, C.chance b - D * C.chance a) := mul_pos hM (by linarith)
    linarith
  · intro h
    refine hev.mono fun T hT => ?_
    rw [hT]
    exact mul_nonpos_of_nonneg_of_nonpos hM.le (by linarith)

end Life

/-! ## 3. Habitat: the environment of the animal's place (002.34, 006.25(b,c), 008.12(c)) -/

section Habitat

variable {W : World} {C : Contract W}

/-- **The cascade protects the habitat.** If some law left by step 4 meets the floor `t`, every law the cascade admits
keeps the habitat of the beings depending on it at `e₀` or above, in every generation. -/
theorem cascade_protects_habitat {I : Institutions C} {t e₀ : ℝ}
    (hfl : ∃ l ∈ Contract.cascadeRights C I, Contract.Floor C t l) {l : C.Law} (hl : l ∈ Contract.Cascade C I t)
    {p : Place} {h : ℝ → ℝ} {P : W.Being → Prop} (hD : Dependent C l p h P) (hlow : ∀ e, e < e₀ → h e < t)
    (s : C.State) (n : ℕ) : e₀ ≤ C.env l s p n :=
  floor_protects_habitat (Contract.cascade_floor hfl hl) hD hlow s n

open Environment in
/-- **The habitat premise is consistent, with the floor, in every generation.** In Lex.Environment's world of persons
and dolphins (a dolphin of lower standing in every generation), the dolphins depend on Earth's environment under the
sustaining law, that law meets the floor 2, and the floor keeps Earth's environment at 2 or above in every generation
and state. -/
theorem habitat_consistent :
    Dependent animalC true .earth id (fun b => animalWorld.kind b = .animal) ∧
      Contract.Floor animalC 2 true ∧ ∀ s n, (2 : ℝ) ≤ animalC.env true s .earth n := by
  have hD : Dependent animalC true .earth id (fun b => animalWorld.kind b = .animal) := by
    intro n
    refine ⟨(n, true), rfl, rfl, rfl, fun s => ?_⟩
    show shareA true (n, true) + animalC.env true s .earth n ≤ animalC.env true s .earth n
    simp [shareA]
  exact ⟨hD, animal_floor, fun s n => floor_protects_habitat animal_floor hD (fun e he => he) s n⟩

end Habitat

/-! ## 4. Trustees and damages (004.31(b)) -/

section Damages

variable {W : World} {C : Contract W}

/-- **Damages for the animal's relief, not the keeper's purse (every weighting).** `lK` pays the damages for harm to
the animal `a` to its keeper and leaves `a`'s suffering unrelieved; `lC` pays the same damages to its trustee for its
relief: `a`'s goods are the same, its suffering lower in some state and never higher, and nobody else suffers. Then
`lK` fails step 1 (and, when some justified law protects ex ante, the cascade never admits it). -/
theorem damages_to_keeper_fail_step0 {lK lC : C.Law} {a : W.Being} (ha : W.kind a = .animal)
    (hf : lC ∈ C.feasible) (hgoods : ∀ s, Suffering.goods C lC s a = Suffering.goods C lK s a)
    (hle : ∀ s, C.suffering lC s a ≤ C.suffering lK s a) (hlt : ∃ s, C.suffering lC s a < C.suffering lK s a)
    (hothers : ∀ s b, b ≠ a → C.suffering lC s b = 0) : ¬ Contract.ProtectsExAnte C lK :=
  (Relieves.of_spare hf hgoods hle hlt hothers).not_protectsExAnte ha

/-- **Higher damages never raise the risk the injurer chooses (clean model).** An injurer choosing care `x` at cost
`c x` against a chance of harm `π x`, paying damages `D` per harm, minimizes `c x + π x D`. If `x` is its choice under
damages `D` and `x'` under larger damages `D'`, then `π x' ≤ π x`. So damages at the animal's full loss leave no more
expected harm than damages discounted by its standing; where the difference is strict and the injurer's extra care
costs only goods, the discounted law fails step 1 (`Relieves`). -/
theorem care_mono_damages {X : Type*} {c π : X → ℝ} {D D' : ℝ} {x x' : X} (hDD : D < D')
    (hx : ∀ y, c x + π x * D ≤ c y + π y * D) (hx' : ∀ y, c x' + π x' * D' ≤ c y + π y * D') :
    π x' ≤ π x := by
  have h1 := hx x'
  have h2 := hx' x
  by_contra hc
  push Not at hc
  nlinarith

end Damages

/-! ## 5. Keepers (004.40) -/

section Keepers

variable {W : World} {C : Contract W}

/-- **Under negligence the keeper keeps too many animals (clean model, Lex.Torts).** If the keeper pays due care `a`
per animal kept but not the residual expected harm, while the efficient number weighs the full cost `b > a`, the number
it keeps, `sN`, is at least the efficient number `sE`. -/
theorem keeper_negligence_excess {u : ℝ → ℝ} {S : Set ℝ} {a b sN sE : ℝ} (hab : a < b) (hsN : sN ∈ S)
    (hsE : sE ∈ S) (hN : ∀ s ∈ S, u s - s * a ≤ u sN - sN * a) (hE : ∀ s ∈ S, u s - s * b ≤ u sE - sE * b) :
    sE ≤ sN :=
  Torts.activity_excess hab hsN hsE hN hE

/-- **Strictly too many, with a loss (clean model, Lex.Torts).** With a differentiable benefit and a positive efficient
number, the keeper under negligence keeps strictly more animals than is efficient, and welfare is strictly lower. -/
theorem keeper_negligence_strict {u : ℝ → ℝ} {a b sN sE uN uE : ℝ} (hab : a < b) (hsE : 0 < sE) (hsN : 0 ≤ sN)
    (huE : HasDerivAt u uE sE) (huN : HasDerivAt u uN sN)
    (hN : ∀ s, 0 ≤ s → u s - s * a ≤ u sN - sN * a) (hE : ∀ s, 0 ≤ s → u s - s * b ≤ u sE - sE * b) :
    sE < sN ∧ u sN - sN * b < u sE - sE * b :=
  Torts.activity_strict hab hsE hsN huE huN hN hE

/-- **Under strict liability the keeper's payoff is the social surplus (clean model, Lex.Torts).** A keeper of `s`
animals with care `x` per animal, paying for its care and for every harm, chooses exactly the efficient number and
care: the keeper controls the activity level (V55's condition). -/
theorem keeper_strict_efficient {X : Type*} {u : ℝ → ℝ} {c π : X → ℝ} {h : ℝ} {S : Set ℝ} {s : ℝ} {x : X} :
    (∀ s' ∈ S, ∀ x', u s' - s' * (c x' + π x' * h) ≤ u s - s * (c x + π x * h)) ↔
      ∀ s' ∈ S, ∀ x', u s' - s' * Torts.socialCost c π h x' ≤ u s - s * Torts.socialCost c π h x :=
  Torts.strict_activity_iff

/-- **The animal is never liable (every chooser, every weighting).** A sanction on an animal changes no being's
conduct (the animal is not a party and cannot know the law, W4), so every other being fares the same with or without
it; if the animal is never better off and in some state worse off under it, the law with the sanction is not
justified. -/
theorem animal_sanction_rejected {lS l : C.Law} {a : W.Being} (hl : l ∈ C.feasible)
    (hothers : ∀ s b, b ≠ a → C.welfare lS s b = C.welfare l s b)
    (hle : ∀ s, C.welfare lS s a ≤ C.welfare l s a) (hlt : ∃ s, C.welfare lS s a < C.welfare l s a) :
    ¬ C.Justified lS :=
  harm_without_gain_rejected hl (fun s b hb => (hothers s b hb).le) hle hlt

/-- **The keeper is the animal's guardian (every chooser; Lex.Freedom).** For a being that cannot judge its own good in
any state (an animal), the restated freedom clause is the veil's own verdict on lifting any curtailment: every
justified law meets it. The keeper decides for the animal by the animal's good as the veil weighs it, not by its own
lights. -/
theorem keeper_guardian (I : Institutions C) {l : C.Law} (h : C.Justified l) {a : W.Being} {x : W.Liberty}
    (ha : ∀ s, ¬ I.competent s a) (hf : I.lift l a x ∈ C.feasible) :
    ¬ Contract.SuperiorP C (Contract.judged C I.competent l (I.lift l a x) a) (C.welfare l) :=
  Freedom.guardianship h ha hf

end Keepers

/-! ## 6. Cruelty offences (005.43) -/

section Cruelty

variable {W : World} {C : Contract W}

/-- **A permit for cruelty driven by malice is rejected (every chooser).** Under premise H (the cruel actor, when bad,
harms the animal, and gains only malice, which the veil does not count), the law that permits the cruelty is not
justified. -/
theorem cruelty_permit_rejected {lP lB : C.Law} {k a : W.Being} (h : HarmInBadHands C lP lB k a)
    (hB : lB ∈ C.feasible) : ¬ C.Justified lP :=
  h.not_justified hB

/-- **A permit for cruelty fails step 1, whatever the gain (every weighting).** If a feasible law relieves the animal
of the suffering a law permits, the permitting law does not protect ex ante: gains in goods, or pleasure in cruelty,
never justify suffering at step 0. -/
theorem cruelty_fails_step0 {lP lB : C.Law} {a : W.Being} (ha : W.kind a = .animal) (h : Relieves C lB lP a) :
    ¬ Contract.ProtectsExAnte C lP :=
  h.not_protectsExAnte ha

/-- **Why cruelty is an offence and not only a tort (clean model; Shavell's boundary, Lex.CriminalGeneral).** A cruel
act brings its actor `m > 0`. Damages `D` are claimed with chance `p` (by the animal's trustee: the animal cannot sue).
(a) Damages deter exactly when `m ≤ p D`. (b) With nobody able to sue (`p = 0`) they deter nothing. (c) A sanction `S`
imposed with chance `p > 0` deters exactly when `S ≥ m / p`; where the cruel gain exceeds the expected damages
`p h`, the least deterring sanction `m / p` exceeds the harm `h` itself. -/
theorem cruelty_sanction {m p D h : ℝ} (hm : 0 < m) :
    (0 ≤ p * D - m ↔ m ≤ p * D) ∧ (p = 0 → p * D - m < 0) ∧
      (0 < p → ∀ S, (m ≤ p * S ↔ m / p ≤ S)) ∧ (0 < p → p * h < m → h < m / p) := by
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, fun hp => by rw [hp]; linarith, fun hp S => ?_,
    fun hp hph => ?_⟩
  · rw [div_le_iff₀ hp]; constructor <;> intro h <;> linarith
  · rw [lt_div_iff₀ hp]; linarith

/-- **For animals without standing, disapproval grounds no ban (every chooser; disapproval is not counted).** An animal without
standing holds no position. If banning a being's conduct towards it (`lB` against the permit `lP`) spares every other
being only disapproval, and the actor is no worse off under the permit, the ban is not superior to the permit. A ban
then rests only on real effects on beings with standing, or on extending standing. -/
theorem ban_not_superior_of_disapproval (D : Disapproval C) {lB lP : C.Law} {k : W.Being}
    (hOnly : D.Only lB lP k) (hk : ∀ s, C.welfare lB s k ≤ C.welfare lP s k) : ¬ C.Superior lB lP := by
  refine Contract.not_superior_of_le fun s b => ?_
  by_cases hb : b = k
  · rw [hb]; exact hk s
  · exact D.welfare_le_of_only hOnly s b hb

end Cruelty

/-! ## 7. Biodiversity: option value and the Noah's Ark problem (006.25(a)) -/

section Option

variable {σ : Type*} {S : Finset σ} {π : σ → ℝ}

/-- **The quasi-option value is never negative (Arrow–Fisher; Henry).** Keeping a species while its value `X` is
learned, and destroying it later only if the gain `d` from destruction is larger, is worth `E max(X, d)`; deciding now
is worth `max(E X, d)` at best. The first is never smaller (`Lex.qov_nonneg`, the one quasi-option value). -/
theorem option_ge (hπ : ∀ s ∈ S, 0 ≤ π s) (hm : ∑ s ∈ S, π s = 1) (X : σ → ℝ) (d : ℝ) :
    max (∑ s ∈ S, π s * X s) d ≤ ∑ s ∈ S, π s * max (X s) d := by
  have h := Lex.qov_nonneg hπ hm d X
  rw [max_comm] at h
  calc max (∑ s ∈ S, π s * X s) d ≤ ∑ s ∈ S, π s * max d (X s) := h
    _ = ∑ s ∈ S, π s * max (X s) d := by simp_rw [max_comm d]

/-- **The naive rule can destroy what is worth keeping (a worked case).** A species worth 0 or 3 with equal chances,
against a gain of 2 from destroying it now: its expected value 3/2 is below 2, so comparing means destroys it, yet
keeping it while learning is worth 5/2 > 2, and any waiting cost below 1/2 keeps it. -/
theorem option_reverses_naive :
    (∑ s : Bool, (1 / 2 : ℝ) * (if s then 3 else 0)) < 2 ∧
      (2 : ℝ) < ∑ s : Bool, (1 / 2 : ℝ) * max (if s then 3 else 0) 2 ∧
      ∑ s : Bool, (1 / 2 : ℝ) * max ((if s then (3 : ℝ) else 0) - 2) 0 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num

end Option

section Ark

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expected worth of a funding plan `x` (a share `x i ∈ [0, 1]` of each project funded): `V i` is project `i`'s
worth if fully funded, Weitzman's (distinctiveness + direct utility) × gain in survival chance. -/
def arkValue (V x : ι → ℝ) : ℝ := ∑ i, V i * x i

/-- The cost of a funding plan: `K i > 0` is project `i`'s full cost. -/
def arkCost (K x : ι → ℝ) : ℝ := ∑ i, K i * x i

/-- A funding plan is feasible when every share is in `[0, 1]` and the cost is within the budget `B`. -/
def ArkFeasible (K : ι → ℝ) (B : ℝ) (x : ι → ℝ) : Prop := (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ arkCost K x ≤ B

/-- **Weitzman's exchange (the Noah's Ark problem, 1998).** If project `i` has a higher ratio of worth to cost than
project `j`, `i` is not fully funded and `j` is funded at all, moving funds from `j` to `i` keeps the cost and raises
the worth: some feasible plan is worth strictly more. -/
theorem weitzman_exchange {V K : ι → ℝ} {B : ℝ} (hK : ∀ i, 0 < K i) {x : ι → ℝ} (hx : ArkFeasible K B x)
    {i j : ι} (hr : V j / K j < V i / K i) (hi : x i < 1) (hj : 0 < x j) :
    ∃ x', ArkFeasible K B x' ∧ arkValue V x < arkValue V x' := by
  have hij : i ≠ j := fun h => by rw [h] at hr; exact lt_irrefl _ hr
  set ε := min ((1 - x i) * K i) (x j * K j) with hε
  have hε0 : 0 < ε := lt_min (mul_pos (by linarith) (hK i)) (mul_pos hj (hK j))
  have hεi : ε / K i ≤ 1 - x i := by
    rw [div_le_iff₀ (hK i)]; exact min_le_left _ _
  have hεj : ε / K j ≤ x j := by
    rw [div_le_iff₀ (hK j)]; exact min_le_right _ _
  have hai : 0 ≤ ε / K i := (div_pos hε0 (hK i)).le
  have haj : 0 ≤ ε / K j := (div_pos hε0 (hK j)).le
  let x' : ι → ℝ := fun k => x k + (if k = i then ε / K i else 0) - (if k = j then ε / K j else 0)
  have hsum : ∀ F : ι → ℝ, ∑ k, F k * x' k = ∑ k, F k * x k + F i * (ε / K i) - F j * (ε / K j) := by
    intro F
    simp only [x', mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨x', ⟨fun k => ?_, ?_⟩, ?_⟩
  · have hb := hx.1 k
    by_cases hki : k = i
    · rw [hki]
      have e : x' i = x i + ε / K i := by simp [x', hij]
      have hb' := hx.1 i
      rw [e]
      constructor <;> linarith
    · by_cases hkj : k = j
      · rw [hkj]
        have e : x' j = x j - ε / K j := by simp [x', Ne.symm hij]
        have hb' := hx.1 j
        rw [e]
        constructor <;> linarith
      · have e : x' k = x k := by simp [x', hki, hkj]
        rw [e]
        exact hb
  · unfold arkCost
    rw [hsum K]
    have e1 : K i * (ε / K i) = ε := by rw [mul_comm]; exact div_mul_cancel₀ ε (hK i).ne'
    have e2 : K j * (ε / K j) = ε := by rw [mul_comm]; exact div_mul_cancel₀ ε (hK j).ne'
    rw [e1, e2]
    linarith [hx.2, show arkCost K x = ∑ k, K k * x k from rfl]
  · unfold arkValue
    rw [hsum V]
    have e : V i * (ε / K i) - V j * (ε / K j) = ε * (V i / K i - V j / K j) := by ring
    have : 0 < ε * (V i / K i - V j / K j) := mul_pos hε0 (by linarith)
    linarith

/-- **Weitzman's ranking.** In a plan of the greatest worth within the budget, whenever project `i` has a higher ratio
of worth to cost than project `j`, either `i` is fully funded or `j` gets nothing: projects are funded in the order of
(distinctiveness + utility) × survival gain ÷ cost. (Utilitarian: the worth is linear in the survival chances.) -/
theorem weitzman_ranking {V K : ι → ℝ} {B : ℝ} (hK : ∀ i, 0 < K i) {x : ι → ℝ} (hx : ArkFeasible K B x)
    (hopt : ∀ x', ArkFeasible K B x' → arkValue V x' ≤ arkValue V x) {i j : ι} (hr : V j / K j < V i / K i) :
    x i = 1 ∨ x j = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨x', hx', hlt⟩ := weitzman_exchange hK hx hr (lt_of_le_of_ne (hx.1 i).2 hc.1)
    (lt_of_le_of_ne (hx.1 j).1 (Ne.symm hc.2))
  exact absurd (hopt x' hx') (not_le.2 hlt)

end Ark

/-! ## 8. Production and research: charges for harms that are not suffering (006.30(a,b)) -/

section Charge

/-- **The charge at the animal's standing (utilitarian).** A producer at level `q` earns `π q` (concave,
differentiable at `qs`) and takes from an animal a loss `L` per unit that is not suffering (a painless death, a lost
habitat). The utilitarian veil weighs the producer at chance `cP > 0` and the animal at `cA`; let `qs` be the level the
veil prefers. Then a charge per unit equal to the loss weighted by the ratio of standings, `cA / cP · L`, makes `qs` the
producer's own best level (Lex.MarketFailures' `pigou_charge`). Suffering is not priced so: it is judged at step 0. -/
theorem standing_charge {π : ℝ → ℝ} {qs cP cA L : ℝ} (hcP : 0 < cP) (hc : ConcaveOn ℝ Set.univ π)
    (hπ : DifferentiableAt ℝ π qs) (hs : ∀ q, cP * π q - cA * L * q ≤ cP * π qs - cA * L * qs) :
    ∀ q, π q - cA / cP * L * q ≤ π qs - cA / cP * L * qs := by
  have hH : DifferentiableAt ℝ (fun q : ℝ => cA / cP * L * q) qs :=
    (differentiableAt_id).const_mul _
  have hs' : ∀ q, π q - (fun q : ℝ => cA / cP * L * q) q ≤ π qs - (fun q : ℝ => cA / cP * L * q) qs := by
    intro q
    have h1 := hs q
    have e1 : cP * π q - cA * L * q = cP * (π q - cA / cP * L * q) := by field_simp
    have e2 : cP * π qs - cA * L * qs = cP * (π qs - cA / cP * L * qs) := by field_simp
    rw [e1, e2] at h1
    exact le_of_mul_le_mul_left h1 hcP
  have key := MarketFailures.pigou_charge hc hπ hH hs'
  have hd : deriv (fun q : ℝ => cA / cP * L * q) qs = cA / cP * L := by
    rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  intro q
  have := key q
  rw [hd] at this
  exact this

end Charge

/-! ## 9. Migratory species and the level that reaches them (008.15) -/

section Migratory

variable {W : World} {C : Contract W}

/-- **A level that does not reach a being a task affects is not able to handle it (L1).** -/
theorem not_able_of_unreached {j : C.Level} {t : C.Task} {b : W.Being} (hb : b ∈ C.affected t)
    (hj : b ∉ C.scope j) : ¬ C.able j t :=
  fun h => hj (C.able_scope j t h hb)

/-- **A migratory species: neither range polity alone is able.** If protecting the species affects a being outside
the first polity's reach and a being outside the second's (the animals, and those who act on them, in each part of
the range), neither polity is able to handle the task alone. -/
theorem migratory_neither {j₁ j₂ : C.Level} {t : C.Task} {b₁ b₂ : W.Being} (h1 : b₁ ∈ C.affected t)
    (h2 : b₂ ∈ C.affected t) (h1' : b₁ ∉ C.scope j₂) (h2' : b₂ ∉ C.scope j₁) : ¬ C.able j₁ t ∧ ¬ C.able j₂ t :=
  ⟨not_able_of_unreached h2 h2', not_able_of_unreached h1 h1'⟩

/-- **Subsidiarity assigns the protection to a level reaching the whole range** (the core's P4): under a subsidiary
law every task goes to a level whose reach contains every being it affects. -/
theorem subsidiary_reaches_range {l : C.Law} (hS : C.Subsidiary l) (t : C.Task) :
    C.affected t ⊆ C.scope (C.assigned l t) :=
  C.able_scope _ _ (hS t).1

/-- **The same under the derived form of P4** (`SubsidiaryCapable`): the assigned level reaches the whole range. -/
theorem subsidiaryCapable_reaches_range {move : C.Law → C.Task → C.Level → C.Law} {can : C.Level → C.Task → Prop}
    {l : C.Law} (hS : Contract.SubsidiaryCapable C move can l) (t : C.Task) :
    C.affected t ⊆ C.scope (C.assigned l t) :=
  (hS t).1.1

/-- **A range polity alone under-protects (clean model).** Protection costs `c` and brings `B` to the beings of the
whole range, of which the polity's own beings get the share `ω < 1`. Acting alone it protects only if `ω B ≥ c`; the
one veil over the whole range wants protection whenever `B ≥ c`. So whenever `ω B < c ≤ B`, the veil wants protection
that no polity alone provides. -/
theorem range_state_underprotects {ω B c : ℝ} (hlow : ω * B < c) (hhigh : c ≤ B) :
    ω * B - c < 0 ∧ 0 ≤ B - c :=
  ⟨by linarith, by linarith⟩

end Migratory

/-! ## 10. Models: three individuals and a dolphin, with G3, for every chance of the dolphin

Four beings: 0, 1, 2 individuals (parties and actors), 3 a dolphin (an animal with standing: sentient, not a party,
not an actor). Three states of equal weight; in state `s` the individual `s` is bad and no other being, so every
individual is bad with chance 1/3 (G3). The dolphin's chance (and standing) is any `α` with `0 < α < 1`, below an
individual's 1. Welfare is goods `γ ∈ [0, 1]` plus the environment, less suffering. Every axiom of `Lex.Axioms`
holds. The builder (`con`, the stateless `sl` and their lemmas) is `Worlds.Animal3`. -/

namespace M

open Worlds.Animal3

/-! ### M1: the thing law (or intensive farming) against the being law, for every α -/

/-- M1's goods: under the thing law (`false`) the keeper, individual 0, gains 1; otherwise nobody gains. -/
def g1 (l : Bool) (b : B) : ℝ := if l = false ∧ b = 0 then 1 else 0

/-- M1's suffering: under the thing law the dolphin suffers 1; otherwise nobody suffers. -/
def sf1 (l : Bool) (b : B) : ℝ := if l = false ∧ b = 3 then 1 else 0

/-- M1's goods are in `[0, 1]`. -/
theorem g1_nonneg (l : Bool) (b : B) : 0 ≤ g1 l b := by unfold g1; split_ifs <;> norm_num
/-- M1's goods are in `[0, 1]`. -/
theorem g1_le (l : Bool) (b : B) : g1 l b ≤ 1 := by unfold g1; split_ifs <;> norm_num
/-- M1's suffering is not negative. -/
theorem sf1_nonneg (l : Bool) (b : B) : 0 ≤ sf1 l b := by unfold sf1; split_ifs <;> norm_num

/-- **Model M1.** The being law `true` and the thing law `false` (read also as intensive farming, whaling by a
painful method, or capture for trade: suffering imposed on an animal for a gain in goods). -/
noncomputable abbrev m1 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : Contract world :=
  sl Bool α hα0 hα1 g1 g1_nonneg g1_le sf1 sf1_nonneg

/-- **Not a thing, for every weighting (M1).** For every chance `α ∈ (0, 1)` of the dolphin: the thing law and the
being law are both justified by the veil; the utilitarian strictly prefers the thing law (the keeper's gain outweighs
the dolphin's suffering at its lower standing); the being law relieves the dolphin, so the thing law fails step 1
while the being law passes; and the cascade admits the being law alone. -/
theorem thing_model (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (m1 α hα0 hα1).Justified false ∧ (m1 α hα0 hα1).Justified true ∧
      (∀ T, (m1 α hα0 hα1).value T id true < (m1 α hα0 hα1).value T id false) ∧
      Relieves (m1 α hα0 hα1) true false 3 ∧
      ¬ Contract.ProtectsExAnte (m1 α hα0 hα1) false ∧ Contract.ProtectsExAnte (m1 α hα0 hα1) true ∧
      ∀ (I : Institutions (m1 α hα0 hα1)) t, Contract.Cascade (m1 α hα0 hα1) I t = {true} := by
  have hjF : (m1 α hα0 hα1).Justified false := sl_justified fun l' hl' => by
    have : l' = true := by cases l' <;> simp_all
    subst this
    exact ⟨id, chooser_id, by norm_num [Worlds.Animal3.val, g1, sf1]; linarith⟩
  have hjT : (m1 α hα0 hα1).Justified true := sl_justified fun l' hl' => by
    have : l' = false := by cases l' <;> simp_all
    subst this
    exact ⟨fun x => min x 0, chooser_min 0, by norm_num [Worlds.Animal3.val, g1, sf1, min_def]; linarith⟩
  have hR : Relieves (m1 α hα0 hα1) true false 3 := by
    refine ⟨Set.mem_univ _, ⟨0, by show sf1 true 3 < sf1 false 3; norm_num [sf1]⟩, ?_, fun b => ?_⟩
    · rw [sl_expWelfare, sl_expWelfare]; norm_num [g1, sf1]
    · rw [sl_expSuffering, sl_expSuffering]; norm_num [sf1]
  have hpT : Contract.ProtectsExAnte (m1 α hα0 hα1) true := sl_protects_of_zero fun b => by simp [sf1]
  have hnF : ¬ Contract.ProtectsExAnte (m1 α hα0 hα1) false := hR.not_protectsExAnte (by decide)
  refine ⟨hjF, hjT, fun T => ?_, hR, hnF, hpT, fun I t => sl_cascade_eq hjT hpT (fun l hl => ?_) I t⟩
  · rw [sl_value, sl_value]
    norm_num [Worlds.Animal3.val, g1, sf1]
    linarith
  · have : l = false := by cases l <;> simp_all
    rw [this]; exact hnF

/-! ### M5: veterinary care (the `better` clause of `Relieves` is needed) -/

/-- M5's goods: under treatment (`false`) the dolphin is healed (goods 1); untreated, it has none. -/
def g5 (l : Bool) (b : B) : ℝ := if l = false ∧ b = 3 then 1 else 0

/-- M5's suffering: the treatment hurts the dolphin (1/4); untreated, nothing. -/
noncomputable def sf5 (l : Bool) (b : B) : ℝ := if l = false ∧ b = 3 then 1 / 4 else 0

/-- M5's goods are in `[0, 1]`. -/
theorem g5_nonneg (l : Bool) (b : B) : 0 ≤ g5 l b := by unfold g5; split_ifs <;> norm_num
/-- M5's goods are in `[0, 1]`. -/
theorem g5_le (l : Bool) (b : B) : g5 l b ≤ 1 := by unfold g5; split_ifs <;> norm_num
/-- M5's suffering is not negative. -/
theorem sf5_nonneg (l : Bool) (b : B) : 0 ≤ sf5 l b := by unfold sf5; split_ifs <;> norm_num

/-- **Model M5.** Treatment `false` against no treatment `true`. -/
noncomputable abbrev m5 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : Contract world :=
  sl Bool α hα0 hα1 g5 g5_nonneg g5_le sf5 sf5_nonneg

/-- **A guardian's treatment passes step 1 (M5, every α).** Not treating spares the dolphin the treatment's pain and
gives no being comparable suffering, yet the dolphin is better off treated: every clause of `Relieves` holds except
`better`, and the treatment protects ex ante (its own greater good). So `better` is needed. -/
theorem vet_model (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (∃ s, (m5 α hα0 hα1).suffering true s 3 < (m5 α hα0 hα1).suffering false s 3) ∧
      (∀ b, Contract.expSuffering (m5 α hα0 hα1) true b < Contract.expSuffering (m5 α hα0 hα1) false 3) ∧
      ¬ ((m5 α hα0 hα1).expWelfare false 3 < (m5 α hα0 hα1).expWelfare true 3) ∧
      Contract.ProtectsExAnte (m5 α hα0 hα1) false := by
  refine ⟨⟨0, by show sf5 true 3 < sf5 false 3; norm_num [sf5]⟩, fun b => ?_, ?_, ?_⟩
  · rw [sl_expSuffering, sl_expSuffering]; norm_num [sf5]
  · rw [sl_expWelfare, sl_expWelfare]; norm_num [g5, sf5]
  · rw [sl_protects_iff]
    intro b l'
    cases l' <;> fin_cases b <;> norm_num [g5, sf5]

/-! ### M6: subsistence (the `below` clause of `Relieves` is needed) -/

/-- M6's suffering: under the use of the animal (`false`) the dolphin suffers 1; under the ban (`true`) individual 0,
who lives off the animal, suffers hunger 1. -/
def sf6 (l : Bool) (b : B) : ℝ := if (l = false ∧ b = 3) ∨ (l = true ∧ b = 0) then 1 else 0

/-- M6's suffering is not negative. -/
theorem sf6_nonneg (l : Bool) (b : B) : 0 ≤ sf6 l b := by unfold sf6; split_ifs <;> norm_num

/-- **Model M6.** Use `false` against ban `true`; nobody has goods. -/
noncomputable abbrev m6 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : Contract world :=
  sl Bool α hα0 hα1 (fun _ _ => 0) (fun _ _ => le_rfl) (fun _ _ => zero_le_one) sf6 sf6_nonneg

/-- **Sparing a person equal suffering passes step 1 (M6, every α).** The ban spares the dolphin and leaves it better
off, but makes individual 0 suffer as much: every clause of `Relieves` holds except `below`, and both laws protect ex
ante (P5's qualified form). So `below` is needed. -/
theorem subsistence_model (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (∃ s, (m6 α hα0 hα1).suffering true s 3 < (m6 α hα0 hα1).suffering false s 3) ∧
      (m6 α hα0 hα1).expWelfare false 3 < (m6 α hα0 hα1).expWelfare true 3 ∧
      Contract.ProtectsExAnte (m6 α hα0 hα1) false ∧ Contract.ProtectsExAnte (m6 α hα0 hα1) true := by
  refine ⟨⟨0, by show sf6 true 3 < sf6 false 3; norm_num [sf6]⟩, ?_, ?_, ?_⟩
  · rw [sl_expWelfare, sl_expWelfare]; norm_num [sf6]
  · rw [sl_protects_iff]
    intro b l'
    cases l' <;> fin_cases b <;> norm_num [sf6]
  · rw [sl_protects_iff]
    intro b l'
    cases l' <;> fin_cases b <;> norm_num [sf6]

/-! ### M2: life at its standing -/

/-- M2's goods: everyone has 1/2 under the sparing law (`true`); under the killing law (`false`) individual 0 gains
1/4 and the dolphin loses its life (its goods fall to 0). Nobody suffers: the killing is painless. -/
noncomputable def g2 (l : Bool) (b : B) : ℝ :=
  if l = false ∧ b = 0 then 3 / 4 else if l = false ∧ b = 3 then 0 else 1 / 2

/-- M2's goods are in `[0, 1]`. -/
theorem g2_nonneg (l : Bool) (b : B) : 0 ≤ g2 l b := by unfold g2; split_ifs <;> norm_num
/-- M2's goods are in `[0, 1]`. -/
theorem g2_le (l : Bool) (b : B) : g2 l b ≤ 1 := by unfold g2; split_ifs <;> norm_num

/-- **Model M2.** Sparing `true` against painless killing `false`. -/
noncomputable abbrev m2 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : Contract world :=
  sl Bool α hα0 hα1 g2 g2_nonneg g2_le (fun _ _ => 0) (fun _ _ => le_rfl)

/-- **Life at its standing (M2, every α).** The killing gains individual 0 a quarter and costs the dolphin a half.
The sparing law is superior exactly when `α ≥ 1/2`; it is always justified; the killing law is justified exactly when
`α < 1/2`; and both protect ex ante, since a painless killing imposes no suffering: step 1 does not reach it. The
veil's verdict depends on the animal's standing; step 1's does not. -/
theorem life_model (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ((m2 α hα0 hα1).Superior true false ↔ 1 / 2 ≤ α) ∧ (m2 α hα0 hα1).Justified true ∧
      ((m2 α hα0 hα1).Justified false ↔ α < 1 / 2) ∧
      Contract.ProtectsExAnte (m2 α hα0 hα1) false ∧ Contract.ProtectsExAnte (m2 α hα0 hα1) true := by
  have : Nonempty (m2 α hα0 hα1).State := ⟨(0 : Fin 3)⟩
  have hw : ∀ l s b, (m2 α hα0 hα1).welfare l s b = g2 l b := fun l s b => by rw [sl_welfare]; ring
  have hgain : ∀ s b, b ∈ ({0} : Finset B) →
      (m2 α hα0 hα1).welfare false s b = (m2 α hα0 hα1).welfare true s b + 1 / 4 := by
    intro s b hb
    rw [Finset.mem_singleton] at hb
    rw [hb, hw, hw]
    norm_num [g2]
  have hloss : ∀ s, (m2 α hα0 hα1).welfare false s 3 = (m2 α hα0 hα1).welfare true s 3 - 1 / 2 := by
    intro s
    rw [hw, hw]
    norm_num [g2]
  have hrest : ∀ s b, b ∉ ({0} : Finset B) → b ≠ 3 →
      (m2 α hα0 hα1).welfare false s b = (m2 α hα0 hα1).welfare true s b := by
    intro s b hb hb3
    rw [Finset.mem_singleton] at hb
    rw [hw, hw]
    fin_cases b <;> simp_all [g2]
  have hmg : ∀ s b, b ∈ ({0} : Finset B) → (1 / 2 : ℝ) ≤ (m2 α hα0 hα1).welfare true s b := by
    intro s b hb
    rw [Finset.mem_singleton] at hb
    rw [hb, hw]
    norm_num [g2]
  have hma : ∀ s, (m2 α hα0 hα1).welfare true s 3 ≤ 1 / 2 := by
    intro s
    rw [hw]
    norm_num [g2]
  have key0 := killing_weighed_at_standing (C := m2 α hα0 hα1) (by decide : (3 : B) ∉ ({0} : Finset B))
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) < 1 / 2) hgain hloss hrest hmg hma
  have c0 : (m2 α hα0 hα1).chance 0 = 1 := by
    show chanceM α 0 = 1
    simp [chanceM]
  have c3 : (m2 α hα0 hα1).chance 3 = α := by
    show chanceM α 3 = α
    simp [chanceM]
  have key : (m2 α hα0 hα1).Superior true false ↔ 1 / 2 ≤ α := by
    rw [key0, Finset.sum_singleton, c0, c3]
    constructor <;> intro h <;> linarith
  have hjT : (m2 α hα0 hα1).Justified true := sl_justified fun l' hl' => by
    have : l' = false := by cases l' <;> simp_all
    subst this
    exact ⟨fun x => min x (1 / 2), chooser_min _, by norm_num [Worlds.Animal3.val, g2, min_def]; linarith⟩
  refine ⟨key, hjT, ⟨fun h => ?_, fun h => ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩⟩,
    sl_protects_of_zero fun _ => rfl, sl_protects_of_zero fun _ => rfl⟩
  · by_contra hc
    exact h.2 true (Set.mem_univ _) (key.2 (not_lt.1 hc))
  · cases l'
    · exact Contract.superior_irrefl _ hsup
    · exact absurd (key.1 hsup) (not_le.2 h)

/-! ### M4: subsistence hunting (the ordering premise of `killing_weighed_at_standing` is needed) -/

/-- M4's goods: under the sparing law (`true`) the hunter, individual 0, has nothing, the others 1/2 and the dolphin
1; under the hunt (`false`) the hunter gains 1/4 and the dolphin loses half its goods (a painless death in part of
the population, say). Nobody suffers. -/
noncomputable def g4 (l : Bool) (b : B) : ℝ :=
  if b = 0 then (if l then 0 else 1 / 4) else if b = 3 then (if l then 1 else 1 / 2) else 1 / 2

/-- M4's goods are in `[0, 1]`. -/
theorem g4_nonneg (l : Bool) (b : B) : 0 ≤ g4 l b := by unfold g4; split_ifs <;> norm_num
/-- M4's goods are in `[0, 1]`. -/
theorem g4_le (l : Bool) (b : B) : g4 l b ≤ 1 := by unfold g4; split_ifs <;> norm_num

/-- **Model M4.** Sparing `true` against a subsistence hunt `false` by the worst-off being. -/
noncomputable abbrev m4 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : Contract world :=
  sl Bool α hα0 hα1 g4 g4_nonneg g4_le (fun _ _ => 0) (fun _ _ => le_rfl)

/-- **The ordering premise is needed (M4, every α above 1/2).** The hunt gives the hunter 1/4 and takes 1/2 from the
dolphin, so the exact condition of `killing_weighed_at_standing` holds (the standing-weighted loss is at least the
gain) and the utilitarian strictly prefers sparing; yet the sparing law is not superior and the hunt is justified,
because the hunter is the worst-off being and a prioritarian chooser (`min (·, 1/4)`) prefers the hunt. The ordering
fails: the spared dolphin is better off than the hunter. Readings: subsistence hunting by the poor (the IWC's
aboriginal subsistence whaling), where the veil alone does not reject the hunt; a painful method still answers to
step 1 (M6). -/
theorem hunt_model (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hα : 1 / 2 < α) :
    (1 / 4 : ℝ) * (m4 α hα0 hα1).chance 0 ≤ 1 / 2 * (m4 α hα0 hα1).chance 3 ∧
      (∀ T, (m4 α hα0 hα1).value T id false < (m4 α hα0 hα1).value T id true) ∧
      ¬ (m4 α hα0 hα1).Superior true false ∧ (m4 α hα0 hα1).Justified false ∧ (m4 α hα0 hα1).Justified true := by
  have c0 : (m4 α hα0 hα1).chance 0 = 1 := by
    show chanceM α 0 = 1
    simp [chanceM]
  have c3 : (m4 α hα0 hα1).chance 3 = α := by
    show chanceM α 3 = α
    simp [chanceM]
  have hjF : (m4 α hα0 hα1).Justified false := sl_justified fun l' hl' => by
    have : l' = true := by cases l' <;> simp_all
    subst this
    exact ⟨fun x => min x (1 / 4), chooser_min _, by norm_num [Worlds.Animal3.val, g4, min_def]⟩
  have hjT : (m4 α hα0 hα1).Justified true := sl_justified fun l' hl' => by
    have : l' = false := by cases l' <;> simp_all
    subst this
    exact ⟨id, chooser_id, by norm_num [Worlds.Animal3.val, g4]; linarith⟩
  refine ⟨by rw [c0, c3]; linarith, fun T => ?_, fun h => hjF.2 true (Set.mem_univ _) h, hjF, hjT⟩
  rw [sl_value, sl_value]
  norm_num [Worlds.Animal3.val, g4]
  linarith

/-! ### M3: research and the 3Rs -/

/-- M3's goods: everyone has 1/2, except that the refined method (law 2) costs the laboratory, individual 0, a
quarter. -/
noncomputable def g3 (l : Fin 3) (b : B) : ℝ := if l = 2 ∧ b = 0 then 1 / 4 else 1 / 2

/-- M3's suffering, with the disease's suffering `Dz` for individual 1 when there is no research (law 0); the crude
method (law 1) makes the dolphin suffer 1/2, the refined method (law 2) 1/4. -/
noncomputable def sf3 (Dz : ℝ) (l : Fin 3) (b : B) : ℝ :=
  if l = 0 ∧ b = 1 then Dz else if l = 1 ∧ b = 3 then 1 / 2 else if l = 2 ∧ b = 3 then 1 / 4 else 0

/-- M3's goods are in `[0, 1]`. -/
theorem g3_nonneg (l : Fin 3) (b : B) : 0 ≤ g3 l b := by unfold g3; split_ifs <;> norm_num
/-- M3's goods are in `[0, 1]`. -/
theorem g3_le (l : Fin 3) (b : B) : g3 l b ≤ 1 := by unfold g3; split_ifs <;> norm_num
/-- M3's suffering is not negative. -/
theorem sf3_nonneg {Dz : ℝ} (hD : 0 ≤ Dz) (l : Fin 3) (b : B) : 0 ≤ sf3 Dz l b := by
  unfold sf3; split_ifs <;> norm_num [hD]

/-- **Model M3.** No research (law 0), the crude method (law 1), the refined method (law 2, the 3Rs). -/
noncomputable abbrev m3 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (Dz : ℝ) (hD : 0 ≤ Dz) : Contract world :=
  sl (Fin 3) α hα0 hα1 g3 g3_nonneg g3_le (sf3 Dz) (sf3_nonneg hD)

/-- **Research worth doing (M3 with the disease's suffering 1/2, every α).** The crude method is justified by the veil,
and so is the refined one; the refined method protects ex ante (it spares individual 1 more suffering than it
imposes); the crude method fails step 1 (the refined one relieves the dolphin); no research fails step 1 (the refined
method spares individual 1 and imposes less); and the cascade admits the refined method alone. -/
theorem research_model_worth (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (m3 α hα0 hα1 (1 / 2) (by norm_num)).Justified 1 ∧ (m3 α hα0 hα1 (1 / 2) (by norm_num)).Justified 2 ∧
      Relieves (m3 α hα0 hα1 (1 / 2) (by norm_num)) 2 1 3 ∧
      ¬ Contract.ProtectsExAnte (m3 α hα0 hα1 (1 / 2) (by norm_num)) 1 ∧
      ¬ Contract.ProtectsExAnte (m3 α hα0 hα1 (1 / 2) (by norm_num)) 0 ∧
      Contract.ProtectsExAnte (m3 α hα0 hα1 (1 / 2) (by norm_num)) 2 ∧
      ∀ (I : Institutions (m3 α hα0 hα1 (1 / 2) (by norm_num))) t,
        Contract.Cascade (m3 α hα0 hα1 (1 / 2) (by norm_num)) I t = {2} := by
  have hj1 : (m3 α hα0 hα1 (1 / 2) (by norm_num)).Justified 1 := sl_justified fun l' hl' => by
    fin_cases l'
    · exact ⟨fun x => min x (1 / 2), chooser_min _, by norm_num [Worlds.Animal3.val, g3, sf3, min_def]; linarith⟩
    · exact absurd rfl hl'
    · exact ⟨id, chooser_id, by norm_num [Worlds.Animal3.val, g3, sf3]; linarith⟩
  have hj2 : (m3 α hα0 hα1 (1 / 2) (by norm_num)).Justified 2 := sl_justified fun l' hl' => by
    fin_cases l'
    · exact ⟨fun x => min x (1 / 4), chooser_min _, by norm_num [Worlds.Animal3.val, g3, sf3, min_def]⟩
    · exact ⟨fun x => min x (1 / 4), chooser_min _, by norm_num [Worlds.Animal3.val, g3, sf3, min_def]; linarith⟩
    · exact absurd rfl hl'
  have hR : Relieves (m3 α hα0 hα1 (1 / 2) (by norm_num)) 2 1 3 := by
    refine ⟨Set.mem_univ _, ⟨0, by show sf3 (1 / 2) 2 3 < sf3 (1 / 2) 1 3; norm_num [sf3]⟩, ?_, fun b => ?_⟩
    · rw [sl_expWelfare, sl_expWelfare]; norm_num [g3, sf3]
    · rw [sl_expSuffering, sl_expSuffering]
      fin_cases b <;> norm_num [sf3]
  have hn1 := hR.not_protectsExAnte (by decide)
  have hn0 : ¬ Contract.ProtectsExAnte (m3 α hα0 hα1 (1 / 2) (by norm_num)) 0 := by
    rw [sl_protects_iff]
    intro h
    have := h 1 2 (by norm_num [sf3])
    norm_num [g3, sf3] at this
  have hp2 : Contract.ProtectsExAnte (m3 α hα0 hα1 (1 / 2) (by norm_num)) 2 := by
    rw [sl_protects_iff]
    intro b l'
    fin_cases l' <;> fin_cases b <;> norm_num [g3, sf3]
  refine ⟨hj1, hj2, hR, hn1, hn0, hp2, fun I t => sl_cascade_eq hj2 hp2 (fun l hl => ?_) I t⟩
  fin_cases l
  · exact hn0
  · exact hn1
  · exact absurd rfl hl

/-- **Research not worth doing (M3 with the disease's suffering 1/8, every α).** Now the refined method imposes more
suffering than it spares: it fails step 1 (no research spares the dolphin, and individual 1's suffering without it is
smaller); no research protects ex ante and is justified; and the cascade admits no research alone. -/
theorem research_model_not_worth (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (m3 α hα0 hα1 (1 / 8) (by norm_num)).Justified 0 ∧
      ¬ Contract.ProtectsExAnte (m3 α hα0 hα1 (1 / 8) (by norm_num)) 2 ∧
      ¬ Contract.ProtectsExAnte (m3 α hα0 hα1 (1 / 8) (by norm_num)) 1 ∧
      Contract.ProtectsExAnte (m3 α hα0 hα1 (1 / 8) (by norm_num)) 0 ∧
      ∀ (I : Institutions (m3 α hα0 hα1 (1 / 8) (by norm_num))) t,
        Contract.Cascade (m3 α hα0 hα1 (1 / 8) (by norm_num)) I t = {0} := by
  have hj0 : (m3 α hα0 hα1 (1 / 8) (by norm_num)).Justified 0 := sl_justified fun l' hl' => by
    fin_cases l'
    · exact absurd rfl hl'
    · exact ⟨fun x => min x (3 / 8), chooser_min _, by norm_num [Worlds.Animal3.val, g3, sf3, min_def]; linarith⟩
    · exact ⟨fun x => min x (3 / 8), chooser_min _, by norm_num [Worlds.Animal3.val, g3, sf3, min_def]; linarith⟩
  have hn2 : ¬ Contract.ProtectsExAnte (m3 α hα0 hα1 (1 / 8) (by norm_num)) 2 := by
    rw [sl_protects_iff]
    intro h
    have := h 3 0 (by norm_num [sf3])
    norm_num [g3, sf3] at this
  have hn1 : ¬ Contract.ProtectsExAnte (m3 α hα0 hα1 (1 / 8) (by norm_num)) 1 := by
    rw [sl_protects_iff]
    intro h
    have := h 3 0 (by norm_num [sf3])
    norm_num [g3, sf3] at this
  have hp0 : Contract.ProtectsExAnte (m3 α hα0 hα1 (1 / 8) (by norm_num)) 0 := by
    rw [sl_protects_iff]
    intro b l'
    fin_cases l' <;> fin_cases b <;> norm_num [g3, sf3]
  refine ⟨hj0, hn2, hn1, hp0, fun I t => sl_cascade_eq hj0 hp0 (fun l hl => ?_) I t⟩
  fin_cases l
  · exact absurd rfl hl
  · exact hn1
  · exact hn2

/-! ### M7: habitat, with G3 -/

/-- M7's goods: under destruction (`false`) individual 0 gains 1 from the dolphins' habitat; otherwise nobody. -/
def g7 (l : Bool) (_ : Fin 3) (b : B) : ℝ := if l = false ∧ b = 0 then 1 else 0

/-- M7's environment: the habitat is kept (1) under `true`, destroyed (0) under `false`. -/
def e7 (l : Bool) (_ : Fin 3) : ℝ := if l then 1 else 0

/-- M7's goods are in `[0, 1]`. -/
theorem g7_nonneg (l : Bool) (s : Fin 3) (b : B) : 0 ≤ g7 l s b := by unfold g7; split_ifs <;> norm_num
/-- M7's goods are in `[0, 1]`. -/
theorem g7_le (l : Bool) (s : Fin 3) (b : B) : g7 l s b ≤ 1 := by unfold g7; split_ifs <;> norm_num
/-- M7's environment is not negative. -/
theorem e7_nonneg (l : Bool) (s : Fin 3) : 0 ≤ e7 l s := by unfold e7; split_ifs <;> norm_num

/-- **Model M7.** Keeping the habitat `true` against destroying it `false`; nobody suffers. -/
noncomputable abbrev m7 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : Contract world :=
  con Bool α hα0 hα1 g7 g7_nonneg g7_le e7 e7_nonneg (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ => True)

/-- **The habitat premise holds with G3 (M7, every α).** Bad actors are a minority; under the law keeping the habitat
every being has welfare at least 1 (the floor 1); the dolphin's goods are bounded by its habitat; so the floor keeps the
habitat at 1 (`floor_habitat_level`); and the destroying law leaves the dolphin below the floor. -/
theorem habitat_model (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    BadMinority (m7 α hα0 hα1) ∧ Contract.Floor (m7 α hα0 hα1) 1 true ∧
      (∀ s, (1 : ℝ) ≤ (m7 α hα0 hα1).env true s (world.place 3) (world.gen 3)) ∧
      ¬ Contract.Floor (m7 α hα0 hα1) 1 false := by
  have hF : Contract.Floor (m7 α hα0 hα1) 1 true := by
    intro s b
    show (1 : ℝ) ≤ g7 true s b + e7 true s - 0
    norm_num [g7, e7]
  refine ⟨badMinority hα0 hα1 g7_nonneg g7_le e7_nonneg (fun _ _ _ => le_rfl), hF,
    fun s => floor_habitat_level hF (a := 3) (h := fun e => e) (fun s => ?_) (fun e he => he) s, fun h => ?_⟩
  · show g7 true s 3 + e7 true s ≤ e7 true s
    norm_num [g7]
  · have := h 0 3
    have e : (m7 α hα0 hα1).welfare false 0 3 = 0 := by
      show g7 false 0 3 + e7 false 0 - 0 = 0
      norm_num [g7, e7]
    rw [e] at this
    norm_num at this

/-- **G3 in the models.** Bad actors are a minority in M1–M7, for every α. -/
theorem models_badMinority (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    BadMinority (m1 α hα0 hα1) ∧ BadMinority (m2 α hα0 hα1) ∧
      BadMinority (m3 α hα0 hα1 (1 / 2) (by norm_num)) ∧ BadMinority (m3 α hα0 hα1 (1 / 8) (by norm_num)) ∧
      BadMinority (m4 α hα0 hα1) ∧ BadMinority (m5 α hα0 hα1) ∧ BadMinority (m6 α hα0 hα1) ∧
      BadMinority (m7 α hα0 hα1) :=
  ⟨sl_badMinority hα0 hα1 g1_nonneg g1_le sf1_nonneg,
    sl_badMinority hα0 hα1 g2_nonneg g2_le (fun _ _ => le_rfl),
    sl_badMinority hα0 hα1 g3_nonneg g3_le (sf3_nonneg (by norm_num)),
    sl_badMinority hα0 hα1 g3_nonneg g3_le (sf3_nonneg (by norm_num)),
    sl_badMinority hα0 hα1 g4_nonneg g4_le (fun _ _ => le_rfl),
    sl_badMinority hα0 hα1 g5_nonneg g5_le sf5_nonneg,
    sl_badMinority hα0 hα1 (fun _ _ => le_rfl) (fun _ _ => zero_le_one) sf6_nonneg,
    badMinority hα0 hα1 g7_nonneg g7_le e7_nonneg (fun _ _ _ => le_rfl)⟩

/-! ### The model builder, moved to `Lex.Worlds` (`Worlds.Animal3`; deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias B := Worlds.Animal3.B
@[deprecated (since := "2026-12-11")] alias kindM := Worlds.Animal3.kindM
@[deprecated (since := "2026-12-11")] alias world := Worlds.Animal3.world
@[deprecated (since := "2026-12-11")] alias chanceM := Worlds.Animal3.chanceM
@[deprecated (since := "2026-12-11")] alias badM := Worlds.Animal3.badM
@[deprecated (since := "2026-12-11")] alias con := Worlds.Animal3.con
@[deprecated (since := "2026-12-11")] alias upto_all := Worlds.Animal3.upto_all
@[deprecated (since := "2026-12-11")] alias badMinority := Worlds.Animal3.badMinority
@[deprecated (since := "2026-12-11")] alias sl := Worlds.Animal3.sl
@[deprecated (since := "2026-12-11")] alias val := Worlds.Animal3.val
@[deprecated (since := "2026-12-11")] alias sl_welfare := Worlds.Animal3.sl_welfare
@[deprecated (since := "2026-12-11")] alias sl_value := Worlds.Animal3.sl_value
@[deprecated (since := "2026-12-11")] alias sl_justified := Worlds.Animal3.sl_justified
@[deprecated (since := "2026-12-11")] alias sl_expSuffering := Worlds.Animal3.sl_expSuffering
@[deprecated (since := "2026-12-11")] alias sl_expWelfare := Worlds.Animal3.sl_expWelfare
@[deprecated (since := "2026-12-11")] alias sl_protects_iff := Worlds.Animal3.sl_protects_iff
@[deprecated (since := "2026-12-11")] alias sl_protects_of_zero := Worlds.Animal3.sl_protects_of_zero
@[deprecated (since := "2026-12-11")] alias sl_cascade_eq := Worlds.Animal3.sl_cascade_eq
@[deprecated (since := "2026-12-11")] alias sl_badMinority := Worlds.Animal3.sl_badMinority

end M

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias Relieves := Contract.Relieves
@[deprecated (since := "2026-12-11")] alias Relieves.not_protectsExAnte := Contract.Relieves.not_protectsExAnte
@[deprecated (since := "2026-12-11")] alias Relieves.not_mem_cascade := Contract.Relieves.not_mem_cascade
@[deprecated (since := "2026-12-11")] alias Relieves.not_mem_order := Contract.Relieves.not_mem_order
@[deprecated (since := "2026-12-11")] alias reweigh := Contract.reweigh
@[deprecated (since := "2026-12-11")] alias protectsExAnte_reweigh := Contract.protectsExAnte_reweigh
@[deprecated (since := "2026-12-11")] alias relieves_reweigh := Contract.relieves_reweigh
@[deprecated (since := "2026-12-11")] alias mass_pos := Contract.mass_pos
@[deprecated (since := "2026-12-11")] alias floor_habitat := Contract.floor_habitat
@[deprecated (since := "2026-12-11")] alias floor_habitat_level := Contract.floor_habitat_level
@[deprecated (since := "2026-12-11")] alias Dependent := Contract.Dependent
@[deprecated (since := "2026-12-11")] alias floor_protects_habitat := Contract.floor_protects_habitat
@[deprecated (since := "2026-12-11")] alias option_gt := Lex.option_gt
@[deprecated (since := "2026-12-11")] alias option_value_iff := Lex.option_value_iff

end Lex.Animals
