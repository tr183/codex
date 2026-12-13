/-
Lex.ThreeActors: the model results that G3 excludes, restated with three actors (a repair module).
It imports Lex.Criminal, Lex.Tax and Lex.Courts and edits none of them.

WHY THE REPAIR
The premise G3 says bad actors are a minority (the core's
`BadMinority`). G3 excludes every world with two actors: under G1 and G2 each of two actors is bad with chance at
least 1/2 (`BadMinority.not_two`). The following models all have each actor bad with chance exactly 1/2:
- the model classes of Lex.Criminal (`DM`, `DN`, `HP.hpC`, `Becker`);
- the trial models M1–M3 and the retroactivity models R0–R2 of Lex.DueProcess;
- the court world of Lex.Courts (`Courts.court_not_badMinority`);
- the economies of Lex.Tax (two states, each actor bad in one: `Tax.Models.econU_not_badMinority`).
Their theorems stay true, but the chapters cite them as results in worlds the premises now rule out.

HOW
Each model is restated with three actors and one bad actor per state (`Worlds.oneBad 3`), so each actor is bad with
chance 1/3: G1, G2 and G3 hold together, and so does every axiom of `Lex.Axioms`.
- Lex.Criminal (section 4). `Crim3.mk3` is `Worlds.mkPers` over `Worlds.pers 3 kd hna`, with states `(j, x)`. The
  kinds of the persons stay a parameter, so kind is still never the ground. In DM, DN and HP a third person neither
  offends nor is harmed. In Becker the bad actor `j` offends against `j + 1`, and `j + 2` is untouched, which keeps
  the models' symmetry (`Becker3.wel_rotate`).
- Lex.DueProcess (section 3). `DueProcess.mk` over `Worlds.humans 3`, with a third individual whom the rule does not
  touch.
- Lex.Courts (section 2). `Courts3.court` is `Courts.court` over `Worlds.humans 3`, with states `(k, z)` of chance
  `luck z / 3`. The third individual is neither a party nor a payer.
- Lex.Tax (section 1). `Tax3.econU3` is `Tax.Models.econU` over the same three-being world, with three states.
G3 follows in every case from one general lemma, `BadMinority.of_unique` (section 0): with at least three actors and
exactly one bad actor in each state, G2 puts each actor's chance of being bad at a third of the total at most.
`models_badMinority` (section 5) collects the cases.

WHAT IS RE-PROVED
Every model theorem the chapters cite is proved again in its three-actor form, for the same choosers as
the original (every chooser wherever the original held for every chooser; the utilitarian where it was the
utilitarian's), under the same hypotheses, and G3 holds in each model. The cited theorems that involve no world (for example
`Criminal.DM.deters_true_iff`, `Courts.model_appeal_util`, `Tax.Models.Astar_shape`, `Tax.Models.maximin_bound`,
`Tax.Models.screening_q`, `Tax.Models.he_tstar`, `Tax.Models.tNash_model`) need no restatement. Nor do the
general-system theorems (`Criminal.DeterCase.superior`, `DueProcess.Trial.floor`, `Courts.Reform.superior` and the
others), which never used the chance of being bad.

WHAT FAILED, AND WHY
- DueProcess M2 (`prior_needed`) fails at its original figures. With three individuals the prior chance of guilt is
  1/3. At a = -2, c = 1, h = 3 that equals `t* = 1/3`, so convicting without evidence is a tie for the utilitarian
  and the prior is not above `t*`. The model was re-parametrized (a = -3, h = 4, so `t* = 1/4 < 1/3`), and
  `Due3.prior_needed` holds.
- The figures of M3 change: the posteriors are 9/11 and 1/19 (they were 9/10 and 1/10), and the utilitarian's net
  gains are 5 and -35 (they were 7 and -17). `t* = 2/3` and the verdicts (`Due3.T3_justified_iff`) do not change.
- Several value formulas change with the third actor. In Criminal's DM the sanctions on innocent conduct fall in four
  states (`2 (σ + ρ)` replaces `σ + ρ`). Becker's value has the factor 3 for 2 and terms `φ 0`. DN's value is
  `φ (-2) + 17 φ 0`. HP's sovereignty model loses 3 in two states. Every Tax value has the factor 3 for 2. No verdict
  changes.
Nothing else failed.

NEW RESULTS (G3 used)
- `Due3.prior_lt_half` (general axiom system): under G3 the prior chance of guilt is below 1/2.
- `Due3.prior_below_of_badMinority`: G3 together with `c₂ ≤ c₁` (that is, `t* ≥ 1/2`) gives the prior premise of the
  presumption of innocence. Hence `Due3.acquits_of_badMinority` and `Due3.needs_evidence_of_badMinority` (every
  chooser). The premise `c₂ ≤ c₁` is needed (`Due3.prior_needed`: G3 holds, `c₂ > c₁`, and a justified law convicts
  without evidence) and consistent (`Due3.trial_consistent`: `c₂ = 1 ≤ c₁ = 2`).
- `Courts3.model_bench_G3`: `Courts.bench_size_of_badMinority` instantiated in a court world, with a judge's
  competence of 2/3 coming from G3 alone. The bench of three is justified and the single judge is not (every chooser).

PREMISES. No new premise about the world. The one new hypothesis, `c₂ ≤ c₁` of the DueProcess corollaries, is
inline and is shown needed and consistent (above).

NOT DERIVABLE. Nothing new. The originals' open items stand: the number of the standard of proof, the exact bench and
appeal sizes, the band of redistribution. No priority rule is proposed.

CHOICES MADE
1. The third actor is untouched by the rules compared (a bystander), so that every original verdict is kept. In
   Becker, where any person may offend, the roles rotate (each person offends against the next).
2. Exactly three actors (`n = 3`), the least number G3 allows, not a general `n ≥ 3`.
3. Lex.Tax's world already has three beings: three states replace two, and the world is kept.
4. DueProcess M2 is re-parametrized rather than dropped.
-/
import Lex.Criminal
import Lex.Tax
import Lex.Courts

open Finset

namespace Lex.ThreeActors

/-! ## 0. G3 from one bad actor per state

`BadMinority.of_unique` (moved to the core; formerly `BadMinority.of_unique` here, kept as a
deprecated alias): in a world of finitely many beings, all actors, at least three, with exactly one bad being in each
state, bad actors are a minority (G3), whatever the states and their weights. Every model below gets G3 from it. -/

/-! ## 1. Lex.Tax's models with three states, one bad being in each -/

namespace Tax3

open Worlds.Gen3 (world B3 upto_univ)

/-- **`Tax.Models.econU` with G3.** The same three-being world of `Lex.MarketFailures` (a producer, a consumer of the
next generation, an official), the same economy (laws `L`, feasible `F`, welfare `w` unbounded, its positive part the
share, its negative part the suffering), but three equally likely states, in each of which exactly one being is bad
(`Worlds.oneBad 3`): every being is bad with chance `1/3` (G1, G2, G3). Welfare does not depend on the state, as in
every model of Lex.Tax. Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev econU3 (L : Type) (F : Set L) (w : L → B3 → ℝ) : Contract world where
  Law := L
  feasible := F
  State := Fin 3
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := Worlds.oneBad 3
  bad_actor _ _ _ := trivial
  some_bad := Worlds.oneBad_some_bad
  some_good s := (Worlds.oneBad_some_good (by norm_num) s).imp fun _ hb => ⟨trivial, hb⟩
  bad_possible b _ := Worlds.oneBad_possible (by norm_num) b
  bad_chance_eq b b' _ _ := Worlds.oneBad_chance_eq b b'
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split := fun L => by simp
  copies_equal := fun _ _ _ => rfl
  persons_equal := fun _ _ _ _ => rfl
  animal_lower := fun _ _ h _ => by cases h
  welfare l _ b := w l b
  suffering l _ b := max (-w l b) 0
  share l _ b := max (w l b) 0
  good _ x _ := x
  env l _ _ _ := ∑ b, max (w l b) 0
  use l _ _ _ := ∑ b, max (w l b) 0
  regen _ x := 2 * x
  suffering_nonneg := fun _ _ _ => le_max_right _ _
  suffering_sentient := fun _ _ _ h => absurd trivial h
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun l _ b => (max_zero_sub_max_neg_zero_eq_self (w l b)).symm
  good_mono_share := fun _ _ _ _ h => h
  good_mono_env := fun _ _ => monotone_const
  use_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_step := fun _ _ _ _ => by ring
  regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
  share_nonneg := fun _ _ _ => le_max_right _ _
  budget := fun l _ _ _ g _ => Finset.sum_le_univ_sum_of_nonneg fun _ => le_max_right _ _
  Action := Unit
  act _ _ _ := ()
  payoffIf l _ b _ := w l b
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun _ _ _ => by simp
  selfish _ _ := True
  self_interest := fun _ _ _ _ _ _ => le_rfl
  mostly_selfish := fun _ _ => by simp
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible := fun _ _ _ h => h.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := Set.univ
  power _ _ _ _ := 0
  power_nonneg := fun _ _ _ _ => le_rfl
  power_total := fun _ _ _ _ => by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope := fun _ _ h => h.elim
  smaller_irrefl := fun _ h => h
  able_scope := fun _ _ _ => subset_rfl

/-- **G3 holds in every `econU3` model**: each of the three beings is bad in exactly one of three equally likely
states, so with chance `1/3 < 1/2` (contrast `Tax.Models.econU_not_badMinority`). -/
theorem econU3_badMinority {L : Type} {F : Set L} {w : L → B3 → ℝ} : BadMinority (econU3 L F w) :=
  BadMinority.of_unique (by simp) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩

/-- The veil's value in an `econU3` contract, from the horizon `1` on: three times the sum over the beings. -/
theorem econU3_value {L : Type} {F : Set L} {w : L → B3 → ℝ} {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : L) :
    (econU3 L F w).value T φ l = 3 * (φ (w l 0) + φ (w l 1) + φ (w l 2)) := by
  simp only [Contract.value, upto_univ hT]
  simp [Fin.sum_univ_three]
  ring

/-- In every `econU3` contract the two types of `{0, 1}` (by `Tax.Models.tyM`) have veil weight `1` each. -/
theorem wt_econU3 {L : Type} {F : Set L} {w : L → B3 → ℝ} (i : Bool) :
    Contract.wt (econU3 L F w) {0, 1} Tax.Models.tyM i = 1 := by
  cases i <;> simp [Contract.wt, Tax.Models.tyM, Finset.filter_insert, Finset.filter_singleton]

/-! ### (b) The Mirrlees model under G3 -/

/-- **The Mirrlees contract under G3** (`Tax.Models.mirC` with three states): laws are allocations, the feasible ones
the admissible ones; being 0 is of low ability, being 1 of high ability, being 2 outside the tax economy. -/
noncomputable abbrev mirC : Contract world :=
  econU3 Tax.Alloc {A | Tax.Admissible Tax.Models.vLq Tax.Models.vHq 1 1 0 A} fun A b => Tax.Models.wM A 0 b

/-- **G3 holds in the Mirrlees contract.** -/
theorem mir_badMinority : BadMinority mirC := econU3_badMinority

/-- **Premise TT holds in the Mirrlees contract under G3** (`Tax.Models.mir_twoTypes`). -/
theorem mir_twoTypes : Tax.TwoTypes mirC {0, 1} Tax.Models.tyM Tax.Models.vLq Tax.Models.vHq 0 id where
  wL_pos := by rw [wt_econU3]; norm_num
  wH_pos := by rw [wt_econU3]; norm_num
  inside := fun A s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [Tax.Models.wM, Tax.Models.tyM]
  outside := fun A A' s b hb => by
    fin_cases b <;> simp_all [Tax.Models.wM]
  rich := fun A hA => ⟨A, by rw [wt_econU3, wt_econU3] at hA; exact hA, rfl⟩

/-- The veil's value of an allocation in the Mirrlees contract under G3, from the horizon `1` on. -/
theorem mir_value {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (A : Tax.Alloc) :
    mirC.value T φ A = 3 * (φ (Tax.UL Tax.Models.vLq A) + φ (Tax.UH Tax.Models.vHq A) + φ 0) := by
  rw [econU3_value hT]
  simp [Tax.Models.wM]

/-- **The maximin optimum is justified under G3** (`Tax.Models.Astar_justified`). -/
theorem Astar_justified : mirC.Justified Tax.Models.Astar := by
  refine ⟨Tax.Models.Astar_admissible, fun A' hA' hsup => ?_⟩
  obtain ⟨hpref, φ, hφ, hlt⟩ := hsup
  obtain ⟨T, hT, hT1⟩ := ((hpref.apply (fun z => min z (2 / 3)) (chooser_min _)).and
    (Filter.eventually_ge_atTop 1)).exists
  rw [mir_value hT1, mir_value hT1] at hT
  have hUL : Tax.UL Tax.Models.vLq Tax.Models.Astar = 2 / 3 := by
    norm_num [Tax.UL, Tax.Models.Astar, Tax.Models.vLq]
  have hUH : Tax.UH Tax.Models.vHq Tax.Models.Astar = 7 / 9 := by
    norm_num [Tax.UH, Tax.Models.Astar, Tax.Models.vHq]
  rw [hUL, hUH] at hT
  have hb := (Tax.Models.maximin_bound hA').1
  have hge : 2 / 3 ≤ Tax.UL Tax.Models.vLq A' := by
    by_contra hc; push Not at hc
    have := min_le_right (Tax.UH Tax.Models.vHq A') (2 / 3)
    rw [min_eq_left hc.le] at hT
    norm_num at hT
    linarith
  have hA'eq : A' = Tax.Models.Astar := (Tax.Models.maximin_bound hA').2 (le_antisymm hb hge)
  subst hA'eq
  obtain ⟨T', hT'⟩ := hlt.exists
  exact lt_irrefl _ hT'

/-- **The veil rejects laissez-faire under G3** (`Tax.Models.mir_lf_not_justified`). -/
theorem mir_lf_not_justified : ¬ mirC.Justified (Tax.lf 1 1 0 1 2) := fun h => by
  have := Tax.Justified.not_laissezFaire mir_twoTypes Tax.Models.screening_q (by norm_num) h
  rw [wt_econU3, wt_econU3] at this
  exact this rfl

/-- **The band under G3: the low income lies in `[2/3, 1]`** for every justified law (every chooser), and the high
type earns its first best `2` (`Tax.Models.mir_band`). -/
theorem mir_band {A : Tax.Alloc} (h : mirC.Justified A) : 2 / 3 ≤ A.yL ∧ A.yL ≤ 1 ∧ A.yH = 2 := by
  have hA : Tax.Admissible Tax.Models.vLq Tax.Models.vHq (Contract.wt mirC {0, 1} Tax.Models.tyM false)
      (Contract.wt mirC {0, 1} Tax.Models.tyM true) 0 A := by
    rw [wt_econU3, wt_econU3]; exact h.1
  obtain ⟨hle, hband⟩ := Tax.Justified.bottom_band (alloc := id) mir_twoTypes Tax.Models.screening_q h hA
  obtain ⟨htop, -⟩ := Tax.Justified.mirrlees (alloc := id) mir_twoTypes Tax.Models.screening_q h hA
  refine ⟨?_, hle, htop⟩
  by_contra hlt; push Not at hlt
  have hy0 : 0 ≤ A.yL := h.1.2.2.1
  have := hband (2 / 3) (by norm_num) (by norm_num) (by
    simp only [id, Tax.D, Tax.Models.vLq, Tax.Models.vHq]; nlinarith)
  rw [wt_econU3, wt_econU3] at this
  simp only [id, Tax.D, Tax.Models.vLq, Tax.Models.vHq] at this
  nlinarith [sq_nonneg (A.yL - 2 / 3)]

/-- **The other end of the band is justified under G3** (`Tax.Models.R0q_justified`): the costless redistribution. -/
theorem R0q_justified : mirC.Justified Tax.Models.R0q := by
  refine ⟨by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      norm_num [Tax.Models.R0q, Tax.UL, Tax.UH, Tax.Models.vLq, Tax.Models.vHq, Tax.Budget],
    fun A' hA' hsup => ?_⟩
  obtain ⟨hpref, φ, hφ, hlt⟩ := hsup
  obtain ⟨T, ⟨hT1, hT2⟩, hT3⟩ := (((hpref.apply id chooser_id).and (hpref.apply (fun z => min z (5 / 8)) (chooser_min _))).and
    (Filter.eventually_ge_atTop 1)).exists
  rw [mir_value hT3, mir_value hT3] at hT1 hT2
  have hUL : Tax.UL Tax.Models.vLq Tax.Models.R0q = 5 / 8 := by norm_num [Tax.UL, Tax.Models.R0q, Tax.Models.vLq]
  have hUH : Tax.UH Tax.Models.vHq Tax.Models.R0q = 7 / 8 := by norm_num [Tax.UH, Tax.Models.R0q, Tax.Models.vHq]
  rw [hUL, hUH] at hT1 hT2
  obtain ⟨⟨h1, -⟩, hb, hy0, hy1⟩ := hA'
  obtain ⟨cL, yL, cH, yH⟩ := A'
  simp only [Tax.UL, Tax.UH, Tax.Models.vLq, Tax.Models.vHq, Tax.Budget, id] at hT1 hT2 h1 hb hy0 hy1 ⊢
  have htot : (cL - yL ^ 2 / 2) + (cH - yH ^ 2 / 4) = 3 / 2 := by
    nlinarith [sq_nonneg (yL - 1), sq_nonneg (yH - 2)]
  have hyL : (yL - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (yL - 1), sq_nonneg (yH - 2)]
  have hyH : (yH - 2) ^ 2 = 0 := by nlinarith [sq_nonneg (yL - 1), sq_nonneg (yH - 2)]
  have e1 : yL = 1 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hyL; linarith
  have e2 : yH = 2 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hyH; linarith
  subst e1 e2
  have hcap : cL - 1 / 2 ≤ 5 / 8 := by nlinarith
  have hge : 5 / 8 ≤ cL - 1 / 2 := by
    by_contra hc; push Not at hc
    have hm2 := min_le_right (cH - 2 ^ 2 / 4) (5 / 8)
    rw [min_eq_left (show cL - 1 ^ 2 / 2 ≤ 5 / 8 by nlinarith)] at hT2
    norm_num at hT2
    nlinarith
  have ecL : cL = 9 / 8 := by norm_num at hcap hge ⊢; linarith
  have ecH : cH = 15 / 8 := by norm_num at htot; linarith
  subst ecL ecH
  obtain ⟨T', hT'⟩ := hlt.exists
  exact lt_irrefl _ hT'

/-- **Richness is needed, under G3** (`Tax.Models.mir_rich_needed`): if laissez-faire is the only feasible law, it is
justified and redistributes nothing. -/
theorem mir_rich_needed :
    (econU3 Tax.Alloc {Tax.lf 1 1 0 1 2} fun A b => Tax.Models.wM A 0 b).Justified (Tax.lf 1 1 0 1 2) ∧
      (Tax.lf 1 1 0 1 2).cL = (Tax.lf 1 1 0 1 2).yL :=
  ⟨Contract.justified_of_feasible_eq_singleton rfl, by norm_num [Tax.lf]⟩

/-! ### (a) TU needed and consistent under G3 -/

/-- **The tax-mix contract under G3** (`Tax.Models.taxC` with three states). -/
noncomputable abbrev taxC : Contract world := econU3 Bool Set.univ fun l b => Tax.Models.wTax l 0 b

/-- **TU is needed for (a), under G3** (`Tax.Models.tu_needed`): without lump-sum transfers the effort-tax law is
justified although the rent-tax law is feasible and gives the group a strictly larger total in every state. -/
theorem tu_needed : taxC.Justified false ∧ true ∈ taxC.feasible ∧
    ∀ s, Contract.total taxC Finset.univ false s < Contract.total taxC Finset.univ true s := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, Set.mem_univ _, fun s => ?_⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · refine Contract.not_superior_of_lt (chooser_min (1 / 2)) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econU3_value hT, econU3_value hT]
      norm_num [Tax.Models.wTax]
  · simp [Contract.total, Fin.sum_univ_three, Tax.Models.wTax]
    norm_num

/-- **Model A of `Lex.MarketFailures` under G3**: splits of welfare between the producer and the consumer, every split
with total at most `1/2` feasible, the official at `0`. -/
noncomputable abbrev modelA : Contract world :=
  econU3 MarketFailures.Models.Split MarketFailures.Models.FA fun p b => MarketFailures.Models.wA p 0 b

/-- The group's total in Model A under G3. -/
theorem modelA_total (p : MarketFailures.Models.Split) (s : Fin 3) :
    Contract.total modelA {0, 1} p s = p.1.1 + p.1.2 := by
  simp [Contract.total, MarketFailures.Models.wA]

/-- **TU holds in Model A under G3** (`MarketFailures.Models.modelA_TU`). -/
theorem modelA_TU : Contract.TU modelA {0, 1} := by
  intro p hp p' hp' hge
  have hd := hge 0
  rw [modelA_total, modelA_total] at hd
  obtain ⟨⟨x, y⟩, h1, h2, h3, h4⟩ := p
  obtain ⟨⟨x', y'⟩, h1', h2', h3', h4'⟩ := p'
  have hp2 : x' + y' ≤ 1 / 2 := hp'
  simp only at hd h1 h2 h3 h4 h1' h2' h3' h4'
  refine ⟨⟨(x + (x' + y' - (x + y)) / 2, y + (x' + y' - (x + y)) / 2),
    ⟨by linarith, by linarith, by linarith, by linarith⟩⟩,
    show (x + (x' + y' - (x + y)) / 2) + (y + (x' + y' - (x + y)) / 2) ≤ 1 / 2 by linarith, fun s b => ?_⟩
  rw [modelA_total, modelA_total]
  fin_cases b <;> simp [MarketFailures.Models.wA]

/-- **The premises of (a) are consistent under G3** (`Tax.Models.tu_instance`): in Model A with three states, the
split `(0, 0)`, read as a law that taxes effort fully, is not justified (`Tax.distorting_mix_not_justified`). -/
theorem tu_instance : ¬ modelA.Justified Tax.Models.zeroA := by
  have : Nonempty modelA.State := ⟨(0 : Fin 3)⟩
  refine Tax.distorting_mix_not_justified (G := {0, 1}) (l' := MarketFailures.Models.eqA) (β := 0) (h := 0)
    (R := 0) (x := 1) (tp := 0) (τ := 0) (t := 1) modelA_TU one_pos (Or.inr one_ne_zero)
    (show (1 / 4 : ℝ) + 1 / 4 ≤ 1 / 2 by norm_num) (fun s b hb => ?_) (fun s => ?_)
  · fin_cases b <;> simp_all [MarketFailures.Models.wA]
  · rw [modelA_total, modelA_total]
    simp [Tax.Models.zeroA, MarketFailures.Models.eqA, Tax.surplus]
    norm_num

/-! ### (c) Saving under G3 -/

/-- **The separable saving contract under G3** (`Tax.Models.asC` with three states). -/
noncomputable abbrev asC : Contract world :=
  econU3 Tax.SAlloc {A | Tax.SAdmissible Tax.Models.vLq Tax.Models.vHq Tax.Models.hq Tax.Models.hq 1 1 1 0 A}
    fun A b => Tax.Models.wS Tax.Models.hq A 0 b

/-- **Premise TTS with separability holds under G3** (`Tax.Models.as_twoTypes`). -/
theorem as_twoTypes :
    Tax.TwoTypesS asC {0, 1} Tax.Models.tyM Tax.Models.vLq Tax.Models.vHq Tax.Models.hq Tax.Models.hq 1 0 id where
  wL_pos := by rw [wt_econU3]; norm_num
  wH_pos := by rw [wt_econU3]; norm_num
  inside := fun A s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [Tax.Models.wS, Tax.Models.tyM]
  outside := fun A A' s b hb => by
    fin_cases b <;> simp_all [Tax.Models.wS]
  rich := fun A hA => ⟨A, by rw [wt_econU3, wt_econU3] at hA; exact hA, rfl⟩

/-- **Saving undistorted under G3** (`Tax.Models.as_result`): every justified law with an admissible allocation leaves
both types' saving at its undistorted level. -/
theorem as_result {A : Tax.SAlloc} (h : asC.Justified A)
    (hA : Tax.SAdmissible Tax.Models.vLq Tax.Models.vHq Tax.Models.hq Tax.Models.hq 1 1 1 0 A) :
    A.bL = 1 ∧ A.bH = 1 :=
  Tax.Justified.saving_undistorted as_twoTypes zero_le_one Tax.Models.hq_unique h
    (by rw [wt_econU3, wt_econU3]; exact hA)

/-- **The non-separable saving contract under G3** (`Tax.Models.nsC` with three states). -/
noncomputable abbrev nsC : Contract world :=
  econU3 Tax.SAlloc {A | Tax.SAdmissible Tax.Models.vLq Tax.Models.vHq Tax.Models.hq Tax.Models.hq' 1 1 1 (-20) A}
    fun A b => Tax.Models.wS Tax.Models.hq' A 0 b

/-- **Every premise of the saving result but separability holds under G3** (`Tax.Models.ns_twoTypes`). -/
theorem ns_twoTypes :
    Tax.TwoTypesS nsC {0, 1} Tax.Models.tyM Tax.Models.vLq Tax.Models.vHq Tax.Models.hq Tax.Models.hq' 1 (-20)
      id where
  wL_pos := by rw [wt_econU3]; norm_num
  wH_pos := by rw [wt_econU3]; norm_num
  inside := fun A s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [Tax.Models.wS, Tax.Models.tyM]
  outside := fun A A' s b hb => by
    fin_cases b <;> simp_all [Tax.Models.wS]
  rich := fun A hA => ⟨A, by rw [wt_econU3, wt_econU3] at hA; exact hA, rfl⟩

/-- The veil's value of an allocation in the non-separable contract under G3, from the horizon `1` on. -/
theorem ns_value {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (A : Tax.SAlloc) :
    nsC.value T φ A = 3 * (φ (Tax.SUL Tax.Models.vLq Tax.Models.hq A) +
      φ (Tax.SUH Tax.Models.vHq Tax.Models.hq' A) + φ 0) := by
  rw [econU3_value hT]
  simp [Tax.Models.wS]

/-- **A justified law of the non-separable contract taxes the low type's saving, under G3**
(`Tax.Models.Ans_justified`). -/
theorem Ans_justified : nsC.Justified Tax.Models.Ans := by
  refine ⟨Tax.Models.Ans_admissible, fun A' hA' hsup => ?_⟩
  obtain ⟨hpref, φ, hφ, hlt⟩ := hsup
  obtain ⟨T, hT, hT1⟩ := ((hpref.apply (fun z => min z (155 / 12)) (chooser_min _)).and
    (Filter.eventually_ge_atTop 1)).exists
  rw [ns_value hT1, ns_value hT1] at hT
  have hUL : Tax.SUL Tax.Models.vLq Tax.Models.hq Tax.Models.Ans = 155 / 12 := by
    norm_num [Tax.SUL, Tax.Models.Ans, Tax.Models.vLq, Tax.Models.hq]
  have hUH : Tax.SUH Tax.Models.vHq Tax.Models.hq' Tax.Models.Ans = 469 / 36 := by
    norm_num [Tax.SUH, Tax.Models.Ans, Tax.Models.vHq, Tax.Models.hq']
  rw [hUL, hUH] at hT
  have hb := (Tax.Models.ns_bound hA').1
  have hge : 155 / 12 ≤ Tax.SUL Tax.Models.vLq Tax.Models.hq A' := by
    by_contra hc; push Not at hc
    have := min_le_right (Tax.SUH Tax.Models.vHq Tax.Models.hq' A') (155 / 12)
    rw [min_eq_left hc.le] at hT
    norm_num at hT
    linarith
  have hA'eq : A' = Tax.Models.Ans := (Tax.Models.ns_bound hA').2 (le_antisymm hb hge)
  subst hA'eq
  obtain ⟨T', hT'⟩ := hlt.exists
  exact lt_irrefl _ hT'

/-- **Separability is needed for (c), under G3** (`Tax.Models.separability_needed`). -/
theorem separability_needed :
    nsC.Justified Tax.Models.Ans ∧ Tax.Models.Ans.bL ≠ 1 ∧
      (∀ b, b ≠ 1 → Tax.Models.hq b - 1 * b < Tax.Models.hq 1 - 1 * 1) ∧ Tax.Models.hq 1 ≠ Tax.Models.hq' 1 :=
  ⟨Ans_justified, by norm_num [Tax.Models.Ans], Tax.Models.hq_unique,
    by norm_num [Tax.Models.hq, Tax.Models.hq']⟩

/-! ### (d) Heirs under G3 -/

/-- **The heirs contract under G3** (`Tax.Models.heC` with three states). -/
noncomputable abbrev heC : Contract world :=
  econU3 (ℝ × ℝ) {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} fun p b => Tax.Models.wHe p 0 b

/-- **Premise HE holds under G3** (`Tax.Models.he_heirs`). -/
theorem he_heirs : Tax.Heirs heC {0, 1} Tax.Models.tyM 1 4 0 2 (fun t τ => (t, τ)) where
  wL_pos := by rw [wt_econU3]; norm_num
  wH_pos := by rw [wt_econU3]; norm_num
  inside := fun t τ s b hb => by
    rw [wt_econU3, wt_econU3]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [Tax.Models.wHe, Tax.Models.tyM]
  outside := fun t τ t' τ' s b hb => by
    fin_cases b <;> simp_all [Tax.Models.wHe]
  feasible := fun t τ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩
  x_nonneg := by norm_num
  x_le := by norm_num
  A_le := by norm_num

/-- The veil's value of a pair of rates in the heirs contract under G3, from the horizon `1` on. -/
theorem he_value {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (p : ℝ × ℝ) :
    heC.value T φ p = 3 * (φ (Tax.Models.wHe p 0 0) + φ (Tax.Models.wHe p 0 1) + φ 0) := by
  rw [econU3_value hT]
  simp [Tax.Models.wHe]

/-- **A justified law of the heirs contract under G3 taxes inheritances at `100%` and earnings at `3/8 < 1/2`**
(`Tax.Models.he_justified`). -/
theorem he_justified : heC.Justified (3 / 8, 1) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, fun p' hp' hsup => ?_⟩
  obtain ⟨hpref, φ, hφ, hlt⟩ := hsup
  obtain ⟨T, hT, hT1⟩ := ((hpref.apply (fun z => min z (57 / 32)) (chooser_min _)).and
    (Filter.eventually_ge_atTop 1)).exists
  rw [he_value hT1, he_value hT1] at hT
  have hL : Tax.Models.wHe (3 / 8, 1) 0 0 = 57 / 32 := by
    norm_num [Tax.Models.wHe, Tax.heir, Tax.wmean]
  have hH : Tax.Models.wHe (3 / 8, 1) 0 1 = 303 / 128 := by
    norm_num [Tax.Models.wHe, Tax.heir, Tax.wmean]
  rw [hL, hH] at hT
  have hb := (Tax.Models.he_bound hp').1
  have hge : 57 / 32 ≤ Tax.Models.wHe p' 0 0 := by
    by_contra hc; push Not at hc
    have := min_le_right (Tax.Models.wHe p' 0 1) (57 / 32)
    rw [min_eq_left hc.le] at hT
    norm_num at hT
    linarith
  have hp'eq : p' = (3 / 8, 1) := (Tax.Models.he_bound hp').2 (le_antisymm hb hge)
  subst hp'eq
  obtain ⟨T', hT'⟩ := hlt.exists
  exact lt_irrefl _ hT'

/-! ### (e) Competition under G3 -/

/-- **The competition contract under G3** (`Tax.Models.raceC` with three states). -/
noncomputable abbrev raceC : Contract world := econU3 Bool Set.univ fun l b => Tax.Models.wRace l 0 b

/-- **The race is rejected under G3** (`Tax.Models.race_model`): the local rate `tNash = 1` is the uniform
equilibrium of local choices, and the race law is not justified. -/
theorem race_model :
    (∀ i x, Tax.Wj 10 1 1 2 (Function.update (fun _ : Fin 2 => Tax.tNash (Fin 2) 1 1 2) i x) i ≤
      Tax.Wj 10 1 1 2 (fun _ : Fin 2 => Tax.tNash (Fin 2) 1 1 2) i) ∧ ¬ raceC.Justified false :=
  ⟨(Tax.symmetric_nash (by norm_num) (by norm_num) (by simp)).1,
    Tax.race_not_justified (home := Tax.Models.homeM) (tC := 9) (lco := true) (fun s b => rfl) (fun s b => rfl)
      (Set.mem_univ _) one_pos (by norm_num) (by rw [Tax.Models.tNash_model]; norm_num) (0 : Fin 3) (0 : B3)⟩

/-- **A uniform land tax is rejected under G3** (`Tax.Models.land_model`). -/
theorem land_model : ¬ (econU3 Bool Set.univ fun l b => Tax.Models.wLand l 0 b).Justified false :=
  Tax.uniform_land_not_justified (home := fun b => decide (b = 1)) (fun s b => rfl) (fun s b => rfl)
    (Set.mem_univ true) (by norm_num) (by norm_num) one_pos one_pos (by norm_num) (by norm_num) (0 : Fin 3)
    (1 : B3) (0 : B3) (by decide) (by decide)

/-- **Every Lex.Tax model, restated, carries G3.** The Mirrlees, tax-mix, Model A, saving (separable and not), heirs,
competition and land contracts with three states each satisfy `BadMinority`. -/
theorem models_badMinority :
    BadMinority mirC ∧ BadMinority taxC ∧ BadMinority modelA ∧ BadMinority asC ∧ BadMinority nsC ∧
      BadMinority heC ∧ BadMinority raceC ∧
      BadMinority (econU3 Bool Set.univ fun l b => Tax.Models.wLand l 0 b) :=
  ⟨econU3_badMinority, econU3_badMinority, econU3_badMinority, econU3_badMinority, econU3_badMinority,
    econU3_badMinority, econU3_badMinority, econU3_badMinority⟩

end Tax3

/-! ## 2. Lex.Courts's court world with three individuals -/

namespace Courts3

open Worlds (humans upto_humans)
open Courts (mass errAfter)

open Classical in
/-- **The court world with three individuals** (`Courts.court` restated). Individual `0` is a litigant, `1` a
taxpayer, `2` a third individual whom the court's laws do not touch. A state `(k, z)` says which individual is the bad
actor (`k`, one per state: `Worlds.oneBad 3`) and the luck of the case (`z`, with chance `luck z`); each state has
chance `luck z / 3`, so each individual is bad with chance `1/3` (G1, G2, G3). The laws are any type `L`, the feasible
ones any set; welfare is minus a suffering `σ ≥ 0`. Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev court (n : ℕ) (luck : Fin (n + 1) → ℝ) (hluck : ∀ z, 0 < luck z) (L : Type) (feas : Set L)
    (σ : L → Fin 3 × Fin (n + 1) → Fin 3 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) : Contract (humans 3) where
  Law := L
  feasible := feas
  State := Fin 3 × Fin (n + 1)
  states := univ
  mem_states := mem_univ
  prob s := luck s.2 / 3
  prob_pos s := div_pos (hluck s.2) three_pos
  bad s b := Worlds.oneBad 3 s.1 b
  bad_actor _ _ _ := trivial
  some_bad s := ⟨s.1, rfl⟩
  some_good s := (Worlds.oneBad_some_good (by norm_num) s.1).imp fun _ hb => ⟨trivial, hb⟩
  bad_possible b _ := by
    obtain ⟨⟨s, hs⟩, s', hs'⟩ := Worlds.oneBad_possible (n := 3) (by norm_num) b
    exact ⟨⟨(s, 0), hs⟩, (s', 0), hs'⟩
  bad_chance_eq b b' _ _ := by
    rw [Finset.sum_filter, Finset.sum_filter]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.oneBad]
    fin_cases b <;> fin_cases b' <;> simp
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
  suffering_nonneg := hσ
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
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b x := if x = () then -σ l s b else -σ l s b - 1
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := by simp
  selfish _ _ := True
  self_interest _ _ _ _ _ x := by cases x; exact le_rfl
  mostly_selfish _ _ := by
    have h : 0 < ∑ s ∈ (univ : Finset (Fin 3 × Fin (n + 1))), luck s.2 / 3 :=
      sum_pos (fun s _ => div_pos (hluck s.2) three_pos) univ_nonempty
    simp only [filter_true]
    linarith
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ hl _ := hl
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

/-- **The court world with three individuals carries G3** (contrast `Courts.court_not_badMinority`): each individual is
bad with chance `1/3`. -/
theorem court_badMinority (n : ℕ) (luck : Fin (n + 1) → ℝ) (hluck : ∀ z, 0 < luck z) (L : Type) (feas : Set L)
    (σ : L → Fin 3 × Fin (n + 1) → Fin 3 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) :
    BadMinority (court n luck hluck L feas σ hσ) :=
  BadMinority.of_unique (by simp) (fun _ => trivial) fun s => ⟨s.1, rfl, fun _ h => h⟩

/-- In the appeal models with three individuals, the case of luck `z` goes wrong with `m` layers of review when
`z + m < 3`: chance `1/2, 1/4, 1/8` for `m = 0, 1, 2` (`Courts.mass_court4`). -/
theorem mass_court4 {L : Type} {feas : Set L} {σ : L → Fin 3 × Fin 4 → Fin 3 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b}
    {m : ℕ} (hm : m ≤ 2) (b : Fin 3) :
    mass (court 3 Courts.luck4 Courts.luck4_pos L feas σ hσ) (fun s _ => (s.2 : ℕ) + m < 3) b =
      errAfter (1 / 2) (1 / 2) 0 m := by
  interval_cases m <;>
    simp [mass, Fintype.sum_prod_type, Fin.sum_univ_four, Courts.luck4, errAfter] <;> norm_num

/-- Every state's chances add up to one, in the appeal models with three individuals. -/
theorem total_court4 {L : Type} {feas : Set L} {σ : L → Fin 3 × Fin 4 → Fin 3 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b}
    (τ : ℝ) : ∑ s ∈ (court 3 Courts.luck4 Courts.luck4_pos L feas σ hσ).states,
      (court 3 Courts.luck4 Courts.luck4_pos L feas σ hσ).prob s * τ = τ := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_four, Courts.luck4]
  ring

/-! ### The two-law models with three individuals -/

/-- **Three laws** (`Courts.σD` with a third individual): `0`, no reform; `1`, the reform funded by the taxpayer
(`τ`); `2`, the same reform paid by the litigant. Individual `2` is untouched. -/
noncomputable def σD (τ : ℝ) (l : Fin 3) (s : Fin 3 × Fin 4) (b : Fin 3) : ℝ :=
  if b = 0 then 1 + (if l = 2 then τ else 0) + (if (s.2 : ℕ) + (if l = 0 then 0 else 1) < 3 then 1 else 0)
  else if b = 1 then (if l = 1 then τ else 0) else 0

/-- The suffering of the two-law court models is never negative. -/
theorem σD_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (l : Fin 3) (s : Fin 3 × Fin 4) (b : Fin 3) : 0 ≤ σD τ l s b := by
  unfold σD
  split_ifs <;> linarith

/-- The two-law court model with three individuals and feasible laws `feas`. -/
noncomputable abbrev CD (τ : ℝ) (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : Contract (humans 3) :=
  court 3 Courts.luck4 Courts.luck4_pos (Fin 3) feas (σD τ) (σD_nonneg hτ)

/-- The litigant and the taxpayer are different individuals. -/
theorem disj01 : Disjoint ({0} : Finset (Fin 3)) {1} := Finset.disjoint_singleton.2 (by decide)

/-- The third individual is neither a party nor a payer. -/
theorem eq_two {b : Fin 3} (h0 : b ∉ ({0} : Finset (Fin 3))) (h1 : b ∉ ({1} : Finset (Fin 3))) : b = 2 := by
  fin_cases b <;> simp_all

/-- **The reform, publicly funded**, with three individuals (`Courts.RD`). -/
noncomputable def RD (τ : ℝ) (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : Courts.Reform (CD τ hτ feas) 0 1 where
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  wrong s _ := (s.2 : ℕ) + 0 < 3
  wrong' s _ := (s.2 : ℕ) + 1 < 3
  party_l s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σD τ 0 s 0 = _
    simp only [σD]
    split_ifs <;> norm_num at *
  party_l' s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σD τ 1 s 0 = _
    simp only [σD]
    split_ifs <;> norm_num at *
  cost _ _ := τ
  cost_nonneg _ _ := hτ
  payer_l' s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σD τ 1 s 1 = -σD τ 0 s 1 - τ
    simp [σD]
  other s b hb hj := by
    rw [eq_two hb hj]
    show -σD τ 1 s 2 = -σD τ 0 s 2
    simp [σD]

/-- The publicly funded reform is progressive when it costs the taxpayer at most 1: the taxpayer stays at or above
every party. -/
theorem RD_progressive {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (feas : Set (Fin 3)) : (RD τ hτ feas).Progressive := by
  intro s j hj
  rw [Finset.mem_singleton.1 hj]
  show (-1 : ℝ) ≤ -σD τ 1 s 1
  simp [σD]
  exact hτ1

/-- The reform halves the litigant's rate of wrong decisions, from `1/2` to `1/4`, with three individuals as with
two. -/
theorem RD_rates {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) :
    ∀ b ∈ (RD τ hτ feas).parties, mass (CD τ hτ feas) (RD τ hτ feas).wrong b = 1 / 2 * 1 ∧
      mass (CD τ hτ feas) (RD τ hτ feas).wrong' b = 1 / 4 * 1 := by
  intro b _
  refine ⟨?_, ?_⟩
  · rw [show (RD τ hτ feas).wrong = fun s _ => (s.2 : ℕ) + 0 < 3 from rfl, mass_court4 (by norm_num)]
    norm_num [errAfter]
  · rw [show (RD τ hτ feas).wrong' = fun s _ => (s.2 : ℕ) + 1 < 3 from rfl, mass_court4 (by norm_num)]
    norm_num [errAfter]

/-- The litigant's stake in the reform is 1. -/
theorem RD_stake {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : (RD τ hτ feas).stake (fun _ => 1) = 1 := by
  simp [Courts.Reform.stake, RD]

/-- The reform's expected burden on the taxpayer is its cost `τ`. -/
theorem RD_burden {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : (RD τ hτ feas).burden = τ := by
  unfold Courts.Reform.burden
  rw [show (RD τ hτ feas).payers = {1} from rfl, Finset.sum_singleton]
  show 1 * _ = τ
  rw [one_mul]
  exact total_court4 τ

/-- The reform's expected gain to the litigant is `1/4`. -/
theorem RD_gain {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : (RD τ hτ feas).gain = 1 / 4 := by
  rw [Courts.Reform.gain_rates _ (RD_rates hτ feas), RD_stake]
  norm_num

/-- **The same reform, its cost moved from the litigant to the taxpayer**, with three individuals (`Courts.TD`). -/
noncomputable def TD (τ : ℝ) (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : Courts.Transfer (CD τ hτ feas) 2 1 where
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  fee _ _ := τ
  tax _ _ := τ
  fee_nonneg _ _ := hτ
  tax_nonneg _ _ := hτ
  party_l' s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σD τ 1 s 0 = -σD τ 2 s 0 + τ
    simp only [σD]
    split_ifs <;> norm_num at *
    ring
  party_le s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σD τ 1 s 0 ≤ -1
    simp only [σD]
    split_ifs <;> norm_num at *
  payer_l' s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σD τ 1 s 1 = -σD τ 2 s 1 - τ
    simp [σD]
  other s b hb hj := by
    rw [eq_two hb hj]
    show -σD τ 1 s 2 = -σD τ 2 s 2
    simp [σD]

/-- Moving the reform's cost to the taxpayer is progressive when it is at most 1. -/
theorem TD_progressive {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (feas : Set (Fin 3)) :
    (TD τ hτ feas).Progressive := by
  intro s j hj
  rw [Finset.mem_singleton.1 hj]
  show (-1 : ℝ) ≤ -σD τ 1 s 1
  simp [σD]
  exact hτ1

/-- The litigant's expected relief from the transfer is `τ`. -/
theorem TD_relief {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : (TD τ hτ feas).relief = τ := by
  unfold Courts.Transfer.relief
  rw [show (TD τ hτ feas).parties = {0} from rfl, Finset.sum_singleton]
  show 1 * _ = τ
  rw [one_mul]
  exact total_court4 τ

/-- The taxpayer's expected levy from the transfer is `τ`. -/
theorem TD_levy {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : (TD τ hτ feas).levy = τ := by
  unfold Courts.Transfer.levy
  rw [show (TD τ hτ feas).payers = {1} from rfl, Finset.sum_singleton]
  show 1 * _ = τ
  rw [one_mul]
  exact total_court4 τ

/-- **Consistency under G3** (`Courts.model_public_reform`). With a cost `0 < τ < 1/4`, all three laws feasible and
three individuals (G3 holds, `court_badMinority`), the veil chooses the publicly funded reform: law `1` is justified,
neither no reform (`0`) nor the reform paid by the litigant (`2`) is. -/
theorem model_public_reform {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < 1 / 4) :
    (CD τ hτ0.le Set.univ).Justified 1 ∧ ¬ (CD τ hτ0.le Set.univ).Justified 0 ∧
      ¬ (CD τ hτ0.le Set.univ).Justified 2 := by
  have hp := RD_progressive hτ0.le (by linarith) Set.univ
  have hl : (RD τ hτ0.le Set.univ).Lowers :=
    Courts.Reform.lowers_of_rates _ (RD_rates hτ0.le Set.univ) (by norm_num) (fun _ _ => zero_le_one)
  have hsup10 : (CD τ hτ0.le Set.univ).Superior 1 0 :=
    (RD τ hτ0.le Set.univ).superior hp hl (by rw [RD_burden, RD_gain]; exact hτ)
  have hsup12 : (CD τ hτ0.le Set.univ).Superior 1 2 :=
    (TD τ hτ0.le Set.univ).superior (TD_progressive hτ0.le (by linarith) Set.univ)
      (by rw [TD_levy, TD_relief]) (by rw [TD_relief]; exact hτ0)
  refine ⟨⟨trivial, fun k _ hk => ?_⟩, fun hj => hj.2 1 trivial hsup10, fun hj => hj.2 1 trivial hsup12⟩
  fin_cases k
  · exact (RD τ hτ0.le Set.univ).not_superior_back hp (by rw [RD_gain]; norm_num) hk
  · exact Contract.superior_irrefl _ hk
  · exact Contract.superior_asymm hsup12 hk

/-- **Progressive funding is needed, under G3** (`Courts.progressive_needed`): with only the litigant-funded reform on
offer, the law without it is justified, though the utilitarian strictly prefers the reform. -/
theorem progressive_needed {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < 1 / 4) :
    (CD τ hτ0.le {0, 2}).Justified 0 ∧
      ∀ T, (CD τ hτ0.le {0, 2}).value T id 0 < (CD τ hτ0.le {0, 2}).value T id 2 := by
  constructor
  · refine ⟨Or.inl rfl, fun k hk => ?_⟩
    rcases hk with rfl | hk
    · exact Contract.superior_irrefl _
    · rw [Set.mem_singleton_iff.1 hk]
      refine Courts.self_funded_not_superior (w := -1) (L := 1) (fee := τ) (b₀ := 0) (s₀ := (0, 0)) ?_ ?_ hτ0
      · intro s b
        show (-1 : ℝ) - 1 ≤ -σD τ 0 s b
        simp only [σD]
        split_ifs <;> norm_num at *
      · show -σD τ 2 (0, 0) 0 = -1 - 1 - τ
        simp [σD]
        ring
  · intro T
    have h1 := (RD τ hτ0.le {0, 2}).value_id_sub (T := T) (by simp [upto_humans]) (by simp [upto_humans])
    have h2 := (TD τ hτ0.le {0, 2}).value_id_sub (T := T) (by simp [upto_humans]) (by simp [upto_humans])
    rw [RD_gain, RD_burden] at h1
    rw [TD_relief, TD_levy] at h2
    linarith

/-- **Worth the cost is needed, under G3** (`Courts.worth_needed`). -/
theorem worth_needed {τ : ℝ} (hτ0 : 1 / 4 < τ) (hτ1 : τ ≤ 1) :
    (CD τ (by linarith) {0, 1}).Justified 0 ∧ (RD τ (by linarith) {0, 1}).Progressive :=
  ⟨(RD τ (by linarith) {0, 1}).justified_old rfl (by rw [RD_gain, RD_burden]; exact hτ0),
    RD_progressive (by linarith) hτ1 _⟩

/-- **Each part's two-law hypotheses are consistent under G3** (`Courts.parts_consistent`): in the model with
`τ = 1/8` and three individuals, the publicly funded reform receives the verdict of `appeal_prefers_iff`,
`insulation_superior`, `random_assignment_superior`, `adversarial_prefers` and `counsel_superior`. -/
theorem parts_consistent :
    (CD (1 / 8) (by norm_num) Set.univ).Prefers 1 0 ∧ (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧
      (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧ (CD (1 / 8) (by norm_num) Set.univ).Prefers 1 0 ∧
      (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hc : ∀ b ∈ (RD (1 / 8) (by norm_num) Set.univ).parties, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) b :=
    fun _ _ => zero_le_one
  have hr := RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have hb : (RD (1 / 8) (by norm_num) Set.univ).burden = 1 / 8 := RD_burden _ _
  have hs : (RD (1 / 8) (by norm_num) Set.univ).stake (fun _ => 1) = 1 := RD_stake _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (Courts.appeal_prefers_iff (e := 1 / 2) (r := 1 / 2) (e' := 0) _ hp hc (fun b hb' => ?_)
      (by norm_num)).2 ?_
    · rw [(hr b hb').1, (hr b hb').2]; norm_num [errAfter]
    · rw [hb, hs]; norm_num
  · refine Courts.insulation_superior (e₀ := 1 / 4) (β := 1 / 3) _ hp hc (by norm_num) (by norm_num)
      (fun b hb' => ?_) ?_
    · rw [(hr b hb').1, (hr b hb').2]; norm_num
    · rw [hb, hs]; norm_num
  · refine Courts.random_assignment_superior (p := 1 / 2) (e₀ := 0) (N := 2) _ hp hc (by norm_num) (by norm_num)
      (by norm_num) (fun b hb' => ?_) ?_
    · rw [(hr b hb').1, (hr b hb').2]; norm_num
    · rw [hb, hs]; norm_num
  · refine Courts.adversarial_prefers (α := 1 / 2) (β := 0) _ hp hc (by norm_num) (fun b hb' => ?_) ?_
    · rw [(hr b hb').1, (hr b hb').2]; norm_num
    · rw [hb, hs]; norm_num
  · refine Courts.counsel_superior (eu := 1 / 2) (ec := 1 / 4) _ hp hc (by norm_num) (fun b hb' => hr b hb') ?_
    rw [hb, hs]; norm_num

/-! ### The ladder models with three individuals -/

/-- **Layers of review** (`Courts.σA` with a third, untouched individual). -/
noncomputable def σA (τ : ℝ) (m : ℕ) (s : Fin 3 × Fin 4) (b : Fin 3) : ℝ :=
  if b = 0 then 1 + (if (s.2 : ℕ) + m < 3 then 1 else 0) else if b = 1 then m * τ else 0

/-- The suffering of the appeal ladder models is never negative. -/
theorem σA_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) (s : Fin 3 × Fin 4) (b : Fin 3) : 0 ≤ σA τ m s b := by
  unfold σA
  split_ifs <;> positivity

/-- The appeal ladder model with three individuals: zero, one or two layers of review are feasible. -/
noncomputable abbrev CA (τ : ℝ) (hτ : 0 ≤ τ) : Contract (humans 3) :=
  court 3 Courts.luck4 Courts.luck4_pos ℕ {m | m ≤ 2} (σA τ) (σA_nonneg hτ)

/-- The ladder of the appeal model with three individuals (`Courts.LA`). -/
noncomputable def LA (τ : ℝ) (hτ : 0 ≤ τ) : Courts.Ladder (CA τ hτ) where
  lay m := m
  K := 2
  feasible_lay _ hm := hm
  only_lay l hl := ⟨l, hl, rfl⟩
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  case _ := 1
  case_nonneg _ _ := zero_le_one
  E := errAfter (1 / 2) (1 / 2) 0
  wrong m s _ := (s.2 : ℕ) + m < 3
  wrong_mass m hm b _ := (mass_court4 hm b).trans (mul_one _).symm
  party m _ s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σA τ m s 0 = _
    simp only [σA]
    split_ifs <;> norm_num at *
  tax _ _ := τ
  tax_nonneg _ _ := hτ
  payer m _ s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σA τ m s 1 = -σA τ 0 s 1 - m * τ
    simp [σA]
  other m _ s b hb hj := by
    rw [eq_two hb hj]
    show -σA τ m s 2 = -σA τ 0 s 2
    simp [σA]

/-- The appeal ladder is progressive when a layer costs at most `1/2`. -/
theorem LA_progressive {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2) : (LA τ hτ).Progressive := by
  intro s j hj
  rw [Finset.mem_singleton.1 hj]
  show (-1 : ℝ) ≤ -σA τ 2 s 1
  simp only [σA]
  norm_num
  linarith

/-- The litigant's stake in the appeal ladder is 1. -/
theorem LA_stake {τ : ℝ} (hτ : 0 ≤ τ) : (LA τ hτ).stake = 1 := by
  simp [Courts.Ladder.stake, LA]

/-- Each layer of review costs the taxpayer `τ` in expectation. -/
theorem LA_perRung {τ : ℝ} (hτ : 0 ≤ τ) : (LA τ hτ).perRung = τ := by
  unfold Courts.Ladder.perRung
  rw [show (LA τ hτ).payers = {1} from rfl, Finset.sum_singleton]
  show 1 * _ = τ
  rw [one_mul]
  exact total_court4 τ

/-- **The veil's number of layers under G3** (`Courts.model_appeal_layers`): with layers costing `3/16` of a wrong
decision and three individuals, exactly one or two layers of review are justified. -/
theorem model_appeal_layers (n : ℕ) (hn : n ≤ 2) : (CA (3 / 16) (by norm_num)).Justified n ↔ 1 ≤ n := by
  have hD : (0 : ℝ) < 1 / 2 * (1 / 2) - (1 - 1 / 2) * 0 := by norm_num
  have hρ0 : (0 : ℝ) < 1 - 1 / 2 - 0 := by norm_num
  exact Courts.Ladder.justified_iff (Lad := LA (3 / 16) (by norm_num)) (k := 1)
    (LA_progressive (by norm_num) (by norm_num)) (Courts.errAfter_strictAnti hD hρ0)
    (Courts.drop_errAfter_antitone hD.le hρ0.le (by norm_num)) (by rw [LA_stake]; norm_num)
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [LA_perRung, LA_stake, show (LA (3 / 16) (by norm_num)).E = errAfter (1 / 2) (1 / 2) 0 from rfl,
        Courts.drop_errAfter_zero]
      norm_num)
    (by
      rw [LA_perRung, LA_stake, show (LA (3 / 16) (by norm_num)).E = errAfter (1 / 2) (1 / 2) 0 from rfl,
        Courts.drop_errAfter]
      norm_num) hn

/-! ### The bench models with three individuals -/

/-- **Bench size** (`Courts.σB` with a third, untouched individual). -/
noncomputable def σB (τ : ℝ) (m : ℕ) (s : Fin 3 × Fin 3) (b : Fin 3) : ℝ :=
  if b = 0 then 1 + (if (s.2 : ℕ) + m < 2 then 1 else 0) else if b = 1 then m * τ else 0

/-- The suffering of the bench models is never negative. -/
theorem σB_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) (s : Fin 3 × Fin 3) (b : Fin 3) : 0 ≤ σB τ m s b := by
  unfold σB
  split_ifs <;> positivity

/-- The bench model with three individuals (luck `Courts.luck3`): a single judge or a bench of three. -/
noncomputable abbrev CB (τ : ℝ) (hτ : 0 ≤ τ) : Contract (humans 3) :=
  court 2 Courts.luck3 Courts.luck3_pos ℕ {m | m ≤ 1} (σB τ) (σB_nonneg hτ)

/-- In the bench model with three individuals, a bench of `2m + 1` (`m ≤ 1`) errs with chance `1 - R m`, `R` the
jury sequence at `3/4` (`Courts.mass_bench`). -/
theorem mass_bench {τ : ℝ} {hτ : 0 ≤ τ} {m : ℕ} (hm : m ≤ 1) (b : Fin 3) :
    mass (CB τ hτ) (fun s _ => (s.2 : ℕ) + m < 2) b = 1 - Courts.juryRec (3 / 4) m := by
  interval_cases m <;>
    simp [mass, Fintype.sum_prod_type, Fin.sum_univ_three, Courts.luck3, Courts.juryRec] <;> norm_num

/-- The ladder of the bench model with three individuals (`Courts.LB`). -/
noncomputable def LB (τ : ℝ) (hτ : 0 ≤ τ) : Courts.Ladder (CB τ hτ) where
  lay m := m
  K := 1
  feasible_lay _ hm := hm
  only_lay l hl := ⟨l, hl, rfl⟩
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  case _ := 1
  case_nonneg _ _ := zero_le_one
  E m := 1 - Courts.juryRec (3 / 4) m
  wrong m s _ := (s.2 : ℕ) + m < 2
  wrong_mass m hm b _ := (mass_bench hm b).trans (mul_one _).symm
  party m _ s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σB τ m s 0 = _
    simp only [σB]
    split_ifs <;> norm_num at *
  tax _ _ := τ
  tax_nonneg _ _ := hτ
  payer m _ s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σB τ m s 1 = -σB τ 0 s 1 - m * τ
    simp [σB]
  other m _ s b hb hj := by
    rw [eq_two hb hj]
    show -σB τ m s 2 = -σB τ 0 s 2
    simp [σB]

/-- **The veil's bench size under G3** (`Courts.model_bench`): judges right with chance `3/4`, two judges costing
`1/16`; with three individuals the bench of three is justified and the single judge is not. -/
theorem model_bench (n : ℕ) (hn : n ≤ 1) : (CB (1 / 16) (by norm_num)).Justified n ↔ 1 ≤ n := by
  have hR := Courts.juryRec_law (3 / 4)
  have hq : (1 : ℝ) / 2 < 3 / 4 := by norm_num
  have hq1 : (3 : ℝ) / 4 < 1 := by norm_num
  have hp : (LB (1 / 16) (by norm_num)).Progressive := by
    intro s j hj
    rw [Finset.mem_singleton.1 hj]
    show (-1 : ℝ) ≤ -σB (1 / 16) 1 s 1
    simp only [σB]
    norm_num
  have hstake : (LB (1 / 16) (by norm_num)).stake = 1 := by simp [Courts.Ladder.stake, LB]
  have hrung : (LB (1 / 16) (by norm_num)).perRung = 1 / 16 := by
    unfold Courts.Ladder.perRung
    rw [show (LB (1 / 16) (by norm_num)).payers = {1} from rfl, Finset.sum_singleton]
    show 1 * ∑ s : Fin 3 × Fin 3, Courts.luck3 s.2 / 3 * (1 / 16) = 1 / 16
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, Courts.luck3]
    norm_num
  have hE : (LB (1 / 16) (by norm_num)).E = fun m => 1 - Courts.juryRec (3 / 4) m := rfl
  exact Courts.Ladder.justified_iff (Lad := LB (1 / 16) (by norm_num)) (k := 1) hp
    (by rw [hE]; exact Courts.benchErr_strictAnti hR hq hq1)
    (by rw [hE]; exact Courts.benchErr_drop_antitone hR hq hq1)
    (by rw [hstake]; norm_num)
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [hrung, hstake, hE, Courts.drop_benchErr, hR.2 0]
      norm_num)
    (by
      rw [hrung, hstake, hE, Courts.drop_benchErr, hR.2 1]
      norm_num) hn

/-! ### The bench under G3: competence from the chance of being good

`Courts.bench_size_of_badMinority` reads a judge's competence as its chance of being good, `1 − pBad/mass`, and
needs G3. Its original court world has two actors and cannot carry G3 (`Courts.court_not_badMinority`). Here it is
instantiated: in the court world with three individuals each is good with chance `2/3`, and a bench whose judges are
right exactly when good gives the veil's bench size through G3, with no competence assumed. -/

/-- The luck of a case in the G3 bench model: chances `7/27`, `2/27`, `2/3`. A case of luck `z` goes wrong before a
bench of `2m + 1` when `z + m < 2`: with chance `1/3` before one judge and `7/27` before three, Condorcet's jury at
competence `2/3`. -/
noncomputable def luckG : Fin 3 → ℝ := ![7 / 27, 2 / 27, 2 / 3]

/-- Every luck of a case in the G3 bench model has a positive chance. -/
theorem luckG_pos (z : Fin 3) : 0 < luckG z := by fin_cases z <;> norm_num [luckG]

/-- **The G3 bench model**: the court world with three individuals, luck `luckG`, a single judge or a bench of
three feasible, two judges costing the taxpayer `τ`. -/
noncomputable abbrev CG (τ : ℝ) (hτ : 0 ≤ τ) : Contract (humans 3) :=
  court 2 luckG luckG_pos ℕ {m | m ≤ 1} (σB τ) (σB_nonneg hτ)

open Classical in
/-- **In the G3 bench model every actor is good with chance `2/3`**: a judge's competence read as its chance of being
good (`1 − pBad/mass`, as in `Courts.bench_size_of_badMinority`) is `2/3`. -/
theorem CG_competence {τ : ℝ} {hτ : 0 ≤ τ} :
    1 - (CG τ hτ).pBad 0 / ∑ s ∈ (CG τ hτ).states, (CG τ hτ).prob s = 2 / 3 := by
  simp only [Contract.pBad]
  rw [Finset.sum_filter]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, luckG, Worlds.oneBad]
  norm_num

/-- In the G3 bench model a bench of `2m + 1` (`m ≤ 1`) errs with chance `1 − jury(2/3, m)`. -/
theorem mass_benchG {τ : ℝ} {hτ : 0 ≤ τ} {m : ℕ} (hm : m ≤ 1) (b : Fin 3) :
    mass (CG τ hτ) (fun s _ => (s.2 : ℕ) + m < 2) b = 1 - Majority.jury (2 / 3) m := by
  interval_cases m
  · rw [Majority.jury_zero]
    simp [mass, Fintype.sum_prod_type, Fin.sum_univ_three, luckG]
    norm_num
  · rw [Majority.jury_one]
    simp [mass, Fintype.sum_prod_type, luckG]
    norm_num

/-- The ladder of the G3 bench model, its rate of error the jury at a judge's chance of being good. -/
noncomputable def LG (τ : ℝ) (hτ : 0 ≤ τ) : Courts.Ladder (CG τ hτ) where
  lay m := m
  K := 1
  feasible_lay _ hm := hm
  only_lay l hl := ⟨l, hl, rfl⟩
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  case _ := 1
  case_nonneg _ _ := zero_le_one
  E m := 1 - Majority.jury (1 - (CG τ hτ).pBad 0 / ∑ s ∈ (CG τ hτ).states, (CG τ hτ).prob s) m
  wrong m s _ := (s.2 : ℕ) + m < 2
  wrong_mass m hm b _ := by
    rw [mass_benchG hm b, CG_competence, mul_one]
  party m _ s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σB τ m s 0 = _
    simp only [σB]
    split_ifs <;> norm_num at *
  tax _ _ := τ
  tax_nonneg _ _ := hτ
  payer m _ s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σB τ m s 1 = -σB τ 0 s 1 - m * τ
    simp [σB]
  other m _ s b hb hj := by
    rw [eq_two hb hj]
    show -σB τ m s 2 = -σB τ 0 s 2
    simp [σB]

/-- **The veil's bench size from G3 alone (every chooser).** In the G3 bench model (three individuals, each bad with
chance `1/3`; two judges costing `1/27` of what a wrong decision costs), `Courts.bench_size_of_badMinority` applies:
a judge's competence is its chance of being good, `2/3`, and the bench of three is justified, the single judge not. No
competence is assumed: it comes from G3 and G2. -/
theorem model_bench_G3 (n : ℕ) (hn : n ≤ 1) : (CG (1 / 27) (by norm_num)).Justified n ↔ 1 ≤ n := by
  have hp : (LG (1 / 27) (by norm_num)).Progressive := by
    intro s j hj
    rw [Finset.mem_singleton.1 hj]
    show (-1 : ℝ) ≤ -σB (1 / 27) 1 s 1
    simp only [σB]
    norm_num
  have hstake : (LG (1 / 27) (by norm_num)).stake = 1 := by simp [Courts.Ladder.stake, LG]
  have hrung : (LG (1 / 27) (by norm_num)).perRung = 1 / 27 := by
    unfold Courts.Ladder.perRung
    rw [show (LG (1 / 27) (by norm_num)).payers = {1} from rfl, Finset.sum_singleton]
    show 1 * ∑ s : Fin 3 × Fin 3, luckG s.2 / 3 * (1 / 27) = 1 / 27
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, luckG]
    norm_num
  obtain ⟨k, -, hk2, hk3⟩ := Courts.bench_size_of_badMinority (LG (1 / 27) (by norm_num))
    (court_badMinority _ _ _ _ _ _ _) (j := 0) trivial rfl hp (by rw [hstake]; norm_num)
    (by rw [hrung]; norm_num)
  have hk : 1 ≤ k := by
    by_contra h
    obtain rfl : k = 0 := by omega
    rw [CG_competence, hstake, hrung, Majority.jury_one, Majority.jury_zero] at hk2
    norm_num at hk2
  have hmin : min k (LG (1 / 27) (by norm_num)).K = 1 := by
    show min k 1 = 1
    omega
  have h := hk3 n hn
  rw [hmin] at h
  exact h

/-- **Every court model, restated, carries G3.** -/
theorem models_badMinority {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) :
    BadMinority (CD τ hτ feas) ∧ BadMinority (CA τ hτ) ∧ BadMinority (CB τ hτ) :=
  ⟨court_badMinority _ _ _ _ _ _ _, court_badMinority _ _ _ _ _ _ _, court_badMinority _ _ _ _ _ _ _⟩

end Courts3

/-! ## 3. Lex.DueProcess's trial and retroactivity worlds with three individuals -/

namespace Due3

open Worlds (humans upto_humans)

/-! ### G3 and the prior chance of guilt (general axiom system)

Moved to `Lex.DueProcess`: `DueProcess.Trial.sum_pG_add_sum_pI`,
`Trial.prior_lt_half` (under G3 the prior chance of guilt is below one half), `Trial.prior_below_of_badMinority` (G3
and `c₂ ≤ c₁` give the prior premise of the presumption of innocence), `Trial.acquits_of_badMinority` and
`Trial.needs_evidence_of_badMinority`. The `Due3` names remain as deprecated aliases at the end of `Due3`. -/

/-! ### The court models with three individuals -/

section Court

variable {E : Type} [Fintype E] [Nonempty E] [DecidableEq E]

/-- **The court models with three individuals** (`DueProcess.court` restated). Individual `0` is the accused, `1`
the victim, `2` a third individual the rule does not touch. A state `(k, e)` says which individual is the bad actor
(`k`, one per state: `Worlds.oneBad 3`) and what the court sees (`e`), with chance `q k e`; each individual is bad with
the same total chance (`h1`, `h2`: G2), so with chance `1/3` (G3). The accused, at welfare `a`, bears the sanction `c`
when convicted; the victim, at `v`, suffers `h` when the accused is guilty and acquitted. -/
noncomputable abbrev court (q : Fin 3 → E → ℝ) (hq : ∀ k e, 0 < q k e) (h1 : ∑ e, q 1 e = ∑ e, q 0 e)
    (h2 : ∑ e, q 2 e = ∑ e, q 0 e) {a c v h : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (hv : v ≤ 0) (hh : 0 ≤ h) :
    Contract (humans 3) :=
  DueProcess.mk (Finset E) (Fin 3 × E) Unit (fun s => q s.1 s.2) (fun s => hq s.1 s.2)
    (fun s b => Worlds.oneBad 3 s.1 b) (fun s => ⟨s.1, rfl⟩) (fun s => Worlds.oneBad_some_good (by norm_num) s.1)
    (fun b => by
      obtain ⟨⟨s, hs⟩, s', hs'⟩ := Worlds.oneBad_possible (n := 3) (by norm_num) b
      exact ⟨⟨(s, Classical.arbitrary E), hs⟩, (s', Classical.arbitrary E), hs'⟩)
    (fun b b' => by
      rw [Finset.sum_filter, Finset.sum_filter]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.oneBad]
      fin_cases b <;> fin_cases b' <;> simp [h1, h2])
    (fun r s b => if b = 0 then -a + (if s.2 ∈ r then c else 0)
      else if b = 1 then -v + (if (0 : Fin 3) = s.1 ∧ s.2 ∉ r then h else 0) else 0)
    (fun r s b => by split_ifs <;> linarith) (fun _ _ _ => ())

/-- **The court world with three individuals carries G3.** -/
theorem court_badMinority (q : Fin 3 → E → ℝ) (hq : ∀ k e, 0 < q k e) (h1 : ∑ e, q 1 e = ∑ e, q 0 e)
    (h2 : ∑ e, q 2 e = ∑ e, q 0 e) {a c v h : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (hv : v ≤ 0) (hh : 0 ≤ h) :
    BadMinority (court q hq h1 h2 ha hc hv hh) :=
  BadMinority.of_unique (by simp) (fun _ => trivial) fun s => ⟨s.1, rfl, fun _ h => h⟩

/-- The trial in a court model with three individuals: the accused is `0`, the victim `1`, the court sees `e`. -/
noncomputable def courtTrial (q : Fin 3 → E → ℝ) (hq : ∀ k e, 0 < q k e) (h1 : ∑ e, q 1 e = ∑ e, q 0 e)
    (h2 : ∑ e, q 2 e = ∑ e, q 0 e) {a c v h : ℝ} (ha : a ≤ 0) (hc : 0 < c) (hv : v ≤ 0) (hh : 0 < h) :
    DueProcess.Trial (court q hq h1 h2 ha hc.le hv hh.le) E where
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
    by_cases h1 : (0 : Fin 3) = s.1
    · have h1' : s.1 = 0 := h1.symm
      by_cases h2 : s.2 ∈ r
      · simp [h1', h2, Worlds.oneBad]
      · simp [h1', h2, Worlds.oneBad]
        ring
    · by_cases h2 : s.2 ∈ r <;> simp [h1, h2, Worlds.oneBad]
  welfare_other r s b h0 h1 := by
    have hb : b = 2 := by fin_cases b <;> simp_all
    subst hb
    simp

variable (q : Fin 3 → E → ℝ) (hq : ∀ k e, 0 < q k e) (h1 : ∑ e, q 1 e = ∑ e, q 0 e)
  (h2 : ∑ e, q 2 e = ∑ e, q 0 e) {a c v h : ℝ} (ha : a ≤ 0) (hc : 0 < c) (hv : v ≤ 0) (hh : 0 < h)

/-- With three individuals, the chance of guilt with evidence `e` is `q 0 e`. -/
theorem courtTrial_pG (e : E) : (courtTrial q hq h1 h2 ha hc hv hh).pG e = q 0 e := by
  simp [DueProcess.Trial.pG, courtTrial, Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.oneBad]

/-- With three individuals, the chance of innocence with evidence `e` is `q 1 e + q 2 e`: either other individual
may be the bad actor. -/
theorem courtTrial_pI (e : E) : (courtTrial q hq h1 h2 ha hc hv hh).pI e = q 1 e + q 2 e := by
  simp [DueProcess.Trial.pI, courtTrial, Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.oneBad]

/-- A chooser's cost of a wrongful conviction. -/
theorem courtTrial_cost₁ (φ : ℝ → ℝ) : (courtTrial q hq h1 h2 ha hc hv hh).cost₁ φ = φ a - φ (a - c) := by
  simp [DueProcess.Trial.cost₁, courtTrial]

/-- A chooser's cost of a wrongful acquittal. -/
theorem courtTrial_cost₂ (φ : ℝ → ℝ) :
    (courtTrial q hq h1 h2 ha hc hv hh).cost₂ φ = (φ v - φ (v - h)) - (φ a - φ (a - c)) := by
  simp [DueProcess.Trial.cost₂, DueProcess.Trial.cost₁, courtTrial]

end Court

/-- **M1 with three individuals**: no evidence; the accused at 0 with sanction 1, the victim at 0 with harm 3/2. -/
noncomputable abbrev C1 : Contract (humans 3) :=
  court (E := Unit) (fun _ _ => 1) (fun _ _ => one_pos) rfl rfl (a := 0) (c := 1) (v := 0) (h := 3 / 2)
    le_rfl zero_le_one le_rfl (by norm_num)

/-- The trial of M1 with three individuals. -/
noncomputable abbrev T1 : DueProcess.Trial C1 Unit :=
  courtTrial (E := Unit) (fun _ _ => 1) (fun _ _ => one_pos) rfl rfl (a := 0) (c := 1) (v := 0) (h := 3 / 2)
    le_rfl one_pos le_rfl (by norm_num)

/-- In M1 with three individuals, a chooser's net gain from convicting without evidence (prior of guilt `1/3`). -/
theorem T1_net (φ : ℝ → ℝ) : T1.net φ () = (φ 0 - φ (0 - 3 / 2)) - 3 * (φ 0 - φ (0 - 1)) := by
  simp only [DueProcess.Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂]
  ring

/-- In M1 with three individuals convicting without evidence loses for the utilitarian but gains for the chooser
`min (·) (-1)`. -/
theorem T1_justified : C1.Justified (T1.law univ) := by
  refine ⟨T1.law_feasible _, fun l _ hsup => ?_⟩
  rcases Finset.eq_empty_or_nonempty l with h | ⟨u, hu⟩
  · subst h
    have := ((T1.superior_iff ∅ univ).1 hsup).1 _ (chooser_min (-1))
    simp only [DueProcess.Trial.gain, sum_empty, univ_unique, sum_singleton] at this
    rw [T1_net] at this
    norm_num [min_def] at this
  · have : l = univ := eq_univ_of_forall fun x => by cases x; cases u; exact hu
    subst this
    exact Contract.superior_irrefl _ hsup

/-- **The premise `Severe` is needed, under G3** (`DueProcess.severe_needed` with three individuals): in M1 the
unpunished offence is the more severe loss, the prior is below `t*`, and a justified law convicts without evidence. -/
theorem severe_needed : ∃ (C : Contract (humans 3)) (T : DueProcess.Trial C Unit) (r : Finset Unit),
    BadMinority C ∧ T.VictimSevere ∧ ¬ T.Severe ∧ 0 < T.cost₂ id ∧
    T.cost₂ id * ∑ e, T.pG e < T.cost₁ id * ∑ e, T.pI e ∧
    C.Justified (T.law r) ∧ r ≠ ∅ ∧ ∃ e ∈ r, T.net id e < 0 := by
  refine ⟨C1, T1, univ, court_badMinority _ _ _ _ _ _ _ _, ⟨le_rfl, by norm_num [courtTrial]⟩, fun h => ?_, ?_, ?_,
    T1_justified, univ_nonempty.ne_empty, (), mem_univ _, ?_⟩
  · have := h.finish
    norm_num [courtTrial] at this
  · rw [courtTrial_cost₂]
    norm_num
  · simp only [univ_unique, sum_singleton, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂]
    norm_num
  · rw [T1_net]
    norm_num

/-- **M2 with three individuals: the accused at -3 with sanction 1, the victim at 0 with harm 4** (`DueProcess.C2`
had the accused at -2 and harm 3; with three individuals the prior of guilt is `1/3`, which equals `t* = 1/3` at the
old figures, so convicting without evidence would be a tie: the model was re-parametrized). A wrongful conviction is
the more severe loss, but `c₂ = 3 > c₁ = 1` puts `t* = 1/4` below the prior `1/3`. -/
noncomputable abbrev C2 : Contract (humans 3) :=
  court (E := Unit) (fun _ _ => 1) (fun _ _ => one_pos) rfl rfl (a := -3) (c := 1) (v := 0) (h := 4)
    (by norm_num) zero_le_one le_rfl (by norm_num)

/-- The trial of M2 with three individuals. -/
noncomputable abbrev T2 : DueProcess.Trial C2 Unit :=
  courtTrial (E := Unit) (fun _ _ => 1) (fun _ _ => one_pos) rfl rfl (a := -3) (c := 1) (v := 0) (h := 4)
    (by norm_num) one_pos le_rfl (by norm_num)

/-- In M2 with three individuals, convicting without evidence is a net gain of 1 for the utilitarian. -/
theorem T2_net : T2.net id () = 1 := by
  simp only [DueProcess.Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, id]
  norm_num

/-- **The prior premise is needed, under G3** (`DueProcess.prior_needed` with three individuals; it also shows the
premise `c₂ ≤ c₁` of `DueProcess.Trial.prior_below_of_badMinority` needed): with G3, a wrongful conviction the more severe loss, but the
prior above `t*`, a justified law convicts without any evidence. -/
theorem prior_needed : ∃ (C : Contract (humans 3)) (T : DueProcess.Trial C Unit) (r : Finset Unit),
    BadMinority C ∧ T.Severe ∧ 0 < T.cost₂ id ∧ T.cost₁ id < T.cost₂ id ∧
    ¬ T.cost₂ id * ∑ e, T.pG e < T.cost₁ id * ∑ e, T.pI e ∧ C.Justified (T.law r) ∧ r ≠ ∅ := by
  have hthr : T2.thr id = univ := eq_univ_of_forall fun e => by
    cases e
    exact mem_filter.2 ⟨mem_univ _, by rw [T2_net]; norm_num⟩
  refine ⟨C2, T2, univ, court_badMinority _ _ _ _ _ _ _ _, ⟨by norm_num [courtTrial], by norm_num [courtTrial]⟩,
    ?_, ?_, ?_, ?_, univ_nonempty.ne_empty⟩
  · rw [courtTrial_cost₂]
    norm_num
  · rw [courtTrial_cost₁, courtTrial_cost₂]
    norm_num
  · simp only [univ_unique, sum_singleton, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, id]
    norm_num
  · rw [← hthr]
    exact T2.threshold_justified (fun l _ => ⟨l, rfl⟩) chooser_id fun e => by
      cases e
      rw [T2_net]
      norm_num

/-- The evidence of M3 with three individuals: a guilty accused gives incriminating evidence (`true`) with weight 9 of
10, an innocent one with weight 1 of 10, whichever other individual is the bad actor. -/
noncomputable def q3 (k : Fin 3) (e : Bool) : ℝ := if k = 0 then (if e then 9 else 1) else (if e then 1 else 9)

/-- Every state of M3 with three individuals has a positive chance. -/
theorem q3_pos (k : Fin 3) (e : Bool) : 0 < q3 k e := by
  unfold q3
  split_ifs <;> norm_num

/-- In M3 individual `1` is bad with the same total chance as individual `0` (G2). -/
theorem q3_sym1 : ∑ e, q3 1 e = ∑ e, q3 0 e := by norm_num [q3]

/-- In M3 individual `2` is bad with the same total chance as individual `0` (G2). -/
theorem q3_sym2 : ∑ e, q3 2 e = ∑ e, q3 0 e := by norm_num [q3]

/-- **M3 with three individuals**: the accused at -3 with sanction 2, the victim at 0 with harm 3. -/
noncomputable abbrev C3 : Contract (humans 3) :=
  court q3 q3_pos q3_sym1 q3_sym2 (a := -3) (c := 2) (v := 0) (h := 3) (by norm_num) (by norm_num) le_rfl
    (by norm_num)

/-- The trial of M3 with three individuals. -/
noncomputable abbrev T3 : DueProcess.Trial C3 Bool :=
  courtTrial q3 q3_pos q3_sym1 q3_sym2 (a := -3) (c := 2) (v := 0) (h := 3) (by norm_num) (by norm_num) le_rfl
    (by norm_num)

/-- In M3 with three individuals, convicting on the incriminating evidence is a net gain of 5 for the utilitarian
(7 with two). -/
theorem T3_net_true : T3.net id true = 5 := by
  simp only [DueProcess.Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, id, q3]
  norm_num

/-- In M3 with three individuals, convicting on the exculpatory evidence is a net loss of 35 (17 with two). -/
theorem T3_net_false : T3.net id false = -35 := by
  simp only [DueProcess.Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, id, q3]
  norm_num

/-- In M3 with three individuals the utilitarian's rule convicts exactly on the incriminating evidence. -/
theorem T3_thr : T3.thr id = {true} := by
  ext e
  cases e <;> simp [DueProcess.Trial.thr, T3_net_true, T3_net_false]

/-- In M3 with three individuals, `t* = 2/3`, as with two. -/
theorem T3_tOf : T3.tOf id = 2 / 3 := by
  simp only [DueProcess.Trial.tOf, courtTrial_cost₁, courtTrial_cost₂, id]
  norm_num

/-- In M3 with three individuals, the incriminating evidence makes guilt `9/11` likely (`9/10` with two). -/
theorem T3_post_true : T3.post true = 9 / 11 := by
  simp only [DueProcess.Trial.post, courtTrial_pG, courtTrial_pI, q3]
  norm_num

/-- In M3 with three individuals, the exculpatory evidence makes guilt `1/19` likely (`1/10` with two). -/
theorem T3_post_false : T3.post false = 1 / 19 := by
  simp only [DueProcess.Trial.post, courtTrial_pG, courtTrial_pI, q3]
  norm_num

/-- In M3 with three individuals a wrongful conviction (to -5) is the more severe loss. -/
theorem T3_severe : T3.Severe := ⟨by norm_num [courtTrial], by norm_num [courtTrial]⟩

/-- In M3 with three individuals the utilitarian's rule is justified. -/
theorem T3_justified : C3.Justified (T3.law {true}) := by
  rw [← T3_thr]
  exact T3.threshold_justified (fun l _ => ⟨l, rfl⟩) chooser_id fun e => by
    cases e
    · rw [T3_net_false]; norm_num
    · rw [T3_net_true]; norm_num

/-- **The premises of (b) and (c) are consistent under G3** (`DueProcess.trial_consistent` with three individuals):
G3 holds, a wrongful conviction is the more severe loss, the prior (`1/3`) is below `t* = 2/3`, and the
utilitarian's rule, justified, convicts exactly on the incriminating evidence (posterior `9/11`). -/
theorem trial_consistent : ∃ (C : Contract (humans 3)) (T : DueProcess.Trial C Bool) (r : Finset Bool),
    BadMinority C ∧ T.Severe ∧ 0 < T.cost₂ id ∧ T.cost₂ id * ∑ e, T.pG e < T.cost₁ id * ∑ e, T.pI e ∧
    C.Justified (T.law r) ∧ r = {true} ∧ T.tOf id = 2 / 3 ∧ T.post true = 9 / 11 ∧
    T.post false = 1 / 19 := by
  refine ⟨C3, T3, {true}, court_badMinority _ _ _ _ _ _ _ _, T3_severe, ?_, ?_, T3_justified, rfl, T3_tOf,
    T3_post_true, T3_post_false⟩
  · rw [courtTrial_cost₂]
    norm_num
  · simp only [Fintype.sum_bool, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, id, q3]
    norm_num

/-- In M3 with three individuals the chooser `min (·) (-4)` loses from convicting on any evidence. -/
theorem T3_net_min (e : Bool) : T3.net (fun x => min x (-4)) e < 0 := by
  cases e <;>
    simp only [DueProcess.Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, q3] <;>
    norm_num [min_def]

/-- In M3 with three individuals never convicting is justified (the threshold rule of `min (·) (-4)`). -/
theorem T3_acquit_justified : C3.Justified (T3.law ∅) := by
  have h : T3.thr (fun x => min x (-4)) = ∅ := filter_false_of_mem fun e _ => not_lt.2 (T3_net_min e).le
  rw [← h]
  exact T3.threshold_justified (fun l _ => ⟨l, rfl⟩) (chooser_min (-4)) fun e => (T3_net_min e).ne

/-- **The veil does not fix one standard of proof, under G3** (`DueProcess.T3_justified_iff` with three
individuals): the justified rules are exactly never convicting and convicting on the incriminating evidence. -/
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

/-! ### Retroactivity with three individuals: in state `s` the individual `s` is the bad actor, and its victim is the
individual `s + 1` -/

/-- Three individuals and three equally likely states, one bad actor in each (`DueProcess.mk2` restated). -/
noncomputable abbrev mk3 (L A : Type) [DecidableEq A] (σ : L → Fin 3 → Fin 3 → ℝ)
    (σ_nonneg : ∀ l s b, 0 ≤ σ l s b) (act : L → Fin 3 → Fin 3 → A) : Contract (humans 3) :=
  DueProcess.mk L (Fin 3) A (fun _ => 1) (fun _ => one_pos) (Worlds.oneBad 3) Worlds.oneBad_some_bad
    (Worlds.oneBad_some_good (by norm_num)) (Worlds.oneBad_possible (by norm_num))
    (fun b b' => Worlds.oneBad_chance_eq b b') σ σ_nonneg act

/-- **Every `mk3` world carries G3.** -/
theorem mk3_badMinority {L A : Type} [DecidableEq A] {σ : L → Fin 3 → Fin 3 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b}
    {act : L → Fin 3 → Fin 3 → A} : BadMinority (mk3 L A σ hσ act) :=
  BadMinority.of_unique (by simp) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩

/-- In the retroactivity models with three individuals, a law's worth to a chooser is its valuation summed over the
states and the individuals. -/
theorem mk3_value {L A : Type} [DecidableEq A] (σ : L → Fin 3 → Fin 3 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b)
    (act : L → Fin 3 → Fin 3 → A) (n : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk3 L A σ hσ act).value n φ l = ∑ s : Fin 3, ∑ b : Fin 3, φ (-σ l s b) := by
  simp [Contract.value, upto_humans]

/-- R0 with three individuals: an announced sanction deters; harm costs the victim 4; a retroactive sanction 1. -/
def actR0 (l : Bool × Bool) (s b : Fin 3) : Bool := decide (b = s ∧ l.1 = false)

/-- The retroactive sanction of R0: 1 on the bad actor, when no sanction was announced. -/
noncomputable def sanR0 (l : Bool × Bool) (s b : Fin 3) : ℝ :=
  if l.2 = true ∧ l.1 = false ∧ b = s then 1 else 0

/-- The suffering in R0: 4 for the victim of an undeterred bad actor, plus any sanction. -/
noncomputable def σR0 (l : Bool × Bool) (s b : Fin 3) : ℝ :=
  (if b = s + 1 ∧ l.1 = false then 4 else 0) + sanR0 l s b

/-- The sanctions of R0 are never negative. -/
theorem sanR0_nonneg (l : Bool × Bool) (s b : Fin 3) : 0 ≤ sanR0 l s b := by
  unfold sanR0
  split_ifs <;> norm_num

/-- The suffering in R0 is never negative. -/
theorem σR0_nonneg (l : Bool × Bool) (s b : Fin 3) : 0 ≤ σR0 l s b := by
  have := sanR0_nonneg l s b
  unfold σR0
  split_ifs <;> linarith

/-- The contract of R0 with three individuals. -/
noncomputable abbrev CR0 : Contract (humans 3) := mk3 (Bool × Bool) Bool σR0 σR0_nonneg actR0

/-- The sanctions of R0: nothing is prescribed in advance; dropping the retroactive part leaves the announcement. -/
noncomputable def SR0 : DueProcess.Sanctions CR0 where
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

/-- The outcome of conduct with three individuals: an individual loses 4 when the one before it harms. -/
noncomputable def outR (_ : Fin 3) (f : Fin 3 → Bool) (b : Fin 3) : ℝ := if f (b + 2) = true then -4 else 0

/-- **The premises of (d) are consistent under G3** (`DueProcess.retro_consistent` with three individuals). -/
theorem retro_consistent : ∃ (C : Contract (humans 3)) (S : DueProcess.Sanctions C), BadMinority C ∧
    DueProcess.Announced S ∧ DueProcess.CostOnly S ∧
    (∃ l, C.Justified l ∧ ∀ s b, S.sanction l s b ≤ S.prescribed l s b) ∧
    ∃ l, S.Retroactive l ∧ ¬ C.Justified l := by
  have hA : DueProcess.Announced SR0 := ⟨fun l l' h => by
    change l.1 = l'.1 at h
    funext s b
    change actR0 l s b = actR0 l' s b
    simp only [actR0, h]⟩
  have hC : DueProcess.CostOnly SR0 := ⟨⟨outR, fun l s b => by
    change -σR0 l s b = outR s (actR0 l s) b - sanR0 l s b
    rcases l with ⟨x, y⟩
    fin_cases s <;> fin_cases b <;> cases x <;> cases y <;> simp [σR0, sanR0, actR0, outR]⟩⟩
  refine ⟨CR0, SR0, mk3_badMinority, hA, hC, ⟨(true, false), ⟨Set.mem_univ _, fun l' _ =>
    Contract.not_superior_of_le fun s b => ?_⟩, fun s b => ?_⟩, (false, true), ⟨0, 0, ?_⟩, fun hj => ?_⟩
  · change -σR0 l' s b ≤ -σR0 (true, false) s b
    have h1 : σR0 (true, false) s b = 0 := by simp [σR0, sanR0]
    have h2 := σR0_nonneg l' s b
    linarith
  · change sanR0 (true, false) s b ≤ 0
    simp [sanR0]
  · change (0 : ℝ) < sanR0 (false, true) 0 0
    simp [sanR0]
  · have := DueProcess.nulla_poena hA hC hj 0 0
    change sanR0 (false, true) 0 0 ≤ 0 at this
    norm_num [sanR0] at this

/-- R1 with three individuals: a sanction never announced, which the bad actors of states 1 and 2 anticipate and are
deterred by; the bad actor of state 0 is not deterred, harms, and is sanctioned. -/
def actR1 (l : Bool) (s b : Fin 3) : Bool := decide (b = s ∧ (l = false ∨ s = 0))

/-- The retroactive sanction of R1: 1 on the bad actor of state 0. -/
noncomputable def sanR1 (l : Bool) (s b : Fin 3) : ℝ := if l = true ∧ s = 0 ∧ b = 0 then 1 else 0

/-- The suffering in R1: 4 for the victim of an undeterred bad actor, plus any sanction. -/
noncomputable def σR1 (l : Bool) (s b : Fin 3) : ℝ :=
  (if b = s + 1 ∧ (l = false ∨ s = 0) then 4 else 0) + sanR1 l s b

/-- The sanctions of R1 are never negative. -/
theorem sanR1_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ sanR1 l s b := by
  unfold sanR1
  split_ifs <;> norm_num

/-- The suffering in R1 is never negative. -/
theorem σR1_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ σR1 l s b := by
  have := sanR1_nonneg l s b
  unfold σR1
  split_ifs <;> linarith

/-- The contract of R1 with three individuals. -/
noncomputable abbrev CR1 : Contract (humans 3) := mk3 Bool Bool σR1 σR1_nonneg actR1

/-- The sanctions of R1: none announced; dropping the retroactive part gives the law `false`. -/
noncomputable def SR1 : DueProcess.Sanctions CR1 where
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

/-- **Premise I (incentives only through rules known in advance) is needed, under G3** (`DueProcess.announced_needed`
with three individuals). -/
theorem announced_needed : ∃ (C : Contract (humans 3)) (S : DueProcess.Sanctions C) (l : C.Law),
    BadMinority C ∧ DueProcess.CostOnly S ∧ ¬ DueProcess.Announced S ∧ C.Justified l ∧ S.Retroactive l := by
  refine ⟨CR1, SR1, true, mk3_badMinority, ⟨⟨outR, fun l s b => ?_⟩⟩, fun h => ?_,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, 0, 0, ?_⟩
  · change -σR1 l s b = outR s (actR1 l s) b - sanR1 l s b
    fin_cases s <;> fin_cases b <;> cases l <;> simp [σR1, sanR1, actR1, outR]
  · have := congrFun (congrFun (h.conduct true false rfl) 1) 1
    change actR1 true 1 1 = actR1 false 1 1 at this
    exact absurd this (by decide)
  · cases l'
    · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun n => ?_)
      rw [mk3_value, mk3_value]
      norm_num [Fin.sum_univ_three, σR1, sanR1]
    · exact Contract.superior_irrefl _
  · change (0 : ℝ) < sanR1 true 0 0
    simp [sanR1]

/-- R2 with three individuals: the bad actor harms whatever the law; a retroactive sanction also incapacitates it,
sparing its victim a second harm (8 without the sanction, 4 with it). -/
def actR2 (_ : Bool) (s b : Fin 3) : Bool := decide (b = s)

/-- The retroactive sanction of R2: 1 on the bad actor. -/
noncomputable def sanR2 (l : Bool) (s b : Fin 3) : ℝ := if l = true ∧ b = s then 1 else 0

/-- The suffering in R2: the victim loses 8, or 4 when the offender is incapacitated, plus any sanction. -/
noncomputable def σR2 (l : Bool) (s b : Fin 3) : ℝ :=
  (if b = s + 1 then (if l = true then 4 else 8) else 0) + sanR2 l s b

/-- The sanctions of R2 are never negative. -/
theorem sanR2_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ sanR2 l s b := by
  unfold sanR2
  split_ifs <;> norm_num

/-- The suffering in R2 is never negative. -/
theorem σR2_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ σR2 l s b := by
  have := sanR2_nonneg l s b
  unfold σR2
  split_ifs <;> linarith

/-- The contract of R2 with three individuals. -/
noncomputable abbrev CR2 : Contract (humans 3) := mk3 Bool Bool σR2 σR2_nonneg actR2

/-- The sanctions of R2: none announced; dropping the retroactive part gives the law `false`. -/
noncomputable def SR2 : DueProcess.Sanctions CR2 where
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

/-- **The premise that a sanction is only a cost is needed, under G3** (`DueProcess.costOnly_needed` with three
individuals). -/
theorem costOnly_needed : ∃ (C : Contract (humans 3)) (S : DueProcess.Sanctions C) (l : C.Law),
    BadMinority C ∧ DueProcess.Announced S ∧ ¬ DueProcess.CostOnly S ∧ C.Justified l ∧ S.Retroactive l := by
  refine ⟨CR2, SR2, true, mk3_badMinority, ⟨fun _ _ _ => rfl⟩, ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, 0, 0, ?_⟩
  · rintro ⟨⟨out, hout⟩⟩
    have h1 := hout true 0 1
    have h2 := hout false 0 1
    change -σR2 true 0 1 = out 0 (actR2 true 0) 1 - sanR2 true 0 1 at h1
    change -σR2 false 0 1 = out 0 (actR2 true 0) 1 - sanR2 false 0 1 at h2
    simp [σR2, sanR2] at h1 h2
    linarith
  · cases l'
    · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun n => ?_)
      rw [mk3_value, mk3_value]
      simp [Fin.sum_univ_three, σR2, sanR2]
      norm_num
    · exact Contract.superior_irrefl _
  · change (0 : ℝ) < sanR2 true 0 0
    simp [sanR2]

/-! The prior lemmas moved to `Lex.DueProcess` (deprecated aliases). -/

@[deprecated (since := "2026-12-11")] alias sum_pG_add_sum_pI := DueProcess.Trial.sum_pG_add_sum_pI
@[deprecated (since := "2026-12-11")] alias prior_lt_half := DueProcess.Trial.prior_lt_half
@[deprecated (since := "2026-12-11")] alias prior_below_of_badMinority := DueProcess.Trial.prior_below_of_badMinority
@[deprecated (since := "2026-12-11")] alias acquits_of_badMinority := DueProcess.Trial.acquits_of_badMinority
@[deprecated (since := "2026-12-11")] alias needs_evidence_of_badMinority := DueProcess.Trial.needs_evidence_of_badMinority

end Due3

/-! ## 4. Lex.Criminal's model classes with three persons -/

namespace Crim3

open Worlds (pers upto_pers)

open Classical in
/-- **Three persons** (`Criminal.mk2` restated). The states are `(j, x)`: the person `j` is the bad actor (one per
state, `Worlds.oneBad 3`; each is bad with the same chance `1/3`: G1, G2, G3) and `x` is the rest of the state, with
chance `q x`. The kinds of the three persons are a parameter, so every result holds whether a person is an
individual, an AI or a merged being. Every axiom of `Lex.Axioms` holds (`Worlds.mkPers`). -/
noncomputable abbrev mk3 {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal} (L X A : Type) [Fintype X]
    [Nonempty X] (q : X → ℝ) (hq : ∀ x, 0 < q x) (w : L → Fin 3 × X → Fin 3 → ℝ)
    (act : L → Fin 3 × X → Fin 3 → A) (pay : L → Fin 3 × X → Fin 3 → A → ℝ)
    (mal : L → Fin 3 × X → Fin 3 → ℝ) (sel : Fin 3 × X → Fin 3 → Prop)
    (mal_nonneg : ∀ l s b, 0 ≤ mal l s b) (mal_good : ∀ l s b, ¬ b = s.1 → mal l s b = 0)
    (pay_act : ∀ l s b, pay l s b (act l s b) = w l s b + mal l s b)
    (self_int : ∀ l s b, sel s b → ∀ a, pay l s b a ≤ pay l s b (act l s b))
    (mostly : ∀ b, ∑ s : Fin 3 × X, q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), q s.2)
    (fr : L → Fin 3 → Prop) : Contract (pers 3 kd hna) :=
  Worlds.mkPers L (Fin 3 × X) A (fun s => q s.2) (fun s => hq s.2) (fun s b => Worlds.oneBad 3 s.1 b)
    (fun s => ⟨s.1, rfl⟩) (fun s => Worlds.oneBad_some_good (by norm_num) s.1)
    (fun b => by
      obtain ⟨⟨s, hs⟩, s', hs'⟩ := Worlds.oneBad_possible (n := 3) (by norm_num) b
      exact ⟨⟨(s, Classical.arbitrary X), hs⟩, (s', Classical.arbitrary X), hs'⟩)
    (fun b b' => by
      rw [Finset.sum_filter, Finset.sum_filter]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.oneBad]
      fin_cases b <;> fin_cases b' <;> simp)
    w act pay mal sel mal_nonneg mal_good pay_act self_int mostly fr

/-- Three persons with no incentives modelled (one action; everyone self-interested). -/
noncomputable abbrev mk3T {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal} (L X : Type) [Fintype X] [Nonempty X]
    (q : X → ℝ) (hq : ∀ x, 0 < q x) (w : L → Fin 3 × X → Fin 3 → ℝ) (fr : L → Fin 3 → Prop) :
    Contract (pers 3 kd hna) :=
  mk3 L X Unit q hq w (fun _ _ _ => ()) (fun l s b _ => w l s b) (fun _ _ _ => 0) (fun _ _ => True)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => (add_zero _).symm) (fun _ _ _ _ _ => le_rfl)
    (fun _ => by
      have h : 0 < ∑ s : Fin 3 × X, q s.2 := sum_pos (fun s _ => hq s.2) univ_nonempty
      simp only [filter_true]
      linarith)
    fr

open Classical in
/-- **Every three-person model carries G3**: each person is bad with chance `1/3`. -/
theorem mk3_badMinority {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal} {L X A : Type} [Fintype X] [Nonempty X]
    {q : X → ℝ} {hq : ∀ x, 0 < q x} {w : L → Fin 3 × X → Fin 3 → ℝ}
    {act : L → Fin 3 × X → Fin 3 → A} {pay : L → Fin 3 × X → Fin 3 → A → ℝ}
    {mal : L → Fin 3 × X → Fin 3 → ℝ} {sel : Fin 3 × X → Fin 3 → Prop}
    {mal_nonneg : ∀ l s b, 0 ≤ mal l s b} {mal_good : ∀ l s b, ¬ b = s.1 → mal l s b = 0}
    {pay_act : ∀ l s b, pay l s b (act l s b) = w l s b + mal l s b}
    {self_int : ∀ l s b, sel s b → ∀ a, pay l s b a ≤ pay l s b (act l s b)}
    {mostly : ∀ b, ∑ s : Fin 3 × X, q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), q s.2}
    {fr : L → Fin 3 → Prop} :
    BadMinority (mk3 (kd := kd) (hna := hna) L X A q hq w act pay mal sel mal_nonneg mal_good pay_act self_int
      mostly fr) :=
  BadMinority.of_unique (by simp) (fun _ => trivial) fun s => ⟨s.1, rfl, fun _ h => h⟩

open Classical in
/-- In the three-person models, a law's worth to a chooser is its valuation summed over the states and the three
persons, at every horizon. -/
theorem mk3_value {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal} {L X A : Type} [Fintype X] [Nonempty X]
    {q : X → ℝ} {hq : ∀ x, 0 < q x} {w : L → Fin 3 × X → Fin 3 → ℝ}
    {act : L → Fin 3 × X → Fin 3 → A} {pay : L → Fin 3 × X → Fin 3 → A → ℝ}
    {mal : L → Fin 3 × X → Fin 3 → ℝ} {sel : Fin 3 × X → Fin 3 → Prop}
    {mal_nonneg : ∀ l s b, 0 ≤ mal l s b} {mal_good : ∀ l s b, ¬ b = s.1 → mal l s b = 0}
    {pay_act : ∀ l s b, pay l s b (act l s b) = w l s b + mal l s b}
    {self_int : ∀ l s b, sel s b → ∀ a, pay l s b a ≤ pay l s b (act l s b)}
    {mostly : ∀ b, ∑ s : Fin 3 × X, q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), q s.2}
    {fr : L → Fin 3 → Prop} (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk3 (kd := kd) (hna := hna) L X A q hq w act pay mal sel mal_nonneg mal_good pay_act self_int mostly
      fr).value T φ l = ∑ s : Fin 3 × X, q s.2 * (φ (w l s 0) + φ (w l s 1) + φ (w l s 2)) := by
  simp only [Contract.value, upto_pers, Fin.sum_univ_three]
  exact sum_congr rfl fun s _ => by ring

open Classical in
/-- The profile version of `mk3_value`. -/
theorem mk3_valueP {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal} {L X A : Type} [Fintype X] [Nonempty X]
    {q : X → ℝ} {hq : ∀ x, 0 < q x} {w : L → Fin 3 × X → Fin 3 → ℝ}
    {act : L → Fin 3 × X → Fin 3 → A} {pay : L → Fin 3 × X → Fin 3 → A → ℝ}
    {mal : L → Fin 3 × X → Fin 3 → ℝ} {sel : Fin 3 × X → Fin 3 → Prop}
    {mal_nonneg : ∀ l s b, 0 ≤ mal l s b} {mal_good : ∀ l s b, ¬ b = s.1 → mal l s b = 0}
    {pay_act : ∀ l s b, pay l s b (act l s b) = w l s b + mal l s b}
    {self_int : ∀ l s b, sel s b → ∀ a, pay l s b a ≤ pay l s b (act l s b)}
    {mostly : ∀ b, ∑ s : Fin 3 × X, q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), q s.2}
    {fr : L → Fin 3 → Prop} (T : ℕ) (φ : ℝ → ℝ) (v : Fin 3 × X → Fin 3 → ℝ) :
    Contract.valueP (mk3 (kd := kd) (hna := hna) L X A q hq w act pay mal sel mal_nonneg mal_good pay_act
      self_int mostly fr) T φ v = ∑ s : Fin 3 × X, q s.2 * (φ (v s 0) + φ (v s 1) + φ (v s 2)) := by
  simp only [Contract.valueP, upto_pers, Fin.sum_univ_three]
  exact sum_congr rfl fun s _ => by ring

/-! ### (a) The deterrence models with three persons -/

namespace DM3

variable (P : Criminal.DM)

/-- Person `0` commits the crime: it is the bad actor, and it acts on impulse or the crime pays. Persons `1` (the
victim) and `2` (a third person) have no opportunity to offend. -/
def cm (r : Finset Bool) (s : Fin 3 × Bool) : Prop := s.1 = 0 ∧ (s.2 = false ∨ ¬ P.deters r)

open Classical in
/-- Welfare: person `0` bears the sanction on what the court sees; person `1` bears the harm of the crime; person `2`
is untouched. -/
noncomputable def wel (r : Finset Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if b = 0 then -P.sanc r (decide (cm P r s)) else if b = 1 then (if cm P r s then -P.harm else 0) else 0

open Classical in
/-- What each person does: person `0` commits the crime (`true`) or not. -/
noncomputable def act (r : Finset Bool) (s : Fin 3 × Bool) (b : Fin 3) : Bool := decide (b = 0 ∧ cm P r s)

open Classical in
/-- Payoffs, as in `Criminal.DM.pay`; persons `1` and `2` get their welfare. -/
noncomputable def pay (r : Finset Bool) (s : Fin 3 × Bool) (b : Fin 3) (a : Bool) : ℝ :=
  if b = 0 then
    (if s.1 = 0 then (if a then P.gain - P.sanc r true else -P.sanc r false)
      else (if a then -P.sanc r false - 1 else -P.sanc r false))
  else wel P r s b

open Classical in
/-- Malice: what person `0` gains from the crime when it commits it. -/
noncomputable def mal (r : Finset Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if b = 0 ∧ cm P r s then P.gain else 0

/-- Self-interest: every good actor, and a bad actor when `x = true`. -/
def sel (s : Fin 3 × Bool) (b : Fin 3) : Prop := b ≠ s.1 ∨ s.2 = true

/-- Malice is never negative. -/
theorem mal_nonneg (r : Finset Bool) (s : Fin 3 × Bool) (b : Fin 3) : 0 ≤ mal P r s b := by
  unfold mal; split_ifs; exacts [P.gain_pos.le, le_rfl]

/-- A good actor has no malice. -/
theorem mal_good (r : Finset Bool) (s : Fin 3 × Bool) (b : Fin 3) (h : ¬ b = s.1) : mal P r s b = 0 := by
  unfold mal cm
  split_ifs with h'
  · exact absurd (h'.1.trans h'.2.1.symm) h
  · rfl

/-- What an actor does pays it its welfare plus its malice. -/
theorem pay_act (r : Finset Bool) (s : Fin 3 × Bool) (b : Fin 3) :
    pay P r s b (act P r s b) = wel P r s b + mal P r s b := by
  rcases s with ⟨j, x⟩
  by_cases hb : b = 0
  · subst hb
    by_cases hj : j = 0
    · subst hj
      by_cases hc : cm P r (0, x)
      · simp [pay, act, wel, mal, hc]; ring
      · simp [pay, act, wel, mal, hc]
    · have hc : ¬ cm P r (j, x) := fun h => hj h.1
      simp [pay, act, wel, mal, hc, hj]
  · simp [pay, mal, hb]

/-- **I1 holds**. -/
theorem self_int (r : Finset Bool) (s : Fin 3 × Bool) (b : Fin 3) (hs : sel s b) (a : Bool) :
    pay P r s b a ≤ pay P r s b (act P r s b) := by
  rcases s with ⟨j, x⟩
  by_cases hb : b = 0
  · subst hb
    by_cases hj : j = 0
    · subst hj
      have hx : x = true := hs.resolve_left (by simp)
      subst hx
      by_cases hd : P.deters r
      · have hc : ¬ cm P r (0, true) := fun h => h.2.elim (by simp) (fun h' => h' hd)
        unfold Criminal.DM.deters at hd
        cases a <;> simp [pay, act, hc]
        linarith
      · have hc : cm P r (0, true) := ⟨rfl, Or.inr hd⟩
        unfold Criminal.DM.deters at hd
        push Not at hd
        cases a <;> simp [pay, act, hc]
        linarith
    · have hc : ¬ cm P r (j, x) := fun h => hj h.1
      cases a <;> simp [pay, act, hc, hj]
  · simp [pay, hb]

open Classical in
/-- **I2 holds**: every person is self-interested with a chance above one half. -/
theorem mostly (b : Fin 3) :
    ∑ s : Fin 3 × Bool, P.q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), P.q s.2 := by
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  rw [sum_filter]
  fin_cases b <;> simp [sel, Criminal.DM.q, Fintype.sum_prod_type, Fin.sum_univ_three] <;> linarith

/-- **The deterrence contract with three persons** (`Criminal.DM.contract` restated; persons of any kinds `kd`). -/
noncomputable abbrev contract (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) : Contract (pers 3 kd hna) :=
  mk3 (Finset Bool) Bool Bool P.q P.q_pos (wel P) (act P) (pay P) (mal P) sel (mal_nonneg P) (mal_good P)
    (pay_act P) (self_int P) (mostly P) (fun _ _ => True)

variable (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal)

/-- **G3 holds in the deterrence models with three persons.** -/
theorem badMinority : BadMinority (contract P kd hna) := mk3_badMinority

open Classical in
/-- The deterrence models with three persons are deterrence cases (`Criminal.DM.case`). -/
noncomputable def case : Criminal.DeterCase (contract P kd hna) (Finset Bool) where
  offender := 0
  victim := 1
  offender_actor := trivial
  offender_ne_victim := show (0 : Fin 3) ≠ 1 from by decide
  law r := r
  law_feasible _ := Set.mem_univ _
  never := ∅
  wA := 0
  wV := 0
  pen := P.pen
  harm := P.harm
  pen_pos := P.pen_pos
  harm_pos := P.harm_pos
  commits := cm P
  convicted r s := decide (cm P r s) ∈ r
  never_convicts _ := Finset.notMem_empty _
  welfare_offender r s := by
    show wel P r s 0 = _
    simp [wel, Criminal.DM.sanc]
  welfare_victim r s := by
    show wel P r s 1 = _
    unfold wel
    split_ifs <;> simp_all
  welfare_other r s b h0 h1 := by
    show wel P r s b = wel P ∅ s b
    have hb : b = 2 := by fin_cases b <;> simp_all
    subst hb
    simp [wel]

open Classical in
/-- The utilitarian value of a rule in the deterrence models with three persons: the sanctions on innocent conduct
now fall in the four states where person `0` is good. -/
theorem value_id (T : ℕ) (r : Finset Bool) :
    (contract P kd hna).value T id r =
      P.σ * (if P.deters r then -P.sanc r false else -P.sanc r true - P.harm) +
        P.ρ * (-P.sanc r true - P.harm) + 2 * (P.σ + P.ρ) * (-P.sanc r false) := by
  rw [mk3_value]
  by_cases hd : P.deters r <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, wel, cm, Criminal.DM.q, hd] <;> ring

/-- **Convicting on innocent conduct is worth strictly less, with three persons**
(`Criminal.DM.value_lt_of_false_mem`). -/
theorem value_lt_of_false_mem (T : ℕ) {r : Finset Bool} (hf : false ∈ r) :
    (contract P kd hna).value T id r < (contract P kd hna).value T id (r.erase false) := by
  have hnd : ¬ P.deters r := by
    unfold Criminal.DM.deters
    rw [P.sanc_of_mem hf]
    by_cases ht : true ∈ r
    · rw [P.sanc_of_mem ht]; linarith [P.gain_pos]
    · rw [P.sanc_of_not_mem ht]; linarith [P.gain_pos, P.pen_pos]
  have hf' : false ∉ r.erase false := Finset.notMem_erase false r
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  have hp := P.pen_pos
  have hh := P.harm_pos
  have ht' : P.sanc (r.erase false) true = P.sanc r true := by
    by_cases ht : true ∈ r
    · rw [P.sanc_of_mem ht, P.sanc_of_mem (Finset.mem_erase.2 ⟨by decide, ht⟩)]
    · rw [P.sanc_of_not_mem ht, P.sanc_of_not_mem (fun h => ht (Finset.mem_of_mem_erase h))]
  rw [value_id, value_id, ite_eq_right hnd, P.sanc_of_mem hf, P.sanc_of_not_mem hf', ht']
  have hst : 0 ≤ P.sanc r true := by unfold Criminal.DM.sanc; split_ifs <;> linarith
  split_ifs with hd
  · unfold Criminal.DM.deters at hd
    rw [P.sanc_of_not_mem hf', ht'] at hd
    nlinarith [mul_nonneg hσ.le hst, mul_pos hσ hh, mul_pos (add_pos hσ hρ) hp]
  · nlinarith [mul_nonneg hσ.le hst, mul_pos hσ hh, mul_pos (add_pos hσ hρ) hp]

/-- The chance that convicting on the evidence of the crime convicts, with three persons: `ρ`. -/
theorem pConv_true (hgp : P.gain ≤ P.pen) : (case P kd hna).pConv {true} = P.ρ := by
  have hd : P.deters {true} := P.deters_true_iff.2 hgp
  simp [Criminal.DeterCase.pConv, case, Fintype.sum_prod_type, cm, hd, Criminal.DM.q]

/-- The chance that convicting on the evidence of the crime prevents it, with three persons: `σ`. -/
theorem pPrev_true (hgp : P.gain ≤ P.pen) : (case P kd hna).pPrev {true} = P.σ := by
  have hd : P.deters {true} := P.deters_true_iff.2 hgp
  have hn := P.not_deters_empty
  simp [Criminal.DeterCase.pPrev, case, Fintype.sum_prod_type, cm, hd, hn, Criminal.DM.q]

/-- Convicting on the evidence of the crime creates no crime. -/
theorem deters_case_true : (case P kd hna).Deters {true} := fun _ h =>
  ⟨h.1, Or.inr P.not_deters_empty⟩

/-- **Never convicting is rejected under G3 (every chooser)** (`Criminal.DM.superior_true` with three persons). -/
theorem superior_true (hgp : P.gain ≤ P.pen) (hph : P.pen ≤ P.harm) (hpays : P.pen * P.ρ < P.harm * P.σ) :
    (contract P kd hna).Superior ({true} : Finset Bool) ∅ ∧
      ¬ (contract P kd hna).Justified (∅ : Finset Bool) := by
  have hs : (case P kd hna).HarmSevere := ⟨le_rfl, by show (0 : ℝ) - P.harm ≤ 0 - P.pen; linarith⟩
  have hp : (case P kd hna).Pays {true} := by
    unfold Criminal.DeterCase.Pays
    rw [pConv_true P kd hna hgp, pPrev_true P kd hna hgp]
    show 1 * P.pen * P.ρ < 1 * P.harm * P.σ
    linarith
  exact ⟨(case P kd hna).superior (deters_case_true P kd hna) hs hp,
    (case P kd hna).never_not_justified (deters_case_true P kd hna) hs hp⟩

/-- **Convicting on the evidence is the utilitarian's strict optimum under G3** (`Criminal.DM.value_lt_true`). -/
theorem value_lt_true (hgp : P.gain ≤ P.pen) (hpays : P.pen * P.ρ < P.harm * P.σ) (T : ℕ) {r : Finset Bool}
    (hr : r ≠ {true}) : (contract P kd hna).value T id r < (contract P kd hna).value T id {true} := by
  have hd : P.deters {true} := P.deters_true_iff.2 hgp
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  have hp := P.pen_pos
  have hh := P.harm_pos
  have vt : (contract P kd hna).value T id {true} = -(P.ρ * (P.pen + P.harm)) := by
    rw [value_id, ite_eq_left hd, P.sanc_of_not_mem (by simp), P.sanc_of_mem (by simp)]
    ring
  have ve : (contract P kd hna).value T id ∅ = -((P.σ + P.ρ) * P.harm) := by
    rw [value_id, ite_eq_right P.not_deters_empty, P.sanc_of_not_mem (by simp), P.sanc_of_not_mem (by simp)]
    ring
  by_cases hf : false ∈ r
  · have h1 := value_lt_of_false_mem P kd hna T hf
    have hf' : false ∉ r.erase false := Finset.notMem_erase false r
    by_cases ht : true ∈ r
    · rw [Criminal.DM.rule_eq_true (Finset.mem_erase.2 ⟨by decide, ht⟩) hf'] at h1
      linarith
    · rw [Criminal.DM.rule_eq_empty (fun h => ht (Finset.mem_of_mem_erase h)) hf', ve] at h1
      rw [vt]
      nlinarith
  · by_cases ht : true ∈ r
    · exact absurd (Criminal.DM.rule_eq_true ht hf) hr
    · rw [Criminal.DM.rule_eq_empty ht hf, ve, vt]
      nlinarith

/-- **Convicting on the evidence of the crime is justified under G3** (`Criminal.DM.true_justified`). -/
theorem true_justified (hgp : P.gain ≤ P.pen) (hpays : P.pen * P.ρ < P.harm * P.σ) :
    (contract P kd hna).Justified ({true} : Finset Bool) := by
  refine ⟨Set.mem_univ _, fun r _ hsup => ?_⟩
  by_cases hr : r = {true}
  · subst hr
    exact Contract.superior_irrefl _ hsup
  · exact Contract.not_superior_of_lt chooser_id
      (Filter.Eventually.of_forall fun T => value_lt_true P kd hna hgp hpays T hr) hsup

open Classical in
/-- **Where the sanction exceeds the harm, never convicting is justified, under G3**
(`Criminal.DM.never_justified_of_harm_lt_pen`). -/
theorem never_justified_of_harm_lt_pen (h : P.harm < P.pen) :
    (contract P kd hna).Justified (∅ : Finset Bool) := by
  refine ⟨Set.mem_univ _, fun r _ hsup => ?_⟩
  by_cases hr : r = ∅
  · subst hr
    exact Contract.superior_irrefl _ hsup
  · refine Contract.not_superior_of_floor (t := -P.harm) (fun s b => ?_) ?_ hsup
    · show -P.harm ≤ wel P ∅ s b
      have := P.harm_pos
      unfold wel
      rw [P.sanc_of_not_mem (Finset.notMem_empty _)]
      split_ifs <;> linarith
    · by_cases ht : true ∈ r
      · refine ⟨((0 : Fin 3), false), (0 : Fin 3), ?_⟩
        show wel P r (0, false) 0 < -P.harm
        have hc : cm P r (0, false) := ⟨rfl, Or.inl rfl⟩
        have e : wel P r (0, false) 0 = -P.pen := by simp [wel, hc, P.sanc_of_mem ht]
        rw [e]
        linarith
      · have hf : false ∈ r := by
          by_contra hf
          exact hr (Criminal.DM.rule_eq_empty ht hf)
        refine ⟨((1 : Fin 3), true), (0 : Fin 3), ?_⟩
        show wel P r (1, true) 0 < -P.harm
        have hc : ¬ cm P r (1, true) := fun h => absurd h.1 (by decide)
        have e : wel P r (1, true) 0 = -P.pen := by simp [wel, hc, P.sanc_of_mem hf]
        rw [e]
        linarith

/-- **Where deterrence is not worth its cost, never convicting is justified, under G3**
(`Criminal.DM.never_justified_of_not_pays`). -/
theorem never_justified_of_not_pays (h : P.harm * P.σ < P.pen * P.ρ) :
    (contract P kd hna).Justified (∅ : Finset Bool) := by
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  have hp := P.pen_pos
  have hh := P.harm_pos
  have ve : ∀ T, (contract P kd hna).value T id ∅ = -((P.σ + P.ρ) * P.harm) := fun T => by
    rw [value_id, ite_eq_right P.not_deters_empty, P.sanc_of_not_mem (by simp), P.sanc_of_not_mem (by simp)]
    ring
  have vt : ∀ T, (contract P kd hna).value T id {true} < (contract P kd hna).value T id ∅ := fun T => by
    rw [ve, value_id, P.sanc_of_not_mem (by simp), P.sanc_of_mem (by simp)]
    split_ifs <;> nlinarith
  refine ⟨Set.mem_univ _, fun r _ hsup => ?_⟩
  by_cases hr : r = ∅
  · subst hr
    exact Contract.superior_irrefl _ hsup
  · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_) hsup
    by_cases hf : false ∈ r
    · have h1 := value_lt_of_false_mem P kd hna T hf
      have hf' : false ∉ r.erase false := Finset.notMem_erase false r
      by_cases ht : true ∈ r
      · rw [Criminal.DM.rule_eq_true (Finset.mem_erase.2 ⟨by decide, ht⟩) hf'] at h1
        linarith [vt T]
      · rwa [Criminal.DM.rule_eq_empty (fun h => ht (Finset.mem_of_mem_erase h)) hf'] at h1
    · by_cases ht : true ∈ r
      · rw [Criminal.DM.rule_eq_true ht hf]
        exact vt T
      · exact absurd (Criminal.DM.rule_eq_empty ht hf) hr

end DM3

/-- **(a) The premises are consistent under G3** (`Criminal.deterrence_consistent` with three persons, for persons of
every kind). -/
theorem deterrence_consistent (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ P : Criminal.DM, BadMinority (DM3.contract P kd hna) ∧ (DM3.case P kd hna).Deters {true} ∧
      (DM3.case P kd hna).HarmSevere ∧ (DM3.case P kd hna).Pays {true} ∧
      ¬ (DM3.contract P kd hna).Justified (∅ : Finset Bool) ∧
      (DM3.contract P kd hna).Justified ({true} : Finset Bool) := by
  let P : Criminal.DM := ⟨1, 2, 1 / 2, 2, 1, one_pos, two_pos, by norm_num, two_pos, one_pos⟩
  have hgp : P.gain ≤ P.pen := by norm_num [P]
  have hpays : P.pen * P.ρ < P.harm * P.σ := by norm_num [P]
  refine ⟨P, DM3.badMinority P kd hna, DM3.deters_case_true P kd hna,
    ⟨le_rfl, by show (0 : ℝ) - 2 ≤ 0 - 1; norm_num⟩, ?_,
    (DM3.superior_true P kd hna hgp (by norm_num [P]) hpays).2, DM3.true_justified P kd hna hgp hpays⟩
  unfold Criminal.DeterCase.Pays
  rw [DM3.pConv_true P kd hna hgp, DM3.pPrev_true P kd hna hgp]
  show (1 : ℝ) * 1 * 1 < 1 * 2 * 2
  norm_num

/-- **The premise `HarmSevere` is needed, under G3** (`Criminal.harmSevere_needed` with three persons). -/
theorem harmSevere_needed (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ P : Criminal.DM, BadMinority (DM3.contract P kd hna) ∧ (DM3.case P kd hna).Deters {true} ∧
      (DM3.case P kd hna).Pays {true} ∧ ¬ (DM3.case P kd hna).HarmSevere ∧
      (DM3.contract P kd hna).Justified (∅ : Finset Bool) := by
  let P : Criminal.DM := ⟨3, 2, 1, 2, 1, by norm_num, two_pos, one_pos, two_pos, one_pos⟩
  have hgp : P.gain ≤ P.pen := by norm_num [P]
  refine ⟨P, DM3.badMinority P kd hna, DM3.deters_case_true P kd hna, ?_, fun h => ?_,
    DM3.never_justified_of_harm_lt_pen P kd hna (by norm_num [P])⟩
  · unfold Criminal.DeterCase.Pays
    rw [DM3.pConv_true P kd hna hgp, DM3.pPrev_true P kd hna hgp]
    show (1 : ℝ) * 3 * 1 < 1 * 2 * 2
    norm_num
  · have := h.finish
    change (0 : ℝ) - 2 ≤ 0 - 3 at this
    norm_num at this

/-- **The premise `Pays` is needed, under G3** (`Criminal.pays_needed` with three persons). -/
theorem pays_needed (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ P : Criminal.DM, BadMinority (DM3.contract P kd hna) ∧ (DM3.case P kd hna).Deters {true} ∧
      (DM3.case P kd hna).HarmSevere ∧ ¬ (DM3.case P kd hna).Pays {true} ∧
      (DM3.contract P kd hna).Justified (∅ : Finset Bool) := by
  let P : Criminal.DM := ⟨1, 2, 1 / 2, 1, 3, one_pos, two_pos, by norm_num, one_pos, by norm_num⟩
  have hgp : P.gain ≤ P.pen := by norm_num [P]
  refine ⟨P, DM3.badMinority P kd hna, DM3.deters_case_true P kd hna,
    ⟨le_rfl, by show (0 : ℝ) - 2 ≤ 0 - 1; norm_num⟩, fun h => ?_,
    DM3.never_justified_of_not_pays P kd hna (by norm_num [P])⟩
  unfold Criminal.DeterCase.Pays at h
  rw [DM3.pConv_true P kd hna hgp, DM3.pPrev_true P kd hna hgp] at h
  change (1 : ℝ) * 1 * 3 < 1 * 2 * 1 at h
  norm_num at h

/-! ### The premise `Deters` is needed, with three persons -/

namespace DN3

/-- Person `0` commits the crime in the state `(0, x)` with `x = !l`. -/
def cmN (l : Bool) (s : Fin 3 × Bool) : Prop := s.1 = 0 ∧ s.2 = !l

open Classical in
/-- Welfare: nobody is ever convicted; person `1` bears the harm 2 when the crime is committed. -/
noncomputable def welN (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ := if b = 1 ∧ cmN l s then -2 else 0

/-- The model: three persons of any kinds, six equally likely states, two laws. -/
noncomputable abbrev cN (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) : Contract (pers 3 kd hna) :=
  mk3T Bool Bool (fun _ => 1) (fun _ => one_pos) welN (fun _ _ => True)

open Classical in
/-- The model as a deterrence case. -/
noncomputable def caseN (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) : Criminal.DeterCase (cN kd hna) Bool where
  offender := 0
  victim := 1
  offender_actor := trivial
  offender_ne_victim := show (0 : Fin 3) ≠ 1 from by decide
  law l := l
  law_feasible _ := Set.mem_univ _
  never := false
  wA := 0
  wV := 0
  pen := 1
  harm := 2
  pen_pos := one_pos
  harm_pos := two_pos
  commits := cmN
  convicted _ _ := False
  never_convicts _ h := h
  welfare_offender l s := by
    show welN l s 0 = _
    simp [welN]
  welfare_victim l s := by
    show welN l s 1 = _
    unfold welN
    by_cases h : cmN l s <;> simp [h]
  welfare_other l s b h0 h1 := by
    show welN l s b = welN false s b
    simp [welN, h1]

/-- **The premise `Deters` is needed, under G3** (`Criminal.DN.deters_needed` with three persons). -/
theorem deters_needed (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    BadMinority (cN kd hna) ∧ ¬ (caseN kd hna).Deters true ∧ (caseN kd hna).HarmSevere ∧
      (caseN kd hna).Pays true ∧ (cN kd hna).Justified false := by
  have hv : ∀ T φ (l : Bool), (cN kd hna).value T φ l = φ (-2) + 17 * φ 0 := by
    intro T φ l
    unfold cN mk3T
    rw [mk3_value]
    cases l <;> simp [welN, cmN, Fintype.sum_prod_type, Fin.sum_univ_three] <;> ring
  refine ⟨BadMinority.of_unique (by simp) (fun _ => trivial) fun s => ⟨s.1, rfl, fun _ h => h⟩, fun h => ?_,
    ⟨le_rfl, by show (0 : ℝ) - 2 ≤ 0 - 1; norm_num⟩, ?_, ⟨Set.mem_univ _, fun l _ hsup => ?_⟩⟩
  · have := h ((0 : Fin 3), false) ⟨rfl, rfl⟩
    simp [caseN, cmN] at this
  · unfold Criminal.DeterCase.Pays Criminal.DeterCase.pConv Criminal.DeterCase.pPrev
    show (1 : ℝ) * 1 * _ < 1 * 2 * _
    norm_num [caseN, cmN, Fintype.sum_prod_type, Fin.sum_univ_three]
    exact ⟨((0 : Fin 3), true), by simp⟩
  · obtain ⟨-, φ, -, hlt⟩ := hsup
    obtain ⟨T, hT⟩ := hlt.exists
    rw [hv, hv] at hT
    exact lt_irrefl _ hT

end DN3

/-! ### (b) The harm-principle models with three persons -/

namespace HP3

open Criminal (SelfRegarding OfUse criminalizing_not_justified criminalizing_not_exAnteFreedom
  criminalizing_not_weighed)

/-- The harm-principle models with three persons (`Criminal.HP.hpC` restated): six equally likely states (`(j, ())`:
`j` is the bad actor); the laws are `true` (the conduct is lawful) and `false` (it is a crime for person `0`). -/
noncomputable abbrev hpC (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) (w : Fin 3 × Unit → Fin 3 → ℝ) :
    Contract (pers 3 kd hna) :=
  mk3T Bool Unit (fun _ => 1) (fun _ => one_pos) (fun l s b => if l then w s b else 0)
    (fun l b => l = true ∨ b ≠ 0)

/-- The lift frees the conduct: the law `true`. -/
def liftB (_ : Bool) (_ : Fin 3) (_ : Unit) : Bool := true

/-- Every person can judge its own good. -/
def capAll (_ : Fin 3 × Unit) (_ : Fin 3) : Prop := True

variable (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal)

/-- Welfare in the harm-principle models with three persons: `w` if the conduct is lawful, 0 if it is a crime. -/
theorem welfare_hpC (w : Fin 3 × Unit → Fin 3 → ℝ) (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) :
    (hpC kd hna w).welfare l s b = if l then w s b else 0 := rfl

/-- The lift is the law that leaves the conduct lawful. -/
theorem liftB_eq (l : Bool) (b : Fin 3) (x : Unit) : liftB l b x = true := rfl

/-- Under `false` person `0`'s conduct is curtailed. -/
theorem not_free (w : Fin 3 × Unit → Fin 3 → ℝ) : ¬ (hpC kd hna w).free false (0 : Fin 3) () := by
  simp

/-- The utilitarian value of a law in the harm-principle models with three persons. -/
theorem value_id (w : Fin 3 × Unit → Fin 3 → ℝ) (T : ℕ) (l : Bool) :
    (hpC kd hna w).value T id l = if l then ∑ s : Fin 3 × Unit, (w s 0 + w s 1 + w s 2) else 0 := by
  unfold hpC mk3T
  rw [mk3_value]
  cases l <;> simp

/-- The utilitarian value of a welfare profile in the harm-principle models with three persons. -/
theorem valueP_id (w : Fin 3 × Unit → Fin 3 → ℝ) (T : ℕ) (v : Fin 3 × Unit → Fin 3 → ℝ) :
    Contract.valueP (hpC kd hna w) T id v = ∑ s : Fin 3 × Unit, (v s 0 + v s 1 + v s 2) := by
  unfold hpC mk3T
  rw [mk3_valueP]
  simp

/-- **G3 holds in the harm-principle models with three persons.** -/
theorem badMinority (w : Fin 3 × Unit → Fin 3 → ℝ) : BadMinority (hpC kd hna w) :=
  BadMinority.of_unique (by simp) (fun _ => trivial) fun s => ⟨s.1, rfl, fun _ h => h⟩

/-- **Consistency under G3** (`Criminal.HP.consistent` with three persons). -/
theorem consistent :
    SelfRegarding (hpC kd hna fun _ b => if b = 0 then 1 else 0) liftB false 0 () ∧
    OfUse (hpC kd hna fun _ b => if b = 0 then 1 else 0) liftB false 0 () ∧
    (∀ s, (hpC kd hna fun _ b => if b = 0 then 1 else 0).welfare false s 0 ≤
      (hpC kd hna fun _ b => if b = 0 then 1 else 0).welfare (liftB false 0 ()) s 0) ∧
    ¬ (hpC kd hna fun _ b => if b = 0 then 1 else 0).Justified false ∧
    ¬ (hpC kd hna fun _ b => if b = 0 then 1 else 0).ExAnteFreedom capAll liftB false ∧
    ¬ (hpC kd hna fun _ b => if b = 0 then 1 else 0).WeighedFreedom capAll liftB false ∧
    (hpC kd hna fun _ b => if b = 0 then 1 else 0).Justified true := by
  have hsr : SelfRegarding (hpC kd hna fun _ b => if b = 0 then 1 else 0) liftB false 0 () := by
    intro s c hc
    rw [welfare_hpC, welfare_hpC, liftB_eq]
    simp [hc]
  have hu : OfUse (hpC kd hna fun _ b => if b = 0 then 1 else 0) liftB false 0 () :=
    ⟨((0 : Fin 3), ()), by rw [welfare_hpC, welfare_hpC, liftB_eq]; simp⟩
  have hsov : ∀ s, (hpC kd hna fun _ b => if b = 0 then 1 else 0).welfare false s 0 ≤
      (hpC kd hna fun _ b => if b = 0 then 1 else 0).welfare (liftB false 0 ()) s 0 := fun s => by
    rw [welfare_hpC, welfare_hpC, liftB_eq]
    simp
  have hb : ∀ s, capAll s (0 : Fin 3) := fun _ => trivial
  refine ⟨hsr, hu, hsov, (criminalizing_not_justified hsov (Set.mem_univ _) hsr hu).2,
    criminalizing_not_exAnteFreedom hb (not_free kd hna _) (Set.mem_univ _) hsr hu,
    criminalizing_not_weighed hb (not_free kd hna _) (Set.mem_univ _) hsr hu, Set.mem_univ _, fun l _ => ?_⟩
  refine Contract.not_superior_of_le fun s c => ?_
  rw [welfare_hpC, welfare_hpC]
  cases l <;> by_cases hc : c = 0 <;> simp [hc]

/-- **Sovereignty is needed for the veil's verdict, under G3** (`Criminal.HP.sovereignty_needed` with three persons):
the conduct gains person `0` 1 in one state and loses it 3 in the two others. -/
theorem sovereignty_needed :
    SelfRegarding (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0) liftB false 0 () ∧
    OfUse (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0) liftB false 0 () ∧
    (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0).Justified false ∧
    ¬ (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0).ExAnteFreedom capAll liftB
      false := by
  have hsr : SelfRegarding (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0)
      liftB false 0 () := by
    intro s c hc
    rw [welfare_hpC, welfare_hpC, liftB_eq]
    simp [hc]
  have hu : OfUse (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0) liftB false 0 () :=
    ⟨((0 : Fin 3), ()), by rw [welfare_hpC, welfare_hpC, liftB_eq]; simp⟩
  refine ⟨hsr, hu, ⟨Set.mem_univ _, fun l _ hsup => ?_⟩,
    criminalizing_not_exAnteFreedom (fun _ => trivial) (not_free kd hna _) (Set.mem_univ _) hsr hu⟩
  cases l
  · exact Contract.superior_irrefl _ hsup
  · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_) hsup
    rw [value_id, value_id]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_three]

/-- **Self-regard is needed, under G3** (`Criminal.HP.selfRegarding_needed` with three persons): conduct worth 1 to
person `0` that costs person `1` 3 (person `2` untouched) may be made a crime. -/
theorem selfRegarding_needed :
    OfUse (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0) liftB false 0 () ∧
    ¬ SelfRegarding (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0) liftB false 0 () ∧
    (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0).Justified false ∧
    (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0).ExAnteFreedom capAll liftB false ∧
    (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0).WeighedFreedom capAll liftB false := by
  have hj : ∀ s c, Contract.judged (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0) capAll
      false (liftB false 0 ()) 0 s c = if c = 0 then 1 else if c = 1 then -3 else 0 := by
    intro s c
    unfold Contract.judged
    rw [welfare_hpC, welfare_hpC, liftB_eq]
    by_cases hc : c = 0 <;> simp [hc, capAll]
  have hv : ∀ T, Contract.valueP (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0) T id
      (Contract.judged (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0) capAll false
        (liftB false 0 ()) 0) = -6 := by
    intro T
    rw [valueP_id]
    simp only [hj]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_three]
  have hv0 : ∀ T, (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0).value T id false = 0 :=
    fun T => by rw [value_id]; simp
  have hfree : ∀ b x, ¬ (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0).free false b x →
      b = 0 := by
    intro b x h
    by_contra hb
    exact h (Or.inr hb)
  refine ⟨⟨((0 : Fin 3), ()), ?_⟩, fun h => ?_, ⟨Set.mem_univ _, fun l _ hsup => ?_⟩, fun b x hx _ hsup => ?_,
    fun b x hx _ => ?_⟩
  · rw [welfare_hpC, welfare_hpC, liftB_eq]
    simp
  · have := h ((0 : Fin 3), ()) 1 (show (1 : Fin 3) ≠ 0 by decide)
    rw [welfare_hpC, welfare_hpC, liftB_eq] at this
    norm_num at this
  · cases l
    · exact Contract.superior_irrefl _ hsup
    · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_) hsup
      rw [value_id, value_id]
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_three]
  · obtain rfl := hfree b x hx
    obtain ⟨T, h1⟩ := (Contract.PrefersP.apply hsup.1 id chooser_id).exists
    have e : Contract.valueP (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0) T id
        ((hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0).welfare false) =
        (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0).value T id false := rfl
    rw [e, hv0, hv] at h1
    norm_num at h1
  · obtain rfl := hfree b x hx
    exact Filter.Eventually.of_forall fun T => by rw [hv, hv0]; norm_num

/-- **Self-regard is needed for the cascade's strict freedom step too, under G3**
(`Criminal.HP.selfRegarding_needed_strict` with three persons). -/
theorem selfRegarding_needed_strict :
    (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0).WeighedFreedomStrict capAll liftB
      false := by
  have hj : ∀ s c, Contract.judged (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0) capAll
      false (liftB false 0 ()) 0 s c = if c = 0 then 1 else if c = 1 then -3 else 0 := by
    intro s c
    unfold Contract.judged
    rw [welfare_hpC, welfare_hpC, liftB_eq]
    by_cases hc : c = 0 <;> simp [hc, capAll]
  have hv : ∀ T, Contract.valueP (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0) T id
      (Contract.judged (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0) capAll false
        (liftB false 0 ()) 0) = -6 := by
    intro T
    rw [valueP_id]
    simp only [hj]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_three]
  have hv0 : ∀ T, (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0).value T id false = 0 :=
    fun T => by rw [value_id]; simp
  intro b x hx _
  have hb : b = 0 := by
    by_contra hb
    exact hx (Or.inr hb)
  subst hb
  exact Filter.Eventually.of_forall fun T => by rw [hv, hv0]; norm_num

end HP3

/-! ### (c) The sanction models (Becker) with three persons -/

namespace Becker3

variable (P : Criminal.Becker)

/-- The bad actor offends: it acts on impulse, or the offence pays (`Criminal.Becker.commits`, for three persons). -/
def commits (L : P.San) (s : Fin 3 × Bool) : Prop := s.2 = false ∨ ¬ P.deters L

open Classical in
/-- Welfare with three persons: in the state `(j, x)` the offender `j` bears the fine and the imprisonment; its
victim, the person `j + 1`, bears the harm, receives the fine and bears the further harm of an offender left at
liberty; the third person, `j + 2`, is untouched. -/
noncomputable def wel (L : P.San) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if commits P L s then
    (if b = s.1 then -L.1.1 - L.1.2
      else if b = s.1 + 1 then -P.harm + L.1.1 - (if L.1.2 < P.pbar then P.rep else 0) else 0)
  else 0

open Classical in
/-- Conduct: the bad actor offends (`true`) or not. -/
noncomputable def act (L : P.San) (s : Fin 3 × Bool) (b : Fin 3) : Bool := decide (b = s.1 ∧ commits P L s)

open Classical in
/-- Payoffs: the bad actor gains `gain` from the offence and bears the sanction; the others get their welfare. -/
noncomputable def pay (L : P.San) (s : Fin 3 × Bool) (b : Fin 3) (a : Bool) : ℝ :=
  if b = s.1 then (if a then P.gain - L.1.1 - L.1.2 else 0) else wel P L s b

open Classical in
/-- Malice: what the offender gains from the offence. -/
noncomputable def mal (L : P.San) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if b = s.1 ∧ commits P L s then P.gain else 0

/-- Self-interest: every good actor, and a bad actor when `x = true`. -/
def sel (s : Fin 3 × Bool) (b : Fin 3) : Prop := b ≠ s.1 ∨ s.2 = true

/-- Malice is never negative. -/
theorem mal_nonneg (L : P.San) (s : Fin 3 × Bool) (b : Fin 3) : 0 ≤ mal P L s b := by
  unfold mal; split_ifs; exacts [P.gain_nonneg, le_rfl]

/-- A good actor has no malice. -/
theorem mal_good (L : P.San) (s : Fin 3 × Bool) (b : Fin 3) (h : ¬ b = s.1) : mal P L s b = 0 := by
  unfold mal
  split_ifs with h'
  · exact absurd h'.1 h
  · rfl

/-- What an actor does pays it its welfare plus its malice. -/
theorem pay_act (L : P.San) (s : Fin 3 × Bool) (b : Fin 3) :
    pay P L s b (act P L s b) = wel P L s b + mal P L s b := by
  by_cases hb : b = s.1
  · by_cases hc : commits P L s
    · simp [pay, act, wel, mal, hb, hc]; ring
    · simp [pay, act, wel, mal, hb, hc]
  · simp [pay, mal, hb]

/-- **I1 holds**. -/
theorem self_int (L : P.San) (s : Fin 3 × Bool) (b : Fin 3) (hs : sel s b) (a : Bool) :
    pay P L s b a ≤ pay P L s b (act P L s b) := by
  by_cases hb : b = s.1
  · have hx : s.2 = true := hs.resolve_left (fun h => h hb)
    by_cases hd : P.deters L
    · have hc : ¬ commits P L s := fun h => h.elim (by simp [hx]) (fun h' => h' hd)
      unfold Criminal.Becker.deters at hd
      cases a <;> simp [pay, act, hb, hc]
      linarith
    · have hc : commits P L s := Or.inr hd
      unfold Criminal.Becker.deters at hd
      push Not at hd
      cases a <;> simp [pay, act, hb, hc]
      linarith
  · simp [pay, hb]

open Classical in
/-- **I2 holds**: every person is self-interested with a chance above one half. -/
theorem mostly (b : Fin 3) :
    ∑ s : Fin 3 × Bool, P.q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), P.q s.2 := by
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  rw [sum_filter]
  fin_cases b <;> simp [sel, Criminal.Becker.q, Fintype.sum_prod_type, Fin.sum_univ_three] <;> linarith

/-- **The sanction contract with three persons** (`Criminal.Becker.contract` restated; persons of any kinds `kd`):
every sanction is a feasible law. -/
noncomputable abbrev contract (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) : Contract (pers 3 kd hna) :=
  mk3 P.San Bool Bool P.q P.q_pos (wel P) (act P) (pay P) (mal P) sel (mal_nonneg P) (mal_good P) (pay_act P)
    (self_int P) (mostly P) (fun _ _ => True)

variable (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal)

/-- **G3 holds in the sanction models with three persons.** -/
theorem badMinority : BadMinority (contract P kd hna) := mk3_badMinority

/-- The offender's welfare when it offends. -/
theorem wel_off (L : P.San) (x : Bool) (hc : commits P L (0, x)) : wel P L (0, x) 0 = -L.1.1 - L.1.2 := by
  simp [wel, hc]

open Classical in
/-- The victim's welfare when the offence is committed. -/
theorem wel_vic (L : P.San) (x : Bool) (hc : commits P L (0, x)) :
    wel P L (0, x) 1 = -P.harm + L.1.1 - if L.1.2 < P.pbar then P.rep else 0 := by
  simp [wel, hc]

/-- Nobody's welfare changes when no offence is committed. -/
theorem wel_none (L : P.San) (s : Fin 3 × Bool) (b : Fin 3) (hc : ¬ commits P L s) : wel P L s b = 0 := by
  simp [wel, hc]

/-- The three persons are symmetric: whoever is the bad actor, the offender, its victim and the third person
together face what person `0`, person `1` and person `2` face when person `0` is the bad actor. -/
theorem wel_rotate (φ : ℝ → ℝ) (L : P.San) (j : Fin 3) (x : Bool) :
    φ (wel P L (j, x) 0) + φ (wel P L (j, x) 1) + φ (wel P L (j, x) 2) =
      φ (wel P L (0, x) 0) + φ (wel P L (0, x) 1) + φ 0 := by
  by_cases hc : commits P L (0, x)
  · have hcj : ∀ k, commits P L (k, x) := fun _ => hc
    fin_cases j <;> simp [wel, hcj] <;> ring
  · have hcj : ∀ k, ¬ commits P L (k, x) := fun _ => hc
    simp [wel, hcj]

/-- **The value of a sanction** to a chooser, with three persons: three times the chance-weighted value of the
offender's, the victim's and the third person's welfare, for a self-interested bad actor and for one acting on
impulse (`Criminal.Becker.value_eq`, which has two persons and the factor two). -/
theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (L : P.San) :
    (contract P kd hna).value T φ L = 3 * (P.σ * (φ (wel P L (0, true) 0) + φ (wel P L (0, true) 1) + φ 0) +
      P.ρ * (φ (wel P L (0, false) 0) + φ (wel P L (0, false) 1) + φ 0)) := by
  rw [mk3_value]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  rw [wel_rotate P φ L 0 true, wel_rotate P φ L 0 false, wel_rotate P φ L 1 true, wel_rotate P φ L 1 false,
    wel_rotate P φ L 2 true, wel_rotate P φ L 2 false]
  unfold Criminal.Becker.q
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

open Classical in
/-- **The utilitarian value of a sanction, with three persons**: an offence costs the harm, the imprisonment and the
further harm of an offender left at liberty; the fine is a transfer. -/
theorem value_id (T : ℕ) (L : P.San) :
    (contract P kd hna).value T id L =
      3 * (P.σ * (if P.deters L then 0 else -P.harm - L.1.2 - if L.1.2 < P.pbar then P.rep else 0) +
        P.ρ * (-P.harm - L.1.2 - if L.1.2 < P.pbar then P.rep else 0)) := by
  rw [value_eq]
  have h0 : commits P L (0, false) := Or.inl rfl
  rw [wel_off P L false h0, wel_vic P L false h0]
  by_cases hd : P.deters L
  · have h1 : ¬ commits P L (0, true) := fun h => h.elim (fun h' => Bool.noConfusion h') (fun h' => h' hd)
    rw [wel_none P L (0, true) 0 h1, wel_none P L (0, true) 1 h1, ite_eq_left hd]
    simp only [id]
    ring
  · have h1 : commits P L (0, true) := Or.inr hd
    rw [wel_off P L true h1, wel_vic P L true h1, ite_eq_right hd]
    simp only [id]
    ring

open Classical in
/-- With no incapacitation, the welfare under a sanction. -/
theorem wel_of_rep (hrep : P.rep = 0) (L : P.San) (s : Fin 3 × Bool) (b : Fin 3) :
    wel P L s b = if commits P L s then
      (if b = s.1 then -L.1.1 - L.1.2 else if b = s.1 + 1 then -P.harm + L.1.1 else 0) else 0 := by
  simp [wel, hrep]

/-- **Comparing two sanctions with no incapacitation, with three persons** (`Criminal.Becker.paretoBetter_of`). -/
theorem paretoBetter_of (hrep : P.rep = 0) {L L' : P.San} (hc : P.deters L' ↔ P.deters L)
    (h1 : L'.1.1 + L'.1.2 ≤ L.1.1 + L.1.2) (h2 : L.1.1 ≤ L'.1.1)
    (hs : L'.1.1 + L'.1.2 < L.1.1 + L.1.2 ∨ L.1.1 < L'.1.1) : (contract P kd hna).ParetoBetter L' L := by
  have hcm : ∀ s, commits P L' s ↔ commits P L s := fun s => by unfold commits; rw [hc]
  refine ⟨fun s b => ?_, ?_⟩
  · show wel P L s b ≤ wel P L' s b
    rw [wel_of_rep P hrep, wel_of_rep P hrep, hcm s]
    split_ifs <;> linarith
  · have h0 : ∀ L₀ : P.San, commits P L₀ (0, false) := fun _ => Or.inl rfl
    rcases hs with hs | hs
    · refine ⟨((0 : Fin 3), false), (0 : Fin 3), ?_⟩
      show wel P L (0, false) 0 < wel P L' (0, false) 0
      rw [wel_off P L false (h0 L), wel_off P L' false (h0 L')]
      linarith
    · refine ⟨((0 : Fin 3), false), (1 : Fin 3), ?_⟩
      show wel P L (0, false) 1 < wel P L' (0, false) 1
      rw [wel_vic P L false (h0 L), wel_vic P L' false (h0 L'), hrep]
      simp only [ite_self, sub_zero]
      linarith

/-- **Fines before imprisonment, under G3 (every chooser)** (`Criminal.Becker.not_justified_of_fine_room`). -/
theorem not_justified_of_fine_room (hrep : P.rep = 0) {L : P.San} (hp : 0 < L.1.2) (hf : L.1.1 < P.wealth) :
    ¬ (contract P kd hna).Justified L := by
  set d := min L.1.2 (P.wealth - L.1.1) with hd
  have hd0 : 0 < d := lt_min hp (sub_pos.2 hf)
  have hd1 : d ≤ L.1.2 := min_le_left _ _
  have hd2 : d ≤ P.wealth - L.1.1 := min_le_right _ _
  let L' : P.San := ⟨(L.1.1 + d, L.1.2 - d), by dsimp only; linarith [L.2.1], by dsimp only; linarith,
    by dsimp only; linarith⟩
  have hpb : (contract P kd hna).ParetoBetter L' L :=
    paretoBetter_of P kd hna hrep
      (by unfold Criminal.Becker.deters; dsimp only [L']; constructor <;> intro h <;> linarith)
      (by dsimp only [L']; linarith) (by dsimp only [L']; linarith) (Or.inr (by dsimp only [L']; linarith))
  exact fun hj => hj.efficient ⟨L', Set.mem_univ _, hpb⟩

/-- **No imprisonment beyond what deters, under G3 (every chooser)** (`Criminal.Becker.not_justified_of_excess`). -/
theorem not_justified_of_excess (hrep : P.rep = 0) {L : P.San} (hp : 0 < L.1.2)
    (hx : P.gain < L.1.1 + L.1.2) : ¬ (contract P kd hna).Justified L := by
  set d := min L.1.2 (L.1.1 + L.1.2 - P.gain) with hd
  have hd0 : 0 < d := lt_min hp (sub_pos.2 hx)
  have hd1 : d ≤ L.1.2 := min_le_left _ _
  have hd2 : d ≤ L.1.1 + L.1.2 - P.gain := min_le_right _ _
  let L' : P.San := ⟨(L.1.1, L.1.2 - d), L.2.1, L.2.2.1, by dsimp only; linarith⟩
  have hpb : (contract P kd hna).ParetoBetter L' L :=
    paretoBetter_of P kd hna hrep
      (by unfold Criminal.Becker.deters; dsimp only [L']; constructor <;> intro _ <;> linarith)
      (by dsimp only [L']; linarith) (by dsimp only [L']; linarith) (Or.inl (by dsimp only [L']; linarith))
  exact fun hj => hj.efficient ⟨L', Set.mem_univ _, hpb⟩

/-- **No imprisonment that does not deter, under G3 (every chooser)** (`Criminal.Becker.not_justified_of_useless`). -/
theorem not_justified_of_useless (hrep : P.rep = 0) {L : P.San} (hp : 0 < L.1.2) (hn : ¬ P.deters L) :
    ¬ (contract P kd hna).Justified L := by
  let L' : P.San := ⟨(L.1.1, 0), L.2.1, L.2.2.1, le_rfl⟩
  have hn' : ¬ P.deters L' := by
    unfold Criminal.Becker.deters at hn ⊢
    dsimp only [L']
    linarith
  have hpb : (contract P kd hna).ParetoBetter L' L :=
    paretoBetter_of P kd hna hrep (iff_of_false hn' hn) (by dsimp only [L']; linarith)
      (by dsimp only [L']; linarith) (Or.inl (by dsimp only [L']; linarith))
  exact fun hj => hj.efficient ⟨L', Set.mem_univ _, hpb⟩

/-- **Imprisonment only for an offender who cannot pay, under G3 (every chooser)**
(`Criminal.Becker.prison_only_judgmentProof`). -/
theorem prison_only_judgmentProof (hrep : P.rep = 0) {L : P.San} (hj : (contract P kd hna).Justified L)
    (hp : 0 < L.1.2) : L.1.1 = P.wealth ∧ L.1.1 + L.1.2 = P.gain ∧ P.wealth < P.gain := by
  have hf : L.1.1 = P.wealth := by
    by_contra h
    exact not_justified_of_fine_room P kd hna hrep hp (lt_of_le_of_ne L.2.2.1 h) hj
  have hd : P.deters L := by
    by_contra h
    exact not_justified_of_useless P kd hna hrep hp h hj
  have he : L.1.1 + L.1.2 = P.gain := by
    by_contra h
    exact not_justified_of_excess P kd hna hrep hp (lt_of_le_of_ne hd (Ne.symm h)) hj
  exact ⟨hf, he, by linarith⟩

/-- **No imprisonment of a solvent offender, under G3 (every chooser)** (`Criminal.Becker.no_prison_of_solvent`). -/
theorem no_prison_of_solvent (hrep : P.rep = 0) (hw : P.gain ≤ P.wealth) {L : P.San}
    (hj : (contract P kd hna).Justified L) : L.1.2 = 0 := by
  by_contra h
  have := prison_only_judgmentProof P kd hna hrep hj (lt_of_le_of_ne L.2.2.2 (Ne.symm h))
  linarith [this.2.2]

/-- **The veil's sanction under G3** (`Criminal.Becker.veil_chooses` with three persons; premise D, no
incapacitation): fining the whole wealth and imprisoning for the rest of the gain is justified, the only justified
deterring sanction (every chooser), and the utilitarian's strict optimum. -/
theorem veil_chooses (hrep : P.rep = 0) (hw : P.wealth ≤ P.gain) (hD : P.DeterrencePays) :
    (contract P kd hna).Justified (P.least hw) ∧
      (∀ L : P.San, (contract P kd hna).Justified L → P.deters L → L = P.least hw) ∧
      ∀ L : P.San, L ≠ P.least hw → ∀ T, (contract P kd hna).value T id L <
        (contract P kd hna).value T id (P.least hw) := by
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  have hh := P.harm_pos
  have hdl : P.deters (P.least hw) := by unfold Criminal.Becker.deters Criminal.Becker.least; dsimp only; linarith
  have hlt : ∀ L : P.San, L ≠ P.least hw → ∀ T, (contract P kd hna).value T id L <
      (contract P kd hna).value T id (P.least hw) := by
    intro L hL T
    rw [value_id, value_id, ite_eq_left hdl, hrep]
    simp only [ite_self, sub_zero]
    have hll : (P.least hw).1.2 = P.gain - P.wealth := rfl
    rw [hll]
    by_cases hd : P.deters L
    · rw [ite_eq_left hd]
      have hgt : P.gain - P.wealth < L.1.2 := by
        unfold Criminal.Becker.deters at hd
        have h1 := L.2.2.1
        rcases (show P.gain - P.wealth ≤ L.1.2 by linarith).eq_or_lt with h | h
        · exfalso
          apply hL
          have hf : L.1.1 = P.wealth := by linarith
          exact Subtype.ext (Prod.ext hf h.symm)
        · exact h
      nlinarith
    · rw [ite_eq_right hd]
      unfold Criminal.Becker.DeterrencePays at hD
      nlinarith [L.2.2.2]
  refine ⟨⟨Set.mem_univ _, fun L _ hsup => ?_⟩, fun L hj hd => ?_, hlt⟩
  · by_cases hL : L = P.least hw
    · subst hL
      exact Contract.superior_irrefl _ hsup
    · exact Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => hlt L hL T) hsup
  · rcases L.2.2.2.eq_or_lt with h0 | h0
    · unfold Criminal.Becker.deters at hd
      have hf : L.1.1 = P.wealth := le_antisymm L.2.2.1 (by linarith)
      exact Subtype.ext (Prod.ext hf (by show L.1.2 = P.gain - P.wealth; linarith))
    · obtain ⟨hf, he, -⟩ := prison_only_judgmentProof P kd hna hrep hj h0
      exact Subtype.ext (Prod.ext hf (by show L.1.2 = P.gain - P.wealth; linarith))

/-- **A larger fine, paid to the victim, is weakly preferred by every chooser, under G3** (no incapacitation; up to
half the harm; `Criminal.Becker.prefers_larger_fine`). -/
theorem prefers_larger_fine (hrep : P.rep = 0) {L L' : P.San} (hp : L.1.2 = 0) (hp' : L'.1.2 = 0)
    (hd : P.deters L) (hle : L.1.1 ≤ L'.1.1) (hh : 2 * L'.1.1 ≤ P.harm) : (contract P kd hna).Prefers L' L := by
  have hd' : P.deters L' := by unfold Criminal.Becker.deters at hd ⊢; linarith
  have h0 : ∀ L₀ : P.San, commits P L₀ (0, false) := fun _ => Or.inl rfl
  have h1 : ¬ commits P L (0, true) := fun h => h.elim (fun h' => Bool.noConfusion h') (fun h' => h' hd)
  have h1' : ¬ commits P L' (0, true) := fun h => h.elim (fun h' => Bool.noConfusion h') (fun h' => h' hd')
  refine Contract.Prefers.of_forall fun T φ hφ => ?_
  rw [value_eq, value_eq, wel_none P L _ 0 h1, wel_none P L _ 1 h1, wel_none P L' _ 0 h1',
    wel_none P L' _ 1 h1', wel_off P L false (h0 L), wel_vic P L false (h0 L),
    wel_off P L' false (h0 L'), wel_vic P L' false (h0 L'), hrep, hp, hp']
  simp only [ite_self, sub_zero]
  have hsp : φ (-L.1.1) + φ (-P.harm + L.1.1) ≤ φ (-L'.1.1) + φ (-P.harm + L'.1.1) := by
    have := Contract.spread_le hφ (a := -P.harm + L'.1.1) (b := -L'.1.1) (a' := -P.harm + L.1.1) (b' := -L.1.1)
      (by linarith) (by linarith) (by linarith)
    linarith
  have hs := mul_le_mul_of_nonneg_left hsp P.ρ_pos.le
  linarith

/-- **The least fine that deters is not the veil's fine when the victim could be paid more, under G3**
(`Criminal.Becker.least_fine_not_justified` with three persons). -/
theorem least_fine_not_justified (hrep : P.rep = 0) (hgw : P.gain < P.wealth) (hgh : 2 * P.gain < P.harm) :
    ¬ (contract P kd hna).Justified ⟨(P.gain, 0), P.gain_nonneg, hgw.le, le_rfl⟩ := by
  set f' := min P.wealth (P.harm / 2) with hf'
  have hf1 : f' ≤ P.wealth := min_le_left _ _
  have hf2 : f' ≤ P.harm / 2 := min_le_right _ _
  have hgf : P.gain < f' := lt_min hgw (by linarith)
  set L : P.San := ⟨(P.gain, 0), P.gain_nonneg, hgw.le, le_rfl⟩ with hL
  let L' : P.San := ⟨(f', 0), by dsimp only; linarith [P.gain_nonneg], hf1, le_rfl⟩
  have hd : P.deters L := by unfold Criminal.Becker.deters; rw [hL]; dsimp only; linarith
  have hd' : P.deters L' := by unfold Criminal.Becker.deters; dsimp only [L']; linarith
  have hpref := prefers_larger_fine P kd hna hrep (L := L) (L' := L') rfl rfl hd (by dsimp only [L']; linarith)
    (by dsimp only [L']; linarith)
  have h0 : ∀ L₀ : P.San, commits P L₀ (0, false) := fun _ => Or.inl rfl
  have h1 : ¬ commits P L (0, true) := fun h => h.elim (fun h' => Bool.noConfusion h') (fun h' => h' hd)
  have h1' : ¬ commits P L' (0, true) := fun h => h.elim (fun h' => Bool.noConfusion h') (fun h' => h' hd')
  refine fun hj => hj.2 L' (Set.mem_univ _) ⟨hpref, fun x => min x (-P.harm + f'), chooser_min _,
    Filter.Eventually.of_forall fun T => ?_⟩
  rw [value_eq, value_eq, wel_none P L _ 0 h1, wel_none P L _ 1 h1, wel_none P L' _ 0 h1',
    wel_none P L' _ 1 h1', wel_off P L false (h0 L), wel_vic P L false (h0 L),
    wel_off P L' false (h0 L'), wel_vic P L' false (h0 L'), hrep]
  simp only [ite_self, sub_zero, hL, L']
  have hρ := P.ρ_pos
  have e1 : min (-P.gain) (-P.harm + f') = -P.harm + f' := min_eq_right (by linarith)
  have e2 : min (-P.harm + P.gain) (-P.harm + f') = -P.harm + P.gain := min_eq_left (by linarith)
  have e3 : min (-f') (-P.harm + f') = -P.harm + f' := min_eq_right (by linarith)
  rw [e1, e2, e3, min_self]
  nlinarith

end Becker3

/-- **Incapacitation is needed for the exception, under G3** (`Criminal.Becker.incapacitation_needed` with three
persons, for persons of every kind): imprisonment can be justified for an offender who needs no deterring. -/
theorem incapacitation_needed (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ P : Criminal.Becker, BadMinority (Becker3.contract P kd hna) ∧ P.gain ≤ P.wealth ∧
      ∃ L : P.San, (Becker3.contract P kd hna).Justified L ∧ 0 < L.1.2 := by
  let P : Criminal.Becker := ⟨1, 0, 0, 1, 1, 2, 1, one_pos, le_rfl, le_rfl, one_pos, one_pos, two_pos.le⟩
  let L : P.San := ⟨(0, 1), le_rfl, le_rfl, zero_le_one⟩
  have hdet : ∀ L' : P.San, P.deters L' := fun L' => by
    show (0 : ℝ) ≤ L'.1.1 + L'.1.2
    linarith [L'.2.1, L'.2.2.2]
  have hv : ∀ (L' : P.San) T, (Becker3.contract P kd hna).value T id L' =
      3 * (-1 - L'.1.2 - if L'.1.2 < 1 then 2 else 0) := fun L' T => by
    rw [Becker3.value_id, ite_eq_left (hdet L')]
    show 3 * (1 * 0 + 1 * (-1 - L'.1.2 - if L'.1.2 < 1 then 2 else 0)) = _
    ring
  refine ⟨P, Becker3.badMinority P kd hna, le_rfl, L, ⟨Set.mem_univ _, fun L' _ hsup => ?_⟩, zero_lt_one⟩
  by_cases hL : L' = L
  · subst hL
    exact Contract.superior_irrefl _ hsup
  · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_) hsup
    rw [hv, hv]
    have hf : L'.1.1 = 0 := le_antisymm L'.2.2.1 L'.2.1
    have hp1 : L'.1.2 ≠ 1 := fun h => hL (Subtype.ext (Prod.ext hf h))
    show 3 * (-1 - L'.1.2 - if L'.1.2 < 1 then 2 else 0) < 3 * (-1 - 1 - if (1 : ℝ) < 1 then 2 else 0)
    rw [ite_eq_right (lt_irrefl _)]
    split_ifs with h
    · linarith [L'.2.2.2]
    · have : 1 < L'.1.2 := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hp1)
      linarith

/-- **(c) The premises are consistent under G3** (`Criminal.Becker.sanctions_consistent` with three persons, for
persons of every kind): a judgment-proof offender is fined 1 and imprisoned for 1; a solvent one is fined 1. -/
theorem sanctions_consistent (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    (∃ P : Criminal.Becker, BadMinority (Becker3.contract P kd hna) ∧ P.rep = 0 ∧ P.wealth < P.gain ∧
      P.DeterrencePays ∧ ∃ L : P.San, (Becker3.contract P kd hna).Justified L ∧ L.1 = (1, 1)) ∧
    (∃ P : Criminal.Becker, BadMinority (Becker3.contract P kd hna) ∧ P.rep = 0 ∧ P.gain ≤ P.wealth ∧
      P.DeterrencePays ∧ ∃ L : P.San, (Becker3.contract P kd hna).Justified L ∧ L.1 = (1, 0)) := by
  constructor
  · let P : Criminal.Becker := ⟨4, 2, 1, 2, 1, 0, 1, by norm_num, by norm_num, zero_le_one, two_pos, one_pos, le_rfl⟩
    have hw : P.wealth ≤ P.gain := by norm_num [P]
    have hD : P.DeterrencePays := by unfold Criminal.Becker.DeterrencePays; norm_num [P]
    exact ⟨P, Becker3.badMinority P kd hna, rfl, by norm_num [P], hD, P.least hw,
      (Becker3.veil_chooses P kd hna rfl hw hD).1, by simp [Criminal.Becker.least, P]; norm_num⟩
  · let P : Criminal.Becker := ⟨4, 1, 1, 2, 1, 0, 1, by norm_num, zero_le_one, zero_le_one, two_pos, one_pos, le_rfl⟩
    have hw : P.wealth ≤ P.gain := le_rfl
    have hD : P.DeterrencePays := by unfold Criminal.Becker.DeterrencePays; norm_num [P]
    exact ⟨P, Becker3.badMinority P kd hna, rfl, le_rfl, hD, P.least hw,
      (Becker3.veil_chooses P kd hna rfl hw hD).1, by simp [Criminal.Becker.least, P]⟩

/-- **Kind is never the ground (sanctions), under G3** (`Criminal.Becker.value_kind_free` with three persons). -/
theorem value_kind_free (P : Criminal.Becker) (kd kd' : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal)
    (hna' : ∀ b, kd' b ≠ .animal) (T : ℕ) (φ : ℝ → ℝ) (L : P.San) :
    (Becker3.contract P kd hna).value T φ L = (Becker3.contract P kd' hna').value T φ L := by
  rw [mk3_value, mk3_value]

/-- **Kind is never the ground (justification), under G3** (`Criminal.Becker.justified_kind_free` with three
persons). -/
theorem justified_kind_free (P : Criminal.Becker) (kd kd' : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal)
    (hna' : ∀ b, kd' b ≠ .animal) (L : P.San) :
    (Becker3.contract P kd hna).Justified L ↔ (Becker3.contract P kd' hna').Justified L := by
  have hs : ∀ L₁ L₂ : P.San, (Becker3.contract P kd hna).Superior L₁ L₂ ↔
      (Becker3.contract P kd' hna').Superior L₁ L₂ := by
    intro L₁ L₂
    simp only [Contract.Superior, Contract.Prefers, value_kind_free P kd kd' hna hna']
  exact ⟨fun h => ⟨Set.mem_univ _, fun L' _ hL' => h.2 L' (Set.mem_univ _) ((hs L' L).2 hL')⟩,
    fun h => ⟨Set.mem_univ _, fun L' _ hL' => h.2 L' (Set.mem_univ _) ((hs L' L).1 hL')⟩⟩

/-- Neither an AI nor an individual is an animal. -/
theorem ai_human_human_not_animal : ∀ b, (![.ai, .human, .human] : Fin 3 → Kind) b ≠ .animal := by
  intro b; fin_cases b <;> simp

/-- **The least sanction that deters an AI, under G3** (`Criminal.Becker.ai_least` with an AI and two individuals,
any of whom may offend): the AI's sanction is the same as anyone's. -/
theorem ai_least (P : Criminal.Becker) (hrep : P.rep = 0) (hw : P.wealth ≤ P.gain) (hD : P.DeterrencePays) :
    (Becker3.contract P ![.ai, .human, .human] ai_human_human_not_animal).Justified (P.least hw) ∧
      (∀ L : P.San, (Becker3.contract P ![.ai, .human, .human] ai_human_human_not_animal).Justified L →
        P.deters L → L = P.least hw) ∧
      (P.gain ≤ P.wealth → ∀ L : P.San,
        (Becker3.contract P ![.ai, .human, .human] ai_human_human_not_animal).Justified L → L.1.2 = 0) :=
  ⟨(Becker3.veil_chooses P _ _ hrep hw hD).1, (Becker3.veil_chooses P _ _ hrep hw hD).2.1,
    fun hs _ hj => Becker3.no_prison_of_solvent P _ _ hrep hs hj⟩

end Crim3

/-! ## 5. Every restated model carries G3 -/

/-- **G3 holds in every restated model** (the repair, in one statement). The deterrence, `Deters`-needed,
harm-principle and sanction models of Lex.Criminal (three persons of any kinds), the trial models M1–M3 and the
retroactivity models R0–R2 of Lex.DueProcess (three individuals), the two-law, appeal, bench and G3-bench court
models of Lex.Courts (three individuals), and the Mirrlees, tax-mix, Model A, saving, heirs, competition and land
models of Lex.Tax (three states) all satisfy `BadMinority`: every actor's chance of being bad is `1/3 < 1/2`. -/
theorem models_badMinority (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) (Pd : Criminal.DM)
    (Pb : Criminal.Becker) (w : Fin 3 × Unit → Fin 3 → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) :
    (BadMinority (Crim3.DM3.contract Pd kd hna) ∧ BadMinority (Crim3.DN3.cN kd hna) ∧
      BadMinority (Crim3.HP3.hpC kd hna w) ∧ BadMinority (Crim3.Becker3.contract Pb kd hna)) ∧
    (BadMinority Due3.C1 ∧ BadMinority Due3.C2 ∧ BadMinority Due3.C3 ∧ BadMinority Due3.CR0 ∧
      BadMinority Due3.CR1 ∧ BadMinority Due3.CR2) ∧
    (BadMinority (Courts3.CD τ hτ feas) ∧ BadMinority (Courts3.CA τ hτ) ∧ BadMinority (Courts3.CB τ hτ) ∧
      BadMinority (Courts3.CG τ hτ)) ∧
    (BadMinority Tax3.mirC ∧ BadMinority Tax3.taxC ∧ BadMinority Tax3.modelA ∧ BadMinority Tax3.asC ∧
      BadMinority Tax3.nsC ∧ BadMinority Tax3.heC ∧ BadMinority Tax3.raceC) := by
  have hc : ∀ {n : ℕ} {luck : Fin (n + 1) → ℝ} {hluck : ∀ z, 0 < luck z} {L : Type} {feas : Set L}
      {σ : L → Fin 3 × Fin (n + 1) → Fin 3 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b},
      BadMinority (Courts3.court n luck hluck L feas σ hσ) := fun {_ _ _ _ _ _ _} =>
    Courts3.court_badMinority _ _ _ _ _ _ _
  refine ⟨⟨Crim3.DM3.badMinority Pd kd hna, (Crim3.DN3.deters_needed kd hna).1, Crim3.HP3.badMinority kd hna w,
    Crim3.Becker3.badMinority Pb kd hna⟩, ⟨Due3.court_badMinority _ _ _ _ _ _ _ _,
    Due3.court_badMinority _ _ _ _ _ _ _ _, Due3.court_badMinority _ _ _ _ _ _ _ _, Due3.mk3_badMinority,
    Due3.mk3_badMinority, Due3.mk3_badMinority⟩, ⟨hc, hc, hc, hc⟩, ?_⟩
  exact ⟨Tax3.econU3_badMinority, Tax3.econU3_badMinority, Tax3.econU3_badMinority, Tax3.econU3_badMinority,
    Tax3.econU3_badMinority, Tax3.econU3_badMinority, Tax3.econU3_badMinority⟩

/-! ## Moved to the core (deprecated alias, so that citations resolve) -/

@[deprecated (since := "2026-12-11")] alias badMinority_of_unique := BadMinority.of_unique

end Lex.ThreeActors
