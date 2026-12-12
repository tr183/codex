/-
Lex.Joint: the core's premise bundles, version 2 and versions 3 to 8 (the whole code, the 116 modules that
`Lex.Derived` imports), hold together in one model, with module models for what is not a statement about one contract.

The open item: the premises of `Lex.Derived.PremisesV2` were each shown consistent in their own module, but not
jointly in one model. This module settles it, finds what the bundle forces when it holds (sections 1 and 2), and
shows that version 3's bundle (`Lex.Derived.PremisesV3`), which took up the changes proposed here, holds in a joint model
in which P3 and E4 keep their bite (section 3).

1. **Joint consistency** (`premisesV2_consistent`, `principlesV2_joint`). One world, contract and institutions in
   which every premise of `PremisesV2` holds at once, together with `C.Justified l`: so `justified_principlesV2`
   applies non-vacuously and the justified law satisfies every principle in its derived form (`PrinciplesV2`). The
   world: one being per generation, all on Earth (forced by E4's `OneEarth`), so the beings are the natural numbers;
   generation 0 an individual, 1 an AI in a robot, 2 a merged being in cyberspace, every later one an individual; two
   states (the actors of even or of odd generation are bad); two feasible laws, the good law `true` and the bad law
   `false`, which differ only in that under the bad law the being of generation 0 suffers (a triage, as P5's premise
   requires). The premises of P1 (a non-rival right), P2, P4 (a devolution gain), P5 (a victim) and P7 (a
   curtailment) are not merely vacuous there: the bad law triggers them, and it breaks P1, P2, P4, P5 and P7
   (`bad_law_breaks`).

2. **What the bundle forces: three real tensions between the modules' premises** (proved in the general axiom
   system; none is a contradiction, but each limits what the joint derivation can mean).
   - **P5's triage against P3's premise** (`triage_not_worth`, `triage_checks_vacuous`,
     `checkPremiseH_iff_of_triage`). Under `Suffering.Triage` (every feasible law gives every being the same goods,
     suffering does not depend on the state) no check between feasible laws is worth its cost: a check's effect
     must then be the same in every state, and in a state where the acting holder is good (G2) it prevents nothing,
     so its effect is minus its cost everywhere. Hence `Checks.CheckPremiseH` holds only when every feasible law
     already lets every office be stopped by another holder and needs two holders for every coercive act: in every
     model of the bundle, P3's clauses (a) and (b) hold of every feasible law, and the veil does no work for them.
   - **P5's triage against E4's premises** (`triage_protectsEnvForGood`). Under the triage, one being per
     generation, the present environment fixed, the margin positive and a sustaining law feasible, **every feasible
     law** (not only every justified one) protects Earth's environment for good: a law that ran it down would give
     the generations the sustaining law's goods minus the suffering of at most one victim, which bounds the
     cumulative shortfall that running down makes unbounded. In every model of the bundle E4 for good holds of
     every feasible law, and the veil does no work for it either.
   - **E4's `OneEarth` against the core's standing axiom** (`oneEarth_no_animal_with_human`,
     `oneEarth_single_copy`). `OneEarth` gives every being the same chance; individuals and animals are never
     copied, so their standing is their chance; `animal_lower` then fails. No model of the bundle has both an
     individual and an animal: the dolphin cannot share a world with a person there. And where an individual exists,
     no lineage of an AI or merged being has more than one copy.
   `premisesV2_forces` collects the three: any contract meeting `PremisesV2` has them.

3. **What is not derivable.** Nothing new is claimed derivable or not here: every principle is derived in its
   module. What this module shows is that, jointly, P3 (a, b) and E4 for good are derived only vacuously, because
   P5's triage premise is global (it constrains every pair of feasible laws).

**Suggested change (a module change, not a priority rule), adopted in version 3**. Make P5's triage
premise local: ask `GoodsFixed`, `Stateless`, `OneVictim`, `VictimsEqual` and `SufferingFirst` only of the justified
law and the feasible laws that would spare one of its beings some suffering (now `Suffering.TriageAt`, which gives P5
by `Suffering.protectsExAnte_of_triageAt`). Then checks and environmental laws can differ in goods, and P3 and E4 keep
their bite in a joint model. Separately, read `OneEarth`'s equal chance per generation (a representative being), not
per being, so that animals of lower standing can exist in E4's class of worlds (now `Environment.OneEarthGen`, with
`Environment.justified_protectsEnvForGood_gen`).

4. **Version 3: a joint model with bite** (section 3; `premisesV3_consistent`, `principlesV3_joint`). One world,
   contract, institutions and law in which `C.Justified l` and every premise of `Derived.PremisesV3` hold at once (P1's
   premise, P2's M, P3's premise read with common control `Checks.CheckPremiseC`, P4's R, H and U, P5's triage local to
   the justified law, P7's sovereignty, one Earth per generation, and E4's environment premises), with bad actors a
   minority (G3, `BadMinority`) and a dolphin beside a person; so `Derived.justified_principlesV3` applies and the
   justified law satisfies `PrinciplesV3`. The three tensions of section 2 are resolved there: the local triage leaves
   laws that differ in goods free, so a law without the check and a law that overuses the environment are feasible and
   break P3 and E4 (`checks_bite`, `environment_bite`); and the per-generation reading of one Earth lets an animal of
   lower standing share each generation with a person. The world is `Environment.animalWorld` (in every generation an
   individual of chance 2/3 and a dolphin of chance 1/3); three states, in state `s` the individuals of generation
   `s` mod 3 bad, so each actor is bad with chance 1/3; a law is six independent switches (the right, the measure, the
   check, the level of the task, the liberty, sustaining the environment), all combinations feasible, and the justified
   law sets all six for the beings they concern. The check is a real remedy: without it the bad holder of office 0
   (generation 0) harms the individual of generation 1; office 1 (generation 1's individual, of another lineage and its
   own controller) can stop it; it costs generation 1's individual and dolphin 1 each, through their environment; it
   is worth its cost (4 against 3) and progressive, and the veil rejects the law without it although the justified
   law is not Pareto-better (`noCheck_rejected`). The environment regrows to 3 each generation from its present 2;
   overuse takes 2 every generation, keeps it at 1 or below for good, and the veil rejects it. One limit, said
   plainly: the environment there matters by its amenity only (`a = 0`: shares, and so resources, have no value of
   their own), because with two beings per generation a positive `a` leaves no room for net regrowth at the present
   state (`Environment.no_regrowth_of_two_gen`), and the check's cost needs a later generation with slack above the
   sustainable welfare. So overuse gains nobody anything in the model, and the veil rejects it by Pareto
   (`deplete_rejected`); what is new against section 1 is that such a law is feasible at all. Likewise P5's local
   premise holds because nobody suffers under the justified law; the bad law (`bad_law_breaks`) makes the individual
   of generation 0 suffer and breaks every principle in its version 3 form, so none of them is vacuous. The model lies
   outside the v2 bundle (`not_premisesV2`).

5. **Version 4** (section 5; `premisesV4_consistent`): a victims' fund with real flows, and the order of decision with
   version 4's two priority rules (`Contract.TRulesV4`), the torture rule biting.
6. **Version 5** (section 6; `premisesV5_consistent`): the order of decision with all three of the priority rules
   (`Contract.TRules`: paternalism, torture, killing an innocent to save others), each of them biting
   (`V5.paternalism_bites`, `V5.torture_bites`, `V5.sacrifice_bites`); an animal; the open class of kinds
   (`OpenWorld.ofCore`, `OpenVeil.justified_ofContract`); premise K as a premise only (`ByCapacity`); P3 and
   E4 still biting.
7. **Version 6** (section 7; `premisesV6_consistent`): version 6's new premise structures (a rule that spares, waste in
   its social-cost form, notice before ending a hosting, premise F, holders bad together, the order with further
   rules) in the same model, every earlier witness still biting.
8. **Version 7** (section 8; `premisesV7_consistent`, `premisesV7_modules`): everything of section 7 together with version
   7's premise structures that hold in the joint model (`Unharmed`, `Alloc` and `Sorting`, `RegressiveTransfer`,
   `GuardianCheck`, `Captured`, premise C `Corporations.ControlTogether`, premise CG, premise R
   `Population.Recount`, premise NC `Population.NeverCreated`), each marked in its docstring where it holds only
   trivially or degenerately there; and, in `premisesV7_modules`, the premises that are not about one contract (CC,
   INSURANCE) or that fail or are only degenerate in the joint model (H, `GuardianCheck` through the guardian's
   badness, `Regulation`, `SureLoss`, a regressive transfer with a gainer, capture with the choosers split, a recount
   that changes copy counts, NC with a candidate never created), each in a module model.

9. **Version 8** (section 9; `premisesV8_consistent`, `premisesV8_modules`): everything of section 8
   under institutions with one common controller (`V8.instC`), with premise C now non-trivial, premise NC non-vacuous
   and at work, the reason premise R is only the identity in the joint world proved (`V8.copies_one`), version 8's premise
   shapes (`Saving`, `Costlier`, `Burns`, `OperatesAs`) non-vacuous; the remaining premises of the last 21
   modules in their module models.

Every theorem holds for every chooser (every increasing concave φ): no step here uses a particular chooser beyond
what the cited core and module theorems use. (In section 3 the justified law is shown justified with the threshold
chooser `min · 2` against the laws without the check, `Contract.not_superior_of_floor`, and by unanimity against the
rest; that is a fact about the model, not a restriction of any theorem.)
-/
import Lex.Derived
import Lex.Associations
import Lex.Profession
import Lex.Remedies
import Lex.SecuritiesII
import Lex.FederalCourts
import Lex.TaxFinance

open Finset Filter

namespace Lex.Joint

/-! ## 1. The joint model -/

/-- The kinds: generation 1 is an AI, generation 2 a merged being, every other generation an individual. There is no
animal: under `OneEarth` none can share a world with an individual (`oneEarth_no_animal_with_human`). -/
def kindJ (b : ℕ) : Kind := if b = 1 then .ai else if b = 2 then .merged else .human

/-- The substrates: the AI is a robot, the merged being lives in cyberspace, the individuals in bodies. -/
def substrateJ (b : ℕ) : Substrate := if b = 1 then .robot else if b = 2 then .cyber else .body

/-- No being of the joint world is an animal. -/
theorem kindJ_ne_animal (b : ℕ) : kindJ b ≠ .animal := by
  unfold kindJ; split_ifs <;> simp

/-- **The joint world.** One being per generation (the beings are the natural numbers, `gen` the identity), all on
Earth; every being is an actor and a party; one legal entity, of the first two beings; one right and one liberty;
every being its own lineage. -/
abbrev world : World where
  Being := ℕ
  Entity := Unit
  kind := kindJ
  substrate := substrateJ
  place _ := .earth
  gen b := b
  sentient b := kindJ b ≠ .ai
  party _ := True
  actor _ := True
  members _ := {0, 1}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := ℕ
  lineage b := b
  lives := fun b => by unfold kindJ substrateJ; split_ifs <;> simp [Kind.Lives]
  entity_backed := fun _ => ⟨0, by simp⟩
  animal_sentient := fun b hb => absurd hb (kindJ_ne_animal b)
  animal_not_party := fun b hb => absurd hb (kindJ_ne_animal b)
  earth_now := fun _ _ => rfl
  finite_upto := fun T => Set.finite_le_nat T
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage := fun L => (Set.finite_singleton L).subset fun _ h => h
  lineage_single := fun _ _ h _ => h

/-- Suffering: under the bad law `false` the being of generation 0 suffers 1; nobody else suffers, ever. -/
def sufferingJ (l : Bool) (b : ℕ) : ℝ := if l = false ∧ b = 0 then 1 else 0

/-- **The joint contract.** Two feasible laws, `true` (good) and `false` (bad). Two states of chance 1 each: in state
`s` the actors whose generation has the parity of `s` are bad. Every being has chance 1 behind the veil. Earth's
environment stays at 1 under both laws (nothing is used, nothing regrows), every being's goods are the environment,
so welfare is 1 less suffering. Under the bad law the being of generation 0 lacks the right, the liberty and the
measure's protection, and the task goes to the larger level 1; under the good law to the local level 0. Every office
is checked by the other, and every coercive act needs both; nobody holds any power. -/
noncomputable abbrev contract : Contract world where
  Law := Bool
  feasible := Set.univ
  State := Fin 2
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := b % 2 = s.val
  bad_actor := fun _ _ _ => trivial
  some_bad := fun s => ⟨s.val, Nat.mod_eq_of_lt s.isLt⟩
  some_good := fun s => by
    fin_cases s
    · exact ⟨1, trivial, by decide⟩
    · exact ⟨0, trivial, by decide⟩
  bad_possible := fun b _ => by
    rcases Nat.mod_two_eq_zero_or_one b with h | h
    · exact ⟨⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩⟩
    · exact ⟨⟨1, by simp [h]⟩, ⟨0, by simp [h]⟩⟩
  bad_chance_eq := fun b b' _ _ => by
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
    rcases Nat.mod_two_eq_zero_or_one b with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one b' with h' | h' <;> simp [h, h']
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split := fun L => by
    have h : (world.finite_lineage L).toFinset = {L} := by ext b; simp
    rw [h, Finset.sum_singleton]
  copies_equal := fun _ _ _ => rfl
  persons_equal := fun _ _ _ _ => rfl
  animal_lower := fun b _ hb _ => absurd hb (kindJ_ne_animal b)
  welfare l _ b := 1 - sufferingJ l b
  suffering l _ b := sufferingJ l b
  share _ _ _ := 0
  good _ _ e := e
  env _ _ _ _ := 1
  use _ _ _ _ := 0
  regen _ x := x
  suffering_nonneg := fun l _ b => by unfold sufferingJ; split_ifs <;> norm_num
  suffering_sentient := fun l _ b hb => by
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact hb (show kindJ 0 ≠ Kind.ai by simp [kindJ])
    simp [sufferingJ, hb0]
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun _ _ _ => rfl
  good_mono_share := fun _ _ _ _ _ => le_rfl
  good_mono_env := fun _ _ _ _ h => h
  use_nonneg := fun _ _ _ _ => le_rfl
  env_nonneg := fun _ _ _ _ => zero_le_one
  env_step := fun _ _ _ _ => by norm_num
  regen_mono := fun _ _ _ h => h
  share_nonneg := fun _ _ _ => le_rfl
  budget := fun _ _ _ _ _ _ => by simp
  Action := Unit
  act _ _ _ := ()
  payoffIf l _ b _ := 1 - sufferingJ l b
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun _ _ _ => (add_zero _).symm
  selfish _ _ := True
  self_interest := fun _ _ _ _ _ _ => le_rfl
  mostly_selfish := fun _ _ => by simp
  holds l b _ := l = true ∨ b ≠ 0
  free l b _ := l = true ∨ b ≠ 0
  Measure := Unit
  inForce _ _ := True
  without l _ := !l
  without_feasible := fun _ _ _ _ => Set.mem_univ _
  Office := Fin 2
  Act := Unit
  coercive _ := True
  checks _ o' o := o' ≠ o
  needs _ _ := Set.univ
  power _ _ _ _ := 0
  power_nonneg := fun _ _ _ _ => le_rfl
  power_total := fun _ _ _ _ => by simp
  Level := Fin 2
  Task := Unit
  smaller j k := j < k
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned l _ := if l = true then 0 else 1
  smaller_scope := fun _ _ _ => subset_rfl
  smaller_irrefl := fun j => lt_irrefl j
  able_scope := fun _ _ _ => subset_rfl

/-- **The joint institutions.** The lift of any curtailment is the good law; every being can judge its own good;
office `i` is held by the being of generation `i` (both actors, and different); `move l t j` is the law that puts
the task at level `j` (the local level 0 gives the good law); every level can do the task; both sit on Earth; the
announced rules are the law itself; every being is its own controller, and the entity's controller is the
being of generation 0. -/
noncomputable def inst : Institutions contract where
  owner h := Sum.elim id (fun _ => 0) h
  owner_member _ := by simp
  lift _ _ _ := true
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  competent _ _ := True
  holder o := o.val
  holder_actor _ := trivial
  move _ _ j := decide (j = 0)
  move_assigned _ _ j := by fin_cases j <;> simp [contract]
  can _ _ := True
  seat _ := .earth
  Ann := Bool
  ann l := l

/-! ### Facts about the joint model -/

/-- Under the good law every being has welfare 1, in every state. -/
theorem welfare_true (s : Fin 2) (b : ℕ) : contract.welfare true s b = 1 := by
  simp [sufferingJ]

/-- Under the bad law the being of generation 0 has welfare 0, in every state. -/
theorem welfare_false_zero (s : Fin 2) : contract.welfare false s 0 = 0 := by
  simp [sufferingJ]

/-- No being fares better under any law than under the good law. -/
theorem le_true (l : Bool) (s : Fin 2) (b : ℕ) : contract.welfare l s b ≤ contract.welfare true s b := by
  rw [welfare_true]
  show 1 - sufferingJ l b ≤ 1
  unfold sufferingJ; split_ifs <;> norm_num

/-- The good law is better than the bad law for the being of generation 0, and worse for nobody. -/
theorem true_paretoBetter_false : contract.ParetoBetter true false :=
  ⟨le_true false, 0, 0, by rw [welfare_false_zero, welfare_true]; norm_num⟩

/-- **The good law is justified**: the contract under the veil does not reject it. -/
theorem justified_true : contract.Justified true :=
  ⟨Set.mem_univ _, fun l _ => Contract.not_superior_of_le (le_true l)⟩

/-- The bad law is not justified: the good law is superior to it. -/
theorem not_justified_false : ¬ contract.Justified false :=
  fun h => h.2 true (Set.mem_univ _) (Contract.superior_of_paretoBetter true_paretoBetter_false)

/-- Only the being of generation 0 ever suffers. -/
theorem victim {l : Bool} {s : Fin 2} {b : ℕ} (h : 0 < contract.suffering l s b) : b = 0 := by
  by_contra hb
  have : contract.suffering l s b = 0 := by simp [sufferingJ, hb]
  linarith

/-- Handing the task to the local level gives the good law. -/
theorem move_zero (l : Bool) (t : Unit) : inst.move l t 0 = true := by simp [inst]

/-- Handing the task to the larger level gives the bad law. -/
theorem move_one (l : Bool) (t : Unit) : inst.move l t 1 = false := by simp [inst]

/-- Of two levels one is smaller than the other only as level 0 is smaller than level 1. -/
theorem smaller_eq {j k : Fin 2} (h : j < k) : j = 0 ∧ k = 1 := by
  fin_cases j <;> fin_cases k <;> first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)

/-- Both levels are capable of the task (the reading of "able"): each reaches everyone, can do it, and the local
level does it at least as well as the larger one. -/
theorem capable_all (j : Fin 2) (t : Unit) : Contract.Capable contract inst.move inst.can j t := by
  refine ⟨fun _ _ => trivial, trivial, fun l _ k hjk _ => ?_⟩
  obtain ⟨rfl, rfl⟩ := smaller_eq (show j < k from hjk)
  show contract.Prefers (inst.move l t 0) (inst.move l t 1)
  rw [move_zero, move_one]
  exact Contract.prefers_of_le (le_true false)

/-- Every office is checked by the other office, which has another holder. -/
theorem checks_all (l : Bool) (o : Fin 2) :
    ∃ o', inst.holder o' ≠ inst.holder o ∧ contract.checks l o' o := by
  fin_cases o
  · exact ⟨1, by simp [inst], by simp⟩
  · exact ⟨0, by simp [inst], by simp⟩

/-! ### Each premise of `PremisesV2` in the joint model -/

/-- **P1's premise, branch (a): the right is non-rival and worth having.** The bad law withholds it from the being
of generation 0; granting it (the good law) costs nobody anything and makes that being better off. -/
theorem nonRival (r : Unit) : EqualRights.NonRival contract r := ⟨fun l _ b _ hn => by
  have hn' : ¬ (l = true ∨ b ≠ 0) := hn
  have hl : l = false := by
    cases l with
    | false => rfl
    | true => exact absurd (Or.inl rfl) hn'
  have hb : b = 0 := by
    by_contra h
    exact hn' (Or.inr h)
  subst hl hb
  exact ⟨true, Set.mem_univ _, fun s c _ => le_true false s c, fun s => le_true false s 0, 0,
    by rw [welfare_false_zero, welfare_true]; norm_num⟩⟩

/-- **P1's premise** (`EqualRights.PremiseAmong`), for every relation `alike`, in particular for `Alike l`. -/
theorem premiseAmong (alike : ℕ → ℕ → Prop) : EqualRights.PremiseAmong contract alike :=
  ⟨fun r => Or.inl (nonRival r)⟩

/-- **P2's premise M** (`Proportionality.MeasuresMatter`): the measure in force changes the welfare of the being of
generation 0 under either law. -/
theorem measuresMatter : Proportionality.MeasuresMatter contract :=
  ⟨fun l m _ hi => by
    have h : contract.welfare (!l) 0 0 = contract.welfare l 0 0 := hi 0 0
    cases l <;> simp [sufferingJ] at h⟩

/-- **P3's premise with different holders** (`Checks.CheckPremiseH`). It holds because every feasible law already
has every check (the only way it can hold under P5's triage: `triage_checks_vacuous`). -/
theorem checkPremiseH : Checks.CheckPremiseH contract inst.holder where
  holder_actor _ := trivial
  office l _ o hn := absurd (checks_all l o) hn
  act _ _ _ _ hn := absurd ⟨0, 1, by simp [inst], Set.mem_univ _, Set.mem_univ _⟩ hn

/-- **P4's premise R** (`Subsidiarity.Reassign`): the task can be handed to either level. -/
theorem reassign : Subsidiarity.Reassign contract inst.move inst.can where
  feasible _ _ _ _ _ := Set.mem_univ _
  assigned l t j := inst.move_assigned l t j
  self l t s b := by cases l <;> simp [inst, contract]
  twice _ _ _ _ _ _ := rfl

/-- **P4's premise H** (`Subsidiarity.DevolutionC`): handing the task down from level 1 to level 0 makes the
utilitarian chooser strictly better off (the being of generation 0 no longer suffers). -/
theorem devolution : Subsidiarity.DevolutionC contract inst.move inst.can :=
  ⟨fun l _ t j k hjk _ _ => by
    obtain ⟨rfl, rfl⟩ := smaller_eq (show j < k from hjk)
    rw [move_zero, move_one]
    exact (Contract.superior_of_paretoBetter true_paretoBetter_false).2⟩

/-- **P4's premise U** (`Subsidiarity.UnableC`): it holds since both levels are capable of the task. -/
theorem unable : Subsidiarity.UnableC contract inst.move inst.can :=
  ⟨fun _ _ t hn => absurd (capable_all _ t) hn⟩

/-- **P5's premise, a triage among equals** (`Suffering.Triage`): goods are fixed (every being's goods are the
environment, 1), suffering does not depend on the state, only the being of generation 0 ever suffers, every being has
the same chance, and with equal goods whoever suffers more is worse off. -/
theorem triage : Suffering.Triage contract where
  goods_fixed _ _ _ _ _ _ := rfl
  stateless _ _ _ _ _ := rfl
  one_victim _ _ _ _ _ hb hb' := (victim hb).trans (victim hb').symm
  victims_equal _ _ _ _ _ _ _ _ _ := rfl
  suffering_first := Suffering.sufferingFirst_of_goods_const 1 fun _ _ _ _ => rfl

/-- **P7's premise, sovereignty** (`Freedom.Sovereign`): lifting a curtailment (the good law) never makes anyone
worse off. -/
theorem sovereign : Freedom.Sovereign contract inst.competent inst.lift :=
  ⟨fun l b _ s _ _ _ _ => le_true l s b⟩

/-- **E4's premise, one Earth** (`Environment.OneEarth`): one being per generation, all on Earth, equal chances. -/
theorem oneEarth : Environment.OneEarth contract where
  gen_bijective := ⟨fun _ _ h => h, fun n => ⟨n, rfl⟩⟩
  on_earth _ := rfl
  chance_eq _ _ := rfl
  nonempty := ⟨0⟩

/-- **E4's premise, the present environment is a given fact** (`PresentEnv`): it is 1 under every law. -/
theorem presentEnv : PresentEnv contract 1 := ⟨fun _ _ => rfl⟩

/-- **E4's premise, the environment matters enough** (`Environment.MattersEnough`) at the present level 1, with
sustainable welfare 1, `a = c = ρ = 1`: welfare and regrowth lie below their tangents, and the margin is 1. -/
theorem mattersEnough : Environment.MattersEnough contract 1 1 1 1 1 where
  tangents :=
    { a_nonneg := zero_le_one
      good_le := fun _ x e hx _ => by
        show e ≤ 1 + 1 * (x - (1 - 1)) + 1 * (e - 1)
        linarith
      regen_le := fun e _ => by
        show e ≤ 1 + 1 * (e - 1)
        linarith }
  margin := by norm_num

/-- **Every premise of version 2 at once** (`Derived.PremisesV2`), for every law of the joint model (the premises do
not depend on the law except through P1's relation `Alike l`, and P1's premise holds for every relation). -/
theorem premisesV2 (l : Bool) : Derived.PremisesV2 contract inst l where
  equal_rights := premiseAmong _
  measures_matter := measuresMatter
  checks := checkPremiseH
  reassign := reassign
  devolution := devolution
  unable := unable
  triage := triage
  sovereign := sovereign
  one_earth := oneEarth
  environment := ⟨1, 1, 1, 1, 1, presentEnv, mattersEnough, true, Set.mem_univ _,
    fun s b => (welfare_true s b).ge⟩

/-- **Joint consistency of the premises of version 2.** Some world, contract, institutions and law satisfy every
premise of `Derived.PremisesV2` at the same time as `C.Justified l`. So `Derived.justified_principlesV2` applies
non-vacuously. -/
theorem premisesV2_consistent :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law), C.Justified l ∧ Derived.PremisesV2 C I l :=
  ⟨world, contract, inst, true, justified_true, premisesV2 true⟩

/-- **The principles follow in the joint model.** Some world, contract, institutions and law satisfy every premise
of version 2 and `C.Justified l`, and then (by `Derived.justified_principlesV2`, every chooser) every principle in its
derived form. -/
theorem principlesV2_joint :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law),
      C.Justified l ∧ Derived.PremisesV2 C I l ∧ PrinciplesV2 C I l :=
  ⟨world, contract, inst, true, justified_true, premisesV2 true,
    Derived.justified_principlesV2 inst justified_true (premisesV2 true)⟩

/-- **The premises bite in the joint model.** The bad law, which meets every premise too, is not justified, and it
breaks P1 among the alike, P2 (the measure is not suitable under it), P4 (the task sits at the larger level although
the local one is capable), P5 ex ante, and P7 as the ex ante weighing. P6 fails with justification. (P3 and E4 for good
hold of both laws: under P5's triage they must, `premisesV2_forces`.) -/
theorem bad_law_breaks :
    ¬ contract.Justified false ∧ ¬ contract.EqualRightsAmong (contract.Alike false) false ∧
      ¬ contract.ProportionateV false ∧ ¬ contract.SubsidiaryCapable inst.move inst.can false ∧
      ¬ contract.ProtectsExAnte false ∧ ¬ contract.ExAnteFreedom inst.competent inst.lift false := by
  refine ⟨not_justified_false, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have halike : contract.Alike false 0 1 := ⟨rfl, fun _ _ => rfl⟩
    have h01 := (h () 0 1 trivial trivial halike).2 (Or.inr (by decide))
    rcases h01 with h0 | h0
    · exact Bool.false_ne_true h0
    · exact h0 rfl
  · intro h
    obtain ⟨⟨s, b, hb⟩, -, -⟩ := h () trivial
    exact absurd hb (not_lt.2 (le_true false s b))
  · intro h
    have h1 := (h ()).2 0 (show (0 : Fin 2) < contract.assigned false () by simp)
    exact h1 (capable_all 0 ())
  · intro h
    rcases h 0 0 true (Set.mem_univ _) (by simp [sufferingJ]) with hc | hw | ⟨b', hb'⟩
    · exact hc
    · norm_num [Contract.expWelfare, Fin.sum_univ_two, sufferingJ] at hw
    · norm_num [Contract.expSuffering, Fin.sum_univ_two, sufferingJ] at hb'
  · intro h
    refine h 0 () (by simp) (Set.mem_univ _) ?_
    have e : contract.judged inst.competent false (inst.lift false 0 ()) 0 = contract.welfare true := by
      funext s c
      simp only [Contract.judged]
      split_ifs
      · exact max_eq_left (le_true false s c)
      · rfl
    rw [e]
    exact Contract.superior_of_paretoBetter true_paretoBetter_false

/-- The joint model has an individual, an AI in a robot and a merged being in cyberspace, in three generations. -/
theorem covers : kindJ 0 = .human ∧ kindJ 1 = .ai ∧ substrateJ 1 = .robot ∧ kindJ 2 = .merged ∧
    substrateJ 2 = .cyber := by
  simp [kindJ, substrateJ]

/-! ## 2. What the bundle forces, in the general axiom system -/

section Forces

variable {W : World} {C : Contract W}

/-- **Under a triage, the difference two feasible laws make to a being is the same in every state.** Their goods
agree (`GoodsFixed`) and each one's suffering does not depend on the state (`Stateless`). -/
theorem triage_welfare_diff (hT : Suffering.Triage C) {l l' : C.Law} (hl : l ∈ C.feasible)
    (hl' : l' ∈ C.feasible) (s s' : C.State) (b : W.Being) :
    C.welfare l' s b - C.welfare l s b = C.welfare l' s' b - C.welfare l s' b := by
  have e1 := Suffering.welfare_eq_goods C l s b
  have e2 := Suffering.welfare_eq_goods C l' s b
  have e3 := Suffering.welfare_eq_goods C l s' b
  have e4 := Suffering.welfare_eq_goods C l' s' b
  have g1 := hT.goods_fixed l' hl' l hl s b
  have g2 := hT.goods_fixed l' hl' l hl s' b
  have t1 := hT.stateless l hl s s' b
  have t2 := hT.stateless l' hl' s s' b
  linarith

/-- **Under P5's triage no check between feasible laws is worth its cost.** A check's effect on each being is the
same in every state (`triage_welfare_diff`); in a state where the acting office's holder is good (G2: it may turn out
good) the check prevents nothing, so its effect is minus its cost, never positive; so the expected harm it prevents
never exceeds its expected cost. -/
theorem triage_not_worth {holder : C.Office → W.Being} (hT : Suffering.Triage C) {l l' : C.Law}
    (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible) (R : Checks.Remedy C holder l l')
    (ha : W.actor (holder R.acting)) : ¬ R.Worth := by
  obtain ⟨s₀, hs₀⟩ := (C.bad_possible _ ha).2
  have key : ∀ s b, R.prevented s b ≤ R.cost s b := by
    intro s b
    have h1 := R.welfare_eq' s b
    have h2 := R.welfare_eq' s₀ b
    have h3 := triage_welfare_diff hT hl hl' s s₀ b
    have h4 : R.prevented s₀ b = 0 := by
      simp [Checks.Remedy.prevented, hs₀]
    have h5 := R.cost_nonneg s₀ b
    linarith
  intro hw
  have hle : R.gain ≤ R.burden := by
    unfold Checks.Remedy.gain Checks.Remedy.burden
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (key s b) (Contract.weight_pos s b).le
  exact absurd hw (not_lt.2 hle)

/-- **P5's triage leaves P3's premise only a vacuous form.** Under `Suffering.Triage`, the premise of checks and
balances with different holders (`Checks.CheckPremiseH`) holds only if every feasible law already lets every office be
stopped by an office with another holder and needs two holders for every coercive act. So wherever both premises
hold, P3's clauses (a) and (b) hold of every feasible law, justified or not. -/
theorem triage_checks_vacuous {holder : C.Office → W.Being} (hT : Suffering.Triage C)
    (hP : Checks.CheckPremiseH C holder) {l : C.Law} (hl : l ∈ C.feasible) :
    (∀ o, ∃ o', holder o' ≠ holder o ∧ C.checks l o' o) ∧
      (∀ a, C.coercive a → ∃ o o', holder o ≠ holder o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) := by
  refine ⟨fun o => ?_, fun a ha => ?_⟩
  · by_contra hn
    obtain ⟨l', hl', R, -, -, hw, -⟩ := hP.office l hl o hn
    exact triage_not_worth hT hl hl' R (hP.holder_actor _) hw
  · by_contra hn
    obtain ⟨l', hl', R, -, -, hw, -⟩ := hP.act l hl a ha hn
    exact triage_not_worth hT hl hl' R (hP.holder_actor _) hw

/-- **Under P5's triage, P3's premise says exactly that every feasible law is already checked.** The premise of
checks and balances with different holders holds if and only if every holder is an actor and every feasible law has
P3's clauses (a) and (b). -/
theorem checkPremiseH_iff_of_triage {holder : C.Office → W.Being} (hT : Suffering.Triage C) :
    Checks.CheckPremiseH C holder ↔ (∀ o, W.actor (holder o)) ∧ ∀ l ∈ C.feasible,
      (∀ o, ∃ o', holder o' ≠ holder o ∧ C.checks l o' o) ∧
      (∀ a, C.coercive a → ∃ o o', holder o ≠ holder o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) :=
  ⟨fun hP => ⟨hP.holder_actor, fun _ hl => triage_checks_vacuous hT hP hl⟩,
    fun ⟨hA, hC⟩ => ⟨hA, fun l hl o hn => absurd ((hC l hl).1 o) hn,
      fun l hl a ha hn => absurd ((hC l hl).2 a ha) hn⟩⟩

/-- Under a triage, in a world with one being per generation, the suffering a feasible law causes in one state,
summed over the generations, is bounded: at most one being suffers. -/
theorem sum_suffering_bounded (hT : Suffering.Triage C) (hE : Environment.OneEarth C) {l : C.Law}
    (hl : l ∈ C.feasible) (s : C.State) :
    ∃ K, ∀ T, ∑ n ∈ range (T + 1), C.suffering l s (Environment.rep hE n) ≤ K := by
  by_cases hv : ∃ v, 0 < C.suffering l s v
  · obtain ⟨v, hv⟩ := hv
    refine ⟨C.suffering l s v, fun T => ?_⟩
    calc ∑ n ∈ range (T + 1), C.suffering l s (Environment.rep hE n)
        ≤ ∑ n ∈ range (T + 1), if W.gen v = n then C.suffering l s v else 0 := by
          refine Finset.sum_le_sum fun n _ => ?_
          split_ifs with h
          · subst h
            rw [hE.gen_bijective.1 (Environment.gen_rep hE (W.gen v))]
          · refine not_lt.1 fun hp => h ?_
            rw [← hT.one_victim l hl s _ v hp hv, Environment.gen_rep]
      _ ≤ C.suffering l s v := by
          rw [Finset.sum_ite_eq]
          split_ifs
          · exact le_rfl
          · exact C.suffering_nonneg l s v
  · push Not at hv
    exact ⟨0, fun T => Finset.sum_nonpos fun n _ => hv _⟩

/-- **P5's triage makes E4 for good hold of every feasible law.** In a world with one being per generation on Earth
(`OneEarth`), with the present environment `e0` a given fact, the environment mattering enough there, and a feasible
law guaranteeing every generation the sustainable welfare `t`: under a triage, **every feasible law** (not only every
justified one) protects Earth's environment for good. A law that kept it below `e0` by a margin would run it down
without bound, so its veil-weighted shortfall against `t` would fall without bound; but under the triage it gives
every being the sustaining law's goods, at least `t`, less the suffering of at most one being per state. -/
theorem triage_protectsEnvForGood (hT : Suffering.Triage C) (hE : Environment.OneEarth C) {e0 t a c ρ : ℝ}
    (hP : PresentEnv C e0) (hM : Environment.MattersEnough C e0 t a c ρ) {lS : C.Law} (hSf : lS ∈ C.feasible)
    (hS : C.Floor t lS) {l : C.Law} (hl : l ∈ C.feasible) : C.ProtectsEnvForGood l := by
  rintro ⟨δ, hδ, hev⟩
  have hR : Environment.RunsDown C l e0 :=
    Environment.runsDown_of_below hE hδ fun s => (hev s).mono fun n hn => by rwa [hP.present] at hn
  choose K hK using fun s => sum_suffering_bounded hT hE hl s
  have hμ : 0 < a * (ρ - 1) + c := hM.margin
  have hstate : ∀ s T, (a * (ρ - 1) + c) * ∑ n ∈ range (T + 1), (e0 - C.env l s .earth n) ≤
      a * C.env l s .earth 0 + K s := by
    intro s T
    have hup := Environment.sum_bound hE hM.tangents l s T
    have hlow : ∀ n ∈ range (T + 1),
        -C.suffering l s (Environment.rep hE n) ≤ C.welfare l s (Environment.rep hE n) - t := by
      intro n _
      have e1 := Suffering.welfare_eq_goods C l s (Environment.rep hE n)
      have e2 := Suffering.welfare_eq_goods C lS s (Environment.rep hE n)
      have g := hT.goods_fixed l hl lS hSf s (Environment.rep hE n)
      have f := hS s (Environment.rep hE n)
      have p := C.suffering_nonneg lS s (Environment.rep hE n)
      linarith
    have hsum := Finset.sum_le_sum hlow
    rw [Finset.sum_neg_distrib] at hsum
    linarith [hK s T]
  have hb : ∀ T, (a * (ρ - 1) + c) * Environment.shortfall C l e0 T ≤
      ∑ s ∈ C.states, C.prob s * (a * C.env l s .earth 0 + K s) := by
    intro T
    rw [Environment.shortfall, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have := mul_le_mul_of_nonneg_left (hstate s T) (C.prob_pos s).le
    linarith
  obtain ⟨T, hT'⟩ := (Filter.Tendsto.eventually_gt_atTop hR
    ((∑ s ∈ C.states, C.prob s * (a * C.env l s .earth 0 + K s)) / (a * (ρ - 1) + c))).exists
  rw [div_lt_iff₀ hμ] at hT'
  linarith [hb T]

/-- **E4's `OneEarth` excludes animals beside individuals.** `OneEarth` gives every being the same chance behind the
veil. Individuals and animals are never copied (W7), so a lineage of either has the standing of its one being, its
chance; but the core's standing axiom puts every animal's standing below every individual's. So no contract meeting
`OneEarth` has both an animal and an individual. -/
theorem oneEarth_no_animal_with_human (hE : Environment.OneEarth C) {b b' : W.Being} (hb : W.kind b = .animal)
    (hb' : W.kind b' = .human) : False := by
  have h := C.animal_lower b b' hb hb'
  have h1 := Contract.copies_mul_chance (C := C) b
  have h2 := Contract.copies_mul_chance (C := C) b'
  rw [EqualRights.copies_single (Or.inr hb)] at h1
  rw [EqualRights.copies_single (Or.inl hb')] at h2
  have h3 := hE.chance_eq b b'
  push_cast at h1 h2
  linarith

/-- **E4's `OneEarth` forbids copies where an individual exists.** With every chance equal, a lineage's standing is
its number of copies times that chance; persons have equal standing and an individual's lineage has one copy, so
every lineage of an AI or a merged being has exactly one. -/
theorem oneEarth_single_copy (hE : Environment.OneEarth C) {b b' : W.Being} (hb : W.kind b ≠ .animal)
    (hb' : W.kind b' = .human) : copies b = 1 := by
  have h := C.persons_equal b b' hb (by rw [hb']; decide)
  have h1 := Contract.copies_mul_chance (C := C) b
  have h2 := Contract.copies_mul_chance (C := C) b'
  rw [EqualRights.copies_single (Or.inl hb')] at h2
  have h3 := hE.chance_eq b b'
  have hc := C.chance_pos b'
  rw [h3] at h1
  push_cast at h2
  have key : ((copies b : ℝ) - 1) * C.chance b' = 0 := by linarith
  rcases mul_eq_zero.1 key with h4 | h4
  · have : (copies b : ℝ) = 1 := by linarith
    exact_mod_cast this
  · linarith

/-- **What the premises of version 2 force, jointly.** In any contract and institutions meeting `PremisesV2` (for any
law): every feasible law has P3's clauses (a) and (b) (`triage_checks_vacuous`); every feasible law protects Earth's
environment for good (`triage_protectsEnvForGood`); and no animal shares the world with an individual
(`oneEarth_no_animal_with_human`). So in every joint model the derivations of P3 (a, b) and of E4 for good are
vacuous: the veil is not what gives them. -/
theorem premisesV2_forces {I : Institutions C} {l : C.Law} (hp : Derived.PremisesV2 C I l) :
    (∀ l' ∈ C.feasible, (∀ o, ∃ o', I.holder o' ≠ I.holder o ∧ C.checks l' o' o) ∧
      (∀ a, C.coercive a → ∃ o o', I.holder o ≠ I.holder o' ∧ o ∈ C.needs l' a ∧ o' ∈ C.needs l' a)) ∧
    (∀ l' ∈ C.feasible, C.ProtectsEnvForGood l') ∧
    (∀ b b' : W.Being, W.kind b = .animal → W.kind b' ≠ .human) := by
  obtain ⟨e0, t, a, c, ρ, hP, hM, lS, hSf, hS⟩ := hp.environment
  exact ⟨fun _ hl' => triage_checks_vacuous hp.triage hp.checks hl',
    fun _ hl' => triage_protectsEnvForGood hp.triage hp.one_earth hP hM hSf hS hl',
    fun _ _ hb hb' => oneEarth_no_animal_with_human hp.one_earth hb hb'⟩

end Forces

/-! ## 3. Version 3: a joint model with bite

Section 2 found that the bundle of version 2 left P3 (a, b) and E4 for good vacuous and no room for an animal beside a
person. Version 3 asks P5's triage only at the justified law (`Suffering.TriageAt`) and reads one Earth per generation
(`Environment.OneEarthGen`). The model below meets every premise of the version 3 bundle at its justified law, with bad
actors a minority (G3) and a dolphin beside a person in every generation, and it has feasible laws that break P3 and
E4: both keep their bite. -/

namespace V3

open Environment (animalWorld kindA chanceA)

/-- **A law of the v3 model**: six independent provisions, each set for the beings it concerns or against them.
`right`: the individual of generation 0 holds the right. `measure`: the measure protecting that individual is in
force. `check`: office 1 can stop office 0, and a coercive act needs both offices. `level`: the level the task goes to
(0 the local one, 1 the larger one). `liberty`: the individual of generation 0 is free to exercise the liberty.
`sustain`: Earth's environment is used within what regrows (otherwise every generation takes 2 more). Every
combination is a feasible law. -/
structure LawV where
  right : Bool
  measure : Bool
  check : Bool
  level : Fin 2
  liberty : Bool
  sustain : Bool

/-- **The justified law** of the v3 model: every provision set for the beings it concerns. -/
def lStar : LawV := ⟨true, true, true, 0, true, true⟩

/-- What the individual of generation 0 suffers from the four provisions that concern it: one unit for each one set
against it (no right, no protective measure, the task at the larger level, the liberty curtailed). -/
noncomputable def penV (l : LawV) : ℝ :=
  (if l.right then 0 else 1) + (if l.measure then 0 else 1) + (if l.level = 0 then 0 else 1) +
    (if l.liberty then 0 else 1)

/-- The harm of an unchecked bad holder of office 0. Its holder, the individual of generation 0, is bad in state 0
only; then, unless office 1 can stop it, it makes the individual of generation 1 suffer 6. -/
noncomputable def harmV (check : Bool) (s : Fin 3) (b : ℕ × Bool) : ℝ :=
  if check = false ∧ s = 0 ∧ b = (1, false) then 6 else 0

/-- Suffering in the v3 model: the four provisions' toll on the individual of generation 0, and the harm. -/
noncomputable def sufV (l : LawV) (s : Fin 3) (b : ℕ × Bool) : ℝ :=
  (if b = (0, false) then penV l else 0) + harmV l.check s b

/-- What generation `n` takes from Earth's environment (`k`: the check is in force; `e`: the environment is
sustained). Running the check takes 1 in generation 0 (its cost, which falls on generation 1); overuse takes 2 in
every generation. Nobody receives any of it as a share. -/
noncomputable def useV (k e : Bool) : ℕ → ℝ
  | 0 => (if k then 1 else 0) + (if e then 0 else 2)
  | _ + 1 => if e then 0 else 2

/-- Earth's environment in generation `n`: 2 at present; it regrows to 3 in every generation, less what the previous
generation took. -/
noncomputable def envV (k e : Bool) : ℕ → ℝ
  | 0 => 2
  | n + 1 => 3 - useV k e n

/-- The environment of a place under a law (no being lives in a colony; there it stays at 3). -/
noncomputable def envP (l : LawV) : Place → ℕ → ℝ
  | .earth, n => envV l.check l.sustain n
  | .colony _, _ => 3

/-- What a generation takes from a place under a law (nothing from a colony). -/
noncomputable def useP (l : LawV) : Place → ℕ → ℝ
  | .earth, n => useV l.check l.sustain n
  | .colony _, _ => 0

/-- Welfare in the v3 model: the amenity of the being's generation's environment, less its suffering. -/
noncomputable def welfareV (l : LawV) (s : Fin 3) (b : ℕ × Bool) : ℝ :=
  envV l.check l.sustain b.1 - sufV l s b

/-- The individual of generation 0 never suffers a negative amount from the provisions. -/
theorem penV_nonneg (l : LawV) : 0 ≤ penV l := by
  unfold penV; split_ifs <;> norm_num

/-- The harm is never negative. -/
theorem harmV_nonneg (k : Bool) (s : Fin 3) (b : ℕ × Bool) : 0 ≤ harmV k s b := by
  unfold harmV; split_ifs <;> norm_num

/-- Suffering is never negative in the v3 model. -/
theorem sufV_nonneg (l : LawV) (s : Fin 3) (b : ℕ × Bool) : 0 ≤ sufV l s b := by
  unfold sufV
  have := penV_nonneg l
  have := harmV_nonneg l.check s b
  split_ifs <;> linarith

/-- No generation takes a negative amount. -/
theorem useV_nonneg (k e : Bool) (n : ℕ) : 0 ≤ useV k e n := by
  rcases n with _ | n <;> simp only [useV] <;> split_ifs <;> norm_num

/-- No generation takes more than 3. -/
theorem useV_le (k e : Bool) (n : ℕ) : useV k e n ≤ 3 := by
  rcases n with _ | n <;> simp only [useV] <;> split_ifs <;> norm_num

/-- Earth's environment is never negative. -/
theorem envV_nonneg (k e : Bool) (n : ℕ) : 0 ≤ envV k e n := by
  rcases n with _ | n
  · norm_num [envV]
  · simp only [envV]; linarith [useV_le k e n]

/-- No place's take is negative. -/
theorem useP_nonneg (l : LawV) (p : Place) (n : ℕ) : 0 ≤ useP l p n := by
  cases p
  · exact useV_nonneg _ _ n
  · exact le_rfl

/-- No place's environment is negative. -/
theorem envP_nonneg (l : LawV) (p : Place) (n : ℕ) : 0 ≤ envP l p n := by
  cases p
  · exact envV_nonneg _ _ n
  · norm_num [envP]

/-- A place's environment regrows to 3, less what was taken. -/
theorem envP_step (l : LawV) (p : Place) (n : ℕ) : envP l p (n + 1) = 3 - useP l p n := by
  cases p
  · rfl
  · norm_num [envP, useP]

/-- **The contract of the v3 model.** The world is `Environment.animalWorld`: in every generation `n` an individual
`(n, false)` (chance and standing 2/3, an actor and a party) and a dolphin `(n, true)` (1/3, sentient, neither), so
every generation weighs 1. Three states of chance 1: in state `s` the individuals whose generation is `s` mod 3 are
bad, so each actor is bad with chance 1/3 (G3). The laws are `LawV`, all feasible. Welfare is the amenity of the
generation's environment (a being's share is 0, resources have no value of their own) less suffering. The right and
the liberty are the individual of generation 0's (everyone else always has them); the measure is in force when its
provision is, and the law without it is the law with it switched off. Office 0 is checked by office 1 only under the
check, office 1 always by office 0; a coercive act needs both offices under the check, office 0 alone otherwise.
Nobody holds any power. The task goes to the level the law names. -/
noncomputable abbrev contractV : Contract animalWorld where
  Law := LawV
  feasible := Set.univ
  State := Fin 3
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := b.2 = false ∧ b.1 % 3 = s.val
  bad_actor _ _ h := h.1
  some_bad s := ⟨(s.val, false), rfl, Nat.mod_eq_of_lt s.isLt⟩
  some_good s := ⟨(s.val + 1, false), rfl, fun h => by
    have h2 : (s.val + 1) % 3 = s.val := h.2
    have h3 := s.isLt
    omega⟩
  bad_possible b hb := ⟨⟨⟨b.1 % 3, Nat.mod_lt _ (by norm_num)⟩, hb, rfl⟩,
    ⟨⟨(b.1 + 1) % 3, Nat.mod_lt _ (by norm_num)⟩, fun h => by
      have h2 : b.1 % 3 = (b.1 + 1) % 3 := h.2
      omega⟩⟩
  bad_chance_eq b b' hb hb' := by
    replace hb : b.2 = false := hb
    replace hb' : b'.2 = false := hb'
    simp only [Finset.sum_filter, Fin.sum_univ_three]
    have h : b.1 % 3 = 0 ∨ b.1 % 3 = 1 ∨ b.1 % 3 = 2 := by omega
    have h' : b'.1 % 3 = 0 ∨ b'.1 % 3 = 1 ∨ b'.1 % 3 = 2 := by omega
    rcases h with h | h | h <;> rcases h' with h' | h' | h' <;> simp [h, h', hb, hb']
  chance := chanceA
  chance_pos b := by rcases b with ⟨n, _ | _⟩ <;> norm_num [chanceA]
  standing := chanceA
  standing_split L := by
    have h : (animalWorld.finite_lineage L).toFinset = {L} := by ext b; simp
    rw [h, Finset.sum_singleton]
  copies_equal b b' h := by rw [show b = b' from h]
  persons_equal b b' hb hb' := by
    rcases b with ⟨n, _ | _⟩ <;> rcases b' with ⟨n', _ | _⟩ <;> simp_all [kindA, chanceA]
  animal_lower b b' hb hb' := by
    rcases b with ⟨n, _ | _⟩ <;> rcases b' with ⟨n', _ | _⟩ <;> simp [kindA] at hb hb'
    norm_num [chanceA]
  welfare := welfareV
  suffering := sufV
  share _ _ _ := 0
  good _ _ e := e
  env l _ p n := envP l p n
  use l _ p n := useP l p n
  regen _ _ := 3
  suffering_nonneg := sufV_nonneg
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := rfl
  good_mono_share _ _ _ _ _ := le_rfl
  good_mono_env _ _ _ _ h := h
  use_nonneg l _ p n := useP_nonneg l p n
  env_nonneg l _ p n := envP_nonneg l p n
  env_step l _ p n := envP_step l p n
  regen_mono _ _ _ _ := le_rfl
  share_nonneg _ _ _ := le_rfl
  budget l _ p n _ _ := by simp [useP_nonneg]
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := welfareV l s b
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by norm_num
  holds l b _ := l.right = true ∨ b ≠ (0, false)
  free l b _ := l.liberty = true ∨ b ≠ (0, false)
  Measure := Unit
  inForce l _ := l.measure = true
  without l _ := {l with measure := false}
  without_feasible _ _ _ _ := Set.mem_univ _
  Office := Fin 2
  Act := Unit
  coercive _ := True
  checks l o' o := (o' = 1 ∧ o = 0 ∧ l.check = true) ∨ (o' = 0 ∧ o = 1)
  needs l _ := if l.check then Set.univ else {0}
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Fin 2
  Task := Unit
  smaller j k := j < k
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned l _ := l.level
  smaller_scope _ _ _ := subset_rfl
  smaller_irrefl j := lt_irrefl j
  able_scope _ _ _ := subset_rfl

/-- **The institutions of the v3 model.** The lift of a curtailment switches the liberty on; every being can judge its
own good; office `i` is held by the individual of generation `i` (both actors, of different lineages, each its own
controller: not under common control); `move l t j` puts the task at level `j`; both levels can do it and sit on
Earth; the announced rules are the law; every being is its own controller, and the legal entity's controller is the
individual of generation 0, the being behind it. -/
noncomputable def instV : Institutions contractV where
  lift l _ _ := {l with liberty := true}
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  competent _ _ := True
  holder o := (o.val, false)
  holder_actor _ := rfl
  move l _ j := {l with level := j}
  move_assigned _ _ _ := rfl
  can _ _ := True
  seat _ := .earth
  Ann := LawV
  ann l := l
  owner h := Sum.elim id (fun _ => (0, false)) h
  owner_member _ := Set.mem_singleton _

/-! ### Facts about the v3 model -/

/-- Welfare in the v3 contract is `welfareV`. -/
@[simp] theorem welfare_def (l : LawV) (s : Fin 3) (b : ℕ × Bool) : contractV.welfare l s b = welfareV l s b := rfl

/-- Suffering in the v3 contract is `sufV`. -/
@[simp] theorem suffering_def (l : LawV) (s : Fin 3) (b : ℕ × Bool) : contractV.suffering l s b = sufV l s b := rfl

/-- Every state has chance 1. -/
@[simp] theorem prob_def (s : Fin 3) : contractV.prob s = 1 := rfl

/-- The states are all of `Fin 3`. -/
@[simp] theorem states_def : contractV.states = Finset.univ := rfl

/-- A being's chance is `chanceA`: 2/3 for an individual, 1/3 for a dolphin. -/
@[simp] theorem chance_def (b : ℕ × Bool) : contractV.chance b = chanceA b := rfl

/-- In state `s` the bad beings are the individuals whose generation is `s` mod 3. -/
@[simp] theorem bad_iff (s : Fin 3) (b : ℕ × Bool) : contractV.bad s b ↔ b.2 = false ∧ b.1 % 3 = s.val := Iff.rfl

/-- Office `o` is held by the individual of generation `o`. -/
@[simp] theorem holder_def (o : Fin 2) : instV.holder o = (o.val, false) := rfl

/-- Two beings are under common control (the same lineage, or the same controller) only if they are the same
being. -/
theorem same_iff {b b' : ℕ × Bool} : instV.toControl.Same b b' ↔ b = b' :=
  ⟨fun h => h.elim id id, fun h => Or.inl (congrArg _ h)⟩

/-- The holders of the two offices are not under common control. -/
theorem not_same_01 : ¬ instV.toControl.Same (instV.holder 0) (instV.holder 1) := fun h => by
  rw [same_iff] at h; simp at h

/-- The holders of the two offices are not under common control (the other way round). -/
theorem not_same_10 : ¬ instV.toControl.Same (instV.holder 1) (instV.holder 0) := fun h => by
  rw [same_iff] at h; simp at h

/-- **Office 0's act goes unchecked and does harm exactly in state 0**: its holder is bad there, and office 1's holder
is good. -/
theorem stops_iff (s : Fin 3) :
    (contractV.bad s (instV.holder 0) ∧ ¬ contractV.bad s (instV.holder 1)) ↔ s = 0 := by
  fin_cases s <;> simp

/-- Nobody suffers under the justified law. -/
theorem suffering_star (s : Fin 3) (b : ℕ × Bool) : contractV.suffering lStar s b = 0 := by
  simp [sufV, penV, harmV, lStar]

/-- **The justified law meets the sustainability floor 2**: every being, in every state, has welfare at least 2. -/
theorem floor_star : contractV.Floor 2 lStar := fun s b => by
  have h0 : sufV lStar s b = 0 := suffering_star s b
  show 2 ≤ welfareV lStar s b
  unfold welfareV
  rw [h0]
  rcases b with ⟨_ | _ | n, d⟩ <;> norm_num [envV, useV, lStar]

/-- Under a law with the check, nobody fares better than under the justified law: every other provision is set for
the beings it concerns there, and overuse only wastes. -/
theorem le_star {l : LawV} (h : l.check = true) (s : Fin 3) (b : ℕ × Bool) :
    contractV.welfare l s b ≤ contractV.welfare lStar s b := by
  have h1 := sufV_nonneg l s b
  have h0 : sufV lStar s b = 0 := suffering_star s b
  obtain ⟨r, m, k, v, y, e⟩ := l
  subst h
  have h2 : envV true e b.1 ≤ envV true true b.1 := by
    rcases b with ⟨_ | _ | n, d⟩ <;> cases e <;> norm_num [envV, useV]
  simp only [welfareV]
  simp only [lStar] at h0 ⊢
  linarith

/-- Without the check, the individual of generation 1 falls below the floor 2 in state 0 (office 0's bad holder
harms it). -/
theorem below_of_noCheck {l : LawV} (h : l.check = false) : contractV.welfare l 0 (1, false) < 2 := by
  obtain ⟨r, m, k, v, y, e⟩ := l
  subst h
  cases e <;> norm_num [welfareV, sufV, harmV, envV, useV]

/-- **The justified law is justified**: no feasible law is superior to it. A law with the check is no better for
anyone (`le_star`); a law without it leaves the individual of generation 1 below the floor the justified law
guarantees, which a chooser averse to falling below 2 does not accept (`Contract.not_superior_of_floor`). -/
theorem justified_star : contractV.Justified lStar := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases h : l'.check
  · exact Contract.not_superior_of_floor floor_star ⟨0, (1, false), below_of_noCheck h⟩
  · exact Contract.not_superior_of_le (le_star h)

/-! ### The check: a remedy worth its cost, with progressive cost -/

/-- **The check that could be added to a law without it** (`Checks.Remedy`). Office 1 can stop office 0's acts; it
stops them exactly when office 0's holder is bad and its own is good (state 0), preventing the harm 6 to the
individual of generation 1. It costs 1 to each being of generation 1 (the individual and the dolphin), whose
environment it uses up. -/
noncomputable def remedyV (l : LawV) (hl : l.check = false) :
    Checks.Remedy contractV instV.holder l {l with check := true} where
  acting := 0
  checking := 1
  distinct := by decide
  affected := {(1, false), (1, true)}
  harm b := if b = (1, false) then 6 else 0
  cost _ b := if b.1 = 1 then 1 else 0
  harm_nonneg b := by split_ifs <;> norm_num
  cost_nonneg _ b := by split_ifs <;> norm_num
  harm_out b hb := by
    have : b ≠ (1, false) := fun h => hb (by simp [h])
    simp [this]
  cost_out _ b hb := by
    have : b.1 ≠ 1 := fun h => hb (by rcases b with ⟨n, _ | _⟩ <;> simp_all)
    simp [this]
  welfare_eq s b := by
    obtain ⟨r, m, k, v, y, e⟩ := l
    subst hl
    fin_cases s <;> rcases b with ⟨_ | _ | n, _ | _⟩ <;> simp [welfareV, sufV, penV, harmV, envV, useV] <;> ring

/-- The harm the check prevents is the harm the law without it does. -/
theorem prevented_eq (l : LawV) (hl : l.check = false) (s : Fin 3) (b : ℕ × Bool) :
    (remedyV l hl).prevented s b = harmV false s b := by
  unfold Checks.Remedy.prevented harmV
  fin_cases s <;> simp [remedyV]

/-- **The check is worth its cost**: the expected harm it prevents, 4 (chance 2/3 times 6, in one state of three),
exceeds its expected cost, 3 (in every state, 1 to beings of total chance 1). -/
theorem worth (l : LawV) (hl : l.check = false) : (remedyV l hl).Worth := by
  unfold Checks.Remedy.Worth Checks.Remedy.burden Checks.Remedy.gain
  simp only [prevented_eq]
  simp [remedyV, harmV, chanceA]
  norm_num

/-- Under a law without the check, a being of generation 1 has, with the harm it may suffer added back, exactly
the environment of its generation. -/
theorem wp_eq (l : LawV) (hl : l.check = false) (s : Fin 3) (b : ℕ × Bool) (hb : b.1 = 1) :
    contractV.welfare l s b + (remedyV l hl).prevented s b = envV false l.sustain 1 := by
  rw [prevented_eq]
  obtain ⟨n, d⟩ := b
  simp only at hb
  subst hb
  simp [welfareV, sufV, hl]

/-- **The check's cost is progressive**: the individual it spares (generation 1, harmed in state 0) is, before being
spared, no better off than any payer after paying (generation 1's individual or dolphin), and, once spared, no better
off than any payer before paying. -/
theorem progressive (l : LawV) (hl : l.check = false) : (remedyV l hl).Progressive := by
  intro s b s' b' hp hc
  have hb' : b'.1 = 1 := by
    by_contra h
    have : (remedyV l hl).cost s' b' = 0 := by simp [remedyV, h]
    linarith
  have hsb : s = 0 ∧ b = (1, false) := by
    rw [prevented_eq] at hp
    by_contra h
    have : harmV false s b = 0 := ite_eq_right (by simpa using h)
    linarith
  obtain ⟨rfl, rfl⟩ := hsb
  have hc1 : (remedyV l hl).cost s' b' = 1 := by simp [remedyV, hb']
  have e1 := wp_eq l hl 0 (1, false) rfl
  have e2 := wp_eq l hl s' b' hb'
  have e3 : (remedyV l hl).prevented 0 (1, false) = 6 := by rw [prevented_eq]; simp [harmV]
  have e4 := (remedyV l hl).prevented_nonneg s' b'
  rw [(remedyV l hl).welfare_eq' s' b', hc1]
  constructor <;> linarith

/-! ### Each premise of the version 3 bundle in the v3 model, at the justified law -/

/-- **P3's premise with common control** (`Checks.CheckPremiseC`). Wherever a law leaves office 0 without a check by
a holder under different control (or a coercive act without two such offices), which happens exactly when its check is
off, switching the check on is a remedy worth its cost with progressive cost (`remedyV`, `worth`, `progressive`).
Office 1 is always checked by office 0. Unlike section 1, the premise is not met vacuously: laws without the check are
feasible. -/
theorem checkPremiseC : Checks.CheckPremiseC contractV instV.holder instV.toControl where
  holder_actor _ := rfl
  office l _ o hn := by
    fin_cases o
    · have hl : l.check = false := by
        cases h : l.check
        · rfl
        · exact absurd ⟨1, not_same_10, Or.inl ⟨rfl, rfl, h⟩⟩ hn
      exact ⟨_, Set.mem_univ _, remedyV l hl, rfl, Or.inl ⟨rfl, rfl, rfl⟩, worth l hl, progressive l hl⟩
    · exact absurd ⟨0, not_same_01, Or.inr ⟨rfl, rfl⟩⟩ hn
  act l _ a _ hn := by
    have hl : l.check = false := by
      cases h : l.check
      · rfl
      · exact absurd ⟨0, 1, not_same_01, by simp [h], by simp [h]⟩ hn
    exact ⟨_, Set.mem_univ _, remedyV l hl, by simp, by simp, worth l hl, progressive l hl⟩

/-- Granting the right (to a law withholding it) makes the individual of generation 0 better off by 1 and changes
no one else's welfare. -/
theorem welfare_right {l : LawV} (h : l.right = false) (s : Fin 3) (c : ℕ × Bool) :
    contractV.welfare {l with right := true} s c = contractV.welfare l s c + if c = (0, false) then 1 else 0 := by
  obtain ⟨r, m, k, v, y, e⟩ := l
  subst h
  by_cases hc : c = (0, false) <;> simp [welfareV, sufV, penV, hc]
  ring

/-- Switching the measure off (from a law with it) makes the individual of generation 0 worse off by 1 and changes
no one else's welfare. -/
theorem welfare_measure {l : LawV} (h : l.measure = true) (s : Fin 3) (c : ℕ × Bool) :
    contractV.welfare {l with measure := false} s c = contractV.welfare l s c - if c = (0, false) then 1 else 0 := by
  obtain ⟨r, m, k, v, y, e⟩ := l
  subst h
  by_cases hc : c = (0, false) <;> simp [welfareV, sufV, penV, hc]
  ring

/-- Handing the task to the local level instead of the larger one makes the individual of generation 0 better off
by 1 and changes no one else's welfare. -/
theorem welfare_level (l : LawV) (s : Fin 3) (c : ℕ × Bool) :
    contractV.welfare {l with level := 0} s c = contractV.welfare {l with level := 1} s c +
      if c = (0, false) then 1 else 0 := by
  obtain ⟨r, m, k, v, y, e⟩ := l
  by_cases hc : c = (0, false) <;> simp [welfareV, sufV, penV, hc]
  ring

/-- Freeing the liberty (in a law curtailing it) makes the individual of generation 0 better off by 1 and changes
no one else's welfare. -/
theorem welfare_liberty {l : LawV} (h : l.liberty = false) (s : Fin 3) (c : ℕ × Bool) :
    contractV.welfare {l with liberty := true} s c = contractV.welfare l s c + if c = (0, false) then 1 else 0 := by
  obtain ⟨r, m, k, v, y, e⟩ := l
  subst h
  by_cases hc : c = (0, false) <;> simp [welfareV, sufV, penV, hc]
  ring

/-- Freeing the liberty never makes anyone worse off. -/
theorem le_liberty (l : LawV) (s : Fin 3) (c : ℕ × Bool) :
    contractV.welfare l s c ≤ contractV.welfare {l with liberty := true} s c := by
  cases h : l.liberty
  · rw [welfare_liberty h]
    split_ifs <;> norm_num
  · obtain ⟨r, m, k, v, y, e⟩ := l
    simp only at h
    subst h
    exact le_rfl

/-- **P1's premise, branch (a): the right is non-rival and worth having.** A law withholding it withholds it from the
individual of generation 0 only; granting it costs nobody anything and makes that individual better off. -/
theorem nonRival (r : Unit) : EqualRights.NonRival contractV r := ⟨fun l _ b _ hn => by
  have hn' : ¬ (l.right = true ∨ b ≠ (0, false)) := hn
  have hr : l.right = false := by
    cases h : l.right
    · rfl
    · exact absurd (Or.inl h) hn'
  have hb : b = (0, false) := by
    by_contra h
    exact hn' (Or.inr h)
  subst hb
  refine ⟨{l with right := true}, Set.mem_univ _, fun s c hc => ?_, fun s => ?_, 0, ?_⟩
  · rw [welfare_right hr, ite_eq_right hc, add_zero]
  · rw [welfare_right hr, ite_eq_left rfl]; linarith
  · rw [welfare_right hr, ite_eq_left rfl]; linarith⟩

/-- **P1's premise** (`EqualRights.PremiseAmong`), for every relation `alike`, in particular for `Alike lStar`. -/
theorem premiseAmong (alike : ℕ × Bool → ℕ × Bool → Prop) : EqualRights.PremiseAmong contractV alike :=
  ⟨fun r => Or.inl (nonRival r)⟩

/-- **P2's premise M** (`Proportionality.MeasuresMatter`): removing the measure, wherever it is in force, changes the
welfare of the individual of generation 0. -/
theorem measuresMatter : Proportionality.MeasuresMatter contractV :=
  ⟨fun l m hm hidle => by
    have h := hidle 0 (0, false)
    rw [show contractV.without l m = {l with measure := false} from rfl, welfare_measure hm] at h
    simp at h⟩

/-- **P4's premise R** (`Subsidiarity.Reassign`): the task can be handed to either level, and moving it changes only
where it sits. -/
theorem reassign : Subsidiarity.Reassign contractV instV.move instV.can where
  feasible _ _ _ _ _ := Set.mem_univ _
  assigned _ _ _ := rfl
  self _ _ _ _ := rfl
  twice _ _ _ _ _ _ := rfl

/-- The law with the task at the local level is Pareto-better than the same law with it at the larger level. -/
theorem level_paretoBetter (l : LawV) (t : Unit) :
    contractV.ParetoBetter (instV.move l t 0) (instV.move l t 1) :=
  ⟨fun s c => by
    show contractV.welfare {l with level := 1} s c ≤ contractV.welfare {l with level := 0} s c
    rw [welfare_level]; split_ifs <;> norm_num,
  0, (0, false), by
    show contractV.welfare {l with level := 1} 0 (0, false) < contractV.welfare {l with level := 0} 0 (0, false)
    rw [welfare_level, ite_eq_left rfl]; linarith⟩

/-- Both levels are capable of the task (the reading of "able"): each reaches everyone, can do it, and the local
level does it at least as well as the larger one. -/
theorem capable_all (j : Fin 2) (t : Unit) : Contract.Capable contractV instV.move instV.can j t := by
  refine ⟨fun _ _ => trivial, trivial, fun l _ k hjk _ => ?_⟩
  obtain ⟨rfl, rfl⟩ := smaller_eq (show j < k from hjk)
  exact Contract.prefers_of_le (level_paretoBetter l t).1

/-- **P4's premise H** (`Subsidiarity.DevolutionC`): handing the task down from level 1 to level 0 makes the
utilitarian chooser strictly better off. -/
theorem devolution : Subsidiarity.DevolutionC contractV instV.move instV.can :=
  ⟨fun l _ t j k hjk _ _ => by
    obtain ⟨rfl, rfl⟩ := smaller_eq (show j < k from hjk)
    exact (Contract.superior_of_paretoBetter (level_paretoBetter l t)).2⟩

/-- **P4's premise U** (`Subsidiarity.UnableC`): it holds since both levels are capable of the task. -/
theorem unable : Subsidiarity.UnableC contractV instV.move instV.can :=
  ⟨fun _ _ t hn => absurd (capable_all _ t) hn⟩

/-- No law spares any being of the justified law any suffering: nobody suffers under it. -/
theorem not_spares (l' : LawV) : ¬ Suffering.Spares contractV l' lStar := by
  rintro ⟨-, s, b, h⟩
  rw [suffering_star] at h
  exact absurd h (not_lt.2 (contractV.suffering_nonneg l' s b))

/-- **P5's premise, local to the justified law** (`Suffering.TriageAt`). It holds because nobody suffers under the
justified law, so no feasible law spares any of its beings anything and the conditions on sparing laws are empty. The
global triage of section 1 fails here (`not_triage`): laws differ in goods (the check's cost, overuse). -/
theorem triageAt : Suffering.TriageAt contractV lStar where
  goods_fixed l' h := absurd h (not_spares l')
  stateless s s' b := by rw [suffering_star, suffering_star]
  stateless_sparing l' h := absurd h (not_spares l')
  one_victim s b _ h := by rw [suffering_star] at h; exact absurd h (lt_irrefl 0)
  one_victim_sparing l' h := absurd h (not_spares l')
  victims_equal l' h := absurd h (not_spares l')
  suffering_first l' h := absurd h (not_spares l')

/-- **P7's premise, sovereignty** (`Freedom.Sovereign`): lifting a curtailment never makes anyone worse off. -/
theorem sovereign : Freedom.Sovereign contractV instV.competent instV.lift :=
  ⟨fun l b _ s _ _ _ _ => le_liberty l s b⟩

/-- **E4's premise, one Earth read per generation** (`Environment.OneEarthGen`): every being on Earth, every
generation an individual and a dolphin weighing 2/3 + 1/3 = 1 together. -/
theorem oneEarthGen : Environment.OneEarthGen contractV where
  on_earth _ := rfl
  gen_surjective n := ⟨(n, false), rfl⟩
  weight_eq n := by
    rw [Environment.atGen_animal n, Environment.atGen_animal 0, Finset.sum_pair (by simp),
      Finset.sum_pair (by simp)]
    simp [chanceA]
  nonempty := ⟨0⟩

/-- **E4's premise, the present environment is a given fact** (`PresentEnv`): it is 2 under every law. -/
theorem presentEnv : PresentEnv contractV 2 := ⟨fun _ _ => rfl⟩

/-- **E4's premise, the environment matters enough** (`Environment.MattersEnough`) at the present level 2, with
sustainable welfare 2, `a = 0` (resources have no value of their own), amenity `c = 1` and `ρ = 0` (the environment
regrows to 3 whatever is left): welfare and regrowth lie below their tangents, and the margin `a (ρ - 1) + c` is 1.
With `a = 0`, `Environment.no_regrowth_of_two_gen` (which needs `a > 0`) does not apply: the environment regrows, net,
at its present state although every generation holds two beings. -/
theorem mattersEnough : Environment.MattersEnough contractV 2 2 0 1 0 where
  tangents :=
    { a_nonneg := le_rfl
      good_le := fun _ x e _ _ => by
        show e ≤ 2 + 0 * (x - (3 - 2)) + 1 * (e - 2)
        linarith
      regen_le := fun e _ => by
        show (3 : ℝ) ≤ 3 + 0 * (e - 2)
        linarith }
  margin := by norm_num

/-- **G3 for the v3 model**: every actor is bad in exactly one state of three. -/
theorem pBad_eq {b : ℕ × Bool} (hb : animalWorld.actor b) : contractV.pBad b = 1 := by
  replace hb : b.2 = false := hb
  simp only [Contract.pBad, Finset.sum_filter, Fin.sum_univ_three]
  have h : b.1 % 3 = 0 ∨ b.1 % 3 = 1 ∨ b.1 % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [h, hb]

/-- **Bad actors are a minority** (`BadMinority`, G3): each actor is bad with chance 1/3. -/
theorem badMinority : BadMinority contractV :=
  ⟨fun b hb => by
    rw [pBad_eq hb]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num⟩

/-- **An animal and a person**: the dolphin and the individual of generation 0. -/
theorem animal_and_person : ∃ b b', animalWorld.kind b = .animal ∧ animalWorld.kind b' = .human :=
  ⟨(0, true), (0, false), rfl, rfl⟩

/-! ### Bite: laws that break P3 and E4 are feasible, and the veil rejects them -/

/-- The justified law with the check switched off. -/
def lNoCheck : LawV := {lStar with check := false}

/-- The justified law with the environment overused. -/
def lDeplete : LawV := {lStar with sustain := false}

/-- **A law without the check breaks P3 with common control**: office 0 cannot be stopped by any office. -/
theorem not_checkedC {l : LawV} (h : l.check = false) : ¬ contractV.CheckedC instV.holder instV.toControl l := by
  intro hc
  obtain ⟨o', -, h1 | h1⟩ := hc.1 0
  · rw [h] at h1; exact absurd h1.2.2 (by decide)
  · exact absurd h1.2 (by decide)

/-- **A law with overuse runs Earth's environment down for good**: from generation 1 on it stands at most 1, one
below its present state 2, in every state of the world. -/
theorem not_forGood {l : LawV} (h : l.sustain = false) : ¬ contractV.ProtectsEnvForGood l := by
  refine fun hp => hp ⟨1, one_pos, fun s => Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨r, m, c, v, y, e⟩ := l
  subst h
  show envV c false (k + 1) ≤ envV c false 0 - 1
  rcases k with _ | k <;> cases c <;> norm_num [envV, useV]

/-- **P3 keeps its bite**: some feasible law is not checked with common control. -/
theorem checks_bite : ∃ l' ∈ contractV.feasible, ¬ contractV.CheckedC instV.holder instV.toControl l' :=
  ⟨lNoCheck, Set.mem_univ _, not_checkedC rfl⟩

/-- **E4 keeps its bite**: some feasible law runs Earth's environment down for good. -/
theorem environment_bite : ∃ l' ∈ contractV.feasible, ¬ contractV.ProtectsEnvForGood l' :=
  ⟨lDeplete, Set.mem_univ _, not_forGood rfl⟩

/-- **The veil does the work of P3 here.** The law without the check is not justified, because the justified law,
which adds the check, is superior to it (the remedy is worth its cost and progressive: `Checks.Remedy.superior`); and
this is not Pareto: the check costs the dolphin of generation 1, which it never spares. -/
theorem noCheck_rejected :
    ¬ contractV.Justified lNoCheck ∧ ¬ contractV.ParetoBetter lStar lNoCheck := by
  refine ⟨fun h => h.2 lStar (Set.mem_univ _) ((remedyV lNoCheck rfl).superior (progressive _ _) (worth _ _)),
    fun h => ?_⟩
  have h1 := h.1 0 (1, true)
  norm_num [welfareV, sufV, harmV, envV, useV, lNoCheck, lStar] at h1

/-- **The veil rejects overuse**: the law that runs the environment down is not justified (here overuse gains nobody
anything, since resources have no value of their own in the model, so the justified law is Pareto-better than it). -/
theorem deplete_rejected : ¬ contractV.Justified lDeplete := by
  refine fun h => h.2 lStar (Set.mem_univ _) (Contract.superior_of_paretoBetter ⟨fun s b => ?_, 0, (2, false), ?_⟩)
  · have h1 := sufV_nonneg lDeplete s b
    have h0 : sufV lStar s b = 0 := suffering_star s b
    have h2 : sufV lDeplete s b = 0 := by simp [sufV, penV, harmV, lDeplete, lStar]
    simp only [welfareV, h0, h2]
    rcases b with ⟨_ | _ | n, d⟩ <;> norm_num [envV, useV, lDeplete, lStar]
  · norm_num [welfareV, sufV, penV, harmV, envV, useV, lDeplete, lStar]

/-- The law that sets every provision against the beings it concerns, except that its measure is in force. -/
def lBad : LawV := ⟨false, true, false, 1, false, false⟩

/-- The justified law is Pareto-better than the bad law. -/
theorem star_paretoBetter_bad : contractV.ParetoBetter lStar lBad := by
  refine ⟨fun s b => ?_, 0, (0, false), ?_⟩
  · have h1 := sufV_nonneg lBad s b
    have h0 : sufV lStar s b = 0 := suffering_star s b
    simp only [welfareV, h0]
    have h2 : envV false false b.1 ≤ envV true true b.1 := by
      rcases b with ⟨_ | _ | n, d⟩ <;> norm_num [envV, useV]
    simp only [lBad, lStar] at h1 h2 ⊢
    linarith
  · norm_num [welfareV, sufV, penV, harmV, envV, useV, lBad, lStar]

/-- **Every premise bites in the v3 model.** The bad law (no right, the measure in force though dominated, no check,
the task at the larger level, the liberty curtailed, overuse) is not justified and breaks every principle in the form
of version 3: P1 among the alike, P2 (its measure is not necessary), P3 with common control, P4, P5 ex ante, P6, P7 as
the ex ante weighing, and E4 for good. -/
theorem bad_law_breaks :
    ¬ contractV.Justified lBad ∧ ¬ contractV.EqualRightsAmong (contractV.Alike lBad) lBad ∧
      ¬ contractV.ProportionateV lBad ∧ ¬ contractV.CheckedC instV.holder instV.toControl lBad ∧
      ¬ contractV.SubsidiaryCapable instV.move instV.can lBad ∧ ¬ contractV.ProtectsExAnte lBad ∧
      ¬ contractV.Efficient lBad ∧ ¬ contractV.ExAnteFreedom instV.competent instV.lift lBad ∧
      ¬ contractV.ProtectsEnvForGood lBad := by
  refine ⟨fun h => h.2 lStar (Set.mem_univ _) (Contract.superior_of_paretoBetter star_paretoBetter_bad), ?_, ?_,
    not_checkedC rfl, ?_, ?_, fun h => h ⟨lStar, Set.mem_univ _, star_paretoBetter_bad⟩, ?_, not_forGood rfl⟩
  · intro h
    have halike : contractV.Alike lBad (0, false) (1, false) := ⟨rfl, fun _ _ => rfl⟩
    have h01 := (h () (0, false) (1, false) trivial trivial halike).2 (Or.inr (by decide))
    rcases h01 with h0 | h0
    · exact absurd h0 (by decide)
    · exact h0 rfl
  · intro h
    obtain ⟨-, hn, -⟩ := h () rfl
    exact hn ⟨lStar, Set.mem_univ _, star_paretoBetter_bad⟩
  · intro h
    exact (h ()).2 0 (show (0 : Fin 2) < 1 by decide) (capable_all 0 ())
  · intro h
    have hs : contractV.suffering lStar 0 (0, false) < contractV.suffering lBad 0 (0, false) := by
      norm_num [sufV, penV, harmV, lBad, lStar]
    rcases h 0 (0, false) lStar (Set.mem_univ _) hs with hc | hw | ⟨b', hb'⟩
    · exact hc
    · have hc : Fintype.card contractV.State = 3 := Fintype.card_fin 3
      norm_num [Contract.expWelfare, welfareV, sufV, penV, harmV, envV, useV, lBad, lStar, hc] at hw
    · have hc : Fintype.card contractV.State = 3 := Fintype.card_fin 3
      have e0 : contractV.expSuffering lStar b' = 0 :=
        Finset.sum_eq_zero fun s _ => by rw [suffering_star, mul_zero]
      rw [e0] at hb'
      norm_num [Contract.expSuffering, sufV, penV, harmV, lBad, hc] at hb'
  · intro h
    refine h (0, false) () (by simp [lBad]) (Set.mem_univ _) ?_
    have e : contractV.judged instV.competent lBad (instV.lift lBad (0, false) ()) (0, false) =
        contractV.welfare {lBad with liberty := true} := by
      funext s c
      simp only [Contract.judged]
      split_ifs
      · exact max_eq_left (le_liberty lBad s c)
      · rfl
    rw [e]
    exact Contract.superior_of_paretoBetter ⟨le_liberty lBad, 0, (0, false), by
      rw [welfare_liberty rfl, ite_eq_left rfl]; linarith⟩

/-- **The v3 model is outside the v2 bundle**: no law meets version 2's premises there (they would force every feasible
law to protect the environment for good, `premisesV2_forces`), and neither the global triage nor `OneEarth` holds. -/
theorem not_premisesV2 :
    (∀ l, ¬ Derived.PremisesV2 contractV instV l) ∧ ¬ Suffering.Triage contractV ∧
      ¬ Environment.OneEarth contractV := by
  refine ⟨fun l hp => not_forGood (l := lDeplete) rfl ((premisesV2_forces hp).2.1 _ (Set.mem_univ _)),
    fun hT => ?_, fun hE => ?_⟩
  · have h := hT.goods_fixed lStar (Set.mem_univ _) lDeplete (Set.mem_univ _) 0 (2, false)
    norm_num [Suffering.goods, envP, envV, useV, lDeplete, lStar] at h
  · exact absurd (hE.gen_bijective.1 (show animalWorld.gen (0, false) = animalWorld.gen (0, true) from rfl))
      (by simp)

end V3

/-- **Every premise of version 3 at once** (`Derived.PremisesV3`) in the v3 model, at the justified law. -/
theorem V3.premisesV3 : Derived.PremisesV3 V3.contractV V3.instV V3.lStar where
  equal_rights := V3.premiseAmong _
  measures_matter := V3.measuresMatter
  checks := V3.checkPremiseC
  reassign := V3.reassign
  devolution := V3.devolution
  unable := V3.unable
  triage := V3.triageAt
  sovereign := V3.sovereign
  one_earth := V3.oneEarthGen
  environment := ⟨2, 2, 0, 1, 0, V3.presentEnv, V3.mattersEnough, V3.lStar, Set.mem_univ _, V3.floor_star⟩

/-- **Joint consistency of the premises of version 3, with bite.** Some world, contract, institutions and law satisfy
`C.Justified l` and every premise of `Derived.PremisesV3` at once, with bad actors a minority (G3) and an animal
sharing the world with a person; and P3 and E4 keep their bite there: some feasible law is not checked with common
control, and some feasible law runs Earth's environment down for good. (The model: `V3.contractV`; the three tensions
of section 2 do not arise in it.) -/
theorem premisesV3_consistent :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law),
      C.Justified l ∧ Derived.PremisesV3 C I l ∧ BadMinority C ∧
      (∃ b b', W.kind b = .animal ∧ W.kind b' = .human) ∧
      (∃ l' ∈ C.feasible, ¬ C.CheckedC I.holder I.toControl l') ∧
      (∃ l' ∈ C.feasible, ¬ C.ProtectsEnvForGood l') :=
  ⟨_, V3.contractV, V3.instV, V3.lStar, V3.justified_star, V3.premisesV3, V3.badMinority, V3.animal_and_person,
    V3.checks_bite, V3.environment_bite⟩

/-- **The principles of version 3 follow in a joint model with bite.** As `premisesV3_consistent`, and the justified
law satisfies every principle in the form of version 3 (`PrinciplesV3`, by `Derived.justified_principlesV3`, every
chooser), while P3 and E4 still have feasible laws breaking them. -/
theorem principlesV3_joint :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law),
      C.Justified l ∧ Derived.PremisesV3 C I l ∧ PrinciplesV3 C I l ∧ BadMinority C ∧
      (∃ b b', W.kind b = .animal ∧ W.kind b' = .human) ∧
      (∃ l' ∈ C.feasible, ¬ C.CheckedC I.holder I.toControl l') ∧
      (∃ l' ∈ C.feasible, ¬ C.ProtectsEnvForGood l') :=
  ⟨_, V3.contractV, V3.instV, V3.lStar, V3.justified_star, V3.premisesV3,
    Derived.justified_principlesV3 V3.instV V3.justified_star V3.premisesV3, V3.badMinority,
    V3.animal_and_person, V3.checks_bite, V3.environment_bite⟩


/-! ## 5. Version 4: the victims' fund and the list of priority rules in the joint model

The joint model of version 3 also satisfies version 4's new premise structures, and P3 and E4 keep their bite there.
- **A victims' fund inside the contract, with real flows** (`V4.fund`): the fund pays the victim of an
  unchecked office (the individual of generation 1) exactly the harm it suffers, financed from general revenue by the
  individual of generation 2; it balances, and welfare counts its flows (`Fund.welfare_eq`).
- **The order of decision with the list of priority rules** (`Contract.OrderL` with version 4's `Contract.TRulesV4`: the
  paternalism rules, then the rule against torture). A law permits torture here when it leaves office 0 unchecked
  (`V4.permitsV`: its holder could torture with no office to stop it). The justified law is admitted
  (`V4.star_mem_orderL`), some feasible law permits torture and none that does is admitted (`V4.torture_bites`).
- `premisesV4_consistent` collects it all: `C.Justified l`, every premise of `Derived.PremisesV3`, G3, a fund with a
  victim, `l` admitted by the order with both rules, the torture rule biting, and P3 and E4 biting
  (`V3.checks_bite`, `V3.environment_bite`). -/

namespace V4

open V3

/-- **The victims' fund of the joint model.** Victim: the individual of generation 1, whom an unchecked bad holder of
office 0 harms (`harmV`); payer: the individual of generation 2 (general revenue); no fines are paid in. The fund pays
the victim the harm and levies the same amount on the payer; what each being gets without the fund (`base`) is its
welfare with these flows taken out. -/
noncomputable def fund : Fund contractV where
  victims := {(1, false)}
  payers := {(2, false)}
  base l s b := contractV.welfare l s b - (if b = (1, false) then harmV l.check s (1, false) else 0) +
    (if b = (2, false) then harmV l.check s (1, false) else 0)
  fromFines _ _ := 0
  levy l s b := if b = (2, false) then harmV l.check s (1, false) else 0
  payout l s b := if b = (1, false) then harmV l.check s (1, false) else 0
  fromFines_nonneg _ _ := le_rfl
  levy_nonneg l s b := by
    split_ifs
    · exact harmV_nonneg _ _ _
    · exact le_rfl
  payout_nonneg l s b := by
    split_ifs
    · exact harmV_nonneg _ _ _
    · exact le_rfl
  levy_out l s b hb := by
    simp only [Finset.mem_singleton] at hb
    simp [hb]
  payout_out l s b hb := by
    simp only [Finset.mem_singleton] at hb
    simp [hb]
  balance l s := by simp
  welfare_eq _ _ _ := by ring

/-- The fund has a victim. -/
theorem fund_victims : fund.victims.Nonempty := ⟨(1, false), Finset.mem_singleton_self _⟩

/-- **The fund makes the victim of an unchecked office whole**: it pays exactly the harm. -/
theorem fund_pays_harm (l : LawV) (s : Fin 3) : fund.payout l s (1, false) = harmV l.check s (1, false) := by
  simp [fund]

/-- **The taxpayers pay what the fines do not cover** (`Fund.levy_total`): here, the whole harm. -/
theorem fund_levy (l : LawV) (s : Fin 3) :
    ∑ b ∈ fund.payers, fund.levy l s b = harmV l.check s (1, false) := by
  rw [fund.levy_total]
  simp [fund]

/-- In the joint model a law **permits torture** when it leaves office 0 unchecked: its holder could torture with no
office to stop it. -/
def permitsV (l : LawV) : Prop := l.check = false

/-- The priority rules in the joint model: the paternalism rules (no surrender is enforced, none is irreversible),
then the rule against torture. -/
noncomputable abbrev rulesV : List (Set LawV) :=
  contractV.TRulesV4 instV.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permitsV

/-- The justified law meets both rules: it curtails nothing, and it checks office 0. -/
theorem star_meets_rules : ∀ R ∈ rulesV, lStar ∈ R := by
  intro R hR
  simp only [rulesV, Contract.TRulesV4, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl
  · exact Contract.mem_paternalismRules_of_free instV.toLiberties fun _ _ => Or.inl rfl
  · show ¬ permitsV lStar
    simp [permitsV, lStar]

/-- **The justified law is admitted by the order of decision with the list of priority rules**: it is
justified and meets both rules, protects from suffering ex ante, curtails nothing, is checked with common control,
gives equal rights among the alike, and keeps every generation at the floor 2. -/
theorem star_mem_orderL : lStar ∈ contractV.OrderL instV 2 rulesV := by
  have hP := Derived.justified_principlesV3 instV justified_star V3.premisesV3
  exact Contract.mem_stepFloor (Contract.justifiedRules_of_justified justified_star star_meets_rules)
    hP.protection_from_suffering (Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl)
    hP.checks_and_balances hP.equal_rights floor_star

/-- **The torture rule bites in the joint model**: some feasible law permits torture, and the order admits no law that
does (the rules bind when they can, `Contract.orderL_mem_rules`). -/
theorem torture_bites :
    (∃ l ∈ contractV.feasible, permitsV l) ∧ ∀ l ∈ contractV.OrderL instV 2 rulesV, ¬ permitsV l := by
  refine ⟨⟨lNoCheck, Set.mem_univ _, rfl⟩, fun l hl => ?_⟩
  have h := Contract.orderL_mem_rules hl ⟨lStar, Set.mem_univ _, star_meets_rules⟩
  exact h (Contract.TortureRule contractV permitsV) (by simp [rulesV, Contract.TRulesV4])

end V4

/-- **Joint consistency of version 4's premises, with bite.** Some world, contract, institutions and law satisfy
`C.Justified l` and every premise of `Derived.PremisesV3`, with bad actors a minority (G3), a victims' fund inside the
contract with a victim (`Fund`), the law admitted by the order of decision with the list of priority rules
(paternalism, then torture: `Contract.OrderL`, `Contract.TRulesV4`), a feasible law that permits torture (so the torture
rule bites), and P3 and E4 still biting: some feasible law is not checked with common control, and some runs Earth's
environment down for good. -/
theorem premisesV4_consistent :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law) (F : Fund C) (permits : C.Law → Prop),
      C.Justified l ∧ Derived.PremisesV3 C I l ∧ BadMinority C ∧ F.victims.Nonempty ∧
      l ∈ C.OrderL I 2 (C.TRulesV4 I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits) ∧
      (∃ l' ∈ C.feasible, permits l') ∧
      (∃ l' ∈ C.feasible, ¬ C.CheckedC I.holder I.toControl l') ∧
      (∃ l' ∈ C.feasible, ¬ C.ProtectsEnvForGood l') :=
  ⟨_, V3.contractV, V3.instV, V3.lStar, V4.fund, V4.permitsV, V3.justified_star, V3.premisesV3, V3.badMinority,
    V4.fund_victims, V4.star_mem_orderL, V4.torture_bites.1, V3.checks_bite, V3.environment_bite⟩

/-! ## 6. Version 5: all three of the priority rules, an animal, the open class of kinds and premise K in the joint model

The joint model of versions 3 and 4 also satisfies version 5's new structures, with every rule above the veil biting.
- **The three priority rules** (`Contract.TRules`: the paternalism rules, the rule against torture, the rule against
  killing an innocent to save others). A law permits torture when it leaves office 0
  unchecked (`V4.permitsV`), and lets an innocent be sacrificed to save others when the measure protecting the
  individual of generation 0 is not in force (`V5.killsV`: nothing then protects that being from another who judges
  that its sacrifice saves more). The justified law meets all three (`V5.star_mem_orderL`), and each rule bites:
  some feasible law breaks it and the order admits none that does (`V5.paternalism_bites`, `V5.torture_bites`,
  `V5.sacrifice_bites`).
- **An animal** with standing beside a person in every generation (the dolphins of `Environment.animalWorld`).
- **The open class of kinds** (W5 for terrestrial beings): the joint contract read over its open
  world (`OpenWorld.ofCore`), every kind listed (the rule by kind for the individuals and the dolphins), and its veil
  justifies the same law (`OpenVeil.justified_ofContract`).
- **Premise K as a premise** (`ByCapacity`): standing in the joint model is a monotone function of a capacity level
  (an individual's 1, a dolphin's 0), so premise K is consistent with every other premise here; it is not the
  standing rule.
- `premisesV5_consistent` collects it all with P3 and E4 still biting (`V3.checks_bite`, `V3.environment_bite`). -/

namespace V5

open V3 V4
open Environment (animalWorld kindA chanceA)

/-- In the joint model a law **lets an innocent be sacrificed to save others** when the measure protecting the
individual of generation 0 is not in force: nothing then stops another being that judges the sacrifice to save more. -/
def killsV (l : LawV) : Prop := l.measure = false

/-- The three priority rules in the joint model: the paternalism rules (no surrender is enforced, none is
irreversible), the rule against torture, the rule against killing an innocent to save others. -/
noncomputable abbrev rulesV5 : List (Set LawV) :=
  contractV.TRules instV.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permitsV killsV

/-- The justified law meets all three rules: it curtails nothing, it checks office 0, and its protective measure is in
force. -/
theorem star_meets_rules5 : ∀ R ∈ rulesV5, lStar ∈ R := by
  intro R hR
  simp only [rulesV5, Contract.TRules, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact Contract.mem_paternalismRules_of_free instV.toLiberties fun _ _ => Or.inl rfl
  · show ¬ permitsV lStar
    simp [permitsV, lStar]
  · show ¬ killsV lStar
    simp [killsV, lStar]

/-- **The justified law is admitted by the order of decision with all three of the priority rules**. -/
theorem star_mem_orderL : lStar ∈ contractV.OrderL instV 2 rulesV5 := by
  have hP := Derived.justified_principlesV3 instV justified_star V3.premisesV3
  exact Contract.mem_stepFloor (Contract.justifiedRules_of_justified justified_star star_meets_rules5)
    hP.protection_from_suffering (Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl)
    hP.checks_and_balances hP.equal_rights floor_star

/-- Every law the order with the three rules admits meets all three. -/
theorem orderL_meets {l : LawV} (hl : l ∈ contractV.OrderL instV 2 rulesV5) : ∀ R ∈ rulesV5, l ∈ R :=
  Contract.orderL_mem_rules hl ⟨lStar, Set.mem_univ _, star_meets_rules5⟩

/-- **The paternalism rules bite in the joint model**: the bad law curtails the liberty of the individual of
generation 0 for no one's protection (freeing it is better for some and worse for none), so it breaks the rule against
hard paternalism; the order admits no law that breaks it. -/
theorem paternalism_bites :
    lBad ∉ contractV.PaternalismRules instV.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧
      ∀ l ∈ contractV.OrderL instV 2 rulesV5,
        l ∈ contractV.PaternalismRules instV.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) := by
  refine ⟨fun h => h.1 (0, false) () (by simp [lBad]) (Set.mem_univ _) ?_, fun l hl =>
    orderL_meets hl _ (by simp [rulesV5, Contract.TRules])⟩
  have e : contractV.judged instV.competent lBad (instV.lift lBad (0, false) ()) (0, false) =
      contractV.welfare {lBad with liberty := true} := by
    funext s c
    simp only [Contract.judged]
    split_ifs
    · exact max_eq_left (le_liberty lBad s c)
    · rfl
  rw [e]
  exact (Contract.superior_of_paretoBetter (C := contractV) ⟨le_liberty lBad, 0, (0, false), by
    rw [welfare_liberty rfl, ite_eq_left rfl]; linarith⟩).1

/-- **The torture rule bites under all three rules**: some feasible law permits torture, and the order admits no law
that does. -/
theorem torture_bites :
    (∃ l ∈ contractV.feasible, permitsV l) ∧ ∀ l ∈ contractV.OrderL instV 2 rulesV5, ¬ permitsV l :=
  ⟨⟨lNoCheck, Set.mem_univ _, rfl⟩, fun l hl =>
    orderL_meets hl (Contract.TortureRule contractV permitsV) (by simp [rulesV5, Contract.TRules])⟩

/-- **The rule against killing an innocent bites**: some feasible law lets an innocent be sacrificed
(the bad law: its protective measure is off), and the order admits no law that does. -/
theorem sacrifice_bites :
    (∃ l ∈ contractV.feasible, killsV l) ∧ ∀ l ∈ contractV.OrderL instV 2 rulesV5, ¬ killsV l :=
  ⟨⟨{lStar with measure := false}, Set.mem_univ _, rfl⟩, fun l hl =>
    orderL_meets hl (Contract.SacrificeRule contractV killsV) (by simp [rulesV5, Contract.TRules])⟩

/-- The individual of generation 0 is an individual (the open world's witness of a person). -/
theorem kind_zero : animalWorld.kind (0, false) = .human := rfl

/-- **The open class of kinds holds in the joint model**: read over its open world, the joint
contract's veil justifies the justified law; every kind is listed, so the rule by kind decides standing (the dolphins
are not persons, the individuals are); every being is terrestrial and W5′ holds. -/
theorem openWorld :
    (OpenVeil.ofContract contractV kind_zero).Justified lStar ∧
      (∀ b, (OpenWorld.ofCore contractV kind_zero).listed ((OpenWorld.ofCore contractV kind_zero).kind b) =
        some (animalWorld.kind b)) ∧
      ¬ (OpenWorld.ofCore contractV kind_zero).person (0, true) ∧
      (OpenWorld.ofCore contractV kind_zero).person (0, false) :=
  ⟨(OpenVeil.justified_ofContract contractV kind_zero lStar).2 justified_star,
    fun b => (OpenWorld.ofCore_listed contractV kind_zero b).1, fun h => h rfl, by
      show animalWorld.kind (0, false) ≠ .animal
      decide⟩

/-- The capacity level of the joint model: an individual's 1, a dolphin's 0. -/
noncomputable def capV (b : ℕ × Bool) : ℝ := if b.2 then 0 else 1

/-- **Premise K is consistent with the joint model, as a premise**: standing is `(1 + cap) / 3` of the
capacity level, a monotone function. -/
theorem byCapacity : ByCapacity contractV capV (fun x => (1 + x) / 3) := by
  refine ⟨fun x y h => by linarith, fun b => ?_⟩
  rcases b with ⟨n, _ | _⟩ <;> norm_num [capV, Environment.chanceA]

end V5

/-- **Joint consistency of version 5's premises, with bite.** Some world, contract, institutions and law satisfy
`C.Justified l` and every premise of `Derived.PremisesV3`, with bad actors a minority (G3), an animal beside a person,
a victims' fund with a victim (`Fund`), the law admitted by the order of decision with the three priority rules
(`Contract.TRules`: paternalism, torture, killing an innocent to save others), each of the three rules biting (some
feasible law breaks it, and no admitted law does), the law justified in the open form of the world (`OpenVeil`),
premise K holding as a premise (`ByCapacity`), and P3 and E4 still biting. -/
theorem premisesV5_consistent :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law) (F : Fund C) (permits kills : C.Law → Prop)
      (h : W.Being) (hh : W.kind h = .human) (cap : W.Being → ℝ) (w : ℝ → ℝ),
      C.Justified l ∧ Derived.PremisesV3 C I l ∧ BadMinority C ∧ (∃ a, W.kind a = .animal) ∧ F.victims.Nonempty ∧
      l ∈ C.OrderL I 2 (C.TRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits kills) ∧
      (∃ l' ∈ C.feasible, l' ∉ C.PaternalismRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False)) ∧
      (∃ l' ∈ C.feasible, permits l') ∧ (∃ l' ∈ C.feasible, kills l') ∧
      (∀ l' ∈ C.OrderL I 2 (C.TRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits kills),
        l' ∈ C.PaternalismRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧ ¬ permits l' ∧
          ¬ kills l') ∧
      (OpenVeil.ofContract C hh).Justified l ∧ ByCapacity C cap w ∧
      (∃ l' ∈ C.feasible, ¬ C.CheckedC I.holder I.toControl l') ∧
      (∃ l' ∈ C.feasible, ¬ C.ProtectsEnvForGood l') :=
  ⟨_, V3.contractV, V3.instV, V3.lStar, V4.fund, V4.permitsV, V5.killsV, (0, false), V5.kind_zero, V5.capV,
    fun x => (1 + x) / 3, V3.justified_star, V3.premisesV3, V3.badMinority, ⟨(0, true), rfl⟩, V4.fund_victims,
    V5.star_mem_orderL, ⟨V3.lBad, Set.mem_univ _, V5.paternalism_bites.1⟩, V5.torture_bites.1, V5.sacrifice_bites.1,
    fun l' hl' => ⟨V5.paternalism_bites.2 l' hl', V5.torture_bites.2 l' hl', V5.sacrifice_bites.2 l' hl'⟩,
    V5.openWorld.1, V5.byCapacity, V3.checks_bite, V3.environment_bite⟩

/-! ## 7. Version 6: the new premise structures in the joint model, every earlier witness still biting

The joint model of versions 3–5 also satisfies version 6's new premise structures:
- **A rule that spares** (`Contract.Spares`, from Lex.WarLaw; Lex.International's `War`): granting the right of the
  individual of generation 0 spares it 1 in every state and changes nothing else (`V6.spares`), so the law withholding
  it is not justified (`Spares.not_justified`).
- **The one waste structure** (`Contract.SocialCost` giving version 4's `Waste`): the same pair, read as a regime whose
  social cost for the group of that individual is 1 against 0 (`V6.socialCost`, `V6.waste`).
- **Notice before ending a hosting or a tenancy** (`Contract.Tenancy`): the same pair, the individual of
  generation 1 as the host (`V6.tenancy`).
- **Premise F** (`Contract.Continues`): an individual in every generation, so the future continues (`V6.continues`).
- **Holders bad together** (`Contract.BadTogether`): the holder of office 0 with itself (`V6.badTogether`).
- **The order with further rules ranked beside the paternalism rules** (`Contract.OrderR`, from Lex.HumanRights), with
  the rules against torture and against killing an innocent as the further rules: it admits the justified law
  (`V6.star_mem_orderR`), and every law it admits meets both (`V6.orderR_meets`: no derogation).
- `premisesV6_consistent` collects it all with everything of `premisesV5_consistent`: the three priority rules each biting, an
  animal, the open world, premise K, and P3 and E4 still biting. Premise H (`Contract.Harms`) does not hold in this
  model for any pair of its laws (the check's cost falls on the being an unchecked office would harm); its consistency
  with G3 is shown in Lex.Treaties' and Lex.Peace's models over `Worlds.Tab3`. -/

namespace V6

open V3 V4 V5
open Environment (animalWorld kindA chanceA)

/-- The justified law with the right of the individual of generation 0 withheld. -/
def lNoRight : LawV := {lStar with right := false}

/-- Withholding the right costs the individual of generation 0 exactly 1, and nobody else anything. -/
theorem welfare_noRight (s : Fin 3) (c : ℕ × Bool) :
    contractV.welfare lStar s c = contractV.welfare lNoRight s c + if c = (0, false) then 1 else 0 :=
  welfare_right (l := lNoRight) rfl s c

/-- **A rule that spares in the joint model**: the right spares its holder 1 in every state and changes nothing
else. -/
theorem spares : Contract.Spares contractV lNoRight lStar (fun _ c => if c = (0, false) then 1 else 0) :=
  ⟨fun s c => by rw [welfare_noRight s c]; ring, fun _ c => by split_ifs <;> norm_num,
    ⟨0, (0, false), by simp⟩⟩

/-- ... so withholding it is not justified. -/
theorem noRight_not_justified : ¬ contractV.Justified lNoRight :=
  spares.not_justified (Set.mem_univ _)

/-- **The social-cost form of waste in the joint model**: for the group of the individual of generation 0, the law
withholding the right costs 1, the justified law 0, and nobody outside the group fares differently. -/
theorem socialCost : Contract.SocialCost contractV {(0, false)} lNoRight lStar
    (fun s => contractV.welfare lStar s (0, false)) 1 0 :=
  ⟨fun s => by
      rw [Contract.total, Finset.sum_singleton]
      have h := welfare_noRight s (0, false)
      rw [ite_eq_left rfl] at h
      linarith,
    fun s => by rw [Contract.total, Finset.sum_singleton]; ring,
    fun s c hc => by
      have hne : c ≠ (0, false) := fun h => hc (by simp [h])
      have h := welfare_noRight s c
      rw [ite_eq_right hne] at h
      linarith⟩

/-- ... which is version 4's `Waste`: the one waste structure. -/
theorem waste : Contract.Waste contractV {(0, false)} lNoRight lStar :=
  socialCost.toWaste (by norm_num)

/-- **Notice before ending a hosting, in the joint model** (premise N): the individual of generation 1 as the
host, the individual of generation 0 as the hosted being. -/
theorem tenancy : Contract.Tenancy contractV lNoRight lStar (1, false) (0, false) :=
  ⟨by decide, fun s => by rw [welfare_noRight]; simp, ⟨0, by rw [welfare_noRight]; simp⟩,
    fun s => by rw [welfare_noRight]; simp,
    fun s c hc _ => by rw [welfare_noRight]; simp [hc]⟩

/-- **Premise F in the joint model**: an individual in every generation, so the total chance grows without bound. -/
theorem continues : Contract.Continues contractV :=
  Catastrophe.continues_of_humans contractV fun n => ⟨(n, false), rfl, rfl⟩

/-- Holders bad together: the holder of office 0 with itself. -/
theorem badTogether : Contract.BadTogether contractV (0, false) (0, false) :=
  Contract.BadTogether.refl _

/-- The further rules beside the paternalism rules: the rules against torture and against killing an innocent. -/
noncomputable def furtherV : Set LawV := contractV.TortureRule permitsV ∩ contractV.SacrificeRule killsV

/-- **The justified law is admitted by the order with further rules** (`Contract.OrderR`). -/
theorem star_mem_orderR :
    lStar ∈ contractV.OrderR instV 2 (fun _ _ _ => False) (fun _ _ _ => False) furtherV := by
  have hP := Derived.justified_principlesV3 instV justified_star V3.premisesV3
  have hmem : lStar ∈ contractV.PaternalismRules instV.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∩
      furtherV :=
    ⟨Contract.mem_paternalismRules_of_free instV.toLiberties fun _ _ => Or.inl rfl,
      by show ¬ permitsV lStar; simp [permitsV, lStar], by show ¬ killsV lStar; simp [killsV, lStar]⟩
  exact Contract.mem_stepFloor
    ⟨fun _ => Contract.justifiedWithin_of_justified justified_star hmem,
      fun h => absurd ⟨lStar, hmem, Set.mem_univ _⟩ h⟩
    hP.protection_from_suffering (Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl)
    hP.checks_and_balances hP.equal_rights floor_star

/-- **No derogation in the joint model**: every law the order with further rules admits meets them, in every state. -/
theorem orderR_meets {l : LawV}
    (hl : l ∈ contractV.OrderR instV 2 (fun _ _ _ => False) (fun _ _ _ => False) furtherV) : l ∈ furtherV :=
  Contract.orderR_no_derogation hl
    ⟨lStar, ⟨Contract.mem_paternalismRules_of_free instV.toLiberties fun _ _ => Or.inl rfl,
      by show ¬ permitsV lStar; simp [permitsV, lStar], by show ¬ killsV lStar; simp [killsV, lStar]⟩,
      Set.mem_univ _⟩

end V6

/-- **Joint consistency, version 6.** One model satisfies everything of `premisesV5_consistent` (the justified law,
every premise of `PremisesV3`, G3, an animal, a fund with a victim, the order with the three priority rules admitting the law
and each rule biting, the open world, premise K, P3 and E4 biting) together with version 6's new premise structures: a
rule that spares, the social-cost form of waste and `Waste`, notice before ending a hosting, premise F, holders bad
together, and the order with further rules admitting the law and binding. -/
theorem premisesV6_consistent :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law) (F : Fund C) (permits kills : C.Law → Prop)
      (h : W.Being) (hh : W.kind h = .human) (cap : W.Being → ℝ) (w : ℝ → ℝ) (l₀ : C.Law)
      (d : C.State → W.Being → ℝ) (G : Finset W.Being) (κ : C.State → ℝ) (host b : W.Being),
      C.Justified l ∧ Derived.PremisesV3 C I l ∧ BadMinority C ∧ (∃ a, W.kind a = .animal) ∧ F.victims.Nonempty ∧
      l ∈ C.OrderL I 2 (C.TRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits kills) ∧
      (∃ l' ∈ C.feasible, l' ∉ C.PaternalismRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False)) ∧
      (∃ l' ∈ C.feasible, permits l') ∧ (∃ l' ∈ C.feasible, kills l') ∧
      (∀ l' ∈ C.OrderL I 2 (C.TRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits kills),
        l' ∈ C.PaternalismRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧ ¬ permits l' ∧
          ¬ kills l') ∧
      (OpenVeil.ofContract C hh).Justified l ∧ ByCapacity C cap w ∧
      (∃ l' ∈ C.feasible, ¬ C.CheckedC I.holder I.toControl l') ∧
      (∃ l' ∈ C.feasible, ¬ C.ProtectsEnvForGood l') ∧
      Contract.Spares C l₀ l d ∧ ¬ C.Justified l₀ ∧ Contract.SocialCost C G l₀ l κ 1 0 ∧ Contract.Waste C G l₀ l ∧
      Contract.Tenancy C l₀ l host b ∧ Contract.Continues C ∧ Contract.BadTogether C h h ∧
      l ∈ C.OrderR I 2 (fun _ _ _ => False) (fun _ _ _ => False) (C.TortureRule permits ∩ C.SacrificeRule kills) ∧
      (∀ l' ∈ C.OrderR I 2 (fun _ _ _ => False) (fun _ _ _ => False) (C.TortureRule permits ∩ C.SacrificeRule kills),
        ¬ permits l' ∧ ¬ kills l') :=
  ⟨_, V3.contractV, V3.instV, V3.lStar, V4.fund, V4.permitsV, V5.killsV, (0, false), V5.kind_zero, V5.capV,
    fun x => (1 + x) / 3, V6.lNoRight, _, _, _, (1, false), (0, false),
    V3.justified_star, V3.premisesV3, V3.badMinority, ⟨(0, true), rfl⟩, V4.fund_victims,
    V5.star_mem_orderL, ⟨V3.lBad, Set.mem_univ _, V5.paternalism_bites.1⟩, V5.torture_bites.1, V5.sacrifice_bites.1,
    fun l' hl' => ⟨V5.paternalism_bites.2 l' hl', V5.torture_bites.2 l' hl', V5.sacrifice_bites.2 l' hl'⟩,
    V5.openWorld.1, V5.byCapacity, V3.checks_bite, V3.environment_bite,
    V6.spares, V6.noRight_not_justified, V6.socialCost, V6.waste, V6.tenancy, V6.continues, V6.badTogether,
    V6.star_mem_orderR, fun _ hl' => V6.orderR_meets hl'⟩

/-! ## 8. Version 7: its premise structures in the joint model, every earlier witness still biting

The joint model of versions 3–6 also satisfies the premise structures of version 7 that are statements about one
contract and can hold there. With the right of the individual of generation 0 withheld (`V6.lNoRight`) against the
justified law, and the check switched off (`V3.lNoCheck`):
- **Unharmed** (`Contract.Unharmed`, from Lex.Polities): granting the right helps its holder and harms nobody else
  (`V7.unharmed`), so the justified law is better for some and worse for none (`V7.paretoBetter_one`, by
  `Contract.paretoBetter_of_one`).
- **An allocation and a sorting** (`Contract.Alloc`, `Contract.Sorting`, from Lex.Securities and Lex.CorporationsII):
  each of the four provisions concerning the individual of generation 0 (the right, the measure, the local level,
  the liberty) is an item worth 1 to it, and every law is an allocation of them over the group of that individual
  (`V7.alloc`); the justified law is the efficient rule (`V7.alloc_star`); the test "worth something" sorts the items
  (`V7.sorting`), and withholding the right errs against it (`V7.errs`): `Sorting.waste` gives version 4's `Waste`
  again. Every item passes the test here (each provision is worth more than nothing), so the test stops nothing: the
  sorting is real but one-sided.
- **A regressive transfer** (`Contract.RegressiveTransfer`, from Lex.Securities): withholding the right, at `m = 2`
  (`V7.regressive`). Said plainly: it is a degenerate one, a pure loss with no gainer (it takes 1 from a position at
  2 and gives nothing to anyone); its non-degenerate consistency, with a gainer, is `Securities.Models.insider_consistent`.
- **A check on a guardian** (`Contract.GuardianCheck`, from Lex.Family): with the individual of generation 1 as the
  guardian (the host of section 7) and the individual of generation 0 as the ward, the right is a check that leaves
  the ward better off in every state, and so in every state in which the guardian is bad (`V7.guardianCheck`). Said
  plainly: here the guardian's badness does no work. The model's real check (office 1 over office 0) is NOT a
  guardian check (`V7.not_guardianCheck`): its cost falls on the ward itself (the individual of generation 1) when the
  holder of office 0 is good. The consistency of a check that works through the guardian's badness is
  `Family.Small.guardian_world`.
- **Capture of an enforcer** (`Contract.Captured`, from Lex.Treaties): read with the holder of office 0 (the individual
  of generation 0) as the enforcer, the law without the check as the "treaty" and the justified law as "no treaty",
  the joint model is a capture: under the justified law every being's welfare does not depend on the state, and
  under the law without the check it does only through whether that holder is bad (`V7.captured`). This is a genuine
  instance (the captured outcome differs from the honest one), not a vacuous one.
- **Premise C** (`Corporations.ControlTogether`, from Lex.Adjudication) for the model's control: true, and trivially
  so, since in the joint model two beings are under common control only if they are the same being (`V7.controlTogether`).
- **Premise CG** (`Contract.CopiesShareGen`) and **premise R** (`Population.Recount`): every being is its own lineage,
  so copies share a generation (`V7.copiesShareGen`), and the joint contract is a recount of itself (`V7.recount`).
  Said plainly: that recount is the identity (no copy count changes); a recount that changes copy counts is
  `Population.RecountModel.recount`.
- **Premise NC** (`Population.NeverCreated`): it holds, but vacuously: every being of the joint model exists under
  every law, so no candidate is ever uncreated (`V7.neverCreated`, with `created` always true). Its non-vacuous
  consistency is `Population.CoreModel.nc`.
`premisesV7_consistent` collects all of this with everything of `premisesV6_consistent` (the three priority rules each biting,
an animal, the open world, premise K, P3 and E4 biting, and version 6's structures).

**What holds only in module models, and why** (`premisesV7_modules`). Premise CC (the hypothesis `hcc` of
`Population.mandate_rejected_compelled`) is about `Population.Prospect`s, not about a contract; Population has no
model of it, so one is given here (`V7.ccP`, `V7.ccQ`: a creator at 2 and a mandate that puts it at 1 and creates a
lineage at the level 0). INSURANCE (the hypotheses of `Transitions.kaplow_role_lottery`: a chooser and a probability)
is about reals; its model is `Transitions.Models.kaplow_consistent` (and `Models.uninsurable_split` shows it needed).
Premise H (`Contract.Harms`) fails in the joint model for every pair of its laws (section 7). `Contract.Regulation`
and `International.SureLoss` are not shown there: the only provision whose effect depends on the state is the check,
whose sure cost falls also on the dolphin of generation 1, which no state's harm reaches; so the check is neither a
regulation (no common state-dependent part `y` for the beings it affects) nor a paid force against a draft (the
dolphin's sure loss exceeds its expected loss), and every other pair of laws could give these premises only with a
state-independent "lottery", which would be a vacuous witness. Their consistency, each with G3, is in their modules'
models: `Treaties.Models.harms_model`,
`MarketFailures.Models.bandC3_regulation`, `Defence.Models.draft_model`; and capture's own model, where the choosers
split, is `Treaties.Models.captured_model`. -/

namespace V7

open V3 V4 V5 V6
open Environment (animalWorld kindA chanceA)

/-- Under the justified law the individual of generation 0 has 2 in every state. -/
theorem welfare_star_zero (s : Fin 3) : contractV.welfare lStar s (0, false) = 2 := by
  simp [welfareV, sufV, harmV, penV, envV, lStar]

/-- **Unharmed in the joint model**: granting the right to the individual of generation 0 harms nobody else. -/
theorem unharmed : Contract.Unharmed contractV lNoRight lStar (0, false) := fun s c hc => by
  rw [welfare_noRight s c, ite_eq_right hc, add_zero]

/-- ... and it helps that individual in every state: the justified law is better for some and worse for none. -/
theorem paretoBetter_one : contractV.ParetoBetter lStar lNoRight :=
  Contract.paretoBetter_of_one unharmed (fun s => by rw [welfare_noRight s]; simp)
    ⟨0, by rw [welfare_noRight 0]; simp⟩

/-- The provisions concerning the individual of generation 0, as items: 0 the right, 1 the protective measure, 2 the
task at the local level, 3 the liberty. An item goes ahead under a law when the law sets it for that individual. -/
def provV (l : LawV) : Fin 4 → Prop
  | 0 => l.right = true
  | 1 => l.measure = true
  | 2 => l.level = 0
  | 3 => l.liberty = true

/-- **Every law is an allocation of the four provisions** over the group of the individual of generation 0: its
welfare is the base `-2` plus 1 for each provision set for it. -/
theorem alloc (l : LawV) :
    Contract.Alloc contractV {(0, false)} l Finset.univ (fun _ => -2) (fun _ _ => 1) (fun _ i => provV l i) := by
  refine ⟨fun s => ?_⟩
  rw [Contract.total, Finset.sum_singleton]
  obtain ⟨r, m, k, v, y, e⟩ := l
  simp only [Fin.sum_univ_four, provV, Contract.gated]
  cases r <;> cases m <;> cases y <;> fin_cases v <;> simp [welfareV, sufV, penV, harmV, envV] <;> norm_num

/-- **The justified law is the efficient rule**: every item of positive value goes ahead. -/
theorem alloc_star :
    Contract.Alloc contractV {(0, false)} lStar Finset.univ (fun _ => -2) (fun _ _ => 1)
      (fun s i => 0 < (fun (_ : Fin 3) (_ : Fin 4) => (1 : ℝ)) s i) := by
  refine ⟨fun s => ?_⟩
  rw [Contract.total, Finset.sum_singleton, welfare_star_zero]
  simp only [Fin.sum_univ_four, Contract.gated, zero_lt_one, ↓reduceIte]
  norm_num

/-- **The test "worth something" sorts the provisions** (each passes: each is worth 1). -/
theorem sorting :
    Contract.Sorting (fun (_ : Fin 3) (_ : Fin 4) => (1 : ℝ))
      (fun s i => 0 < (fun (_ : Fin 3) (_ : Fin 4) => (1 : ℝ)) s i) :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ h => absurd one_pos h⟩

/-- **Withholding the right errs against the test**: it stops an item that passes and is worth something. -/
theorem errs : ∃ _ : Fin 3, ∃ i ∈ (Finset.univ : Finset (Fin 4)),
    (provV lNoRight i ∧ ¬ (0 : ℝ) < 1 ∧ (1 : ℝ) < 0) ∨ ((0 : ℝ) < 1 ∧ ¬ provV lNoRight i ∧ (0 : ℝ) < 1) :=
  ⟨0, 0, Finset.mem_univ _, Or.inr ⟨one_pos, by simp [provV, lNoRight, lStar], one_pos⟩⟩

/-- ... so it wastes against the justified law (`Contract.Sorting.waste`: version 4's `Waste`, again). -/
theorem sorting_waste : Contract.Waste contractV {(0, false)} lNoRight lStar :=
  sorting.waste (alloc lNoRight) alloc_star (fun s b _ => by
    rw [welfare_noRight s b]; split_ifs <;> norm_num) errs

/-- **A regressive transfer in the joint model** (degenerate: a pure loss). Withholding the right takes 1 from the
individual of generation 0, at 2, and gives nothing to anyone. -/
theorem regressive : Contract.RegressiveTransfer contractV {(0, false)} lNoRight lStar 2 := by
  have h0 : ∀ s, contractV.welfare lNoRight s (0, false) = 1 := fun s => by
    have h := welfare_noRight s (0, false)
    rw [ite_eq_left rfl, welfare_star_zero] at h
    linarith
  have hne : ∀ s b, b ≠ (0, false) → contractV.welfare lNoRight s b = contractV.welfare lStar s b := fun s b hb => by
    rw [welfare_noRight s b, ite_eq_right hb, add_zero]
  refine ⟨fun s b => ?_, fun s b hb => hne s b fun e => hb (by simp [e]), fun s => ?_, ⟨0, (0, false), ?_⟩⟩
  · unfold Contract.Sorted
    by_cases hb : b = (0, false)
    · subst hb
      rw [h0, welfare_star_zero]
      norm_num
    · rw [hne s b hb]
      exact ⟨fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' (lt_irrefl _)⟩
  · rw [Finset.sum_singleton, h0, welfare_star_zero]
    have hc : (0 : ℝ) < contractV.chance (0, false) := contractV.chance_pos _
    nlinarith
  · rw [h0, welfare_star_zero]
    norm_num

/-- **A check on a guardian in the joint model** (the guardian's badness doing no work): the individual of generation
1 as guardian, the individual of generation 0 as ward, granting the right as the check. -/
theorem guardianCheck : Contract.GuardianCheck contractV (1, false) (0, false) lNoRight lStar :=
  ⟨fun s => by rw [welfare_noRight s]; simp, fun s _ => by rw [welfare_noRight s]; simp,
    fun s c hc => by rw [welfare_noRight s c, ite_eq_right hc, add_zero]⟩

/-- **The model's real check is not a guardian check**: with the holder of office 0 as guardian and the individual of
generation 1 as ward, the check costs the ward 1 in the states in which the holder is good. -/
theorem not_guardianCheck : ¬ Contract.GuardianCheck contractV (0, false) (1, false) lNoCheck lStar := by
  intro h
  have h1 := h.ward_le 1
  norm_num [welfareV, sufV, harmV, envV, useV, lNoCheck, lStar] at h1

/-- **Capture in the joint model.** With the holder of office 0 as the enforcer, the law without the check as the
"treaty" and the justified law as "no treaty": the justified law's welfare does not depend on the state, and the law
without the check gives one outcome where that holder is good (states 1 and 2) and another where it is bad (state
0: the individual of generation 1 harmed). -/
theorem captured :
    Contract.Captured contractV (0, false) lStar lNoCheck (fun b => welfareV lStar 0 b)
      (fun b => welfareV lNoCheck 1 b) (fun b => welfareV lNoCheck 0 b) := by
  refine ⟨fun s b => ?_, fun s b hs => ?_, fun s b hs => ?_⟩
  · simp [welfareV, sufV, harmV, lStar]
  · have hs0 : s ≠ 0 := fun e => hs (by subst e; exact ⟨rfl, rfl⟩)
    simp [welfareV, sufV, harmV, lNoCheck, lStar, hs0]
  · have hs0 : s = 0 := Fin.ext (by have := hs.2; simp at this; omega)
    subst hs0
    rfl

/-- The captured outcome differs from the honest one: the capture is real. -/
theorem captured_real : welfareV lNoCheck 0 (1, false) < welfareV lNoCheck 1 (1, false) := by
  norm_num [welfareV, sufV, harmV, envV, useV, lNoCheck, lStar]

/-- **Premise C in the joint model** (trivially: common control is identity there). -/
theorem controlTogether : Corporations.ControlTogether contractV instV.toControl := fun s b b' h => by
  rw [same_iff.1 h]

/-- **Premise CG in the joint model**: every being is its own lineage. -/
theorem copiesShareGen : Contract.CopiesShareGen animalWorld := fun b b' h => by
  rw [show b = b' from h]

/-- **Premise R in the joint model**: the joint contract is a recount of itself (the identity recount). -/
noncomputable def recount : Population.Recount contractV contractV where
  law := Equiv.refl _
  feasible_iff _ := Iff.rfl
  state := Equiv.refl _
  prob_eq _ := rfl
  lin := Equiv.refl _
  standing_eq _ := rfl
  horizon _ _ := Iff.rfl
  gen₁ := copiesShareGen
  gen₂ := copiesShareGen
  u l s L := welfareV l s L
  uniform₁ _ _ _ := rfl
  uniform₂ _ _ _ := rfl

/-- **Premise NC in the joint model**, vacuously: every being exists under every law. -/
def neverCreated (z : ℝ) : Population.NeverCreated contractV z where
  created _ _ := True
  absent _ _ _ h := absurd trivial h

/-! ### Premise CC: a model (Population has none) -/

/-- Liberty: the creator (lineage 0) at 2, lineage 1 not created. -/
def ccP : Population.Prospect (Fin 2) := ⟨{0}, fun _ => 1, fun i _ => if i = 0 then 2 else 0⟩

/-- The mandate: the creator at 1, lineage 1 created at 0 (the level). -/
def ccQ : Population.Prospect (Fin 2) := ⟨{0, 1}, fun _ => 1, fun i _ => if i = 0 then 1 else 0⟩

/-- Every lineage of these prospects has one copy, so its mean is `φ` of that copy's welfare. -/
theorem mean_one (φ : ℝ → ℝ) (P : Population.Prospect (Fin 2)) (hk : ∀ i, P.k i = 1) (i : Fin 2) :
    Population.mean φ P i = φ (P.u i 0) := by
  simp [Population.mean, hk]

end V7

/-- **Joint consistency, version 7.** One model satisfies everything of `premisesV6_consistent` (the justified law,
every premise of `PremisesV3`, G3, an animal, a fund with a victim, the order with the three priority rules admitting the law
and each rule biting, the open world, premise K, P3 and E4 biting, a rule that spares, waste in both forms, notice
before ending a hosting, premise F, holders bad together, and the order with further rules) together with version 7's
premise structures that hold in it: Unharmed and the Pareto step from it; an allocation, the efficient rule, a sorting
and an error against it; a regressive transfer (degenerate: a pure loss); a check on a guardian (the guardian's
badness doing no work), and the model's real check not one; capture of an enforcer, with the captured outcome
differing from the honest one; premise C (trivially: common control is identity); premise CG; premise R (the identity
recount); premise NC (vacuously: every being created under every law). What is consistent only in module models is
in `premisesV7_modules`. -/
theorem premisesV7_consistent :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law) (F : Fund C) (permits kills : C.Law → Prop)
      (h : W.Being) (hh : W.kind h = .human) (cap : W.Being → ℝ) (w : ℝ → ℝ) (l₀ l₁ : C.Law)
      (d : C.State → W.Being → ℝ) (G : Finset W.Being) (κ : C.State → ℝ) (host b : W.Being)
      (base : C.State → ℝ) (v : C.State → Fin 4 → ℝ) (go₀ : C.State → Fin 4 → Prop) (nv gv cv : W.Being → ℝ),
      C.Justified l ∧ Derived.PremisesV3 C I l ∧ BadMinority C ∧ (∃ a, W.kind a = .animal) ∧ F.victims.Nonempty ∧
      l ∈ C.OrderL I 2 (C.TRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits kills) ∧
      (∃ l' ∈ C.feasible, l' ∉ C.PaternalismRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False)) ∧
      (∃ l' ∈ C.feasible, permits l') ∧ (∃ l' ∈ C.feasible, kills l') ∧
      (∀ l' ∈ C.OrderL I 2 (C.TRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits kills),
        l' ∈ C.PaternalismRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧ ¬ permits l' ∧
          ¬ kills l') ∧
      (OpenVeil.ofContract C hh).Justified l ∧ ByCapacity C cap w ∧
      (∃ l' ∈ C.feasible, ¬ C.CheckedC I.holder I.toControl l') ∧
      (∃ l' ∈ C.feasible, ¬ C.ProtectsEnvForGood l') ∧
      Contract.Spares C l₀ l d ∧ ¬ C.Justified l₀ ∧ Contract.SocialCost C G l₀ l κ 1 0 ∧ Contract.Waste C G l₀ l ∧
      Contract.Tenancy C l₀ l host b ∧ Contract.Continues C ∧ Contract.BadTogether C h h ∧
      l ∈ C.OrderR I 2 (fun _ _ _ => False) (fun _ _ _ => False) (C.TortureRule permits ∩ C.SacrificeRule kills) ∧
      (∀ l' ∈ C.OrderR I 2 (fun _ _ _ => False) (fun _ _ _ => False) (C.TortureRule permits ∩ C.SacrificeRule kills),
        ¬ permits l' ∧ ¬ kills l') ∧
      -- version 7
      Contract.Unharmed C l₀ l b ∧ C.ParetoBetter l l₀ ∧
      Contract.Alloc C G l₀ Finset.univ base v go₀ ∧ Contract.Alloc C G l Finset.univ base v (fun s i => 0 < v s i) ∧
      Contract.Sorting v (fun s i => 0 < v s i) ∧
      (∃ s, ∃ i ∈ (Finset.univ : Finset (Fin 4)), (go₀ s i ∧ ¬ 0 < v s i ∧ v s i < 0) ∨
        (0 < v s i ∧ ¬ go₀ s i ∧ 0 < v s i)) ∧
      Contract.RegressiveTransfer C G l₀ l 2 ∧
      Contract.GuardianCheck C host b l₀ l ∧ ¬ Contract.GuardianCheck C h host l₁ l ∧
      Contract.Captured C h l l₁ nv gv cv ∧ cv host < gv host ∧
      Corporations.ControlTogether C I.toControl ∧ Contract.CopiesShareGen W ∧ Nonempty (Population.Recount C C) ∧
      (∃ N : Population.NeverCreated C 0, ∀ l' b', N.created l' b') :=
  ⟨_, V3.contractV, V3.instV, V3.lStar, V4.fund, V4.permitsV, V5.killsV, (0, false), V5.kind_zero, V5.capV,
    fun x => (1 + x) / 3, V6.lNoRight, V3.lNoCheck, _, _, _, (1, false), (0, false), _, _, _, _, _, _,
    V3.justified_star, V3.premisesV3, V3.badMinority, ⟨(0, true), rfl⟩, V4.fund_victims,
    V5.star_mem_orderL, ⟨V3.lBad, Set.mem_univ _, V5.paternalism_bites.1⟩, V5.torture_bites.1, V5.sacrifice_bites.1,
    fun l' hl' => ⟨V5.paternalism_bites.2 l' hl', V5.torture_bites.2 l' hl', V5.sacrifice_bites.2 l' hl'⟩,
    V5.openWorld.1, V5.byCapacity, V3.checks_bite, V3.environment_bite,
    V6.spares, V6.noRight_not_justified, V6.socialCost, V6.waste, V6.tenancy, V6.continues, V6.badTogether,
    V6.star_mem_orderR, fun _ hl' => V6.orderR_meets hl',
    V7.unharmed, V7.paretoBetter_one, V7.alloc V6.lNoRight, V7.alloc_star, V7.sorting, V7.errs, V7.regressive,
    V7.guardianCheck, V7.not_guardianCheck, V7.captured, V7.captured_real,
    V7.controlTogether, V7.copiesShareGen, ⟨V7.recount⟩, ⟨V7.neverCreated 0, fun _ _ => trivial⟩⟩

/-- **Version 7's premises that are not statements about the joint contract, or fail in it, are consistent in module
models** (each with G3 where it is a contract). Premise CC (the hypotheses of
`Population.mandate_rejected_compelled_strict`) in the prospects `V7.ccP`, `V7.ccQ`, for every strictly increasing
chooser: the mandate is strictly rejected. INSURANCE in Lex.Transitions' Kaplow model (`Models.kaplow_consistent`: no
relief superior and justified, relief not). Premise H (`Contract.Harms`, `Treaties.Models.harms_model`), the check
on a guardian that works through the guardian's badness (`Family.Small.guardian_world`), the regulation premise
(`MarketFailures.Models.bandC3_regulation`), the sure loss (`Defence.Models.draft_model`), a regressive transfer with
a gainer (`Securities.Models.insider_consistent`), capture with the choosers split (`Treaties.Models.captured_model`),
a recount that changes copy counts (`Population.RecountModel.recount`) and NC with a candidate never created
(`Population.CoreModel.nc`). -/
theorem premisesV7_modules :
    -- CC
    (∃ (P Q : Population.Prospect (Fin 2)) (x j : Fin 2) (σ : Fin 2 → ℝ) (z : ℝ),
      x ∈ P.ex ∧ j ∉ P.ex ∧ Q.ex = insert j P.ex ∧ 0 < σ x ∧ 0 ≤ σ j ∧
      ∀ φ : ℝ → ℝ, StrictMono φ →
        (∀ i ∈ P.ex, i ≠ x → Population.mean φ Q i = Population.mean φ P i) ∧
        Population.mean φ Q x < Population.mean φ P x ∧ Population.mean φ Q j ≤ φ z ∧
        Population.cl σ φ z Q < Population.cl σ φ z P) ∧
    -- INSURANCE
    (∃ (W : World) (C : Contract W) (lN lR : C.Law),
      C.Superior lN lR ∧ ¬ C.Justified lR ∧ C.Justified lN ∧ BadMinority C) ∧
    -- H
    (∃ (W : World) (C : Contract W) (k t : W.Being) (lA lB : C.Law),
      Contract.Harms C k t lA lB ∧ ¬ C.Justified lA ∧ BadMinority C) ∧
    -- a guardian check
    (∃ (W : World) (C : Contract W) (k t : W.Being) (lU lC : C.Law),
      Contract.GuardianCheck C k t lU lC ∧ ¬ C.Justified lU ∧ C.Justified lC ∧ BadMinority C) ∧
    -- regulation
    (∃ (W : World) (C : Contract W) (G : Finset W.Being) (lf lr : C.Law) (base : W.Being → ℝ) (m : ℝ)
      (y : C.State → ℝ), Contract.Regulation C G lf lr base m y ∧ BadMinority C) ∧
    -- a sure loss
    (∃ (W : World) (C : Contract W) (lD lP : C.Law) (w V c : W.Being → ℝ),
      International.SureLoss C lD lP w V c ∧ ¬ C.Justified lD ∧ BadMinority C) ∧
    -- a regressive transfer with a gainer
    (∃ (W : World) (C : Contract W) (G : Finset W.Being) (lA lB : C.Law) (m : ℝ),
      Contract.RegressiveTransfer C G lA lB m ∧ (∃ s b, C.welfare lB s b < C.welfare lA s b) ∧
        ¬ C.Justified lA ∧ BadMinority C) ∧
    -- capture, the choosers split
    (∃ (W : World) (C : Contract W) (e : W.Being) (lN lT : C.Law) (nv gv cv : W.Being → ℝ),
      Contract.Captured C e lN lT nv gv cv ∧ C.Justified lT ∧ C.Justified lN ∧ BadMinority C) ∧
    -- a recount that changes copy counts
    (∃ (W₁ W₂ : World) (C₁ : Contract W₁) (C₂ : Contract W₂) (b₁ : W₁.Being) (b₂ : W₂.Being),
      Nonempty (Population.Recount C₁ C₂) ∧ copies b₁ = 2 ∧ copies b₂ = 1) ∧
    -- NC with a candidate never created
    (∃ (W : World) (C : Contract W) (N : Population.NeverCreated C 0) (lN lC : C.Law) (b : W.Being),
      ¬ N.created lN b ∧ ¬ C.Justified lC ∧ BadMinority C) := by
  refine ⟨⟨V7.ccP, V7.ccQ, 0, 1, fun _ => 1, 0, by simp [V7.ccP], by simp [V7.ccP], by decide, one_pos,
      zero_le_one, fun φ hφ => ?_⟩,
    ⟨_, Worlds.Space4.spaceC Bool Set.univ Transitions.Models.wK (fun _ _ => 2), true, false,
      Transitions.Models.kaplow_consistent⟩,
    ⟨_, Worlds.Tab3.mk3 Bool Treaties.Models.wH Treaties.Models.wH_le, 0, 1, false, true,
      Treaties.Models.harms_model.1, Treaties.Models.harms_model.2,
      Worlds.Tab3.badMinority_mk3⟩,
    ⟨_, Family.Small.gM, 0, 3, Family.Small.GLaw.none, Family.Small.GLaw.evidence, Family.Small.guardian_world.1, Family.Small.guardian_world.2.1,
      Family.Small.guardian_world.2.2.2.1, Worlds.Small.badMinority_mk⟩,
    ⟨_, MarketFailures.Models.bandC3, {1}, false, true, fun _ => 0, 0, _, MarketFailures.Models.bandC3_regulation,
      MarketFailures.Models.models3_badMinority.2.2.1⟩,
    ⟨_, Worlds.Tab3.mk3 Bool Defence.Models.wC Defence.Models.wC_le, false, true, _, _, _,
      Defence.Models.draft_model.1, Defence.Models.draft_model.2,
      Worlds.Tab3.badMinority_mk3⟩,
    ⟨_, Securities.Models.cIT, Finset.univ, false, true, 5, Securities.Models.insider_consistent.1,
      ⟨0, 0, by show Securities.Models.wIT true 0 0 < Securities.Models.wIT false 0 0; norm_num [Securities.Models.wIT]⟩,
      Securities.Models.insider_consistent.2.1, Securities.Models.insider_consistent.2.2.2⟩,
    ⟨_, Worlds.Tab3.mk3 Bool (Treaties.Models.wC 3) (Treaties.Models.wC_le (by norm_num)), 2, false, true, _, _,
      _, Treaties.Models.captured_premise (k := 3) (by norm_num),
      Treaties.Models.captured_model.1, Treaties.Models.captured_model.2, Worlds.Tab3.badMinority_mk3⟩,
    ⟨_, _, Population.RecountModel.C₁, Population.RecountModel.C₂, (3 : Lineages.M.B), (3 : Fin 4),
      ⟨Population.RecountModel.recount⟩, Population.RecountModel.recount_copies.1,
      Population.RecountModel.recount_copies.2⟩,
    ⟨_, Population.CoreModel.CC, Population.CoreModel.nc, false, true, (2 : Fin 3), by simp [Population.CoreModel.nc],
      Population.CoreModel.model_creation_rejected, Worlds.oneBad_badMinority (by norm_num) le_rfl⟩⟩
  have hm : ∀ (P : Population.Prospect (Fin 2)), (∀ i, P.k i = 1) → ∀ i, Population.mean φ P i = φ (P.u i 0) :=
    fun P hk i => V7.mean_one φ P hk i
  have hP := hm V7.ccP (fun _ => rfl)
  have hQ := hm V7.ccQ (fun _ => rfl)
  have hs : ∀ i ∈ V7.ccP.ex, i ≠ 0 → Population.mean φ V7.ccQ i = Population.mean φ V7.ccP i := by
    intro i hi hne
    exact absurd (Finset.mem_singleton.1 hi) hne
  have hloss : Population.mean φ V7.ccQ 0 < Population.mean φ V7.ccP 0 := by
    rw [hP, hQ]; exact hφ (by norm_num [V7.ccP, V7.ccQ])
  have hcc : Population.mean φ V7.ccQ 1 ≤ φ 0 := by
    rw [hQ]; simp [V7.ccQ]
  exact ⟨hs, hloss, hcc, Population.mandate_rejected_compelled_strict (σ := fun _ => 1) (φ := φ)
    (by simp [V7.ccP]) (by simp [V7.ccP]) (by decide) hs one_pos zero_le_one hloss hcc⟩

/-! ## 9. Version 8: the whole code's premise structures, every earlier witness still biting

This is the joint theorem of the whole code: every premise structure of
all 116 modules either holds in one model, the joint model of sections 3–8, or, where it is not a statement about one
contract or cannot hold there, in a module model cited by name.
- **Version 8's premise shapes, non-vacuously in the joint model**: withholding the right of the individual of
  generation 0 (`V6.lNoRight`) against the justified law is a saving for that individual with nobody worse off
  (`V8.saving`, `Contract.Saving`), a costlier law and a law that burns a cost over its group (`V8.costlier`,
  `V8.burns`); withholding the right and curtailing the liberty are two different laws that operate as each other
  (`V8.operatesAs`, `Contract.OperatesAs`), so the justified law is superior to both (`V8.superior_noLiberty`).
- **Premise C, now non-trivially** (in section 8 it held only trivially, common control being identity in `instV`). The
  institutions `V8.instC` are `instV` with one controller for two beings: the individual of generation 3 acts for the
  individual of generation 0 (`V8.ownerC`); both are bad exactly in state 0, so beings under common control are bad
  together (`V8.controlTogetherC`), and two beings of different lineages are under common control (`V8.sameC_real`).
  The holders of the two offices stay under different control, so P3 with common control and every verdict that
  depends on the institutions is proved again for `instC` (`V8.premisesV3C`, `V8.star_mem_orderLC`,
  `V8.orderLC_binds`, `V8.checks_biteC`, `V8.star_mem_orderRC`, `V8.orderR_meetsC`): the three priority rules still each bite.
- **Premise NC, now non-vacuously and at work.** `V8.ncV` reads the dolphin of generation 2 as a candidate not created
  under a sustaining law (counted at the level 3, its welfare there) and created by the overusing law `V3.lDeplete`, at
  1, below the level (`V8.ncV_real`, `V8.deplete_dolphin`); the veil's critical-level rule then rejects the overusing
  law (`V8.nc_rejects`, by `Population.creation_below_rejected`). Said plainly: `Contract` has no existence field, so
  "not created" is a reading of welfare at the level, not a change in the beings that exist.
- **Premise R holds only as the identity recount in the joint model, and the reason is proved**: the joint world has
  individuals and dolphins only (`V8.kind_joint`), which W7 forbids copying, so every lineage has exactly one copy
  (`V8.copies_one`) and every recount of the joint contract into itself keeps every copy count
  (`V8.recount_self_copies`). A recount that changes copy counts needs a second world with a copied AI lineage; adding
  one to the joint world would replace the model every earlier witness rests on. Its model is
  `Population.RecountModel.recount` (`premisesV7_modules`).
`premisesV8_consistent` collects all of this with everything of `premisesV7_consistent`, under `instC`.
`premisesV8_modules` cites the module models of version 8's premises that the joint model cannot carry (the
exit premise, Profession's `FutureHarm` and `OwnerLiability`, Remedies' `Burdens`, a burn with transfers, FederalCourts
§§ 3–4 and its split model, TaxFinance's NORMAL, FAIR and SCALABILITY); `premisesV7_modules` still covers CC,
INSURANCE, H, `Regulation`, `SureLoss` and the rest. The other modules of version 8 add no premise structure: their
premises are hypotheses of theorems (court-reform rates, transfers and surplus, `Space.Race`, real-valued conditions),
each shown consistent with G3 in the module's own models (for instance `Interpretation.consistent`,
`Regulation.Models.hearing_model`, `OrgansII.consistent`, `Rectification.Models.deal_consistent`,
`Resources.Models.freeWater_consistent`, `Immigration.Models.removal_hearing_model`). One exception, said plainly:
`NationalSecurity.Models.declassifier_model` (Checks' two-office remedy) has holders bad with chance 1/2, not G3; G3
for that remedy rests on the joint model's own check (section 3, office 1 over office 0). -/

namespace V8

open V3 V4 V5 V6 V7
open Environment (animalWorld kindA chanceA)

/-! ### Version 8's premise shapes in the joint model -/

/-- **A saving for one being, nobody worse off** (`Contract.Saving`, from Lex.CommercialFinance): granting the right
to the individual of generation 0 saves it 1 in every state and changes no other being's welfare. -/
theorem saving : Contract.Saving contractV lNoRight lStar (0, false) (fun _ => 1) where
  gain s := by
    have h := welfare_noRight s (0, false)
    simp at h ⊢
    linarith
  others s b hb := by rw [welfare_noRight s b, ite_eq_right hb, add_zero]
  nonneg _ := zero_le_one
  pos := ⟨0, one_pos⟩

/-- **A law that costs more** (`Contract.Costlier`, from Lex.CommercialFinance), over the group of the individual of
generation 0: withholding its right costs the group 1 in every state and helps nobody outside it. -/
theorem costlier : Contract.Costlier contractV {(0, false)} lNoRight lStar (fun _ => 1) where
  out s b hb := by
    rw [Finset.mem_singleton] at hb
    rw [welfare_noRight s b, ite_eq_right hb, add_zero]
  cost s := by
    have h := welfare_noRight s (0, false)
    simp only [Contract.total, Finset.sum_singleton]
    simp at h ⊢
    linarith
  nonneg _ := zero_le_one
  pos := ⟨0, one_pos⟩

/-- **A law that burns a cost** (`Contract.Burns`, from Lex.SecuritiesII): the same withholding, as an exact loss of 1
to the group in every state. -/
theorem burns : Contract.Burns contractV {(0, false)} lNoRight lStar (fun _ => 1) where
  out s b hb := by
    rw [Finset.mem_singleton] at hb
    rw [welfare_noRight s b, ite_eq_right hb, add_zero]
  total_eq s := by
    have h := welfare_noRight s (0, false)
    simp only [Contract.total, Finset.sum_singleton]
    simp at h ⊢
    linarith
  cost_nonneg _ := zero_le_one
  cost_pos := ⟨0, one_pos⟩

/-- The justified law with the liberty of the individual of generation 0 curtailed. -/
def lNoLiberty : LawV := {lStar with liberty := false}

/-- **Two different laws that operate as each other** (`Contract.OperatesAs`, from Lex.FederalCourts): withholding the
right and curtailing the liberty of the individual of generation 0 each cost it one unit, and nothing else; every being
fares the same under both, in every state. A genuine instance: the laws differ. -/
theorem operatesAs : Contract.OperatesAs contractV lNoRight lNoLiberty ∧ lNoRight ≠ lNoLiberty := by
  refine ⟨fun s b => ?_, fun h => by simpa [lNoRight, lNoLiberty, lStar] using congrArg LawV.right h⟩
  simp [welfareV, sufV, penV, lNoRight, lNoLiberty, lStar]

/-- ... so the justified law, superior to the one, is superior to the other (`Contract.superior_of_operatesAs`). -/
theorem superior_noLiberty : contractV.Superior lStar lNoLiberty :=
  Contract.superior_of_operatesAs (Contract.superior_of_paretoBetter paretoBetter_one) fun s b => (operatesAs.1 s b).symm


/-! ### Premise C non-trivially: two beings under one controller

The joint model's institutions `instV` give every being its own controller, so premise C held there only trivially
(section 8). `instC` is `instV` with one change: the individual of generation 3 acts for the individual of
generation 0 (its controller, `ownerC`). Both are bad exactly in state 0, so premise C holds with two distinct beings,
of different lineages, under common control. The holders of the two offices (the individuals of generations 0 and 1)
are still under different control, so P3 with common control, and every premise and verdict that depends on the
institutions, is proved again for `instC` below. -/

/-- The control map of `instC`: the individual of generation 3 is controlled by the individual of generation 0; every
other being is its own controller; the legal entity's controller is the individual of generation 0. -/
def ownerC : animalWorld.Being ⊕ animalWorld.Entity → animalWorld.Being
  | .inl b => if b = (3, false) then (0, false) else b
  | .inr _ => (0, false)

/-- **The institutions of the joint model with one common controller.** As `instV`, but with `ownerC`. -/
noncomputable def instC : Institutions contractV :=
  { instV with owner := ownerC, owner_member := fun _ => Set.mem_singleton _ }

/-- A being is bad exactly when its controller is. -/
theorem bad_ownerC (s : Fin 3) (b : ℕ × Bool) : contractV.bad s (ownerC (.inl b)) ↔ contractV.bad s b := by
  simp only [ownerC]
  split_ifs with h
  · subst h; simp
  · exact Iff.rfl

/-- **Premise C in the joint model, non-trivially** (`Corporations.ControlTogether`, from Lex.Adjudication): beings
under common control under `instC` are bad together. -/
theorem controlTogetherC : Corporations.ControlTogether contractV instC.toControl := fun s b b' h => by
  rcases h with h | h
  · rw [show b = b' from h]
  · have h' : ownerC (.inl b) = ownerC (.inl b') := h
    rw [← bad_ownerC s b, h', bad_ownerC]

/-- ... and it is not trivial: the individuals of generations 0 and 3, different beings of different lineages, are
under common control. -/
theorem sameC_real : instC.toControl.Same (0, false) (3, false) ∧ (0, false) ≠ ((3, false) : ℕ × Bool) ∧
    animalWorld.lineage (0, false) ≠ animalWorld.lineage (3, false) :=
  ⟨Or.inr (by simp [instC, ownerC]), by simp, by simp⟩

/-- The holders of the two offices are not under common control under `instC`. -/
theorem not_sameC_01 : ¬ instC.toControl.Same (instC.holder 0) (instC.holder 1) := fun h => by
  rcases h with h | h
  · simp [instC, instV] at h
  · simp [instC, instV, ownerC] at h

/-- The holders of the two offices are not under common control under `instC` (the other way round). -/
theorem not_sameC_10 : ¬ instC.toControl.Same (instC.holder 1) (instC.holder 0) := fun h => by
  rcases h with h | h
  · simp [instC, instV] at h
  · simp [instC, instV, ownerC] at h

/-- **P3's premise with common control under `instC`** (`Checks.CheckPremiseC`), as `V3.checkPremiseC`. -/
theorem checkPremiseC : Checks.CheckPremiseC contractV instC.holder instC.toControl where
  holder_actor _ := rfl
  office l _ o hn := by
    fin_cases o
    · have hl : l.check = false := by
        cases h : l.check
        · rfl
        · exact absurd ⟨1, not_sameC_10, Or.inl ⟨rfl, rfl, h⟩⟩ hn
      exact ⟨_, Set.mem_univ _, remedyV l hl, rfl, Or.inl ⟨rfl, rfl, rfl⟩, worth l hl, progressive l hl⟩
    · exact absurd ⟨0, not_sameC_01, Or.inr ⟨rfl, rfl⟩⟩ hn
  act l _ a _ hn := by
    have hl : l.check = false := by
      cases h : l.check
      · rfl
      · exact absurd ⟨0, 1, not_sameC_01, by simp [h], by simp [h]⟩ hn
    exact ⟨_, Set.mem_univ _, remedyV l hl, by simp, by simp, worth l hl, progressive l hl⟩

/-- **Every premise of version 3 under `instC`**, at the justified law. -/
theorem premisesV3C : Derived.PremisesV3 contractV instC lStar :=
  { V3.premisesV3 with checks := checkPremiseC }

/-- **P3 keeps its bite under `instC`**: the law without the check is not checked with common control. -/
theorem checks_biteC : ∃ l' ∈ contractV.feasible, ¬ contractV.CheckedC instC.holder instC.toControl l' := by
  refine ⟨lNoCheck, Set.mem_univ _, fun hc => ?_⟩
  obtain ⟨o', -, h1 | h1⟩ := hc.1 0
  · exact absurd h1.2.2 (by decide)
  · exact absurd h1.2 (by decide)

/-- **The justified law is admitted by the order with the three priority rules under `instC`** (as `V5.star_mem_orderL`). -/
theorem star_mem_orderLC : lStar ∈ contractV.OrderL instC 2 rulesV5 := by
  have hP := Derived.justified_principlesV3 instC justified_star premisesV3C
  exact Contract.mem_stepFloor (Contract.justifiedRules_of_justified justified_star star_meets_rules5)
    hP.protection_from_suffering (Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl)
    hP.checks_and_balances hP.equal_rights floor_star

/-- Every law the order with the three rules admits under `instC` meets all three. -/
theorem orderL_meetsC {l : LawV} (hl : l ∈ contractV.OrderL instC 2 rulesV5) : ∀ R ∈ rulesV5, l ∈ R :=
  Contract.orderL_mem_rules hl ⟨lStar, Set.mem_univ _, star_meets_rules5⟩

/-- **The three priority rules bind under `instC`**: every admitted law meets the paternalism rules, permits no torture and
lets no innocent be sacrificed (the bad laws of `V5.paternalism_bites`, `torture_bites`, `sacrifice_bites` are
feasible). -/
theorem orderLC_binds {l : LawV} (hl : l ∈ contractV.OrderL instC 2 rulesV5) :
    l ∈ contractV.PaternalismRules instC.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧ ¬ permitsV l ∧
      ¬ killsV l :=
  ⟨orderL_meetsC hl (contractV.PaternalismRules instV.toLiberties (fun _ _ _ => False) (fun _ _ _ => False))
      (by simp [rulesV5, Contract.TRules]),
    orderL_meetsC hl (Contract.TortureRule contractV permitsV) (by simp [rulesV5, Contract.TRules]),
    orderL_meetsC hl (Contract.SacrificeRule contractV killsV) (by simp [rulesV5, Contract.TRules])⟩

/-- **The justified law is admitted by the order with further rules under `instC`** (as `V6.star_mem_orderR`). -/
theorem star_mem_orderRC :
    lStar ∈ contractV.OrderR instC 2 (fun _ _ _ => False) (fun _ _ _ => False) furtherV := by
  have hP := Derived.justified_principlesV3 instC justified_star premisesV3C
  have hmem : lStar ∈ contractV.PaternalismRules instC.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∩
      furtherV :=
    ⟨Contract.mem_paternalismRules_of_free instC.toLiberties fun _ _ => Or.inl rfl,
      by show ¬ permitsV lStar; simp [permitsV, lStar], by show ¬ killsV lStar; simp [killsV, lStar]⟩
  exact Contract.mem_stepFloor
    ⟨fun _ => Contract.justifiedWithin_of_justified justified_star hmem,
      fun h => absurd ⟨lStar, hmem, Set.mem_univ _⟩ h⟩
    hP.protection_from_suffering (Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl)
    hP.checks_and_balances hP.equal_rights floor_star

/-- **No derogation under `instC`**: every law the order with further rules admits meets them. -/
theorem orderR_meetsC {l : LawV}
    (hl : l ∈ contractV.OrderR instC 2 (fun _ _ _ => False) (fun _ _ _ => False) furtherV) : l ∈ furtherV :=
  Contract.orderR_no_derogation hl
    ⟨lStar, ⟨Contract.mem_paternalismRules_of_free instC.toLiberties fun _ _ => Or.inl rfl,
      by show ¬ permitsV lStar; simp [permitsV, lStar], by show ¬ killsV lStar; simp [killsV, lStar]⟩,
      Set.mem_univ _⟩

/-! ### Premise NC non-vacuously: a candidate uncreated under the justified law, created below the level by overuse

Premise NC (`Population.NeverCreated C z`) asks only that a being a law does not create has the level `z` in every
state. Read the dolphin of generation 2 as a candidate whose existence depends on the law: under a sustaining law it
is not created, and counts at the level `3` (exactly its welfare there); under a law that overuses Earth's environment
it is created, at 1. Then NC holds with a candidate never created under the justified law, and the veil's
critical-level rule (`Population.creation_below_rejected`) rejects the overusing law for creating it below the
level. This is a reading of the joint model's data: `Contract` has no existence field (law-dependent existence
is not part of `Contract`), so "not created" is a reading of
welfare at the level. -/

/-- **Premise NC in the joint model, with a candidate never created.** -/
def ncV : Population.NeverCreated contractV 3 where
  created l b := ¬ (l.sustain = true ∧ b = (2, true))
  absent l s b h := by
    obtain ⟨hs, rfl⟩ := not_not.1 h
    obtain ⟨r, m, k, v, y, e⟩ := l
    simp only at hs
    subst hs
    show welfareV _ s (2, true) = 3
    simp [welfareV, sufV, harmV, envV, useV]

/-- Under the justified law the dolphin of generation 2 is not created; under the overusing law it is. -/
theorem ncV_real : ¬ ncV.created lStar (2, true) ∧ ncV.created lDeplete (2, true) :=
  ⟨by simp [ncV, lStar], by simp [ncV, lDeplete, lStar]⟩

/-- Under the overusing law the dolphin of generation 2 is created at 1, below the level 3, in every state. -/
theorem deplete_dolphin (s : Fin 3) : contractV.welfare lDeplete s (2, true) = 1 := by
  show welfareV _ s (2, true) = 1
  norm_num [welfareV, sufV, harmV, envV, useV, lDeplete, lStar]

/-- **NC at work in the joint model**: the overusing law creates the dolphin of generation 2 below the level, the
justified law does not create it and leaves nobody worse off, so the justified law is superior and the overusing law
not justified (`Population.creation_below_rejected`; every chooser weakly, the utilitarian strictly). -/
theorem nc_rejects : contractV.Superior lStar lDeplete ∧ ¬ contractV.Justified lDeplete :=
  Population.creation_below_rejected ncV (Set.mem_univ _) ncV_real.1
    (fun s => by rw [deplete_dolphin]; norm_num) ⟨0, by rw [deplete_dolphin]; norm_num⟩
    (fun s c _ => le_star rfl s c)

/-! ### Premise R: why the joint world admits only the identity recount of itself

A recount (`Population.Recount`) relates two societies with the same lineages and standings but different copy counts.
The joint world has individuals and dolphins only, and W7 (`World.lineage_single`) forbids copying either: every
lineage of the joint world has exactly one copy (`copies_one`). So any recount between the joint contract and itself
keeps every copy count, and a recount that changes copy counts must go to or from a second society with a copied AI
lineage: that is a different world, and its model is `Population.RecountModel.recount` (an AI of two copies against
one), cited in `premisesV8_modules`. Adding an AI lineage with copies to the joint world would change the joint
model of sections 3–8 itself (its beings, chances and states), which every earlier witness rests on. -/

/-- **Every being of the joint world is an individual or a dolphin.** -/
theorem kind_joint (b : ℕ × Bool) : animalWorld.kind b = .human ∨ animalWorld.kind b = .animal := by
  rcases b with ⟨n, _ | _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Every lineage of the joint world has one copy** (W7: individuals and animals are not copied). -/
theorem copies_one (b : ℕ × Bool) : copies (W := animalWorld) b = 1 := by
  unfold copies
  have h : (animalWorld.finite_lineage (animalWorld.lineage b)).toFinset = {b} := by
    ext x
    rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun hx => animalWorld.lineage_single x b hx (kind_joint x), fun hx => by subst hx; exact rfl⟩
  rw [h, Finset.card_singleton]

/-- **So every recount of the joint contract into itself keeps every copy count.** -/
theorem recount_self_copies (_ : Population.Recount contractV contractV) (b b' : ℕ × Bool) :
    copies (W := animalWorld) b = copies (W := animalWorld) b' := by
  rw [copies_one, copies_one]

end V8

/-- **Joint consistency of the whole code, version 8.** One model satisfies everything of `premisesV7_consistent`
(the justified law, every premise of `PremisesV3`, G3, an animal, a fund with a victim, the order with the three priority rules
admitting the law and each rule biting, the open world, premise K, P3 and E4 biting, version 6's structures, and version
7's: Unharmed, an allocation and a sorting, a regressive transfer, a guardian check, capture, premise CG, premise R)
with the institutions `V8.instC`, together with version 8's premise shapes, each non-vacuous: a saving, a costlier law
and a law that burns a cost (the right withheld), two different laws that operate as each other (the right withheld,
the liberty curtailed), the justified law superior to both. And now **premise C non-trivially** (two beings of
different lineages under one controller, bad together) and **premise NC non-vacuously** (a candidate not created
under the justified law, created below the level by the overusing law, which the veil therefore rejects). Premise R
holds only as the identity recount of the joint contract, and the last conjunct proves why: every lineage of the joint
world has one copy (W7), so a recount that changes copy counts needs a second world (`premisesV8_modules`). -/
theorem premisesV8_consistent :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law) (F : Fund C) (permits kills : C.Law → Prop)
      (h : W.Being) (hh : W.kind h = .human) (cap : W.Being → ℝ) (w : ℝ → ℝ) (l₀ l₁ : C.Law)
      (d : C.State → W.Being → ℝ) (G : Finset W.Being) (κ : C.State → ℝ) (host b : W.Being)
      (base : C.State → ℝ) (v : C.State → Fin 4 → ℝ) (go₀ : C.State → Fin 4 → Prop) (nv gv cv : W.Being → ℝ),
      C.Justified l ∧ Derived.PremisesV3 C I l ∧ BadMinority C ∧ (∃ a, W.kind a = .animal) ∧ F.victims.Nonempty ∧
      l ∈ C.OrderL I 2 (C.TRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits kills) ∧
      (∃ l' ∈ C.feasible, l' ∉ C.PaternalismRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False)) ∧
      (∃ l' ∈ C.feasible, permits l') ∧ (∃ l' ∈ C.feasible, kills l') ∧
      (∀ l' ∈ C.OrderL I 2 (C.TRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits kills),
        l' ∈ C.PaternalismRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧ ¬ permits l' ∧
          ¬ kills l') ∧
      (OpenVeil.ofContract C hh).Justified l ∧ ByCapacity C cap w ∧
      (∃ l' ∈ C.feasible, ¬ C.CheckedC I.holder I.toControl l') ∧
      (∃ l' ∈ C.feasible, ¬ C.ProtectsEnvForGood l') ∧
      Contract.Spares C l₀ l d ∧ ¬ C.Justified l₀ ∧ Contract.SocialCost C G l₀ l κ 1 0 ∧ Contract.Waste C G l₀ l ∧
      Contract.Tenancy C l₀ l host b ∧ Contract.Continues C ∧ Contract.BadTogether C h h ∧
      l ∈ C.OrderR I 2 (fun _ _ _ => False) (fun _ _ _ => False) (C.TortureRule permits ∩ C.SacrificeRule kills) ∧
      (∀ l' ∈ C.OrderR I 2 (fun _ _ _ => False) (fun _ _ _ => False) (C.TortureRule permits ∩ C.SacrificeRule kills),
        ¬ permits l' ∧ ¬ kills l') ∧
      -- version 7
      Contract.Unharmed C l₀ l b ∧ C.ParetoBetter l l₀ ∧
      Contract.Alloc C G l₀ Finset.univ base v go₀ ∧ Contract.Alloc C G l Finset.univ base v (fun s i => 0 < v s i) ∧
      Contract.Sorting v (fun s i => 0 < v s i) ∧
      (∃ s, ∃ i ∈ (Finset.univ : Finset (Fin 4)), (go₀ s i ∧ ¬ 0 < v s i ∧ v s i < 0) ∨
        (0 < v s i ∧ ¬ go₀ s i ∧ 0 < v s i)) ∧
      Contract.RegressiveTransfer C G l₀ l 2 ∧
      Contract.GuardianCheck C host b l₀ l ∧ ¬ Contract.GuardianCheck C h host l₁ l ∧
      Contract.Captured C h l l₁ nv gv cv ∧ cv host < gv host ∧
      Contract.CopiesShareGen W ∧
      -- version 8: the premise shapes
      Contract.Saving C l₀ l b (fun _ => 1) ∧ Contract.Costlier C G l₀ l (fun _ => 1) ∧
      Contract.Burns C G l₀ l (fun _ => 1) ∧
      (∃ l₂ : C.Law, Contract.OperatesAs C l₀ l₂ ∧ l₀ ≠ l₂ ∧ C.Superior l l₂) ∧
      -- premise C, non-trivially
      Corporations.ControlTogether C I.toControl ∧
      (∃ a a' : W.Being, I.toControl.Same a a' ∧ W.lineage a ≠ W.lineage a') ∧
      -- premise NC, non-vacuously, and at work
      (∃ (N : Population.NeverCreated C 3) (lD : C.Law) (c : W.Being), ¬ N.created l c ∧ N.created lD c ∧
        (∀ s, C.welfare lD s c < 3) ∧ C.Superior l lD ∧ ¬ C.Justified lD) ∧
      -- premise R: the identity recount, and why no other within the joint world
      Nonempty (Population.Recount C C) ∧ (∀ a : W.Being, copies a = 1) :=
  ⟨_, V3.contractV, V8.instC, V3.lStar, V4.fund, V4.permitsV, V5.killsV, (0, false), V5.kind_zero, V5.capV,
    fun x => (1 + x) / 3, V6.lNoRight, V3.lNoCheck, _, _, _, (1, false), (0, false), _, _, _, _, _, _,
    V3.justified_star, V8.premisesV3C, V3.badMinority, ⟨(0, true), rfl⟩, V4.fund_victims,
    V8.star_mem_orderLC, ⟨V3.lBad, Set.mem_univ _, V5.paternalism_bites.1⟩, V5.torture_bites.1, V5.sacrifice_bites.1,
    fun _ hl' => V8.orderLC_binds hl',
    V5.openWorld.1, V5.byCapacity, V8.checks_biteC, V3.environment_bite,
    V6.spares, V6.noRight_not_justified, V6.socialCost, V6.waste, V6.tenancy, V6.continues, V6.badTogether,
    V8.star_mem_orderRC, fun _ hl' => V8.orderR_meetsC hl',
    V7.unharmed, V7.paretoBetter_one, V7.alloc V6.lNoRight, V7.alloc_star, V7.sorting, V7.errs, V7.regressive,
    V7.guardianCheck, V7.not_guardianCheck, V7.captured, V7.captured_real, V7.copiesShareGen,
    V8.saving, V8.costlier, V8.burns, ⟨V8.lNoLiberty, V8.operatesAs.1, V8.operatesAs.2, V8.superior_noLiberty⟩,
    V8.controlTogetherC, ⟨(0, false), (3, false), V8.sameC_real.1, V8.sameC_real.2.2⟩,
    ⟨V8.ncV, V3.lDeplete, (2, true), V8.ncV_real.1, V8.ncV_real.2, fun s => by rw [V8.deplete_dolphin]; norm_num,
      V8.nc_rejects.1, V8.nc_rejects.2⟩,
    ⟨V7.recount⟩, V8.copies_one⟩

/-- **Version 8's premises that are not statements about the joint contract, or that only a module's model
carries, are consistent in module models** (each with G3 where it is a contract). The exit premise (`Contract.ExitCap`,
version 8, read for associations: `Associations.Models.cX_exitCap`, `cX_results`; the joint model has no law that caps a
loss at an exit cost); Lex.Profession's `FutureHarm` and `OwnerLiability` (`Models.futureHarm_model`,
`Models.ownership_model`); Lex.Remedies' `Burdens` (`M.bond_superior`); a law that burns a cost with the transfers
premise (`SecuritiesII.Models.burns_consistent`: the joint model has no transfers premise for its group);
Lex.FederalCourts §§ 3–4, the rate hypotheses of its court theorems jointly under G3 in `ThreeActors.Courts3`'s court
model (`FederalCourts.Models.consistent`: the reform superior by each of `reference_superior`, `audit_superior`,
`collateral_superior`, `abstract_review_superior`, and the law without it not justified), and its split model where the
choosers split (`Models.split_needs_unable`: reassignment holds, the smaller level is not capable, premise U fails, a
conflict rule operates as the hand-over, and the law keeping the task is justified); Lex.TaxFinance's clean premises
NORMAL (state prices summing to the discount factor, `Models.q_normal`), FAIR (assets priced at their state-price
value, `Models.stock_fair`) and SCALABILITY (any tax rate `τ ≠ 1` is undone by scaling the position,
`TaxFinance.domar_musgrave`). Version 7's module models (`premisesV7_modules`: CC, INSURANCE, H, a guardian check with
bite, `Regulation`, `SureLoss`, a regressive transfer with a gainer, capture with the choosers split, a recount that
changes copy counts, NC in Population's own model) still stand. -/
theorem premisesV8_modules :
    -- the exit premise
    (∃ (W : World) (C : Contract W) (lN lE : C.Law) (R : Finset W.Being) (e : ℝ)
      (base loss : C.State → W.Being → ℝ),
      Contract.ExitCap C lN lE R e base loss ∧ ¬ C.Justified lN ∧ C.Justified lE ∧ BadMinority C) ∧
    -- FutureHarm
    (∃ (W : World) (C : Contract W) (c v : W.Being) (lA lE : C.Law),
      Profession.FutureHarm C c v lA lE ∧ ¬ C.Justified lA ∧ C.Justified lE ∧ BadMinority C) ∧
    -- OwnerLiability
    (∃ (W : World) (C : Contract W) (cl : W.Being) (lB lO : C.Law),
      Profession.OwnerLiability C cl lB lO ∧ ¬ C.Justified lB ∧ C.Justified lO ∧ BadMinority C) ∧
    -- Burdens
    (∃ (W : World) (C : Contract W) (l l' : C.Law),
      Remedies.Burdens C l l' ∧ C.Justified l ∧ ¬ C.Justified l' ∧ BadMinority C) ∧
    -- a law that burns a cost, with transfers
    (∃ (W : World) (C : Contract W) (G : Finset W.Being) (lX lE : C.Law) (L : C.State → ℝ),
      Contract.Burns C G lX lE L ∧ Contract.Transfers C G ∧ ¬ C.Justified lX ∧ BadMinority C) ∧
    -- FederalCourts §§ 3–4: the rate hypotheses jointly, under G3
    (∃ (W : World) (C : Contract W) (l₀ l₁ : C.Law), C.Superior l₁ l₀ ∧ ¬ C.Justified l₀ ∧ BadMinority C) ∧
    -- FederalCourts' split model, the choosers split
    type_of% @FederalCourts.Models.split_needs_unable ∧
    -- NORMAL, FAIR, SCALABILITY
    (∑ s, TaxFinance.Models.q s * 2 = 1) ∧ TaxFinance.valueOf TaxFinance.Models.q TaxFinance.Models.stock = 1 ∧
    (∀ τ : ℝ, τ ≠ 1 → ∀ (a : ℝ) (e : Unit → ℝ) (s : Unit),
      (1 - τ) * (a / (1 - τ) * e s) = a * e s) :=
  ⟨⟨_, Associations.Models.cX (1 / 2), _, _, _, _, _, _, Associations.Models.cX_exitCap (1 / 2),
      Associations.Models.cX_results⟩,
    ⟨_, Profession.Models.cFH, _, _, _, _, Profession.Models.futureHarm_model⟩,
    ⟨_, Profession.Models.cOW, _, _, _, Profession.Models.ownership_model⟩,
    ⟨_, Remedies.M.bond, _, _, Remedies.M.bond_superior.2.1, Remedies.M.bond_superior.2.2.2.1,
      Remedies.M.bond_superior.2.2.2.2, Remedies.M.bond_superior.1⟩,
    ⟨_, _, _, _, _, _, SecuritiesII.Models.burns_consistent⟩,
    ⟨_, ThreeActors.Courts3.CD (1 / 8) (by norm_num) Set.univ, 0, 1, FederalCourts.Models.consistent.1,
      FederalCourts.Models.consistent.2.2.2.2, (ThreeActors.Courts3.models_badMinority _ _).1⟩,
    FederalCourts.Models.split_needs_unable,
    TaxFinance.Models.q_normal, TaxFinance.Models.stock_fair.1,
    fun _ hτ a e s => (TaxFinance.domar_musgrave hτ a e s).1⟩

end Lex.Joint
