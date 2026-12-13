/-
Lex.HumansOnly: the Codex restricted to humans is consistent and not vacuous; without animals standing drops out of
every verdict; premise AW, animal protection through human concern.

The social contract of this edition is among humans only: every being with a human part counts as human (an
individual, a merged human–AI being, and the copies or uploads of a human or merged mind, one standing per lineage).
AIs without a human part and animals hold no standing; animals are protected through the humans' own concern for them.
The core's joint models (`Lex.Joint`) contain a dolphin, and in section 1 an AI, as beings with standing. This module
supplies what Constitution Articles 5, 7(4) and 28(2) mark as not yet derived.

1. **Joint consistency among humans** (`humansOnly_consistent`). One world, contract, institutions and law satisfying
   the conjunction of `Joint.premisesV8_consistent`, without its conjunct that some being is an animal, in a world
   whose every being is an individual or a merged being, with a merged lineage of two copies. The world
   (`humanWorld`) is the joint world with each generation's dolphin read as a merged being; the merged beings of
   generations `2k` and `2k + 1` are the two copies of one lineage, so that each lineage, as each individual, has
   standing 2/3 (persons equal, as the core requires; the chances are the joint model's, so every verdict of the joint
   model carries over). Like the dolphins they replace, the merged beings are neither actors nor parties: that is a
   feature of the model, which keeps the joint model's states and badness, not of the premises. Premise NC's
   candidate is now a child, the individual of generation 2, uncreated under the justified law. What changes: the
   merged copies sit in different generations, so premise CG fails in this world (`not_copiesShareGen`), and with it
   the joint model's identity recount (premise R presupposes CG). With the joint model's chances this is forced: a
   merged being of chance 1/3 needs a second copy of chance 1/3 to reach the individuals' standing 2/3, and every
   other being of chance 1/3 lies in another generation. Premises CG and R are shown among humans in a second model
   (`humansOnly_recount`): a merged being copied twice within one generation, recounted against a single copy.

2. **Without animals standing drops out** (`standing_eq_of_noAnimals`, `value_eq_plain`, `value_eq_average`,
   `prefers_iff_plain`, `superior_iff_plain`, `justified_reweigh_iff`). In a world with no animal every lineage has the
   same standing, so under CG the veil's value is that standing times the plain value: the sum over states of the
   unweighted sum, over lineages, of the mean over each lineage's copies; equivalently the horizon's total weight
   times the plain average over lineages. Every verdict of the veil is the plain value's, and no weighting of standing
   within the core's axioms changes any verdict. (Step 1, protection from suffering, is blind to standing in every
   world already: `Contract.protectsExAnte_reweigh`.)

3. **Premise AW** (`AnimalConcern` and its theorems, `ConcernModel.justified_iff`, `ConcernModel.split`). A protection
   law that costs each human some goods and relieves each human's concern about animals' treatment is superior where
   the concern relieved is at least the cost for everyone and more for someone, and rejected in the opposite case
   (every chooser). In a model of three individuals and no animal being, protection is justified exactly when the
   concern is at least the cost. Where concern is uneven the choosers split, and both levels are justified. Protection
   is set by human concern, not by animal standing.

Every theorem holds for every chooser (every increasing concave φ). The tactic `xfer` (section Transfer) is a
proof-search helper that carries a fact about the joint contract to the humans-only contract field by field, where the
two statements differ only in the world; it adds no axiom.
-/
import Lex.Joint

open Finset Filter

namespace Lex.HumansOnly

open Joint Joint.V3 Joint.V4 Joint.V5 Joint.V6 Joint.V7 Joint.V8
open Environment (animalWorld kindA chanceA)

/-- The kinds of the humans-only world: the being `(n, false)` of generation `n` is an individual, `(n, true)` a
merged being. -/
def kindH : ℕ × Bool → Kind
  | (_, false) => .human
  | (_, true) => .merged

/-- The lineages of the humans-only world: every individual is its own lineage; the merged beings of generations `2k`
and `2k + 1` are the two copies of lineage `(k, true)`. -/
def lineageH (b : ℕ × Bool) : ℕ × Bool := if b.2 then (b.1 / 2, true) else b

/-- The copies of a lineage lie in finitely many generations. -/
theorem lineageH_mem {L b : ℕ × Bool} (h : lineageH b = L) : b.1 ≤ 2 * L.1 + 1 := by
  rcases L with ⟨m, c⟩
  rcases b with ⟨n, _ | _⟩ <;> simp [lineageH] at h ⊢ <;> omega

/-- **The humans-only world.** The joint world (`Environment.animalWorld`) with each generation's dolphin read as a
merged being, the merged beings of two successive generations forming one lineage of two copies. Everyone is on
Earth, in a body, and sentient; the individuals are the parties and the actors. -/
abbrev humanWorld : World where
  Being := ℕ × Bool
  Entity := Unit
  kind := kindH
  substrate _ := .body
  place _ := .earth
  gen b := b.1
  sentient _ := True
  party b := b.2 = false
  actor b := b.2 = false
  members _ := {(0, false)}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := ℕ × Bool
  lineage := lineageH
  lives b := by rcases b with ⟨n, _ | _⟩ <;> trivial
  entity_backed _ := ⟨(0, false), Set.mem_singleton _⟩
  animal_sentient _ _ := trivial
  animal_not_party b h := by rcases b with ⟨n, _ | _⟩ <;> simp [kindH] at h
  earth_now _ _ := rfl
  finite_upto T := ((Set.finite_le_nat T).prod Set.finite_univ).subset fun _ hb =>
    Set.mem_prod.2 ⟨hb, Set.mem_univ _⟩
  lineage_kind b b' h := by
    rcases b with ⟨n, _ | _⟩ <;> rcases b' with ⟨n', _ | _⟩ <;> simp_all [lineageH, kindH]
  finite_lineage L := ((Set.finite_le_nat (2 * L.1 + 1)).prod Set.finite_univ).subset fun _ hb =>
    Set.mem_prod.2 ⟨lineageH_mem hb, Set.mem_univ _⟩
  lineage_single b b' h hk := by
    rcases b with ⟨n, _ | _⟩ <;> rcases b' with ⟨n', _ | _⟩ <;> simp_all [lineageH, kindH]

/-- A merged lineage has two copies. -/
theorem copiesOf_true (m : ℕ) :
    (humanWorld.finite_lineage (m, true)).toFinset = {(2 * m, true), (2 * m + 1, true)} := by
  ext ⟨n, c⟩
  rw [Set.Finite.mem_toFinset]
  cases c <;> simp [lineageH]
  omega

/-- An individual is a lineage of one. -/
theorem copiesOf_false (m : ℕ) : (humanWorld.finite_lineage (m, false)).toFinset = {(m, false)} := by
  ext ⟨n, c⟩
  rw [Set.Finite.mem_toFinset]
  cases c <;> simp [lineageH]

/-- **The humans-only joint contract.** The joint contract (`Joint.V3.contractV`) over the humans-only world: the
same laws, states, chances and outcomes; every lineage has standing 2/3 (an individual's chance, or two merged copies
of chance 1/3 each). -/
noncomputable abbrev contractH : Contract humanWorld :=
  { contractV with
    standing := fun _ => 2 / 3
    standing_split := fun L => by
      rcases L with ⟨m, _ | _⟩
      · rw [copiesOf_false, Finset.sum_singleton]; rfl
      · rw [copiesOf_true, Finset.sum_pair (by simp)]
        norm_num [chanceA]
    copies_equal := fun b b' h => by
      show chanceA b = chanceA b'
      rcases b with ⟨n, _ | _⟩ <;> rcases b' with ⟨n', _ | _⟩ <;> simp_all [lineageH, chanceA]
    persons_equal := fun _ _ _ _ => rfl
    animal_lower := fun b _ hb _ => by rcases b with ⟨n, _ | _⟩ <;> simp [kindH] at hb }


section Transfer
open Lean Meta Elab Tactic

/-- Proves a goal from a fact about the joint contract by transferring it field by field: where the two statements are
definitionally equal the fact closes the goal; where the goal is a structure whose instances differ only in the world,
each field is proved from the corresponding projection of the fact. (A proof-search helper; it adds no axiom.) -/
def xferGo : ℕ → Expr → MVarId → MetaM Unit
  | 0, _, g => throwError "xfer: depth exhausted at {g}"
  | n + 1, src, g => g.withContext do
    let gt ← g.getType
    let st ← inferType src
    if ← isDefEq gt st then
      g.assign src
      return
    let ty ← whnf gt
    let sty ← whnf st
    if ty.isForall then
      let (x, g') ← g.intro1
      g'.withContext do xferGo n (mkApp src (mkFVar x)) g'
      return
    if ty.isAppOfArity ``Or 2 && sty.isAppOfArity ``Or 2 then
      let side (A A' : Expr) : MetaM Expr := withLocalDeclD `a A fun a => do
        let m ← mkFreshExprSyntheticOpaqueMVar A'
        xferGo n a m.mvarId!
        mkLambdaFVars #[a] (← instantiateMVars m)
      let ha ← side sty.appFn!.appArg! ty.appFn!.appArg!
      let hb ← side sty.appArg! ty.appArg!
      g.assign (← mkAppM ``Or.imp #[ha, hb, src])
      return
    if ty.isAppOfArity ``Exists 2 && sty.isAppOfArity ``Exists 2 then
      let α := sty.appFn!.appArg!
      let p := sty.appArg!
      let q := ty.appArg!
      let h ← withLocalDeclD `x α fun x => do
        let px ← whnfCore (mkApp p x)
        let qx ← whnfCore (mkApp q x)
        withLocalDeclD `hx px fun hx => do
          let m ← mkFreshExprSyntheticOpaqueMVar qx
          xferGo n hx m.mvarId!
          mkLambdaFVars #[x, hx] (← instantiateMVars m)
      g.assign (← mkAppM ``Exists.imp #[h, src])
      return
    let .const S us := ty.getAppFn | throwError "xfer: cannot transfer {ty}"
    let env ← getEnv
    let some _ := getStructureInfo? env S | throwError "xfer: not a structure {S}"
    let ctor := getStructureCtor env S
    let fields := getStructureFields env S
    let c := mkAppN (mkConst ctor.name us) (ty.getAppArgs.extract 0 ctor.numParams)
    let (ms, _, r) ← forallMetaTelescopeReducing (← inferType c)
    unless ← isDefEq r ty do throwError "xfer: constructor mismatch"
    for i in [0:fields.size] do
      let m := ms[i]!.mvarId!
      unless ← m.isAssigned do
        xferGo n (← mkProjection src fields[i]!) m
    g.assign (mkAppN c ms)

/-- `xfer t`: prove the goal from `t`, a fact about the joint contract, field by field (`xferGo`). -/
elab "xfer " t:term : tactic => do
  let g ← getMainGoal
  let src ← instantiateMVars (← Term.elabTerm t none)
  xferGo 24 src g
  replaceMainGoal []

end Transfer

/-- The institutions of the humans-only model: those of the joint model with one common controller
(`Joint.V8.instC`). -/
noncomputable def instH : Institutions contractH :=
  { instC with isLift := ⟨instC.isLift.1, instC.isLift.2⟩ }

/-! ### Facts about the humans-only joint model -/

/-- **Every being of the humans-only world has a human part**: it is an individual or a merged being. -/
theorem kind_humanWorld (b : ℕ × Bool) : humanWorld.kind b = .human ∨ humanWorld.kind b = .merged := by
  rcases b with ⟨n, _ | _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Every merged lineage has two copies.** -/
theorem copies_merged (m : ℕ) : copies (W := humanWorld) (2 * m, true) = 2 := by
  unfold copies
  have e : (humanWorld.finite_lineage (humanWorld.lineage (2 * m, true))).toFinset =
      {(2 * m, true), (2 * m + 1, true)} := by
    ext ⟨n, c⟩
    rw [Set.Finite.mem_toFinset]
    cases c <;> simp [lineageH]
    omega
  rw [e, Finset.card_pair (by simp)]

/-- **Premise CG fails in the humans-only joint world**: the two copies of a merged lineage are of successive
generations. -/
theorem not_copiesShareGen : ¬ Contract.CopiesShareGen humanWorld := fun h => by
  have := h (0, true) (1, true) (by simp [lineageH])
  simp at this

/-- The joint model's check (`Joint.V3.remedyV`), read in the humans-only contract. -/
noncomputable def remedyH (l : LawV) (hl : l.check = false) :
    Checks.Remedy contractH instH.holder l {l with check := true} :=
  { remedyV l hl with }

/-- The check is worth its cost. -/
theorem worthH (l : LawV) (hl : l.check = false) : (remedyH l hl).Worth := by xfer worth l hl

/-- The check is progressive. -/
theorem progressiveH (l : LawV) (hl : l.check = false) : (remedyH l hl).Progressive := by
  xfer progressive l hl

/-- The holders of the two offices are not under common control. -/
theorem not_sameH_01 : ¬ instH.toControl.Same (instH.holder 0) (instH.holder 1) := fun h => by
  rcases h with h | h
  · simp [instH, instC, instV, lineageH] at h
  · simp [instH, instC, instV, ownerC] at h

/-- The holders of the two offices are not under common control (the other way round). -/
theorem not_sameH_10 : ¬ instH.toControl.Same (instH.holder 1) (instH.holder 0) := fun h => by
  rcases h with h | h
  · simp [instH, instC, instV, lineageH] at h
  · simp [instH, instC, instV, ownerC] at h

/-- **P3's premise with common control** in the humans-only model. -/
theorem checkPremiseH : Checks.CheckPremiseC contractH instH.holder instH.toControl where
  holder_actor _ := rfl
  office l _ o hn := by
    fin_cases o
    · have hl : l.check = false := by
        cases h : l.check
        · rfl
        · exact absurd ⟨1, not_sameH_10, Or.inl ⟨rfl, rfl, h⟩⟩ hn
      exact ⟨_, Set.mem_univ _, remedyH l hl, rfl, Or.inl ⟨rfl, rfl, rfl⟩, worthH l hl, progressiveH l hl⟩
    · exact absurd ⟨0, not_sameH_01, Or.inr ⟨rfl, rfl⟩⟩ hn
  act l _ a _ hn := by
    have hl : l.check = false := by
      cases h : l.check
      · rfl
      · exact absurd ⟨0, 1, not_sameH_01, by simp [h], by simp [h]⟩ hn
    exact ⟨_, Set.mem_univ _, remedyH l hl, by simp [remedyH, remedyV], by simp [remedyH, remedyV], worthH l hl,
      progressiveH l hl⟩

/-- **Every premise of core v3** in the humans-only model, at the justified law. -/
theorem premisesV3H : Derived.PremisesV3 contractH instH lStar where
  equal_rights := by xfer V3.premisesV3.equal_rights
  measures_matter := by xfer V3.premisesV3.measures_matter
  checks := checkPremiseH
  reassign := by xfer V3.premisesV3.reassign
  devolution := by xfer V3.premisesV3.devolution
  unable := by xfer V3.premisesV3.unable
  triage := by xfer V3.premisesV3.triage
  sovereign := by xfer V3.premisesV3.sovereign
  one_earth := by xfer V3.premisesV3.one_earth
  environment := by
    obtain ⟨e0, t, a, c, ρ, hP, hM, lS, hSf, hS⟩ := V3.premisesV3.environment
    exact ⟨e0, t, a, c, ρ, by xfer hP, by xfer hM, lS, hSf, hS⟩

/-- **P3 keeps its bite**: the law without the check is not checked with common control. -/
theorem checks_biteH : ∃ l' ∈ contractH.feasible, ¬ contractH.CheckedC instH.holder instH.toControl l' := by
  refine ⟨lNoCheck, Set.mem_univ _, fun hc => ?_⟩
  obtain ⟨o', -, h1 | h1⟩ := hc.1 0
  · exact absurd h1.2.2 (by decide)
  · exact absurd h1.2 (by decide)

/-- The author's three priority rules in the humans-only model. -/
noncomputable abbrev rulesH : List (Set LawV) :=
  contractH.TRules instH.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permitsV killsV

/-- The justified law meets all three rules. -/
theorem star_meets_rulesH : ∀ R ∈ rulesH, lStar ∈ R := by
  intro R hR
  simp only [rulesH, Contract.TRules, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact Contract.mem_paternalismRules_of_free instH.toLiberties fun _ _ => Or.inl rfl
  · show ¬ permitsV lStar
    simp [permitsV, lStar]
  · show ¬ killsV lStar
    simp [killsV, lStar]

/-- **The justified law is justified in the humans-only contract.** -/
theorem justified_starH : contractH.Justified lStar := justified_star

/-- The justified law meets the floor 2. -/
theorem floor_starH : contractH.Floor 2 lStar := floor_star

/-- **The order of decision with the three rules admits the justified law.** -/
theorem star_mem_orderLH : lStar ∈ contractH.OrderL instH 2 rulesH := by
  have hP := Derived.justified_principlesV3 instH justified_starH premisesV3H
  exact Contract.mem_stepFloor (Contract.justifiedRules_of_justified justified_starH star_meets_rulesH)
    hP.protection_from_suffering (Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl)
    hP.checks_and_balances hP.equal_rights floor_starH

/-- Every law the order admits meets the three rules. -/
theorem orderL_meetsH {l : LawV} (hl : l ∈ contractH.OrderL instH 2 rulesH) : ∀ R ∈ rulesH, l ∈ R :=
  Contract.orderL_mem_rules hl ⟨lStar, Set.mem_univ _, star_meets_rulesH⟩

/-- **The three rules bind**: every admitted law meets the paternalism rules, permits no torture and sacrifices no
innocent. -/
theorem orderLH_binds {l : LawV} (hl : l ∈ contractH.OrderL instH 2 rulesH) :
    l ∈ contractH.PaternalismRules instH.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧ ¬ permitsV l ∧
      ¬ killsV l :=
  ⟨orderL_meetsH hl (contractH.PaternalismRules instH.toLiberties (fun _ _ _ => False) (fun _ _ _ => False))
      (by simp [rulesH, Contract.TRules]),
    orderL_meetsH hl (Contract.TortureRule contractH permitsV) (by simp [rulesH, Contract.TRules]),
    orderL_meetsH hl (Contract.SacrificeRule contractH killsV) (by simp [rulesH, Contract.TRules])⟩

/-- The further rules: against torture and against killing an innocent. -/
noncomputable def furtherH : Set LawV := contractH.TortureRule permitsV ∩ contractH.SacrificeRule killsV

/-- **The order with further rules admits the justified law.** -/
theorem star_mem_orderRH :
    lStar ∈ contractH.OrderR instH 2 (fun _ _ _ => False) (fun _ _ _ => False) furtherH := by
  have hP := Derived.justified_principlesV3 instH justified_starH premisesV3H
  have hmem : lStar ∈ contractH.PaternalismRules instH.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∩
      furtherH :=
    ⟨Contract.mem_paternalismRules_of_free instH.toLiberties fun _ _ => Or.inl rfl,
      by show ¬ permitsV lStar; simp [permitsV, lStar], by show ¬ killsV lStar; simp [killsV, lStar]⟩
  exact Contract.mem_stepFloor
    ⟨fun _ => Contract.justifiedWithin_of_justified justified_starH hmem,
      fun h => absurd ⟨lStar, hmem, Set.mem_univ _⟩ h⟩
    hP.protection_from_suffering (Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl)
    hP.checks_and_balances hP.equal_rights floor_starH

/-- No derogation: every law the order with further rules admits meets them. -/
theorem orderR_meetsH {l : LawV}
    (hl : l ∈ contractH.OrderR instH 2 (fun _ _ _ => False) (fun _ _ _ => False) furtherH) : l ∈ furtherH :=
  Contract.orderR_no_derogation hl
    ⟨lStar, ⟨Contract.mem_paternalismRules_of_free instH.toLiberties fun _ _ => Or.inl rfl,
      by show ¬ permitsV lStar; simp [permitsV, lStar], by show ¬ killsV lStar; simp [killsV, lStar]⟩,
      Set.mem_univ _⟩

/-- The joint model's victims' fund, in the humans-only contract. -/
noncomputable def fundH : Fund contractH := { V4.fund with }

/-- **Premise C**: beings under common control are bad together (merged copies are never bad). -/
theorem controlTogetherH : Corporations.ControlTogether contractH instH.toControl := fun s b b' h => by
  rcases h with h | h
  · rcases b with ⟨n, _ | _⟩ <;> rcases b' with ⟨n', _ | _⟩ <;> simp [lineageH] at h
    · rw [h]
    · exact ⟨fun h => absurd h.1 (by simp), fun h => absurd h.1 (by simp)⟩
  · have h' : ownerC (.inl b) = ownerC (.inl b') := h
    exact (bad_ownerC s b).symm.trans (h' ▸ bad_ownerC s b')

/-- Premise C is not trivial: two individuals of different lineages are under one controller. -/
theorem sameH_real : instH.toControl.Same (0, false) (3, false) ∧
    humanWorld.lineage (0, false) ≠ humanWorld.lineage (3, false) :=
  ⟨Or.inr (by simp [instH, instC, ownerC]), by simp [lineageH]⟩

/-- **Premise NC with a child never created**: under a sustaining law the individual of generation 2 is not created
and counts at the level 3. -/
def ncH : Population.NeverCreated contractH 3 where
  created l b := ¬ (l.sustain = true ∧ b = (2, false))
  absent l s b h := by
    obtain ⟨hs, rfl⟩ := not_not.1 h
    obtain ⟨r, m, k, v, y, e⟩ := l
    simp only at hs
    subst hs
    show welfareV _ s (2, false) = 3
    simp [welfareV, sufV, harmV, envV, useV]

/-- The child is not created under the justified law and is created under the overusing law. -/
theorem ncH_real : ¬ ncH.created lStar (2, false) ∧ ncH.created lDeplete (2, false) :=
  ⟨by simp [ncH, lStar], by simp [ncH, lDeplete, lStar]⟩

/-- Under the overusing law the child is created at 1, below the level. -/
theorem deplete_child (s : Fin 3) : contractH.welfare lDeplete s (2, false) = 1 := by
  show welfareV _ s (2, false) = 1
  norm_num [welfareV, sufV, harmV, envV, useV, lDeplete, lStar]

/-- **NC at work**: the justified law is superior to the overusing law, which is not justified. -/
theorem nc_rejectsH : contractH.Superior lStar lDeplete ∧ ¬ contractH.Justified lDeplete :=
  Population.creation_below_rejected ncH (Set.mem_univ _) ncH_real.1
    (fun s => by rw [deplete_child]; norm_num) ⟨0, by rw [deplete_child]; norm_num⟩
    (fun s c _ => le_star rfl s c)

/-- Premise K as a premise: every lineage has the same capacity, and standing is `(1 + 1) / 3`. -/
theorem byCapacityH : ByCapacity contractH (fun _ => 1) (fun x => (1 + x) / 3) :=
  ⟨fun x y h => by linarith, fun _ => by norm_num⟩

/-- **Joint consistency of the Codex among humans** (Constitution Articles 5 and 7). One world, contract, institutions
and law satisfy every conjunct of `Joint.premisesV8_consistent` but the existence of an animal, in a world whose every
being is an individual or a merged being, with a merged lineage of two copies: the justified law; every premise of
`Derived.PremisesV3`; G3; a fund with a victim; the order with the author's three rules admitting the law, each rule biting and
binding; the open world; premise K; P3 and E4 biting; core v6's and v7's premise structures; core v8's premise
shapes; premise C non-trivially; premise NC with a child never created. Premise CG fails in this world, as the last
conjunct says (see the module header); premises CG and R among humans are `humansOnly_recount`. -/
theorem humansOnly_consistent :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law) (F : Fund C) (permits kills : C.Law → Prop)
      (h : W.Being) (hh : W.kind h = .human) (cap : W.Being → ℝ) (w : ℝ → ℝ) (l₀ l₁ : C.Law)
      (d : C.State → W.Being → ℝ) (G : Finset W.Being) (κ : C.State → ℝ) (host b : W.Being)
      (base : C.State → ℝ) (v : C.State → Fin 4 → ℝ) (go₀ : C.State → Fin 4 → Prop) (nv gv cv : W.Being → ℝ),
      -- every being has a human part: an individual or a merged being, and some merged lineage is copied
      (∀ a : W.Being, W.kind a = .human ∨ W.kind a = .merged) ∧
      (∃ a : W.Being, W.kind a = .merged ∧ copies a = 2) ∧
      C.Justified l ∧ Derived.PremisesV3 C I l ∧ BadMinority C ∧ F.victims.Nonempty ∧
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
      Contract.Unharmed C l₀ l b ∧ C.ParetoBetter l l₀ ∧
      Contract.Alloc C G l₀ Finset.univ base v go₀ ∧ Contract.Alloc C G l Finset.univ base v (fun s i => 0 < v s i) ∧
      Contract.Sorting v (fun s i => 0 < v s i) ∧
      (∃ s, ∃ i ∈ (Finset.univ : Finset (Fin 4)), (go₀ s i ∧ ¬ 0 < v s i ∧ v s i < 0) ∨
        (0 < v s i ∧ ¬ go₀ s i ∧ 0 < v s i)) ∧
      Contract.RegressiveTransfer C G l₀ l 2 ∧
      Contract.GuardianCheck C host b l₀ l ∧ ¬ Contract.GuardianCheck C h host l₁ l ∧
      Contract.Captured C h l l₁ nv gv cv ∧ cv host < gv host ∧
      Contract.Saving C l₀ l b (fun _ => 1) ∧ Contract.Costlier C G l₀ l (fun _ => 1) ∧
      Contract.Burns C G l₀ l (fun _ => 1) ∧
      (∃ l₂ : C.Law, Contract.OperatesAs C l₀ l₂ ∧ l₀ ≠ l₂ ∧ C.Superior l l₂) ∧
      Corporations.ControlTogether C I.toControl ∧
      (∃ a a' : W.Being, I.toControl.Same a a' ∧ W.lineage a ≠ W.lineage a') ∧
      (∃ (N : Population.NeverCreated C 3) (lD : C.Law) (c : W.Being), W.kind c = .human ∧ ¬ N.created l c ∧
        N.created lD c ∧ (∀ s, C.welfare lD s c < 3) ∧ C.Superior l lD ∧ ¬ C.Justified lD) ∧
      ¬ Contract.CopiesShareGen W := by
  refine ⟨humanWorld, contractH, instH, lStar, fundH, permitsV, killsV, (0, false), rfl, fun _ => 1,
    fun x => (1 + x) / 3, lNoRight, lNoCheck, fun _ c => if c = (0, false) then 1 else 0, {(0, false)},
    fun s => contractV.welfare lStar s (0, false), (1, false), (0, false), fun _ => -2, fun _ _ => 1,
    fun _ i => provV lNoRight i, fun b => welfareV lStar 0 b, fun b => welfareV lNoCheck 1 b,
    fun b => welfareV lNoCheck 0 b,
    kind_humanWorld, ⟨(0, true), rfl, copies_merged 0⟩, justified_starH, premisesV3H, by xfer badMinority,
    V4.fund_victims, star_mem_orderLH, ⟨lBad, Set.mem_univ _, V5.paternalism_bites.1⟩, V5.torture_bites.1,
    V5.sacrifice_bites.1, fun _ hl' => orderLH_binds hl',
    (OpenVeil.justified_ofContract contractH _ lStar).2 justified_starH, byCapacityH, checks_biteH,
    V3.environment_bite, by xfer V6.spares, V6.noRight_not_justified, by xfer V6.socialCost, by xfer V6.waste,
    by xfer V6.tenancy, V6.continues, V6.badTogether, star_mem_orderRH, fun _ hl' => orderR_meetsH hl',
    V7.unharmed, V7.paretoBetter_one, by xfer V7.alloc lNoRight, by xfer V7.alloc_star, V7.sorting, V7.errs,
    by xfer V7.regressive, by xfer V7.guardianCheck, fun hg => V7.not_guardianCheck (by xfer hg),
    by xfer V7.captured, V7.captured_real, by xfer V8.saving, by xfer V8.costlier, by xfer V8.burns,
    ⟨V8.lNoLiberty, V8.operatesAs.1, V8.operatesAs.2, V8.superior_noLiberty⟩, controlTogetherH,
    ⟨(0, false), (3, false), sameH_real⟩,
    ⟨ncH, lDeplete, (2, false), rfl, ncH_real.1, ncH_real.2, fun s => by rw [deplete_child]; norm_num,
      nc_rejectsH.1, nc_rejectsH.2⟩, not_copiesShareGen⟩


/-! ### Premises CG and R among humans: a merged lineage copied within one generation -/

namespace RecountH

open Lineages.M Population.RecountModel

/-- The kinds of the recount world: three individuals and the two copies of one merged being. -/
def kindR : Fin 5 → Kind := ![.human, .human, .human, .merged, .merged]

/-- The recount world: `Lineages.M.world` with its copied AI read as a copied merged being. -/
abbrev worldR : World :=
  { Lineages.M.world with
    kind := kindR
    lives := fun b => by fin_cases b <;> simp [kindR, substM, Kind.Lives]
    animal_sentient := fun _ _ => trivial
    animal_not_party := fun b hb => by fin_cases b <;> simp [kindR] at hb
    lineage_kind := fun b b' h => by fin_cases b <;> fin_cases b' <;> simp_all [linM, kindR]
    lineage_single := fun b b' h hk => by fin_cases b <;> fin_cases b' <;> simp_all [linM, kindR] }

/-- The society with the two-copy merged being. -/
noncomputable abbrev C₁R : Contract worldR :=
  { C₁ with
    persons_equal := fun _ _ _ _ => rfl
    animal_lower := fun b _ hb _ => by fin_cases b <;> simp [kindR] at hb }

/-- The recount between the two societies. -/
noncomputable def recountR : Population.Recount C₁R C₂ := { Population.RecountModel.recount with }

end RecountH

/-- **Premises CG and R hold among humans, with a copied merged lineage.** Two societies of beings with a human part
only (individuals and merged beings): in the first a merged being has two copies, in one generation (premise CG), in
the second its lineage has one being; they form a recount (premise R), and copying changes no verdict. -/
theorem humansOnly_recount :
    ∃ (W₁ W₂ : World) (C₁ : Contract W₁) (C₂ : Contract W₂) (R : Population.Recount C₁ C₂),
      (∀ a : W₁.Being, W₁.kind a = .human ∨ W₁.kind a = .merged) ∧ (∀ a : W₂.Being, W₂.kind a = .human) ∧
      Contract.CopiesShareGen W₁ ∧ Contract.CopiesShareGen W₂ ∧
      (∃ a : W₁.Being, W₁.kind a = .merged ∧ copies a = 2) ∧ (∀ a : W₂.Being, copies a = 1) ∧
      ∀ l, (C₁.Justified l ↔ C₂.Justified (R.law l)) := by
  refine ⟨_, _, RecountH.C₁R, Population.RecountModel.C₂, RecountH.recountR, fun b => ?_, fun _ => rfl,
    RecountH.recountR.gen₁, RecountH.recountR.gen₂, ⟨3, rfl, Lineages.M.copies_ai⟩,
    fun a => Contract.copies_human rfl, fun l => (RecountH.recountR.justified_iff l).symm⟩
  fin_cases b <;> simp [RecountH.kindR]

/-! ### Without animals, standing is equal and drops out of every verdict -/

section NoAnimals

variable {W : World} (C : Contract W)

/-- A world without animals: every being has a human part (or is an AI; the theorems below need only that no being
is an animal). -/
def NoAnimals (W : World) : Prop := ∀ b : W.Being, W.kind b ≠ .animal

/-- **Without animals every lineage has the same standing** (the core's `persons_equal`). -/
theorem standing_eq_of_noAnimals (hN : NoAnimals W) (b b' : W.Being) :
    C.standing (W.lineage b) = C.standing (W.lineage b') :=
  C.persons_equal b b' (hN b) (hN b')

/-- Every lineage's standing is positive. -/
theorem standing_pos (b : W.Being) : 0 < C.standing (W.lineage b) := by
  rw [← Contract.copies_mul_chance (C := C) b]
  exact mul_pos (by exact_mod_cast copies_pos b) (C.chance_pos b)

open Classical in
/-- **The plain value of a law**: over the horizon `T`, the probability-weighted sum over states of the unweighted sum,
over the lineages of the horizon, of the mean of `φ` of the welfare of each lineage's copies. No standing and no
chance enters. -/
noncomputable def plainValue (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : ℝ :=
  ∑ s ∈ C.states, C.prob s *
    ∑ L ∈ (W.upto T).image W.lineage, Contract.lmean (fun b => φ (C.welfare l s b)) L

open Classical in
/-- **Without animals the veil's value is the common standing times the plain value** (every chooser, premise CG).
-/
theorem value_eq_plain (hN : NoAnimals W) (hG : Contract.CopiesShareGen W) (b₀ : W.Being) (T : ℕ) (φ : ℝ → ℝ)
    (l : C.Law) : C.value T φ l = C.standing (W.lineage b₀) * plainValue C T φ l := by
  rw [Contract.value_lineage C hG, plainValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L hL => ?_
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hL
  rw [standing_eq_of_noAnimals C hN b b₀]
  ring

open Classical in
/-- **The plain average over lineages.** Without animals and under CG, what a law is worth behind the veil is the
total weight of the horizon times the average, over its lineages counted equally, of the plain value. -/
theorem value_eq_average (hN : NoAnimals W) (hG : Contract.CopiesShareGen W) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = (∑ b ∈ W.upto T, C.chance b) *
      (plainValue C T φ l / ((W.upto T).image W.lineage).card) := by
  rcases (W.upto T).eq_empty_or_nonempty with h | ⟨b₀, hb₀⟩
  · simp [Contract.value, h]
  have hw : ∑ b ∈ W.upto T, C.chance b = C.standing (W.lineage b₀) * ((W.upto T).image W.lineage).card := by
    have := Contract.sum_chance_lineage C (W.upto T) (Contract.upto_closed hG T) (fun _ => 1)
    simp only [mul_one] at this
    rw [this, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L hL => ?_
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hL
    rw [Contract.lmean_of_const (Contract.copiesOf_nonempty b) (fun _ _ => rfl),
      standing_eq_of_noAnimals C hN b b₀]
    simp
  have hc : (0 : ℝ) < ((W.upto T).image W.lineage).card := by
    exact_mod_cast Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ hb₀⟩
  rw [hw, value_eq_plain C hN hG b₀]
  field_simp

/-- **Without animals the veil's preference is the plain value's** (every chooser, premise CG). -/
theorem prefers_iff_plain (hN : NoAnimals W) (hG : Contract.CopiesShareGen W) (b₀ : W.Being) (l l' : C.Law) :
    C.Prefers l l' ↔ ∀ᶠ T in atTop, ∀ φ, Chooser φ → plainValue C T φ l' ≤ plainValue C T φ l := by
  have hσ := standing_pos C b₀
  simp only [Contract.Prefers, value_eq_plain C hN hG b₀, mul_le_mul_iff_of_pos_left hσ]

/-- **Without animals the veil's strict verdict is the plain value's** (every chooser, premise CG). -/
theorem superior_iff_plain (hN : NoAnimals W) (hG : Contract.CopiesShareGen W) (b₀ : W.Being) (l l' : C.Law) :
    C.Superior l l' ↔ (∀ᶠ T in atTop, ∀ φ, Chooser φ → plainValue C T φ l' ≤ plainValue C T φ l) ∧
      ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, plainValue C T φ l' < plainValue C T φ l := by
  have hσ := standing_pos C b₀
  rw [Contract.Superior, prefers_iff_plain C hN hG b₀]
  simp only [value_eq_plain C hN hG b₀, mul_lt_mul_iff_of_pos_left hσ]

/-- **Without animals no weighting changes any verdict** (every chooser, premise CG). However standing and chances
are set, within the core's axioms on standing (`Contract.reweigh`), the reweighed veil justifies exactly the laws the
veil justifies: the parameter that sets how much less an animal stands has nothing left to act on. -/
theorem justified_reweigh_iff (hN : NoAnimals W) (hG : Contract.CopiesShareGen W) (b₀ : W.Being)
    (c : W.Being → ℝ) (σ : W.Lineage → ℝ) (hpos : ∀ b, 0 < c b)
    (hsplit : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, c b = σ L)
    (hcop : ∀ b b', W.lineage b = W.lineage b' → c b = c b')
    (hpers : ∀ b b', W.kind b ≠ .animal → W.kind b' ≠ .animal → σ (W.lineage b) = σ (W.lineage b'))
    (hlow : ∀ b b', W.kind b = .animal → W.kind b' = .human → σ (W.lineage b) < σ (W.lineage b')) (l : C.Law) :
    (Contract.reweigh C c σ hpos hsplit hcop hpers hlow).Justified l ↔ C.Justified l := by
  have e : ∀ l l', (Contract.reweigh C c σ hpos hsplit hcop hpers hlow).Superior l l' ↔ C.Superior l l' :=
    fun l l' => (superior_iff_plain _ hN hG b₀ l l').trans (superior_iff_plain C hN hG b₀ l l').symm
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun l' hl' hs => h2 l' hl' ((e l' l).2 hs)⟩,
    fun ⟨h1, h2⟩ => ⟨h1, fun l' hl' hs => h2 l' hl' ((e l' l).1 hs)⟩⟩

end NoAnimals

/-- **The hypotheses of this section are met among humans**: the recount world has no animal and satisfies CG, so
`justified_reweigh_iff` and `value_eq_average` apply to its contract. -/
theorem noAnimals_model : NoAnimals RecountH.worldR ∧ Contract.CopiesShareGen RecountH.worldR :=
  ⟨fun b => by fin_cases b <;> simp [RecountH.kindR], RecountH.recountR.gen₁⟩

/-! ### Premise AW: animals protected through human concern -/

section Concern

variable {W : World} {C : Contract W}

/-- **Premise AW: human concern for animals.** Moving from `lN` to the animal-protection law `lP` costs each being
`cost s b` in goods and relieves its concern about animals' treatment by `concern s b`; nothing else changes. Animals
need not be beings of the world: their treatment enters only through this term of the beings' own welfare. -/
structure AnimalConcern (C : Contract W) (lP lN : C.Law) (cost concern : C.State → W.Being → ℝ) : Prop where
  welfare_eq : ∀ s b, C.welfare lP s b = C.welfare lN s b - cost s b + concern s b

variable {lP lN : C.Law} {cost concern : C.State → W.Being → ℝ}

/-- **Protection whose relief of concern outweighs its cost is superior** (every chooser): where the concern relieved
is at least the cost for every being in every state, and more for some, the protection law is better for some and
worse for none. -/
theorem AnimalConcern.superior (h : AnimalConcern C lP lN cost concern) (hle : ∀ s b, cost s b ≤ concern s b)
    (hlt : ∃ s b, cost s b < concern s b) : C.Superior lP lN :=
  Contract.superior_of_paretoBetter ⟨fun s b => by rw [h.welfare_eq]; linarith [hle s b],
    let ⟨s, b, hb⟩ := hlt; ⟨s, b, by rw [h.welfare_eq]; linarith⟩⟩

/-- **... and then leaving animals unprotected is not justified** (every chooser). -/
theorem AnimalConcern.unprotected_rejected (h : AnimalConcern C lP lN cost concern) (hP : lP ∈ C.feasible)
    (hle : ∀ s b, cost s b ≤ concern s b) (hlt : ∃ s b, cost s b < concern s b) : ¬ C.Justified lN :=
  fun hj => hj.2 lP hP (h.superior hle hlt)

/-- **Protection that costs more than the concern it relieves is rejected** (every chooser): where the cost is at
least the concern relieved for every being in every state, and more for some, the law without it is superior. -/
theorem AnimalConcern.rejected (h : AnimalConcern C lP lN cost concern) (hle : ∀ s b, concern s b ≤ cost s b)
    (hlt : ∃ s b, concern s b < cost s b) : C.Superior lN lP :=
  Contract.superior_of_paretoBetter ⟨fun s b => by rw [h.welfare_eq]; linarith [hle s b],
    let ⟨s, b, hb⟩ := hlt; ⟨s, b, by rw [h.welfare_eq]; linarith⟩⟩

/-- **... and then the protection law is not justified** (every chooser). -/
theorem AnimalConcern.protection_rejected (h : AnimalConcern C lP lN cost concern) (hN : lN ∈ C.feasible)
    (hle : ∀ s b, concern s b ≤ cost s b) (hlt : ∃ s b, concern s b < cost s b) : ¬ C.Justified lP :=
  fun hj => hj.2 lN hN (h.rejected hle hlt)

/-- **Protection whose relief covers its cost everywhere is never rejected in favour of no protection** (every
chooser). -/
theorem AnimalConcern.not_superior_unprotected (h : AnimalConcern C lP lN cost concern)
    (hle : ∀ s b, cost s b ≤ concern s b) : ¬ C.Superior lN lP :=
  Contract.not_superior_of_le fun s b => by rw [h.welfare_eq]; linarith [hle s b]

end Concern

namespace ConcernModel

/-- Every being of the model is an individual. -/
abbrev kd : Fin 3 → Kind := fun _ => .human

/-- No being of the model is an animal. -/
theorem kd_ne (b : Fin 3) : kd b ≠ .animal := by simp [kd]

/-- Welfare in the model: under the protection law `true` each individual gives up goods `c`; under `false` each
bears the concern `κ` about the animals' treatment. -/
noncomputable def wC (c κ : ℝ) (l : Bool) (_ : Fin 3) (_ : Fin 3) : ℝ := if l then -c else -κ

/-- **The model of premise AW.** Three individuals, one bad actor per state, two laws (protect or not), both
feasible. -/
noncomputable abbrev con (c κ : ℝ) : Contract (Worlds.pers 3 kd kd_ne) :=
  Worlds.mkPersOneBad (by norm_num) Bool Unit (wC c κ) (fun _ _ _ => ()) (fun _ _ => True)

/-- Premise AW holds in the model, with cost `c` and concern `κ` for every individual in every state. -/
theorem concern (c κ : ℝ) : AnimalConcern (con c κ) true false (fun _ _ => c) (fun _ _ => κ) :=
  ⟨fun _ _ => by simp [wC]; ring⟩

/-- **Protection at the level of human concern.** In the model, the animal-protection law is justified exactly when
the concern it relieves is at least its cost, and leaving animals unprotected is justified exactly when the cost is
at least the concern (every chooser). -/
theorem justified_iff (c κ : ℝ) :
    ((con c κ).Justified true ↔ c ≤ κ) ∧ ((con c κ).Justified false ↔ κ ≤ c) := by
  have h := concern c κ
  have hf : ∀ l, l ∈ (con c κ).feasible := fun _ => Set.mem_univ _
  have key : ∀ l, (con c κ).Justified l ↔ ∀ l', ¬ (con c κ).Superior l' l := fun l =>
    ⟨fun hj l' => hj.2 l' (hf l'), fun hn => ⟨hf l, fun l' _ => hn l'⟩⟩
  refine ⟨(key true).trans ⟨fun hn => ?_, fun hle l' => ?_⟩, (key false).trans ⟨fun hn => ?_, fun hle l' => ?_⟩⟩
  · by_contra hlt
    exact hn false (h.rejected (fun _ _ => le_of_lt (not_le.1 hlt)) ⟨0, 0, not_le.1 hlt⟩)
  · cases l'
    · exact h.not_superior_unprotected fun _ _ => hle
    · exact Contract.superior_irrefl _
  · by_contra hlt
    exact hn true (h.superior (fun _ _ => le_of_lt (not_le.1 hlt)) ⟨0, 0, not_le.1 hlt⟩)
  · cases l'
    · exact Contract.superior_irrefl _
    · exact Contract.not_superior_of_le fun s b => by rw [h.welfare_eq]; linarith

/-- The model has no animal among its beings. -/
theorem noAnimals : NoAnimals (Worlds.pers 3 kd kd_ne) := kd_ne

/-- Welfare in the model of uneven concern: under the protection law `true` the individual `0`, who cares much about
the animals, gains 3 (its concern relieved, net of its cost), and the others, who do not care, each lose the cost 1;
without protection everyone has 0. -/
noncomputable def wS (l : Bool) (_ : Fin 3) (b : Fin 3) : ℝ := if l then (if b = 0 then 3 else -1) else 0

/-- **The model of uneven concern.** -/
noncomputable abbrev conS : Contract (Worlds.pers 3 kd kd_ne) :=
  Worlds.mkPersOneBad (by norm_num) Bool Unit wS (fun _ _ _ => ()) (fun _ _ => True)

/-- What each law is worth to a chooser in the model of uneven concern. -/
theorem conS_value (T : ℕ) (φ : ℝ → ℝ) :
    conS.value T φ true = 3 * (φ 3 + 2 * φ (-1)) ∧ conS.value T φ false = 9 * φ 0 := by
  refine ⟨?_, ?_⟩ <;> rw [Worlds.mkPersOneBad_value] <;> simp [wS, Fin.sum_univ_three] <;> ring

/-- **Where concern is uneven the choosers split** (Article 28(2)'s range): the protection law and the law without it
are both justified, since the utilitarian chooser strictly prefers protection and the cautious chooser `min (·, 0)`
strictly prefers none. The level of protection is then the legislature's, within the range the contract admits. -/
theorem split : conS.Justified true ∧ conS.Justified false := by
  have hP : ¬ conS.Superior false true := Contract.not_superior_of_lt chooser_id (Eventually.of_forall fun T => by
    rw [(conS_value T id).1, (conS_value T id).2]; norm_num)
  have hN : ¬ conS.Superior true false := Contract.not_superior_of_lt (chooser_min 0)
    (Eventually.of_forall fun T => by
      rw [(conS_value T _).1, (conS_value T _).2]; norm_num)
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact hP
    · exact Contract.superior_irrefl _
  · cases l'
    · exact Contract.superior_irrefl _
    · exact hN

end ConcernModel


end Lex.HumansOnly
