import Lex.Joint
import Lex.GeneralTheorems

open Finset Filter

namespace Lex.HumansOnly

open Joint Joint.V3 Joint.V4 Joint.V5 Joint.V6 Joint.V7 Joint.V8
open Environment (animalWorld kindA chanceA)

def kindH : ℕ × Bool → Kind
  | (_, false) => .human
  | (_, true) => .merged

def lineageH (b : ℕ × Bool) : ℕ × Bool := if b.2 then (b.1 / 2, true) else b

theorem lineageH_mem {L b : ℕ × Bool} (h : lineageH b = L) : b.1 ≤ 2 * L.1 + 1 := by
  rcases L with ⟨m, c⟩
  rcases b with ⟨n, _ | _⟩ <;> simp [lineageH] at h ⊢ <;> omega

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

theorem copiesOf_true (m : ℕ) :
    (humanWorld.finite_lineage (m, true)).toFinset = {(2 * m, true), (2 * m + 1, true)} := by
  ext ⟨n, c⟩
  rw [Set.Finite.mem_toFinset]
  cases c <;> simp [lineageH]
  omega

theorem copiesOf_false (m : ℕ) : (humanWorld.finite_lineage (m, false)).toFinset = {(m, false)} := by
  ext ⟨n, c⟩
  rw [Set.Finite.mem_toFinset]
  cases c <;> simp [lineageH]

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
    animal_lower := fun b _ hb _ => by apply le_of_lt; rcases b with ⟨n, _ | _⟩ <;> simp [kindH] at hb }

section Transfer
open Lean Meta Elab Tactic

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

elab "xfer " t:term : tactic => do
  let g ← getMainGoal
  let src ← instantiateMVars (← Term.elabTerm t none)
  xferGo 24 src g
  replaceMainGoal []

end Transfer

noncomputable def instH : Institutions contractH :=
  { instC with
    isLift := ⟨instC.isLift.1, instC.isLift.2⟩
    exact := fun l b x hx hf =>
      let e := instC.exact l b x hx hf
      ⟨e.frees, e.free_else, e.holds_eq, e.checks_eq, e.needs_eq, e.assigned_eq, e.inForce_eq⟩
    feasible_of_exact := fun l b x hl hx l' hl' e => instC.feasible_of_exact l b x hl hx l' hl'
      ⟨e.frees, e.free_else, e.holds_eq, e.checks_eq, e.needs_eq, e.assigned_eq, e.inForce_eq⟩ }

theorem kind_humanWorld (b : ℕ × Bool) : humanWorld.kind b = .human ∨ humanWorld.kind b = .merged := by
  rcases b with ⟨n, _ | _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem copies_merged (m : ℕ) : copies (W := humanWorld) (2 * m, true) = 2 := by
  unfold copies
  have e : (humanWorld.finite_lineage (humanWorld.lineage (2 * m, true))).toFinset =
      {(2 * m, true), (2 * m + 1, true)} := by
    ext ⟨n, c⟩
    rw [Set.Finite.mem_toFinset]
    cases c <;> simp [lineageH]
    omega
  rw [e, Finset.card_pair (by simp)]

theorem not_copiesShareGen : ¬ Contract.CopiesShareGen humanWorld := fun h => by
  have := h (0, true) (1, true) (by simp [lineageH])
  simp at this

noncomputable def remedyH (l : LawV) (hl : l.check = false) :
    Checks.Remedy contractH instH.holder l {l with check := true} :=
  { remedyV l hl with }

theorem worthH (l : LawV) (hl : l.check = false) : (remedyH l hl).Worth := by xfer worth l hl

theorem progressiveH (l : LawV) (hl : l.check = false) : (remedyH l hl).Progressive := by
  xfer progressive l hl

theorem not_sameH_01 : ¬ instH.toControl.Same (instH.holder 0) (instH.holder 1) := fun h => by
  rcases h with h | h
  · simp [instH, instC, instV, lineageH] at h
  · simp [instH, instC, instV, ownerC] at h

theorem not_sameH_10 : ¬ instH.toControl.Same (instH.holder 1) (instH.holder 0) := fun h => by
  rcases h with h | h
  · simp [instH, instC, instV, lineageH] at h
  · simp [instH, instC, instV, ownerC] at h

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

theorem premisesV3H : Derived.PremisesV3 contractH instH lStar where
  equal_rights := by xfer V3.premiseAmong contractH.AlikeV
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

theorem checks_biteH : ∃ l' ∈ contractH.feasible, ¬ contractH.CheckedC instH.holder instH.toControl l' := by
  refine ⟨lNoCheck, Set.mem_univ _, fun hc => ?_⟩
  obtain ⟨o', -, h1 | h1⟩ := hc.1 0
  · exact absurd h1.2.2 (by decide)
  · exact absurd h1.2 (by decide)

noncomputable abbrev rulesH : List (Set LawV) :=
  contractH.TRulesV5 instH.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permitsV killsV

theorem star_meets_rulesH : ∀ R ∈ rulesH, lStar ∈ R := by
  intro R hR
  simp only [rulesH, Contract.TRulesV5, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact Contract.mem_paternalismRules_of_free instH.toLiberties fun _ _ => Or.inl rfl
  · show ¬ permitsV lStar
    simp [permitsV, lStar]
  · show ¬ killsV lStar
    simp [killsV, lStar]

theorem justified_starH : contractH.Justified lStar := justified_star

theorem floor_starH : contractH.Floor 2 lStar := floor_star

theorem star_veiledH : contractH.VeiledProtects lStar :=
  Contract.veiledProtects_of_zero fun s b => by show sufV lStar s b = 0; simp [sufV, penV, harmV, lStar]

theorem star_mem_orderLH : lStar ∈ contractH.OrderL instH 2 rulesH := by
  have hP := Derived.justified_principlesV3 instH justified_starH premisesV3H
  exact Contract.mem_stepFloor (Contract.justifiedRules_of_justified justified_starH star_meets_rulesH)
    star_veiledH (Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl)
    hP.checks_and_balances hP.equal_rights floor_starH

theorem orderL_meetsH {l : LawV} (hl : l ∈ contractH.OrderL instH 2 rulesH) : ∀ R ∈ rulesH, l ∈ R :=
  Contract.orderL_mem_rules hl ⟨lStar, Set.mem_univ _, star_meets_rulesH⟩

theorem orderLH_binds {l : LawV} (hl : l ∈ contractH.OrderL instH 2 rulesH) :
    l ∈ contractH.PaternalismRules instH.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧ ¬ permitsV l ∧
      ¬ killsV l :=
  ⟨orderL_meetsH hl (contractH.PaternalismRules instH.toLiberties (fun _ _ _ => False) (fun _ _ _ => False))
      (by simp [rulesH, Contract.TRulesV5]),
    orderL_meetsH hl (Contract.TortureRule contractH permitsV) (by simp [rulesH, Contract.TRulesV5]),
    orderL_meetsH hl (Contract.SacrificeRule contractH killsV) (by simp [rulesH, Contract.TRulesV5])⟩

noncomputable def furtherH : Set LawV := contractH.TortureRule permitsV ∩ contractH.SacrificeRule killsV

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
    star_veiledH (Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl)
    hP.checks_and_balances hP.equal_rights floor_starH

theorem orderR_meetsH {l : LawV}
    (hl : l ∈ contractH.OrderR instH 2 (fun _ _ _ => False) (fun _ _ _ => False) furtherH) : l ∈ furtherH :=
  Contract.orderR_no_derogation hl
    ⟨lStar, ⟨Contract.mem_paternalismRules_of_free instH.toLiberties fun _ _ => Or.inl rfl,
      by show ¬ permitsV lStar; simp [permitsV, lStar], by show ¬ killsV lStar; simp [killsV, lStar]⟩,
      Set.mem_univ _⟩

noncomputable def fundH : Fund contractH := { V4.fund with }

theorem controlTogetherH : Corporations.ControlTogether contractH instH.toControl := fun s b b' h => by
  rcases h with h | h
  · rcases b with ⟨n, _ | _⟩ <;> rcases b' with ⟨n', _ | _⟩ <;> simp [lineageH] at h
    · rw [h]
    · exact ⟨fun h => absurd h.1 (by simp), fun h => absurd h.1 (by simp)⟩
  · have h' : ownerC (.inl b) = ownerC (.inl b') := h
    exact (bad_ownerC s b).symm.trans (h' ▸ bad_ownerC s b')

theorem sameH_real : instH.toControl.Same (0, false) (3, false) ∧
    humanWorld.lineage (0, false) ≠ humanWorld.lineage (3, false) :=
  ⟨Or.inr (by simp [instH, instC, ownerC]), by simp [lineageH]⟩

def ncH : Population.NeverCreated contractH 3 where
  created l b := ¬ (l.sustain = true ∧ b = (2, false))
  absent l s b h := by
    obtain ⟨hs, rfl⟩ := not_not.1 h
    obtain ⟨r, m, k, v, y, e⟩ := l
    simp only at hs
    subst hs
    show welfareV _ s (2, false) = 3
    simp [welfareV, sufV, harmV, envV, useV]

theorem ncH_real : ¬ ncH.created lStar (2, false) ∧ ncH.created lDeplete (2, false) :=
  ⟨by simp [ncH, lStar], by simp [ncH, lDeplete, lStar]⟩

theorem deplete_child (s : Fin 3) : contractH.welfare lDeplete s (2, false) = 1 := by
  show welfareV _ s (2, false) = 1
  norm_num [welfareV, sufV, harmV, envV, useV, lDeplete, lStar]

theorem nc_rejectsH : contractH.Superior lStar lDeplete ∧ ¬ contractH.Justified lDeplete :=
  Population.creation_below_rejected ncH (Set.mem_univ _) ncH_real.1
    (fun s => by rw [deplete_child]; norm_num) ⟨0, by rw [deplete_child]; norm_num⟩
    (fun s c _ => le_star rfl s c)

theorem byCapacityH : ByCapacity contractH (fun _ => 1) (fun x => (1 + x) / 3) :=
  ⟨fun x y h => by linarith, fun _ => by norm_num⟩

theorem humansOnly_consistent :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law) (F : Fund C) (permits kills : C.Law → Prop)
      (h : W.Being) (hh : W.kind h = .human) (cap : W.Being → ℝ) (w : ℝ → ℝ) (l₀ l₁ : C.Law)
      (d : C.State → W.Being → ℝ) (G : Finset W.Being) (κ : C.State → ℝ) (host b : W.Being)
      (base : C.State → ℝ) (v : C.State → Fin 4 → ℝ) (go₀ : C.State → Fin 4 → Prop) (nv gv cv : W.Being → ℝ),

      (∀ a : W.Being, W.kind a = .human ∨ W.kind a = .merged) ∧
      (∃ a : W.Being, W.kind a = .merged ∧ copies a = 2) ∧
      C.Justified l ∧ Derived.PremisesV3 C I l ∧ BadMinority C ∧ F.victims.Nonempty ∧
      l ∈ C.OrderL I 2 (C.TRulesV5 I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits kills) ∧
      (∃ l' ∈ C.feasible, l' ∉ C.PaternalismRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False)) ∧
      (∃ l' ∈ C.feasible, permits l') ∧ (∃ l' ∈ C.feasible, kills l') ∧
      (∀ l' ∈ C.OrderL I 2 (C.TRulesV5 I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits kills),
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

namespace RecountH

open Lineages.M Population.RecountModel

def kindR : Fin 5 → Kind := ![.human, .human, .human, .merged, .merged]

abbrev worldR : World :=
  { Lineages.M.world with
    kind := kindR
    lives := fun b => by fin_cases b <;> simp [kindR, substM, Kind.Lives]
    animal_sentient := fun _ _ => trivial
    animal_not_party := fun b hb => by fin_cases b <;> simp [kindR] at hb
    lineage_kind := fun b b' h => by fin_cases b <;> fin_cases b' <;> simp_all [linM, kindR]
    lineage_single := fun b b' h hk => by fin_cases b <;> fin_cases b' <;> simp_all [linM, kindR] }

noncomputable abbrev C₁R : Contract worldR :=
  { C₁ with
    persons_equal := fun _ _ _ _ => rfl
    animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [kindR] at hb }

noncomputable def recountR : Population.Recount C₁R C₂ := { Population.RecountModel.recount with }

end RecountH

theorem humansOnly_recount :
    ∃ (W₁ W₂ : World) (C₁ : Contract W₁) (C₂ : Contract W₂) (R : Population.Recount C₁ C₂),
      (∀ a : W₁.Being, W₁.kind a = .human ∨ W₁.kind a = .merged) ∧ (∀ a : W₂.Being, W₂.kind a = .human) ∧
      Contract.CopiesShareGen W₁ ∧ Contract.CopiesShareGen W₂ ∧
      (∃ a : W₁.Being, W₁.kind a = .merged ∧ copies a = 2) ∧ (∀ a : W₂.Being, copies a = 1) ∧
      ∀ l, (C₁.Justified l ↔ C₂.Justified (R.law l)) := by
  refine ⟨_, _, RecountH.C₁R, Population.RecountModel.C₂, RecountH.recountR, fun b => ?_, fun _ => rfl,
    RecountH.recountR.gen₁, RecountH.recountR.gen₂, ⟨3, rfl, Lineages.M.copies_ai⟩,
    fun a => Contract.copies_of_single (fun _ h => h), fun l => (RecountH.recountR.justified_iff l).symm⟩
  fin_cases b <;> simp [RecountH.kindR]

section NoAnimals

variable {W : World} (C : Contract W)

def NoAnimals (W : World) : Prop := ∀ b : W.Being, W.kind b ≠ .animal

theorem standing_eq_of_noAnimals (hN : NoAnimals W) (b b' : W.Being) :
    C.standing (W.lineage b) = C.standing (W.lineage b') :=
  C.persons_equal b b' (hN b) (hN b')

theorem standing_pos (b : W.Being) : 0 < C.standing (W.lineage b) := by
  rw [← Contract.copies_mul_chance (C := C) b]
  exact mul_pos (by exact_mod_cast copies_pos b) (C.chance_pos b)

open Classical in

noncomputable def plainValue (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : ℝ :=
  ∑ s ∈ C.states, C.prob s *
    ∑ L ∈ (W.upto T).image W.lineage, Contract.lmean (fun b => φ (C.welfare l s b)) L

open Classical in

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

theorem prefers_iff_plain (hN : NoAnimals W) (hG : Contract.CopiesShareGen W) (b₀ : W.Being) (l l' : C.Law) :
    C.Prefers l l' ↔ ∀ᶠ T in atTop, ∀ φ, Chooser φ → plainValue C T φ l' ≤ plainValue C T φ l := by
  have hσ := standing_pos C b₀
  simp only [Contract.Prefers, value_eq_plain C hN hG b₀, mul_le_mul_iff_of_pos_left hσ]

theorem superior_iff_plain (hN : NoAnimals W) (hG : Contract.CopiesShareGen W) (b₀ : W.Being) (l l' : C.Law) :
    C.Superior l l' ↔ (∀ᶠ T in atTop, ∀ φ, Chooser φ → plainValue C T φ l' ≤ plainValue C T φ l) ∧
      ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, plainValue C T φ l' < plainValue C T φ l := by
  have hσ := standing_pos C b₀
  rw [Contract.Superior, prefers_iff_plain C hN hG b₀]
  simp only [value_eq_plain C hN hG b₀, mul_lt_mul_iff_of_pos_left hσ]

theorem justified_reweigh_iff (hN : NoAnimals W) (hG : Contract.CopiesShareGen W) (b₀ : W.Being)
    (c : W.Being → ℝ) (σ : W.Lineage → ℝ) (hpos : ∀ b, 0 < c b)
    (hsplit : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, c b = σ L)
    (hcop : ∀ b b', W.lineage b = W.lineage b' → c b = c b')
    (hpers : ∀ b b', W.kind b ≠ .animal → W.kind b' ≠ .animal → σ (W.lineage b) = σ (W.lineage b'))
    (hlow : ∀ b b', W.kind b = .animal → W.kind b' = .human → σ (W.lineage b) ≤ σ (W.lineage b')) (l : C.Law) :
    (Contract.reweigh C c σ hpos hsplit hcop hpers hlow).Justified l ↔ C.Justified l :=
  General.justified_iff_of_superior_iff (C := C) (C' := Contract.reweigh C c σ hpos hsplit hcop hpers hlow)
    (fun l => l) (fun l => ⟨l, rfl⟩) (fun _ => Iff.rfl)
    (fun l l' => (superior_iff_plain (Contract.reweigh C c σ hpos hsplit hcop hpers hlow) hN hG b₀ l l').trans
      (superior_iff_plain C hN hG b₀ l l').symm) l

end NoAnimals

theorem noAnimals_model : NoAnimals RecountH.worldR ∧ Contract.CopiesShareGen RecountH.worldR :=
  ⟨fun b => by fin_cases b <;> simp [RecountH.kindR], RecountH.recountR.gen₁⟩

section Concern

variable {W : World} {C : Contract W}

structure AnimalConcern (C : Contract W) (lP lN : C.Law) (cost concern : C.State → W.Being → ℝ) : Prop where
  welfare_eq : ∀ s b, C.welfare lP s b = C.welfare lN s b - cost s b + concern s b

variable {lP lN : C.Law} {cost concern : C.State → W.Being → ℝ}

theorem AnimalConcern.superior (h : AnimalConcern C lP lN cost concern) (hle : ∀ s b, cost s b ≤ concern s b)
    (hlt : ∃ s b, cost s b < concern s b) : C.Superior lP lN :=
  Contract.superior_of_paretoBetter ⟨fun s b => by rw [h.welfare_eq]; linarith [hle s b],
    let ⟨s, b, hb⟩ := hlt; ⟨s, b, by rw [h.welfare_eq]; linarith⟩⟩

theorem AnimalConcern.unprotected_rejected (h : AnimalConcern C lP lN cost concern) (hP : lP ∈ C.feasible)
    (hle : ∀ s b, cost s b ≤ concern s b) (hlt : ∃ s b, cost s b < concern s b) : ¬ C.Justified lN :=
  fun hj => hj.2 lP hP (h.superior hle hlt)

theorem AnimalConcern.rejected (h : AnimalConcern C lP lN cost concern) (hle : ∀ s b, concern s b ≤ cost s b)
    (hlt : ∃ s b, concern s b < cost s b) : C.Superior lN lP :=
  Contract.superior_of_paretoBetter ⟨fun s b => by rw [h.welfare_eq]; linarith [hle s b],
    let ⟨s, b, hb⟩ := hlt; ⟨s, b, by rw [h.welfare_eq]; linarith⟩⟩

theorem AnimalConcern.protection_rejected (h : AnimalConcern C lP lN cost concern) (hN : lN ∈ C.feasible)
    (hle : ∀ s b, concern s b ≤ cost s b) (hlt : ∃ s b, concern s b < cost s b) : ¬ C.Justified lP :=
  fun hj => hj.2 lN hN (h.rejected hle hlt)

theorem AnimalConcern.not_superior_unprotected (h : AnimalConcern C lP lN cost concern)
    (hle : ∀ s b, cost s b ≤ concern s b) : ¬ C.Superior lN lP :=
  Contract.not_superior_of_le fun s b => by rw [h.welfare_eq]; linarith [hle s b]

end Concern

namespace ConcernModel

abbrev kd : Fin 3 → Kind := fun _ => .human

theorem kd_ne (b : Fin 3) : kd b ≠ .animal := by simp [kd]

noncomputable def wC (c κ : ℝ) (l : Bool) (_ : Fin 3) (_ : Fin 3) : ℝ := if l then -c else -κ

noncomputable abbrev con (c κ : ℝ) : Contract (Worlds.pers 3 kd kd_ne) :=
  Worlds.mkPersOneBad (by norm_num) Bool Unit (wC c κ) (fun _ _ _ => ()) (fun _ _ => True)

theorem concern (c κ : ℝ) : AnimalConcern (con c κ) true false (fun _ _ => c) (fun _ _ => κ) :=
  ⟨fun _ _ => by simp [wC]; ring⟩

theorem justified_iff (c κ : ℝ) :
    ((con c κ).Justified true ↔ c ≤ κ) ∧ ((con c κ).Justified false ↔ κ ≤ c) := by
  have h := concern c κ
  have hf : ∀ l, l ∈ (con c κ).feasible := fun _ => Set.mem_univ _
  have hall : ∀ l ∈ (con c κ).feasible, l = true ∨ l = false := fun l _ => by cases l <;> simp
  refine ⟨(General.justified_iff_of_pair (hf true) (hf false) hall).trans ⟨fun hn => ?_, fun hle => ?_⟩,
    (General.justified_iff_of_pair (hf false) (hf true) fun l hl => (hall l hl).symm).trans
      ⟨fun hn => ?_, fun hle => ?_⟩⟩
  · by_contra hlt
    exact hn (h.rejected (fun _ _ => le_of_lt (not_le.1 hlt)) ⟨0, 0, not_le.1 hlt⟩)
  · exact h.not_superior_unprotected fun _ _ => hle
  · by_contra hlt
    exact hn (h.superior (fun _ _ => le_of_lt (not_le.1 hlt)) ⟨0, 0, not_le.1 hlt⟩)
  · exact Contract.not_superior_of_le fun s b => by rw [h.welfare_eq]; linarith

theorem noAnimals : NoAnimals (Worlds.pers 3 kd kd_ne) := kd_ne

noncomputable def wS (l : Bool) (_ : Fin 3) (b : Fin 3) : ℝ := if l then (if b = 0 then 3 else -1) else 0

noncomputable abbrev conS : Contract (Worlds.pers 3 kd kd_ne) :=
  Worlds.mkPersOneBad (by norm_num) Bool Unit wS (fun _ _ _ => ()) (fun _ _ => True)

theorem conS_value (T : ℕ) (φ : ℝ → ℝ) :
    conS.value T φ true = 3 * (φ 3 + 2 * φ (-1)) ∧ conS.value T φ false = 9 * φ 0 := by
  refine ⟨?_, ?_⟩ <;> rw [Worlds.mkPersOneBad_value] <;> simp [wS, Fin.sum_univ_three] <;> ring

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
