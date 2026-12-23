import Lex.Assemble
import Lex.Derived
import Lex.Associations
import Lex.Profession
import Lex.Remedies
import Lex.SecuritiesII
import Lex.FederalCourts
import Lex.TaxFinance

open Finset Filter

namespace Lex.Joint

def kindJ (b : ℕ) : Kind := if b = 1 then .ai else if b = 2 then .merged else .human

def substrateJ (b : ℕ) : Substrate := if b = 1 then .robot else if b = 2 then .cyber else .body

theorem kindJ_ne_animal (b : ℕ) : kindJ b ≠ .animal := by
  unfold kindJ; split_ifs <;> simp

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

abbrev LawJ := Bool × Bool

abbrev gd : LawJ := (true, true)

abbrev bd : LawJ := (false, false)

noncomputable def sufferingJ (l : LawJ) (b : ℕ) : ℝ :=
  if b = 0 then (if l.1 = true then 0 else 2 / 3) + (if l.2 = true then 0 else 1 / 3) else 0

theorem sufferingJ_nonneg (l : LawJ) (b : ℕ) : 0 ≤ sufferingJ l b := by
  unfold sufferingJ; split_ifs <;> norm_num

noncomputable abbrev contract : Contract world :=
  Assemble.assemble LawJ Set.univ
    { State := Fin 2, states := Finset.univ, bad := fun s b => b % 2 = s.val
      some_bad := fun s => ⟨s.val, Nat.mod_eq_of_lt s.isLt⟩
      some_good := fun s => by
        fin_cases s
        · exact ⟨1, trivial, by decide⟩
        · exact ⟨0, trivial, by decide⟩
      bad_possible := fun b _ => by
        rcases Nat.mod_two_eq_zero_or_one b with h | h
        · exact ⟨⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩⟩
        · exact ⟨⟨1, by simp [h]⟩, ⟨0, by simp [h]⟩⟩
      standing_split := fun L => by
        have h : (world.finite_lineage L).toFinset = {L} := by ext b; simp
        rw [h, Finset.sum_singleton]
      animal_lower := fun b _ hb _ => absurd hb (kindJ_ne_animal b) }
    { welfare := fun l _ b => 1 - sufferingJ l b, suffering := fun l _ b => sufferingJ l b
      share := fun _ _ _ => 0, good := fun _ _ e => e, env := fun _ _ _ _ => 1, use := fun _ _ _ _ => 0
      regen := fun _ x => x
      suffering_nonneg := fun l _ b => sufferingJ_nonneg l b
      suffering_sentient := fun l _ b hb => by
        have hb0 : b ≠ 0 := by
          rintro rfl
          exact hb (show kindJ 0 ≠ Kind.ai by simp [kindJ])
        simp [sufferingJ, hb0]
      welfare_eq := fun _ _ _ => rfl, good_mono_share := fun _ _ _ _ _ => le_rfl
      good_mono_env := fun _ _ _ _ h => h, env_nonneg := fun _ _ _ _ => zero_le_one
      env_step := fun _ _ _ _ => by norm_num, regen_mono := fun _ _ _ h => h
      budget := fun _ _ _ _ _ _ => by simp }
    (N := { holds := fun l b _ => l.1 = true ∨ b ≠ 0, free := fun l b _ => l.2 = true ∨ b ≠ 0
            inForce := fun _ _ => True, without := fun l _ => (!l.1, l.2)
            without_feasible := fun _ _ _ _ => Set.mem_univ _, Office := Fin 2, coercive := fun _ => True
            checks := fun _ o' o => o' ≠ o, Level := Fin 2, smaller := fun j k => j < k
            assigned := fun l _ => if l.1 = true then 0 else 1
            smaller_scope := fun _ _ _ => subset_rfl, smaller_irrefl := fun j => lt_irrefl j })

noncomputable def inst : Institutions contract where
  owner h := Sum.elim id (fun _ => 0) h
  owner_member _ := by simp
  lift l _ _ := (l.1, true)
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  exact l b x hx _ := by
    have hb : b = 0 := by by_contra h; exact hx (Or.inr h)
    subst hb
    exact { frees := Or.inl rfl
            free_else := fun c _ hc => iff_of_true (Or.inl rfl) (Or.inr fun e => hc ⟨e, Subsingleton.elim _ _⟩)
            holds_eq := fun _ _ => Iff.rfl, checks_eq := fun _ _ => Iff.rfl, needs_eq := fun _ => rfl
            assigned_eq := fun _ => rfl, inForce_eq := fun _ => Iff.rfl }
  feasible_of_exact _ _ _ _ _ _ _ _ := Set.mem_univ _
  competent _ _ := True
  holder o := o.val
  holder_actor _ := trivial
  move l _ j := (decide (j = 0), l.2)
  move_assigned _ _ j := by fin_cases j <;> simp [contract]
  can _ _ := True
  seat _ := .earth
  Ann := LawJ
  ann l := l

theorem welfare_true (s : Fin 2) (b : ℕ) : contract.welfare gd s b = 1 := by
  simp [sufferingJ]

theorem welfare_false_zero (s : Fin 2) : contract.welfare bd s 0 = 0 := by
  show (1 : ℝ) - sufferingJ bd 0 = 0
  norm_num [sufferingJ]

theorem le_true (l : LawJ) (s : Fin 2) (b : ℕ) : contract.welfare l s b ≤ contract.welfare gd s b := by
  rw [welfare_true]
  show 1 - sufferingJ l b ≤ 1
  linarith [sufferingJ_nonneg l b]

theorem le_local (c : Bool) (s : Fin 2) (b : ℕ) :
    contract.welfare (false, c) s b ≤ contract.welfare (true, c) s b := by
  show 1 - sufferingJ (false, c) b ≤ 1 - sufferingJ (true, c) b
  unfold sufferingJ; split_ifs <;> simp_all <;> norm_num

theorem local_paretoBetter (c : Bool) : contract.ParetoBetter (true, c) (false, c) :=
  ⟨le_local c, (0 : Fin 2), (0 : ℕ), by
    show 1 - sufferingJ (false, c) 0 < 1 - sufferingJ (true, c) 0
    cases c <;> norm_num [sufferingJ]⟩

theorem le_lift (l : LawJ) (s : Fin 2) (b : ℕ) : contract.welfare l s b ≤ contract.welfare (l.1, true) s b := by
  show 1 - sufferingJ l b ≤ 1 - sufferingJ (l.1, true) b
  unfold sufferingJ; split_ifs <;> simp_all <;> norm_num

theorem lift_paretoBetter : contract.ParetoBetter (false, true) bd :=
  ⟨le_lift bd, (0 : Fin 2), (0 : ℕ), by
    show 1 - sufferingJ bd 0 < 1 - sufferingJ (false, true) 0
    norm_num [sufferingJ]⟩

theorem true_paretoBetter_false : contract.ParetoBetter gd bd :=
  ⟨le_true bd, 0, 0, by rw [welfare_false_zero, welfare_true]; norm_num⟩

theorem justified_true : contract.Justified gd :=
  ⟨Set.mem_univ _, fun l _ => Contract.not_superior_of_le (le_true l)⟩

theorem not_justified_false : ¬ contract.Justified bd :=
  fun h => h.2 gd (Set.mem_univ _) (Contract.superior_of_paretoBetter true_paretoBetter_false)

theorem victim {l : LawJ} {s : Fin 2} {b : ℕ} (h : 0 < contract.suffering l s b) : b = 0 := by
  by_contra hb
  have : contract.suffering l s b = 0 := by simp [sufferingJ, hb]
  linarith

theorem move_zero (l : LawJ) (t : Unit) : inst.move l t 0 = (true, l.2) := by simp [inst]

theorem move_one (l : LawJ) (t : Unit) : inst.move l t 1 = (false, l.2) := by simp [inst]

theorem smaller_eq {j k : Fin 2} (h : j < k) : j = 0 ∧ k = 1 := by
  fin_cases j <;> fin_cases k <;> first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)

theorem capable_all (j : Fin 2) (t : Unit) : Contract.Capable contract inst.move inst.can j t := by
  refine ⟨fun _ _ => trivial, trivial, fun l _ k hjk _ => ?_⟩
  obtain ⟨rfl, rfl⟩ := smaller_eq (show j < k from hjk)
  show contract.Prefers (inst.move l t 0) (inst.move l t 1)
  rw [move_zero, move_one]
  exact Contract.prefers_of_le (le_local l.2)

theorem checks_all (l : LawJ) (o : Fin 2) :
    ∃ o', inst.holder o' ≠ inst.holder o ∧ contract.checks l o' o := by
  fin_cases o
  · exact ⟨1, by simp [inst], by simp⟩
  · exact ⟨0, by simp [inst], by simp⟩

theorem nonRival (r : Unit) : EqualRights.NonRival contract r := ⟨fun l _ b _ hn => by
  have hn' : ¬ (l.1 = true ∨ b ≠ 0) := hn
  obtain ⟨g, c⟩ := l
  have hl : g = false := by
    cases g with
    | false => rfl
    | true => exact absurd (Or.inl rfl) hn'
  have hb : b = 0 := by
    by_contra h
    exact hn' (Or.inr h)
  subst hl hb
  refine ⟨(true, c), Set.mem_univ _, fun s x _ => le_local c s x, fun s => le_local c s 0, 0, ?_⟩
  show 1 - sufferingJ (false, c) 0 < 1 - sufferingJ (true, c) 0
  cases c <;> norm_num [sufferingJ]⟩

theorem premiseAmong (alike : ℕ → ℕ → Prop) : EqualRights.PremiseAmong contract alike :=
  ⟨fun r => Or.inl (nonRival r)⟩

theorem measuresMatter : Proportionality.MeasuresMatter contract :=
  ⟨fun l m _ hi => by
    have h : contract.welfare (!l.1, l.2) 0 0 = contract.welfare l 0 0 := hi 0 0
    obtain ⟨g, c⟩ := l
    change 1 - sufferingJ (!g, c) 0 = 1 - sufferingJ (g, c) 0 at h
    cases g <;> cases c <;> norm_num [sufferingJ] at h⟩

theorem checkPremiseH : Checks.CheckPremiseH contract inst.holder where
  holder_actor _ := trivial
  office l _ o hn := absurd (checks_all l o) hn
  act _ _ _ _ hn := absurd ⟨0, 1, by simp [inst], Set.mem_univ _, Set.mem_univ _⟩ hn

theorem reassign : Subsidiarity.Reassign contract inst.move inst.can where
  feasible _ _ _ _ _ := Set.mem_univ _
  assigned l t j := inst.move_assigned l t j
  self l t s b := by rcases l with ⟨_ | _, _ | _⟩ <;> simp [inst, contract]
  twice _ _ _ _ _ _ := rfl

theorem devolution : Subsidiarity.DevolutionC contract inst.move inst.can :=
  ⟨fun l _ t j k hjk _ _ => by
    obtain ⟨rfl, rfl⟩ := smaller_eq (show j < k from hjk)
    rw [move_zero, move_one]
    exact (Contract.superior_of_paretoBetter (local_paretoBetter l.2)).2⟩

theorem unable : Subsidiarity.UnableC contract inst.move inst.can :=
  ⟨fun _ _ t hn => absurd (capable_all _ t) hn⟩

theorem triage : Suffering.Triage contract where
  goods_fixed _ _ _ _ _ _ := rfl
  stateless _ _ _ _ _ := rfl
  one_victim _ _ _ _ _ hb hb' := (victim hb).trans (victim hb').symm
  victims_equal _ _ _ _ _ _ _ _ _ := rfl
  suffering_first := Suffering.sufferingFirst_of_goods_const 1 fun _ _ _ _ => rfl

theorem sovereign : Freedom.Sovereign contract inst.competent inst.lift :=
  ⟨fun l b _ s _ _ _ _ => le_lift l s b⟩

theorem oneEarth : Environment.OneEarth contract where
  gen_bijective := ⟨fun _ _ h => h, fun n => ⟨n, rfl⟩⟩
  on_earth _ := rfl
  chance_eq _ _ := rfl
  nonempty := ⟨0⟩

theorem presentEnv : PresentEnv contract 1 := ⟨fun _ _ => rfl⟩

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

theorem premisesV2 (l : LawJ) : Derived.PremisesV2 contract inst l where
  equal_rights := premiseAmong _
  measures_matter := measuresMatter
  checks := checkPremiseH
  reassign := reassign
  devolution := devolution
  unable := unable
  triage := triage
  sovereign := sovereign
  one_earth := oneEarth
  environment := ⟨1, 1, 1, 1, 1, presentEnv, mattersEnough, gd, Set.mem_univ _,
    fun s b => (welfare_true s b).ge⟩

theorem premisesV2_consistent :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law), C.Justified l ∧ Derived.PremisesV2 C I l :=
  ⟨world, contract, inst, gd, justified_true, premisesV2 gd⟩

theorem principlesV2_joint :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law),
      C.Justified l ∧ Derived.PremisesV2 C I l ∧ PrinciplesV2 C I l :=
  ⟨world, contract, inst, gd, justified_true, premisesV2 gd,
    Derived.justified_principlesV2 inst justified_true (premisesV2 gd)⟩

theorem bad_law_breaks :
    ¬ contract.Justified bd ∧ ¬ contract.EqualRightsAmong (contract.Alike bd) bd ∧
      ¬ contract.ProportionateV bd ∧ ¬ contract.SubsidiaryCapable inst.move inst.can bd ∧
      ¬ contract.ProtectsExAnte bd ∧ ¬ contract.ExAnteFreedom inst.competent inst.lift bd := by
  refine ⟨not_justified_false, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have halike : contract.Alike bd 0 1 := ⟨rfl, fun _ _ => rfl⟩
    have h01 := (h () 0 1 trivial trivial halike).2 (Or.inr (by decide))
    rcases h01 with h0 | h0
    · exact Bool.false_ne_true h0
    · exact h0 rfl
  · intro h
    obtain ⟨⟨s, b, hb⟩, -, -⟩ := h () trivial
    exact absurd hb (not_lt.2 (le_local false s b))
  · intro h
    have h1 := (h ()).2 0 (show (0 : Fin 2) < contract.assigned bd () by simp)
    exact h1 (capable_all 0 ())
  · intro h
    rcases h 0 0 gd (Set.mem_univ _) (by norm_num [sufferingJ]) with hc | hw | ⟨b', -, hb'⟩
    · exact hc
    · norm_num [Contract.expWelfare, Fin.sum_univ_two, sufferingJ] at hw
    · norm_num [Contract.expSuffering, Fin.sum_univ_two, sufferingJ] at hb'
  · intro h
    refine h 0 () (by simp) (Set.mem_univ _) ?_
    have e : contract.judged inst.competent bd (inst.lift bd 0 ()) 0 = contract.welfare (false, true) := by
      funext s c
      simp only [Contract.judged]
      split_ifs
      · exact max_eq_left (le_lift bd s c)
      · rfl
    rw [e]
    exact Contract.superior_of_paretoBetter lift_paretoBetter

theorem covers : kindJ 0 = .human ∧ kindJ 1 = .ai ∧ substrateJ 1 = .robot ∧ kindJ 2 = .merged ∧
    substrateJ 2 = .cyber := by
  simp [kindJ, substrateJ]

section Forces

variable {W : World} {C : Contract W}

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

theorem checkPremiseH_iff_of_triage {holder : C.Office → W.Being} (hT : Suffering.Triage C) :
    Checks.CheckPremiseH C holder ↔ (∀ o, W.actor (holder o)) ∧ ∀ l ∈ C.feasible,
      (∀ o, ∃ o', holder o' ≠ holder o ∧ C.checks l o' o) ∧
      (∀ a, C.coercive a → ∃ o o', holder o ≠ holder o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) :=
  ⟨fun hP => ⟨hP.holder_actor, fun _ hl => triage_checks_vacuous hT hP hl⟩,
    fun ⟨hA, hC⟩ => ⟨hA, fun l hl o hn => absurd ((hC l hl).1 o) hn,
      fun l hl a ha hn => absurd ((hC l hl).2 a ha) hn⟩⟩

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

theorem oneEarth_animal_weight_eq (hE : Environment.OneEarth C) {b b' : W.Being} (hb : W.kind b = .animal)
    (hs' : W.Single b') : C.standing (W.lineage b) = C.standing (W.lineage b') := by
  have h1 := Contract.copies_mul_chance (C := C) b
  have h2 := Contract.copies_mul_chance (C := C) b'
  rw [EqualRights.copies_single (Or.inr hb)] at h1
  rw [EqualRights.copies_single (Or.inl hs')] at h2
  have h3 := hE.chance_eq b b'
  push_cast at h1 h2
  linarith

theorem oneEarth_single_copy (hE : Environment.OneEarth C) {b b' : W.Being} (hb : W.kind b ≠ .animal)
    (hb' : W.kind b' = .human) (hs' : W.Single b') : copies b = 1 := by
  have h := C.persons_equal b b' hb (by rw [hb']; decide)
  have h1 := Contract.copies_mul_chance (C := C) b
  have h2 := Contract.copies_mul_chance (C := C) b'
  rw [EqualRights.copies_single (Or.inl hs')] at h2
  have h3 := hE.chance_eq b b'
  have hc := C.chance_pos b'
  rw [h3] at h1
  push_cast at h2
  have key : ((copies b : ℝ) - 1) * C.chance b' = 0 := by linarith
  rcases mul_eq_zero.1 key with h4 | h4
  · have : (copies b : ℝ) = 1 := by linarith
    exact_mod_cast this
  · linarith

theorem premisesV2_forces {I : Institutions C} {l : C.Law} (hp : Derived.PremisesV2 C I l) :
    (∀ l' ∈ C.feasible, (∀ o, ∃ o', I.holder o' ≠ I.holder o ∧ C.checks l' o' o) ∧
      (∀ a, C.coercive a → ∃ o o', I.holder o ≠ I.holder o' ∧ o ∈ C.needs l' a ∧ o' ∈ C.needs l' a)) ∧
    (∀ l' ∈ C.feasible, C.ProtectsEnvForGood l') ∧
    (∀ b b' : W.Being, W.kind b = .animal → W.kind b' = .human → W.Single b' →
      C.standing (W.lineage b) = C.standing (W.lineage b')) := by
  obtain ⟨e0, t, a, c, ρ, hP, hM, lS, hSf, hS⟩ := hp.environment
  exact ⟨fun _ hl' => triage_checks_vacuous hp.triage hp.checks hl',
    fun _ hl' => triage_protectsEnvForGood hp.triage hp.one_earth hP hM hSf hS hl',
    fun _ _ hb _ hs' => oneEarth_animal_weight_eq hp.one_earth hb hs'⟩

end Forces

section Kit

variable {W : World} {C : Contract W}

theorem not_spares_of_no_suffering {l : C.Law} (h0 : ∀ s b, C.suffering l s b = 0) (l' : C.Law) :
    ¬ Suffering.Spares C l' l := by
  rintro ⟨-, s, b, h⟩
  rw [h0] at h
  exact absurd h (not_lt.2 (C.suffering_nonneg l' s b))

theorem triageAt_of_no_suffering {l : C.Law} (h0 : ∀ s b, C.suffering l s b = 0) : Suffering.TriageAt C l where
  goods_fixed l' h := absurd h (not_spares_of_no_suffering h0 l')
  stateless s s' b := by rw [h0, h0]
  stateless_sparing l' h := absurd h (not_spares_of_no_suffering h0 l')
  one_victim s b _ h := by rw [h0] at h; exact absurd h (lt_irrefl 0)
  one_victim_sparing l' h := absurd h (not_spares_of_no_suffering h0 l')
  victims_equal l' h := absurd h (not_spares_of_no_suffering h0 l')
  suffering_first l' h := absurd h (not_spares_of_no_suffering h0 l')

theorem mattersEnough_of_amenity {ê t : ℝ} (hg : ∀ b x e, 0 ≤ x → 0 ≤ e → C.good b x e ≤ t + (e - ê))
    (hr : ∀ e, 0 ≤ e → C.regen .earth e ≤ C.regen .earth ê) : Environment.MattersEnough C ê t 0 1 0 where
  tangents :=
    { a_nonneg := le_rfl
      good_le := fun b x e hx he => by linarith [hg b x e hx he]
      regen_le := fun e he => by linarith [hr e he] }
  margin := by norm_num

end Kit

namespace V3

open Environment (animalWorld kindA chanceA)

structure LawV where
  right : Bool
  measure : Bool
  check : Bool
  level : Fin 2
  liberty : Bool
  sustain : Bool

def lStar : LawV := ⟨true, true, true, 0, true, true⟩

noncomputable def penV (l : LawV) : ℝ :=
  (if l.right then 0 else 1) + (if l.measure then 0 else 1) + (if l.level = 0 then 0 else 1) +
    (if l.liberty then 0 else 1)

noncomputable def harmV (check : Bool) (s : Fin 3) (b : ℕ × Bool) : ℝ :=
  if check = false ∧ s = 0 ∧ b = (1, false) then 6 else 0

noncomputable def sufV (l : LawV) (s : Fin 3) (b : ℕ × Bool) : ℝ :=
  (if b = (0, false) then penV l else 0) + harmV l.check s b

noncomputable def useV (k e : Bool) : ℕ → ℝ
  | 0 => (if k then 1 else 0) + (if e then 0 else 2)
  | _ + 1 => if e then 0 else 2

noncomputable def envV (k e : Bool) : ℕ → ℝ
  | 0 => 2
  | n + 1 => 3 - useV k e n

noncomputable def envP (l : LawV) : Place → ℕ → ℝ
  | .earth, n => envV l.check l.sustain n
  | .colony _, _ => 3

noncomputable def useP (l : LawV) : Place → ℕ → ℝ
  | .earth, n => useV l.check l.sustain n
  | .colony _, _ => 0

noncomputable def welfareV (l : LawV) (s : Fin 3) (b : ℕ × Bool) : ℝ :=
  envV l.check l.sustain b.1 - sufV l s b

theorem penV_nonneg (l : LawV) : 0 ≤ penV l := by
  unfold penV; split_ifs <;> norm_num

theorem harmV_nonneg (k : Bool) (s : Fin 3) (b : ℕ × Bool) : 0 ≤ harmV k s b := by
  unfold harmV; split_ifs <;> norm_num

theorem sufV_nonneg (l : LawV) (s : Fin 3) (b : ℕ × Bool) : 0 ≤ sufV l s b := by
  unfold sufV
  have := penV_nonneg l
  have := harmV_nonneg l.check s b
  split_ifs <;> linarith

theorem useV_nonneg (k e : Bool) (n : ℕ) : 0 ≤ useV k e n := by
  rcases n with _ | n <;> simp only [useV] <;> split_ifs <;> norm_num

theorem useV_le (k e : Bool) (n : ℕ) : useV k e n ≤ 3 := by
  rcases n with _ | n <;> simp only [useV] <;> split_ifs <;> norm_num

theorem envV_nonneg (k e : Bool) (n : ℕ) : 0 ≤ envV k e n := by
  rcases n with _ | n
  · norm_num [envV]
  · simp only [envV]; linarith [useV_le k e n]

theorem useP_nonneg (l : LawV) (p : Place) (n : ℕ) : 0 ≤ useP l p n := by
  cases p
  · exact useV_nonneg _ _ n
  · exact le_rfl

theorem envP_nonneg (l : LawV) (p : Place) (n : ℕ) : 0 ≤ envP l p n := by
  cases p
  · exact envV_nonneg _ _ n
  · norm_num [envP]

theorem envP_step (l : LawV) (p : Place) (n : ℕ) : envP l p (n + 1) = 3 - useP l p n := by
  cases p
  · rfl
  · norm_num [envP, useP]

noncomputable abbrev contractV : Contract animalWorld :=
  Assemble.assemble LawV Set.univ
    { State := Fin 3, states := Finset.univ, bad := fun s b => b.2 = false ∧ b.1 % 3 = s.val
      bad_actor := fun _ _ h => h.1
      some_bad := fun s => ⟨(s.val, false), rfl, Nat.mod_eq_of_lt s.isLt⟩
      some_good := fun s => ⟨(s.val + 1, false), rfl, fun h => by
        have h2 : (s.val + 1) % 3 = s.val := h.2
        have h3 := s.isLt
        omega⟩
      bad_possible := fun b hb => ⟨⟨⟨b.1 % 3, Nat.mod_lt _ (by norm_num)⟩, hb, rfl⟩,
        ⟨⟨(b.1 + 1) % 3, Nat.mod_lt _ (by norm_num)⟩, fun h => by
          have h2 : b.1 % 3 = (b.1 + 1) % 3 := h.2
          omega⟩⟩
      chance := chanceA, chance_pos := fun b => by rcases b with ⟨n, _ | _⟩ <;> norm_num [chanceA]
      standing := chanceA
      standing_split := fun L => by
        have h : (animalWorld.finite_lineage L).toFinset = {L} := by ext b; simp
        rw [h, Finset.sum_singleton]
      copies_equal := fun b b' h => by rw [show b = b' from h]
      persons_equal := fun b b' hb hb' => by
        rcases b with ⟨n, _ | _⟩ <;> rcases b' with ⟨n', _ | _⟩ <;> simp_all [kindA, chanceA]
      animal_lower := fun b b' hb hb' => by
        apply le_of_lt
        rcases b with ⟨n, _ | _⟩ <;> rcases b' with ⟨n', _ | _⟩ <;> simp [kindA] at hb hb'
        norm_num [chanceA] }
    { welfare := welfareV, suffering := sufV, share := fun _ _ _ => 0, good := fun _ _ e => e
      env := fun l _ p n => envP l p n, use := fun l _ p n => useP l p n, regen := fun _ _ => 3
      suffering_nonneg := sufV_nonneg, welfare_eq := fun _ _ _ => rfl
      good_mono_share := fun _ _ _ _ _ => le_rfl, good_mono_env := fun _ _ _ _ h => h
      use_nonneg := fun l _ p n => useP_nonneg l p n, env_nonneg := fun l _ p n => envP_nonneg l p n
      env_step := fun l _ p n => envP_step l p n, regen_mono := fun _ _ _ _ => le_rfl
      budget := fun l _ p n _ _ => by simp [useP_nonneg] }
    (N := { holds := fun l b _ => l.right = true ∨ b ≠ (0, false)
            free := fun l b _ => l.liberty = true ∨ b ≠ (0, false), inForce := fun l _ => l.measure = true
            without := fun l _ => {l with measure := false}, without_feasible := fun _ _ _ _ => Set.mem_univ _
            Office := Fin 2, coercive := fun _ => True
            checks := fun l o' o => (o' = 1 ∧ o = 0 ∧ l.check = true) ∨ (o' = 0 ∧ o = 1)
            needs := fun l _ => if l.check then Set.univ else {0}, Level := Fin 2, smaller := fun j k => j < k
            assigned := fun l _ => l.level, smaller_scope := fun _ _ _ => subset_rfl
            smaller_irrefl := fun j => lt_irrefl j })

noncomputable def instV : Institutions contractV where
  lift l _ _ := {l with liberty := true}
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  exact l b x hx _ := by
    have hb : b = (0, false) := by by_contra h; exact hx (Or.inr h)
    subst hb
    exact { frees := Or.inl rfl
            free_else := fun c _ hc => iff_of_true (Or.inl rfl) (Or.inr fun e => hc ⟨e, Subsingleton.elim _ _⟩)
            holds_eq := fun _ _ => Iff.rfl, checks_eq := fun _ _ => Iff.rfl, needs_eq := fun _ => rfl
            assigned_eq := fun _ => rfl, inForce_eq := fun _ => Iff.rfl }
  feasible_of_exact _ _ _ _ _ _ _ _ := Set.mem_univ _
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

@[simp] theorem welfare_def (l : LawV) (s : Fin 3) (b : ℕ × Bool) : contractV.welfare l s b = welfareV l s b := rfl

@[simp] theorem suffering_def (l : LawV) (s : Fin 3) (b : ℕ × Bool) : contractV.suffering l s b = sufV l s b := rfl

@[simp] theorem prob_def (s : Fin 3) : contractV.prob s = 1 := rfl

@[simp] theorem states_def : contractV.states = Finset.univ := rfl

@[simp] theorem chance_def (b : ℕ × Bool) : contractV.chance b = chanceA b := rfl

@[simp] theorem bad_iff (s : Fin 3) (b : ℕ × Bool) : contractV.bad s b ↔ b.2 = false ∧ b.1 % 3 = s.val := Iff.rfl

@[simp] theorem holder_def (o : Fin 2) : instV.holder o = (o.val, false) := rfl

theorem same_iff {b b' : ℕ × Bool} : instV.toControl.Same b b' ↔ b = b' :=
  ⟨fun h => h.elim id id, fun h => Or.inl (congrArg _ h)⟩

theorem not_same_01 : ¬ instV.toControl.Same (instV.holder 0) (instV.holder 1) := fun h => by
  rw [same_iff] at h; simp at h

theorem not_same_10 : ¬ instV.toControl.Same (instV.holder 1) (instV.holder 0) := fun h => by
  rw [same_iff] at h; simp at h

theorem stops_iff (s : Fin 3) :
    (contractV.bad s (instV.holder 0) ∧ ¬ contractV.bad s (instV.holder 1)) ↔ s = 0 := by
  fin_cases s <;> simp

theorem suffering_star (s : Fin 3) (b : ℕ × Bool) : contractV.suffering lStar s b = 0 := by
  simp [sufV, penV, harmV, lStar]

theorem floor_star : contractV.Floor 2 lStar := fun s b => by
  have h0 : sufV lStar s b = 0 := suffering_star s b
  show 2 ≤ welfareV lStar s b
  unfold welfareV
  rw [h0]
  rcases b with ⟨_ | _ | n, d⟩ <;> norm_num [envV, useV, lStar]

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

theorem below_of_noCheck {l : LawV} (h : l.check = false) : contractV.welfare l 0 (1, false) < 2 := by
  obtain ⟨r, m, k, v, y, e⟩ := l
  subst h
  cases e <;> norm_num [welfareV, sufV, harmV, envV, useV]

theorem star_veiled : contractV.VeiledProtects lStar :=
  Contract.veiledProtects_of_zero fun s b => by show sufV lStar s b = 0; simp [sufV, penV, harmV, lStar]

theorem justified_star : contractV.Justified lStar := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases h : l'.check
  · exact Contract.not_superior_of_floor floor_star ⟨0, (1, false), below_of_noCheck h⟩
  · exact Contract.not_superior_of_le (le_star h)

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

theorem prevented_eq (l : LawV) (hl : l.check = false) (s : Fin 3) (b : ℕ × Bool) :
    (remedyV l hl).prevented s b = harmV false s b := by
  unfold Checks.Remedy.prevented harmV
  fin_cases s <;> simp [remedyV]

theorem worth (l : LawV) (hl : l.check = false) : (remedyV l hl).Worth := by
  unfold Checks.Remedy.Worth Checks.Remedy.burden Checks.Remedy.gain
  simp only [prevented_eq]
  simp [remedyV, harmV, chanceA]
  norm_num

theorem wp_eq (l : LawV) (hl : l.check = false) (s : Fin 3) (b : ℕ × Bool) (hb : b.1 = 1) :
    contractV.welfare l s b + (remedyV l hl).prevented s b = envV false l.sustain 1 := by
  rw [prevented_eq]
  obtain ⟨n, d⟩ := b
  simp only at hb
  subst hb
  simp [welfareV, sufV, hl]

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

theorem welfare_right {l : LawV} (h : l.right = false) (s : Fin 3) (c : ℕ × Bool) :
    contractV.welfare {l with right := true} s c = contractV.welfare l s c + if c = (0, false) then 1 else 0 := by
  obtain ⟨r, m, k, v, y, e⟩ := l
  subst h
  by_cases hc : c = (0, false) <;> simp [welfareV, sufV, penV, hc]
  ring

theorem welfare_measure {l : LawV} (h : l.measure = true) (s : Fin 3) (c : ℕ × Bool) :
    contractV.welfare {l with measure := false} s c = contractV.welfare l s c - if c = (0, false) then 1 else 0 := by
  obtain ⟨r, m, k, v, y, e⟩ := l
  subst h
  by_cases hc : c = (0, false) <;> simp [welfareV, sufV, penV, hc]
  ring

theorem welfare_level (l : LawV) (s : Fin 3) (c : ℕ × Bool) :
    contractV.welfare {l with level := 0} s c = contractV.welfare {l with level := 1} s c +
      if c = (0, false) then 1 else 0 := by
  obtain ⟨r, m, k, v, y, e⟩ := l
  by_cases hc : c = (0, false) <;> simp [welfareV, sufV, penV, hc]
  ring

theorem welfare_liberty {l : LawV} (h : l.liberty = false) (s : Fin 3) (c : ℕ × Bool) :
    contractV.welfare {l with liberty := true} s c = contractV.welfare l s c + if c = (0, false) then 1 else 0 := by
  obtain ⟨r, m, k, v, y, e⟩ := l
  subst h
  by_cases hc : c = (0, false) <;> simp [welfareV, sufV, penV, hc]
  ring

theorem le_liberty (l : LawV) (s : Fin 3) (c : ℕ × Bool) :
    contractV.welfare l s c ≤ contractV.welfare {l with liberty := true} s c := by
  cases h : l.liberty
  · rw [welfare_liberty h]
    split_ifs <;> norm_num
  · obtain ⟨r, m, k, v, y, e⟩ := l
    simp only at h
    subst h
    exact le_rfl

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

theorem premiseAmong (alike : ℕ × Bool → ℕ × Bool → Prop) : EqualRights.PremiseAmong contractV alike :=
  ⟨fun r => Or.inl (nonRival r)⟩

theorem measuresMatter : Proportionality.MeasuresMatter contractV :=
  ⟨fun l m hm hidle => by
    have h := hidle 0 (0, false)
    rw [show contractV.without l m = {l with measure := false} from rfl, welfare_measure hm] at h
    simp at h⟩

theorem reassign : Subsidiarity.Reassign contractV instV.move instV.can where
  feasible _ _ _ _ _ := Set.mem_univ _
  assigned _ _ _ := rfl
  self _ _ _ _ := rfl
  twice _ _ _ _ _ _ := rfl

theorem level_paretoBetter (l : LawV) (t : Unit) :
    contractV.ParetoBetter (instV.move l t 0) (instV.move l t 1) :=
  ⟨fun s c => by
    show contractV.welfare {l with level := 1} s c ≤ contractV.welfare {l with level := 0} s c
    rw [welfare_level]; split_ifs <;> norm_num,
  0, (0, false), by
    show contractV.welfare {l with level := 1} 0 (0, false) < contractV.welfare {l with level := 0} 0 (0, false)
    rw [welfare_level, ite_eq_left rfl]; linarith⟩

theorem capable_all (j : Fin 2) (t : Unit) : Contract.Capable contractV instV.move instV.can j t := by
  refine ⟨fun _ _ => trivial, trivial, fun l _ k hjk _ => ?_⟩
  obtain ⟨rfl, rfl⟩ := smaller_eq (show j < k from hjk)
  exact Contract.prefers_of_le (level_paretoBetter l t).1

theorem devolution : Subsidiarity.DevolutionC contractV instV.move instV.can :=
  ⟨fun l _ t j k hjk _ _ => by
    obtain ⟨rfl, rfl⟩ := smaller_eq (show j < k from hjk)
    exact (Contract.superior_of_paretoBetter (level_paretoBetter l t)).2⟩

theorem unable : Subsidiarity.UnableC contractV instV.move instV.can :=
  ⟨fun _ _ t hn => absurd (capable_all _ t) hn⟩

theorem not_spares (l' : LawV) : ¬ Suffering.Spares contractV l' lStar :=
  not_spares_of_no_suffering (C := contractV) suffering_star l'

theorem triageAt : Suffering.TriageAt contractV lStar := triageAt_of_no_suffering suffering_star

theorem sovereign : Freedom.Sovereign contractV instV.competent instV.lift :=
  ⟨fun l b _ s _ _ _ _ => le_liberty l s b⟩

theorem oneEarthGen : Environment.OneEarthGen contractV :=
  Environment.oneEarthGen_of_chanceA contractV (fun _ => rfl) ⟨0⟩

theorem presentEnv : PresentEnv contractV 2 := ⟨fun _ _ => rfl⟩

theorem mattersEnough : Environment.MattersEnough contractV 2 2 0 1 0 :=
  mattersEnough_of_amenity (fun _ _ e _ _ => show e ≤ 2 + (e - 2) by linarith) (fun _ _ => le_rfl)

theorem pBad_eq {b : ℕ × Bool} (hb : animalWorld.actor b) : contractV.pBad b = 1 := by
  replace hb : b.2 = false := hb
  simp only [Contract.pBad, Finset.sum_filter, Fin.sum_univ_three]
  have h : b.1 % 3 = 0 ∨ b.1 % 3 = 1 ∨ b.1 % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [h, hb]

theorem badMinority : BadMinority contractV :=
  ⟨fun b hb => by
    rw [pBad_eq hb]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num⟩

theorem animal_and_person : ∃ b b', animalWorld.kind b = .animal ∧ animalWorld.kind b' = .human :=
  ⟨(0, true), (0, false), rfl, rfl⟩

def lNoCheck : LawV := {lStar with check := false}

def lDeplete : LawV := {lStar with sustain := false}

theorem not_checkedC {l : LawV} (h : l.check = false) : ¬ contractV.CheckedC instV.holder instV.toControl l := by
  intro hc
  obtain ⟨o', -, h1 | h1⟩ := hc.1 0
  · rw [h] at h1; exact absurd h1.2.2 (by decide)
  · exact absurd h1.2 (by decide)

theorem not_forGood {l : LawV} (h : l.sustain = false) : ¬ contractV.ProtectsEnvForGood l := by
  refine fun hp => hp ⟨1, one_pos, fun s => Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨r, m, c, v, y, e⟩ := l
  subst h
  show envV c false (k + 1) ≤ envV c false 0 - 1
  rcases k with _ | k <;> cases c <;> norm_num [envV, useV]

theorem checks_bite : ∃ l' ∈ contractV.feasible, ¬ contractV.CheckedC instV.holder instV.toControl l' :=
  ⟨lNoCheck, Set.mem_univ _, not_checkedC rfl⟩

theorem environment_bite : ∃ l' ∈ contractV.feasible, ¬ contractV.ProtectsEnvForGood l' :=
  ⟨lDeplete, Set.mem_univ _, not_forGood rfl⟩

theorem noCheck_rejected :
    ¬ contractV.Justified lNoCheck ∧ ¬ contractV.ParetoBetter lStar lNoCheck := by
  refine ⟨fun h => h.2 lStar (Set.mem_univ _) ((remedyV lNoCheck rfl).superior (progressive _ _) (worth _ _)),
    fun h => ?_⟩
  have h1 := h.1 0 (1, true)
  norm_num [welfareV, sufV, harmV, envV, useV, lNoCheck, lStar] at h1

theorem deplete_rejected : ¬ contractV.Justified lDeplete := by
  refine fun h => h.2 lStar (Set.mem_univ _) (Contract.superior_of_paretoBetter ⟨fun s b => ?_, 0, (2, false), ?_⟩)
  · have h1 := sufV_nonneg lDeplete s b
    have h0 : sufV lStar s b = 0 := suffering_star s b
    have h2 : sufV lDeplete s b = 0 := by simp [sufV, penV, harmV, lDeplete, lStar]
    simp only [welfareV, h0, h2]
    rcases b with ⟨_ | _ | n, d⟩ <;> norm_num [envV, useV, lDeplete, lStar]
  · norm_num [welfareV, sufV, penV, harmV, envV, useV, lDeplete, lStar]

def lBad : LawV := ⟨false, true, false, 1, false, false⟩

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
    rcases h 0 (0, false) lStar (Set.mem_univ _) hs with hc | hw | ⟨b', -, hb'⟩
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

theorem premisesV3_consistent :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law),
      C.Justified l ∧ Derived.PremisesV3 C I l ∧ BadMinority C ∧
      (∃ b b', W.kind b = .animal ∧ W.kind b' = .human) ∧
      (∃ l' ∈ C.feasible, ¬ C.CheckedC I.holder I.toControl l') ∧
      (∃ l' ∈ C.feasible, ¬ C.ProtectsEnvForGood l') :=
  ⟨_, V3.contractV, V3.instV, V3.lStar, V3.justified_star, V3.premisesV3, V3.badMinority, V3.animal_and_person,
    V3.checks_bite, V3.environment_bite⟩

theorem principlesV3_joint :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law),
      C.Justified l ∧ Derived.PremisesV3 C I l ∧ PrinciplesV3 C I l ∧ BadMinority C ∧
      (∃ b b', W.kind b = .animal ∧ W.kind b' = .human) ∧
      (∃ l' ∈ C.feasible, ¬ C.CheckedC I.holder I.toControl l') ∧
      (∃ l' ∈ C.feasible, ¬ C.ProtectsEnvForGood l') :=
  ⟨_, V3.contractV, V3.instV, V3.lStar, V3.justified_star, V3.premisesV3,
    Derived.justified_principlesV3 V3.instV V3.justified_star V3.premisesV3, V3.badMinority,
    V3.animal_and_person, V3.checks_bite, V3.environment_bite⟩

namespace V4

open V3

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

theorem fund_victims : fund.victims.Nonempty := ⟨(1, false), Finset.mem_singleton_self _⟩

theorem fund_pays_harm (l : LawV) (s : Fin 3) : fund.payout l s (1, false) = harmV l.check s (1, false) := by
  simp [fund]

theorem fund_levy (l : LawV) (s : Fin 3) :
    ∑ b ∈ fund.payers, fund.levy l s b = harmV l.check s (1, false) := by
  rw [fund.levy_total]
  simp [fund]

def permitsV (l : LawV) : Prop := l.check = false

noncomputable abbrev rulesV : List (Set LawV) :=
  contractV.TRulesV4 instV.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permitsV

theorem star_meets_rules : ∀ R ∈ rulesV, lStar ∈ R := by
  intro R hR
  simp only [rulesV, Contract.TRulesV4, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl
  · exact Contract.mem_paternalismRules_of_free instV.toLiberties fun _ _ => Or.inl rfl
  · show ¬ permitsV lStar
    simp [permitsV, lStar]

theorem star_mem_orderL : lStar ∈ contractV.OrderL instV 2 rulesV := by
  have hP := Derived.justified_principlesV3 instV justified_star V3.premisesV3
  exact Contract.mem_stepFloor (Contract.justifiedRules_of_justified justified_star star_meets_rules)
    star_veiled (Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl)
    hP.checks_and_balances hP.equal_rights floor_star

theorem torture_bites :
    (∃ l ∈ contractV.feasible, permitsV l) ∧ ∀ l ∈ contractV.OrderL instV 2 rulesV, ¬ permitsV l := by
  refine ⟨⟨lNoCheck, Set.mem_univ _, rfl⟩, fun l hl => ?_⟩
  have h := Contract.orderL_mem_rules hl ⟨lStar, Set.mem_univ _, star_meets_rules⟩
  exact h (Contract.TortureRule contractV permitsV) (by simp [rulesV, Contract.TRulesV4])

end V4

theorem premisesV4_consistent :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law) (F : Fund C) (permits : C.Law → Prop),
      C.Justified l ∧ Derived.PremisesV3 C I l ∧ BadMinority C ∧ F.victims.Nonempty ∧
      l ∈ C.OrderL I 2 (C.TRulesV4 I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits) ∧
      (∃ l' ∈ C.feasible, permits l') ∧
      (∃ l' ∈ C.feasible, ¬ C.CheckedC I.holder I.toControl l') ∧
      (∃ l' ∈ C.feasible, ¬ C.ProtectsEnvForGood l') :=
  ⟨_, V3.contractV, V3.instV, V3.lStar, V4.fund, V4.permitsV, V3.justified_star, V3.premisesV3, V3.badMinority,
    V4.fund_victims, V4.star_mem_orderL, V4.torture_bites.1, V3.checks_bite, V3.environment_bite⟩

namespace V5

open V3 V4
open Environment (animalWorld kindA chanceA)

def killsV (l : LawV) : Prop := l.measure = false

noncomputable abbrev rulesV5 : List (Set LawV) :=
  contractV.TRulesV5 instV.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permitsV killsV

theorem star_meets_rules5 : ∀ R ∈ rulesV5, lStar ∈ R := by
  intro R hR
  simp only [rulesV5, Contract.TRulesV5, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact Contract.mem_paternalismRules_of_free instV.toLiberties fun _ _ => Or.inl rfl
  · show ¬ permitsV lStar
    simp [permitsV, lStar]
  · show ¬ killsV lStar
    simp [killsV, lStar]

theorem star_mem_orderL : lStar ∈ contractV.OrderL instV 2 rulesV5 := by
  have hP := Derived.justified_principlesV3 instV justified_star V3.premisesV3
  exact Contract.mem_stepFloor (Contract.justifiedRules_of_justified justified_star star_meets_rules5)
    star_veiled (Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl)
    hP.checks_and_balances hP.equal_rights floor_star

theorem orderL_meets {l : LawV} (hl : l ∈ contractV.OrderL instV 2 rulesV5) : ∀ R ∈ rulesV5, l ∈ R :=
  Contract.orderL_mem_rules hl ⟨lStar, Set.mem_univ _, star_meets_rules5⟩

theorem paternalism_bites :
    lBad ∉ contractV.PaternalismRules instV.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧
      ∀ l ∈ contractV.OrderL instV 2 rulesV5,
        l ∈ contractV.PaternalismRules instV.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) := by
  refine ⟨fun h => h.1 (0, false) () (by simp [lBad]) (Set.mem_univ _) ?_, fun l hl =>
    orderL_meets hl _ (by simp [rulesV5, Contract.TRulesV5])⟩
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

theorem torture_bites :
    (∃ l ∈ contractV.feasible, permitsV l) ∧ ∀ l ∈ contractV.OrderL instV 2 rulesV5, ¬ permitsV l :=
  ⟨⟨lNoCheck, Set.mem_univ _, rfl⟩, fun l hl =>
    orderL_meets hl (Contract.TortureRule contractV permitsV) (by simp [rulesV5, Contract.TRulesV5])⟩

theorem sacrifice_bites :
    (∃ l ∈ contractV.feasible, killsV l) ∧ ∀ l ∈ contractV.OrderL instV 2 rulesV5, ¬ killsV l :=
  ⟨⟨{lStar with measure := false}, Set.mem_univ _, rfl⟩, fun l hl =>
    orderL_meets hl (Contract.SacrificeRule contractV killsV) (by simp [rulesV5, Contract.TRulesV5])⟩

theorem kind_zero : animalWorld.kind (0, false) = .human := rfl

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

noncomputable def capV (b : ℕ × Bool) : ℝ := if b.2 then 0 else 1

theorem byCapacity : ByCapacity contractV capV (fun x => (1 + x) / 3) := by
  refine ⟨fun x y h => by linarith, fun b => ?_⟩
  rcases b with ⟨n, _ | _⟩ <;> norm_num [capV, Environment.chanceA]

end V5

theorem premisesV5_consistent :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law) (F : Fund C) (permits kills : C.Law → Prop)
      (h : W.Being) (hh : W.kind h = .human) (cap : W.Being → ℝ) (w : ℝ → ℝ),
      C.Justified l ∧ Derived.PremisesV3 C I l ∧ BadMinority C ∧ (∃ a, W.kind a = .animal) ∧ F.victims.Nonempty ∧
      l ∈ C.OrderL I 2 (C.TRulesV5 I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits kills) ∧
      (∃ l' ∈ C.feasible, l' ∉ C.PaternalismRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False)) ∧
      (∃ l' ∈ C.feasible, permits l') ∧ (∃ l' ∈ C.feasible, kills l') ∧
      (∀ l' ∈ C.OrderL I 2 (C.TRulesV5 I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits kills),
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

namespace V6

open V3 V4 V5
open Environment (animalWorld kindA chanceA)

def lNoRight : LawV := {lStar with right := false}

theorem welfare_noRight (s : Fin 3) (c : ℕ × Bool) :
    contractV.welfare lStar s c = contractV.welfare lNoRight s c + if c = (0, false) then 1 else 0 :=
  welfare_right (l := lNoRight) rfl s c

theorem spares : Contract.Spares contractV lNoRight lStar (fun _ c => if c = (0, false) then 1 else 0) :=
  ⟨fun s c => by rw [welfare_noRight s c]; ring, fun _ c => by split_ifs <;> norm_num,
    ⟨0, (0, false), by simp⟩⟩

theorem noRight_not_justified : ¬ contractV.Justified lNoRight :=
  spares.not_justified (Set.mem_univ _)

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

theorem waste : Contract.Waste contractV {(0, false)} lNoRight lStar :=
  socialCost.toWaste (by norm_num)

theorem tenancy : Contract.Tenancy contractV lNoRight lStar (1, false) (0, false) :=
  ⟨by decide, fun s => by rw [welfare_noRight]; simp, ⟨0, by rw [welfare_noRight]; simp⟩,
    fun s => by rw [welfare_noRight]; simp,
    fun s c hc _ => by rw [welfare_noRight]; simp [hc]⟩

theorem continues : Contract.Continues contractV :=
  Catastrophe.continues_of_humans contractV fun n => ⟨(n, false), rfl, rfl, fun _ h => h⟩

theorem badTogether : Contract.BadTogether contractV (0, false) (0, false) :=
  Contract.BadTogether.refl _

noncomputable def furtherV : Set LawV := contractV.TortureRule permitsV ∩ contractV.SacrificeRule killsV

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
    star_veiled (Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl)
    hP.checks_and_balances hP.equal_rights floor_star

theorem orderR_meets {l : LawV}
    (hl : l ∈ contractV.OrderR instV 2 (fun _ _ _ => False) (fun _ _ _ => False) furtherV) : l ∈ furtherV :=
  Contract.orderR_no_derogation hl
    ⟨lStar, ⟨Contract.mem_paternalismRules_of_free instV.toLiberties fun _ _ => Or.inl rfl,
      by show ¬ permitsV lStar; simp [permitsV, lStar], by show ¬ killsV lStar; simp [killsV, lStar]⟩,
      Set.mem_univ _⟩

end V6

theorem premisesV6_consistent :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law) (F : Fund C) (permits kills : C.Law → Prop)
      (h : W.Being) (hh : W.kind h = .human) (cap : W.Being → ℝ) (w : ℝ → ℝ) (l₀ : C.Law)
      (d : C.State → W.Being → ℝ) (G : Finset W.Being) (κ : C.State → ℝ) (host b : W.Being),
      C.Justified l ∧ Derived.PremisesV3 C I l ∧ BadMinority C ∧ (∃ a, W.kind a = .animal) ∧ F.victims.Nonempty ∧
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
        ¬ permits l' ∧ ¬ kills l') :=
  ⟨_, V3.contractV, V3.instV, V3.lStar, V4.fund, V4.permitsV, V5.killsV, (0, false), V5.kind_zero, V5.capV,
    fun x => (1 + x) / 3, V6.lNoRight, _, _, _, (1, false), (0, false),
    V3.justified_star, V3.premisesV3, V3.badMinority, ⟨(0, true), rfl⟩, V4.fund_victims,
    V5.star_mem_orderL, ⟨V3.lBad, Set.mem_univ _, V5.paternalism_bites.1⟩, V5.torture_bites.1, V5.sacrifice_bites.1,
    fun l' hl' => ⟨V5.paternalism_bites.2 l' hl', V5.torture_bites.2 l' hl', V5.sacrifice_bites.2 l' hl'⟩,
    V5.openWorld.1, V5.byCapacity, V3.checks_bite, V3.environment_bite,
    V6.spares, V6.noRight_not_justified, V6.socialCost, V6.waste, V6.tenancy, V6.continues, V6.badTogether,
    V6.star_mem_orderR, fun _ hl' => V6.orderR_meets hl'⟩

namespace V7

open V3 V4 V5 V6
open Environment (animalWorld kindA chanceA)

theorem welfare_star_zero (s : Fin 3) : contractV.welfare lStar s (0, false) = 2 := by
  simp [welfareV, sufV, harmV, penV, envV, lStar]

theorem unharmed : Contract.Unharmed contractV lNoRight lStar (0, false) := fun s c hc => by
  rw [welfare_noRight s c, ite_eq_right hc, add_zero]

theorem paretoBetter_one : contractV.ParetoBetter lStar lNoRight :=
  Contract.paretoBetter_of_one unharmed (fun s => by rw [welfare_noRight s]; simp)
    ⟨0, by rw [welfare_noRight 0]; simp⟩

def provV (l : LawV) : Fin 4 → Prop
  | 0 => l.right = true
  | 1 => l.measure = true
  | 2 => l.level = 0
  | 3 => l.liberty = true

theorem alloc (l : LawV) :
    Contract.Alloc contractV {(0, false)} l Finset.univ (fun _ => -2) (fun _ _ => 1) (fun _ i => provV l i) := by
  refine ⟨fun s => ?_⟩
  rw [Contract.total, Finset.sum_singleton]
  obtain ⟨r, m, k, v, y, e⟩ := l
  simp only [Fin.sum_univ_four, provV, Contract.gated]
  cases r <;> cases m <;> cases y <;> fin_cases v <;> simp [welfareV, sufV, penV, harmV, envV] <;> norm_num

theorem alloc_star :
    Contract.Alloc contractV {(0, false)} lStar Finset.univ (fun _ => -2) (fun _ _ => 1)
      (fun s i => 0 < (fun (_ : Fin 3) (_ : Fin 4) => (1 : ℝ)) s i) := by
  refine ⟨fun s => ?_⟩
  rw [Contract.total, Finset.sum_singleton, welfare_star_zero]
  simp only [Fin.sum_univ_four, Contract.gated, zero_lt_one, ↓reduceIte]
  norm_num

theorem sorting :
    Contract.Sorting (fun (_ : Fin 3) (_ : Fin 4) => (1 : ℝ))
      (fun s i => 0 < (fun (_ : Fin 3) (_ : Fin 4) => (1 : ℝ)) s i) :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ h => absurd one_pos h⟩

theorem errs : ∃ _ : Fin 3, ∃ i ∈ (Finset.univ : Finset (Fin 4)),
    (provV lNoRight i ∧ ¬ (0 : ℝ) < 1 ∧ (1 : ℝ) < 0) ∨ ((0 : ℝ) < 1 ∧ ¬ provV lNoRight i ∧ (0 : ℝ) < 1) :=
  ⟨0, 0, Finset.mem_univ _, Or.inr ⟨one_pos, by simp [provV, lNoRight, lStar], one_pos⟩⟩

theorem sorting_waste : Contract.Waste contractV {(0, false)} lNoRight lStar :=
  sorting.waste (alloc lNoRight) alloc_star (fun s b _ => by
    rw [welfare_noRight s b]; split_ifs <;> norm_num) errs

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

theorem guardianCheck : Contract.GuardianCheck contractV (1, false) (0, false) lNoRight lStar :=
  ⟨fun s => by rw [welfare_noRight s]; simp, fun s _ => by rw [welfare_noRight s]; simp,
    fun s c hc => by rw [welfare_noRight s c, ite_eq_right hc, add_zero]⟩

theorem not_guardianCheck : ¬ Contract.GuardianCheck contractV (0, false) (1, false) lNoCheck lStar := by
  intro h
  have h1 := h.ward_le 1
  norm_num [welfareV, sufV, harmV, envV, useV, lNoCheck, lStar] at h1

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

theorem captured_real : welfareV lNoCheck 0 (1, false) < welfareV lNoCheck 1 (1, false) := by
  norm_num [welfareV, sufV, harmV, envV, useV, lNoCheck, lStar]

theorem controlTogether : Corporations.ControlTogether contractV instV.toControl := fun s b b' h => by
  rw [same_iff.1 h]

theorem copiesShareGen : Contract.CopiesShareGen animalWorld := fun b b' h => by
  rw [show b = b' from h]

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

def neverCreated (z : ℝ) : Population.NeverCreated contractV z where
  created _ _ := True
  absent _ _ _ h := absurd trivial h

def ccP : Population.Prospect (Fin 2) := ⟨{0}, fun _ => 1, fun i _ => if i = 0 then 2 else 0⟩

def ccQ : Population.Prospect (Fin 2) := ⟨{0, 1}, fun _ => 1, fun i _ => if i = 0 then 1 else 0⟩

theorem mean_one (φ : ℝ → ℝ) (P : Population.Prospect (Fin 2)) (hk : ∀ i, P.k i = 1) (i : Fin 2) :
    Population.mean φ P i = φ (P.u i 0) := by
  simp [Population.mean, hk]

end V7

theorem premisesV7_consistent :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law) (F : Fund C) (permits kills : C.Law → Prop)
      (h : W.Being) (hh : W.kind h = .human) (cap : W.Being → ℝ) (w : ℝ → ℝ) (l₀ l₁ : C.Law)
      (d : C.State → W.Being → ℝ) (G : Finset W.Being) (κ : C.State → ℝ) (host b : W.Being)
      (base : C.State → ℝ) (v : C.State → Fin 4 → ℝ) (go₀ : C.State → Fin 4 → Prop) (nv gv cv : W.Being → ℝ),
      C.Justified l ∧ Derived.PremisesV3 C I l ∧ BadMinority C ∧ (∃ a, W.kind a = .animal) ∧ F.victims.Nonempty ∧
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

theorem premisesV7_modules :

    (∃ (P Q : Population.Prospect (Fin 2)) (x j : Fin 2) (σ : Fin 2 → ℝ) (z : ℝ),
      x ∈ P.ex ∧ j ∉ P.ex ∧ Q.ex = insert j P.ex ∧ 0 < σ x ∧ 0 ≤ σ j ∧
      ∀ φ : ℝ → ℝ, StrictMono φ →
        (∀ i ∈ P.ex, i ≠ x → Population.mean φ Q i = Population.mean φ P i) ∧
        Population.mean φ Q x < Population.mean φ P x ∧ Population.mean φ Q j ≤ φ z ∧
        Population.cl σ φ z Q < Population.cl σ φ z P) ∧

    (∃ (W : World) (C : Contract W) (lN lR : C.Law),
      C.Superior lN lR ∧ ¬ C.Justified lR ∧ C.Justified lN ∧ BadMinority C) ∧

    (∃ (W : World) (C : Contract W) (k t : W.Being) (lA lB : C.Law),
      Contract.Harms C k t lA lB ∧ ¬ C.Justified lA ∧ BadMinority C) ∧

    (∃ (W : World) (C : Contract W) (k t : W.Being) (lU lC : C.Law),
      Contract.GuardianCheck C k t lU lC ∧ ¬ C.Justified lU ∧ C.Justified lC ∧ BadMinority C) ∧

    (∃ (W : World) (C : Contract W) (G : Finset W.Being) (lf lr : C.Law) (base : W.Being → ℝ) (m : ℝ)
      (y : C.State → ℝ), Contract.Regulation C G lf lr base m y ∧ BadMinority C) ∧

    (∃ (W : World) (C : Contract W) (lD lP : C.Law) (w V c : W.Being → ℝ),
      International.SureLoss C lD lP w V c ∧ ¬ C.Justified lD ∧ BadMinority C) ∧

    (∃ (W : World) (C : Contract W) (G : Finset W.Being) (lA lB : C.Law) (m : ℝ),
      Contract.RegressiveTransfer C G lA lB m ∧ (∃ s b, C.welfare lB s b < C.welfare lA s b) ∧
        ¬ C.Justified lA ∧ BadMinority C) ∧

    (∃ (W : World) (C : Contract W) (e : W.Being) (lN lT : C.Law) (nv gv cv : W.Being → ℝ),
      Contract.Captured C e lN lT nv gv cv ∧ C.Justified lT ∧ C.Justified lN ∧ BadMinority C) ∧

    (∃ (W₁ W₂ : World) (C₁ : Contract W₁) (C₂ : Contract W₂) (b₁ : W₁.Being) (b₂ : W₂.Being),
      Nonempty (Population.Recount C₁ C₂) ∧ copies b₁ = 2 ∧ copies b₂ = 1) ∧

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

namespace V8

open V3 V4 V5 V6 V7
open Environment (animalWorld kindA chanceA)

theorem saving : Contract.Saving contractV lNoRight lStar (0, false) (fun _ => 1) where
  gain s := by
    have h := welfare_noRight s (0, false)
    simp at h ⊢
    linarith
  others s b hb := by rw [welfare_noRight s b, ite_eq_right hb, add_zero]
  nonneg _ := zero_le_one
  pos := ⟨0, one_pos⟩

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

def lNoLiberty : LawV := {lStar with liberty := false}

theorem operatesAs : Contract.OperatesAs contractV lNoRight lNoLiberty ∧ lNoRight ≠ lNoLiberty := by
  refine ⟨fun s b => ?_, fun h => by simpa [lNoRight, lNoLiberty, lStar] using congrArg LawV.right h⟩
  simp [welfareV, sufV, penV, lNoRight, lNoLiberty, lStar]

theorem superior_noLiberty : contractV.Superior lStar lNoLiberty :=
  Contract.superior_of_operatesAs (Contract.superior_of_paretoBetter paretoBetter_one) fun s b => (operatesAs.1 s b).symm

def ownerC : animalWorld.Being ⊕ animalWorld.Entity → animalWorld.Being
  | .inl b => if b = (3, false) then (0, false) else b
  | .inr _ => (0, false)

noncomputable def instC : Institutions contractV :=
  { instV with owner := ownerC, owner_member := fun _ => Set.mem_singleton _ }

theorem bad_ownerC (s : Fin 3) (b : ℕ × Bool) : contractV.bad s (ownerC (.inl b)) ↔ contractV.bad s b := by
  simp only [ownerC]
  split_ifs with h
  · subst h; simp
  · exact Iff.rfl

theorem controlTogetherC : Corporations.ControlTogether contractV instC.toControl := fun s b b' h => by
  rcases h with h | h
  · rw [show b = b' from h]
  · have h' : ownerC (.inl b) = ownerC (.inl b') := h
    rw [← bad_ownerC s b, h', bad_ownerC]

theorem sameC_real : instC.toControl.Same (0, false) (3, false) ∧ (0, false) ≠ ((3, false) : ℕ × Bool) ∧
    animalWorld.lineage (0, false) ≠ animalWorld.lineage (3, false) :=
  ⟨Or.inr (by simp [instC, ownerC]), by simp, by simp⟩

theorem not_sameC_01 : ¬ instC.toControl.Same (instC.holder 0) (instC.holder 1) := fun h => by
  rcases h with h | h
  · simp [instC, instV] at h
  · simp [instC, instV, ownerC] at h

theorem not_sameC_10 : ¬ instC.toControl.Same (instC.holder 1) (instC.holder 0) := fun h => by
  rcases h with h | h
  · simp [instC, instV] at h
  · simp [instC, instV, ownerC] at h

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

theorem premisesV3C : Derived.PremisesV3 contractV instC lStar :=
  { V3.premisesV3 with checks := checkPremiseC }

theorem checks_biteC : ∃ l' ∈ contractV.feasible, ¬ contractV.CheckedC instC.holder instC.toControl l' := by
  refine ⟨lNoCheck, Set.mem_univ _, fun hc => ?_⟩
  obtain ⟨o', -, h1 | h1⟩ := hc.1 0
  · exact absurd h1.2.2 (by decide)
  · exact absurd h1.2 (by decide)

theorem star_mem_orderLC : lStar ∈ contractV.OrderL instC 2 rulesV5 := by
  have hP := Derived.justified_principlesV3 instC justified_star premisesV3C
  exact Contract.mem_stepFloor (Contract.justifiedRules_of_justified justified_star star_meets_rules5)
    star_veiled (Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl)
    hP.checks_and_balances hP.equal_rights floor_star

theorem orderL_meetsC {l : LawV} (hl : l ∈ contractV.OrderL instC 2 rulesV5) : ∀ R ∈ rulesV5, l ∈ R :=
  Contract.orderL_mem_rules hl ⟨lStar, Set.mem_univ _, star_meets_rules5⟩

theorem orderLC_binds {l : LawV} (hl : l ∈ contractV.OrderL instC 2 rulesV5) :
    l ∈ contractV.PaternalismRules instC.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧ ¬ permitsV l ∧
      ¬ killsV l :=
  ⟨orderL_meetsC hl (contractV.PaternalismRules instV.toLiberties (fun _ _ _ => False) (fun _ _ _ => False))
      (by simp [rulesV5, Contract.TRulesV5]),
    orderL_meetsC hl (Contract.TortureRule contractV permitsV) (by simp [rulesV5, Contract.TRulesV5]),
    orderL_meetsC hl (Contract.SacrificeRule contractV killsV) (by simp [rulesV5, Contract.TRulesV5])⟩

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
    star_veiled (Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl)
    hP.checks_and_balances hP.equal_rights floor_star

theorem orderR_meetsC {l : LawV}
    (hl : l ∈ contractV.OrderR instC 2 (fun _ _ _ => False) (fun _ _ _ => False) furtherV) : l ∈ furtherV :=
  Contract.orderR_no_derogation hl
    ⟨lStar, ⟨Contract.mem_paternalismRules_of_free instC.toLiberties fun _ _ => Or.inl rfl,
      by show ¬ permitsV lStar; simp [permitsV, lStar], by show ¬ killsV lStar; simp [killsV, lStar]⟩,
      Set.mem_univ _⟩

def ncV : Population.NeverCreated contractV 3 where
  created l b := ¬ (l.sustain = true ∧ b = (2, true))
  absent l s b h := by
    obtain ⟨hs, rfl⟩ := not_not.1 h
    obtain ⟨r, m, k, v, y, e⟩ := l
    simp only at hs
    subst hs
    show welfareV _ s (2, true) = 3
    simp [welfareV, sufV, harmV, envV, useV]

theorem ncV_real : ¬ ncV.created lStar (2, true) ∧ ncV.created lDeplete (2, true) :=
  ⟨by simp [ncV, lStar], by simp [ncV, lDeplete, lStar]⟩

theorem deplete_dolphin (s : Fin 3) : contractV.welfare lDeplete s (2, true) = 1 := by
  show welfareV _ s (2, true) = 1
  norm_num [welfareV, sufV, harmV, envV, useV, lDeplete, lStar]

theorem nc_rejects : contractV.Superior lStar lDeplete ∧ ¬ contractV.Justified lDeplete :=
  Population.creation_below_rejected ncV (Set.mem_univ _) ncV_real.1
    (fun s => by rw [deplete_dolphin]; norm_num) ⟨0, by rw [deplete_dolphin]; norm_num⟩
    (fun s c _ => le_star rfl s c)

theorem kind_joint (b : ℕ × Bool) : animalWorld.kind b = .human ∨ animalWorld.kind b = .animal := by
  rcases b with ⟨n, _ | _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem copies_one (b : ℕ × Bool) : copies (W := animalWorld) b = 1 := by
  unfold copies
  have h : (animalWorld.finite_lineage (animalWorld.lineage b)).toFinset = {b} := by
    ext x
    rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun hx => hx, fun hx => by subst hx; exact rfl⟩
  rw [h, Finset.card_singleton]

theorem recount_self_copies (_ : Population.Recount contractV contractV) (b b' : ℕ × Bool) :
    copies (W := animalWorld) b = copies (W := animalWorld) b' := by
  rw [copies_one, copies_one]

end V8

theorem premisesV8_consistent :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law) (F : Fund C) (permits kills : C.Law → Prop)
      (h : W.Being) (hh : W.kind h = .human) (cap : W.Being → ℝ) (w : ℝ → ℝ) (l₀ l₁ : C.Law)
      (d : C.State → W.Being → ℝ) (G : Finset W.Being) (κ : C.State → ℝ) (host b : W.Being)
      (base : C.State → ℝ) (v : C.State → Fin 4 → ℝ) (go₀ : C.State → Fin 4 → Prop) (nv gv cv : W.Being → ℝ),
      C.Justified l ∧ Derived.PremisesV3 C I l ∧ BadMinority C ∧ (∃ a, W.kind a = .animal) ∧ F.victims.Nonempty ∧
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
      Contract.CopiesShareGen W ∧

      Contract.Saving C l₀ l b (fun _ => 1) ∧ Contract.Costlier C G l₀ l (fun _ => 1) ∧
      Contract.Burns C G l₀ l (fun _ => 1) ∧
      (∃ l₂ : C.Law, Contract.OperatesAs C l₀ l₂ ∧ l₀ ≠ l₂ ∧ C.Superior l l₂) ∧

      Corporations.ControlTogether C I.toControl ∧
      (∃ a a' : W.Being, I.toControl.Same a a' ∧ W.lineage a ≠ W.lineage a') ∧

      (∃ (N : Population.NeverCreated C 3) (lD : C.Law) (c : W.Being), ¬ N.created l c ∧ N.created lD c ∧
        (∀ s, C.welfare lD s c < 3) ∧ C.Superior l lD ∧ ¬ C.Justified lD) ∧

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

theorem premisesV8_modules :

    (∃ (W : World) (C : Contract W) (lN lE : C.Law) (R : Finset W.Being) (e : ℝ)
      (base loss : C.State → W.Being → ℝ),
      Contract.ExitCap C lN lE R e base loss ∧ ¬ C.Justified lN ∧ C.Justified lE ∧ BadMinority C) ∧

    (∃ (W : World) (C : Contract W) (c v : W.Being) (lA lE : C.Law),
      Profession.FutureHarm C c v lA lE ∧ ¬ C.Justified lA ∧ C.Justified lE ∧ BadMinority C) ∧

    (∃ (W : World) (C : Contract W) (cl : W.Being) (lB lO : C.Law),
      Profession.OwnerLiability C cl lB lO ∧ ¬ C.Justified lB ∧ C.Justified lO ∧ BadMinority C) ∧

    (∃ (W : World) (C : Contract W) (l l' : C.Law),
      Remedies.Burdens C l l' ∧ C.Justified l ∧ ¬ C.Justified l' ∧ BadMinority C) ∧

    (∃ (W : World) (C : Contract W) (G : Finset W.Being) (lX lE : C.Law) (L : C.State → ℝ),
      Contract.Burns C G lX lE L ∧ Contract.Transfers C G ∧ ¬ C.Justified lX ∧ BadMinority C) ∧

    (∃ (W : World) (C : Contract W) (l₀ l₁ : C.Law), C.Superior l₁ l₀ ∧ ¬ C.Justified l₀ ∧ BadMinority C) ∧

    type_of% @FederalCourts.Models.split_needs_unable ∧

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
