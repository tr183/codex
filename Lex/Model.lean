import Lex.Axioms
import Lex.Assemble
import Lex.GeneralTheorems

namespace Lex.Model

abbrev B := Fin 5

def kindM : B → Kind := ![.human, .ai, .merged, .animal, .human]
def substrateM : B → Substrate := ![.body, .robot, .cyber, .body, .body]
def placeM : B → Place := ![.earth, .earth, .earth, .earth, .colony 0]
def genM : B → ℕ := ![0, 0, 0, 0, 1]

abbrev world : World where
  Being := B
  Entity := Unit
  kind := kindM
  substrate := substrateM
  place := placeM
  gen := genM
  sentient b := b ≠ 1
  party b := b ≠ 3
  actor b := b ≠ 3
  members _ := {0, 1}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B
  lineage b := b
  lives := fun b => by fin_cases b <;> simp [kindM, substrateM, Kind.Lives]
  entity_backed := fun _ => ⟨0, by simp⟩
  animal_sentient := fun b hb => by fin_cases b <;> simp_all [kindM]
  animal_not_party := fun b hb => by fin_cases b <;> simp_all [kindM]
  earth_now := fun b hb => by fin_cases b <;> simp_all [genM, placeM]
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun b b' h _ => h

def sufferingM (l : Bool) (b : B) : ℝ := if l = false ∧ b = 3 then 1 else 0

def envM (l : Bool) (_ : Place) (n : ℕ) : ℝ := if l = true ∨ n = 0 then 1 else 0

def useM (l : Bool) (_ : Place) (n : ℕ) : ℝ := if l = true then 1 else if n = 0 then 2 else 1

def badOf : Fin 4 → B := ![0, 1, 2, 4]

def badM (s : Fin 4) (b : B) : Prop := b = badOf s

noncomputable def powerM (l : Bool) (h : B ⊕ Unit) : ℝ := if l = true then 1 / 6 else if h = Sum.inr () then 1 else 0

theorem powerM_total (l : Bool) (H : Finset (B ⊕ Unit)) : ∑ h ∈ H, powerM l h ≤ 1 := by
  cases l
  · simp only [powerM, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_ite_eq']
    split_ifs <;> norm_num
  · simp only [powerM, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
    have h6 : (H.card : ℝ) ≤ 6 := by
      have := Finset.card_le_univ H
      simp at this
      exact_mod_cast this
    linarith

noncomputable def standingM (b : B) : ℝ := if b = 3 then 1 / 2 else 1

theorem useM_nonneg (l : Bool) (p : Place) (n : ℕ) : 0 ≤ useM l p n := by
  unfold useM; split_ifs <;> norm_num

noncomputable abbrev contract : Contract world :=
  Assemble.assemble Bool Set.univ
    { State := Fin 4, states := Finset.univ, bad := badM
      bad_actor := fun s (b : B) h => by
        rw [badM] at h; subst h; fin_cases s <;> decide
      some_bad := fun s => ⟨badOf s, rfl⟩
      some_good := fun s => by
        fin_cases s
        · exact ⟨(1 : B), by decide, by unfold badM; decide⟩
        · exact ⟨(0 : B), by decide, by unfold badM; decide⟩
        · exact ⟨(0 : B), by decide, by unfold badM; decide⟩
        · exact ⟨(0 : B), by decide, by unfold badM; decide⟩
      bad_possible := fun (b : B) hb => by
        fin_cases b
        · exact ⟨⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩⟩
        · exact ⟨⟨1, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩⟩
        · exact ⟨⟨2, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩⟩
        · exact absurd rfl hb
        · exact ⟨⟨3, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩⟩
      chance := fun b => standingM b, chance_pos := fun b => by unfold standingM; split_ifs <;> norm_num
      standing := standingM
      standing_split := fun L => by
        have : (Set.toFinite {b : B | b = L}).toFinset = {L} := by ext; simp
        simp
      copies_equal := fun b b' h => by rw [show b = b' from h]
      persons_equal := fun (b b' : B) hb hb' => by
        fin_cases b <;> fin_cases b' <;> simp_all [kindM, standingM]
      animal_lower := fun (b b' : B) hb hb' => by
        fin_cases b <;> fin_cases b' <;> simp_all [kindM, standingM] <;> norm_num }
    { welfare := fun l _ b => 0 + envM l (placeM b) (genM b) - sufferingM l b
      suffering := fun l _ b => sufferingM l b, share := fun _ _ _ => 0, good := fun _ s e => s + e
      env := fun l _ => envM l, use := fun l _ => useM l, regen := fun _ x => x + 1
      suffering_nonneg := fun l _ b => by unfold sufferingM; split_ifs <;> norm_num
      suffering_sentient := fun l _ b hb => by
        have h1 : b = 1 := by by_contra h; exact hb h
        subst h1; simp [sufferingM]
      welfare_eq := fun _ _ _ => rfl, good_mono_share := fun _ _ _ _ h => by simpa using h
      good_mono_env := fun _ _ _ _ h => by simpa using h, use_nonneg := fun l _ => useM_nonneg l
      env_nonneg := fun l _ p n => by unfold envM; split_ifs <;> norm_num
      env_step := fun l _ p n => by cases l <;> cases n <;> norm_num [envM, useM]
      regen_mono := fun _ _ _ h => by simpa using h
      budget := fun l _ p n g _ => by simpa using useM_nonneg l p n }
    (N := { holds := fun l b _ => l = true ∨ (b ≠ 3 ∧ b ≠ 4), free := fun l b _ => l = true ∨ b ≠ 3
            inForce := fun _ _ => True, without := fun l _ => !l
            without_feasible := fun _ _ _ _ => Set.mem_univ _, Office := Fin 2, coercive := fun _ => True
            checks := fun l o' o => l = true ∧ o' ≠ o, needs := fun l _ => if l = true then Set.univ else {0}
            power := fun l _ _ => powerM l
            power_nonneg := fun l _ _ h => by unfold powerM; split_ifs <;> norm_num
            power_total := fun l _ _ H => powerM_total l H, Level := Fin 2, smaller := fun j k => j < k
            able := fun j _ => j = 1, assigned := fun l _ => if l = true then 1 else 0
            smaller_scope := fun _ _ _ => subset_rfl, smaller_irrefl := fun j => lt_irrefl j })

theorem welfare_true (s : Fin 4) (b : B) : contract.welfare true s b = 1 := by
  simp [envM, sufferingM]

theorem welfare_false_le (s : Fin 4) (b : B) : contract.welfare false s b ≤ contract.welfare true s b := by
  rw [welfare_true]; fin_cases b <;> simp [envM, sufferingM, genM]

theorem welfare_false_three (s : Fin 4) : contract.welfare false s (3 : B) = 0 := by
  simp [envM, sufferingM, genM]

theorem le_true (l : Bool) (s : Fin 4) (b : B) : contract.welfare l s b ≤ contract.welfare true s b := by
  cases l
  · exact welfare_false_le s b
  · exact le_rfl

theorem true_paretoBetter_false : contract.ParetoBetter true false :=
  ⟨welfare_false_le, (0 : Fin 4), (3 : B), by rw [welfare_false_three, welfare_true]; norm_num⟩

theorem not_paretoBetter_true (l : Bool) : ¬ contract.ParetoBetter l true := by
  rintro ⟨-, s, b, hb⟩
  exact absurd (le_true l s b) (not_le.2 hb)

theorem good_law_justified : contract.Justified true :=
  ⟨Set.mem_univ _, fun l _ => Contract.not_superior_of_le (le_true l)⟩

theorem good_law : Principles contract true where
  equal_rights := fun _ _ _ _ _ => by simp
  proportionality := fun m _ =>
    ⟨⟨(0 : Fin 4), (3 : B), by
        show contract.welfare false (0 : Fin 4) (3 : B) < contract.welfare true (0 : Fin 4) (3 : B)
        rw [welfare_false_three, welfare_true]; norm_num⟩,
      fun ⟨l, _, h⟩ => not_paretoBetter_true l h,
      Contract.prefers_of_le (le_true (contract.without true m))⟩
  checks_and_balances :=
    ⟨fun o => ⟨if o = 0 then 1 else 0, by fin_cases o <;> simp [contract]⟩,
      fun _ _ => ⟨(0 : Fin 2), (1 : Fin 2), by simp [contract]⟩,
      fun _ ⟨l', _, _, hs⟩ => Contract.not_superior_of_le (le_true l') hs⟩
  subsidiarity := fun _ => ⟨by simp, fun j hj => by
    fin_cases j <;> simp_all⟩
  protection_from_suffering := fun s b l' _ h => by
    have h0 : contract.suffering true s b = 0 := by simp [sufferingM]
    have := contract.suffering_nonneg l' s b
    linarith
  efficiency := fun ⟨l, _, h⟩ => not_paretoBetter_true l h
  freedom := fun _ _ h => absurd (Or.inl rfl) h
  environment := fun _ n => by simp [envM]

theorem consistent : ∃ (W : World) (C : Contract W) (l : C.Law), C.Justified l ∧ Principles C l :=
  ⟨world, contract, true, good_law_justified, good_law⟩

theorem bad_law :
    ¬ contract.Justified false ∧ ¬ contract.EqualRights false ∧ ¬ contract.Proportionate false ∧
    ¬ contract.Checked false ∧ ¬ contract.Subsidiary false ∧ ¬ contract.Protects false ∧
    ¬ contract.Efficient false ∧ ¬ contract.MaxFreedom false ∧ ¬ contract.ProtectsEnv false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => h.2 true (Set.mem_univ _) (Contract.superior_of_paretoBetter true_paretoBetter_false)
  · intro h
    have h3 := (h () (0 : B) (3 : B) trivial trivial).1 (Or.inr (by decide))
    rcases h3 with h3 | h3
    · exact Bool.false_ne_true h3
    · exact h3.1 rfl
  · intro h
    obtain ⟨⟨s, b, hb⟩, -, -⟩ := h () trivial
    exact absurd hb (not_lt.2 (welfare_false_le s b))
  · intro h
    obtain ⟨o', -, ho⟩ := h.1 (0 : Fin 2)
    exact Bool.false_ne_true ho.1
  · intro h
    exact absurd (h ()).1 (by simp)
  · intro h
    rcases h (0 : Fin 4) (3 : B) true (Set.mem_univ _) (by simp [sufferingM]) with hc | hw | ⟨b', -, hb'⟩
    · exact hc
    · norm_num [Contract.expWelfare, contract, Fin.sum_univ_four, envM, sufferingM, genM, placeM] at hw
    · norm_num [contract, sufferingM] at hb'
  · exact fun h => h ⟨true, Set.mem_univ _, true_paretoBetter_false⟩
  · intro h
    obtain ⟨s, b', -, hlt⟩ := h (3 : B) () (by simp) true (Set.mem_univ _) (Or.inl rfl)
      (fun _ _ _ => Or.inl rfl)
    exact absurd hlt (not_lt.2 (welfare_false_le s b'))
  · intro h
    have h1 := h 0 1
    norm_num [contract, envM] at h1

theorem covers :
    (∀ k : Kind, ∃ b : B, kindM b = k) ∧ substrateM 1 = .robot ∧ substrateM 2 = .cyber ∧
    placeM 4 = .colony 0 ∧ genM 4 = 1 := by
  refine ⟨fun k => ?_, rfl, rfl, rfl, rfl⟩
  cases k
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

noncomputable def inst : Institutions contract where
  lift _ _ _ := true
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  competent _ b := b ≠ 3
  holder o := if o = 0 then (0 : B) else 1
  holder_actor o := by fin_cases o <;> decide
  move _ _ j := decide (j = 1)
  move_assigned _ _ j := by fin_cases j <;> simp [contract]
  can _ _ := True
  seat _ := .earth
  Ann := Bool
  ann l := l
  owner h := match h with
    | .inl b => b
    | .inr _ => 0
  owner_member _ := by simp

theorem not_prefers_false_true : ¬ contract.Prefers false true :=
  Contract.not_prefers_of_superior (Contract.superior_of_paretoBetter true_paretoBetter_false)

theorem not_capable_zero (t : Unit) : ¬ contract.Capable inst.move inst.can 0 t := by
  rintro ⟨-, -, h⟩
  exact not_prefers_false_true (h true (Set.mem_univ _) 1 (show (0 : Fin 2) < 1 by decide) trivial)

theorem good_law_v2 : PrinciplesV2 contract inst true where
  equal_rights := fun _ _ _ _ _ _ => by simp
  proportionality := fun m _ =>
    ⟨⟨(0 : Fin 4), (3 : B), by
        show contract.welfare false (0 : Fin 4) (3 : B) < contract.welfare true (0 : Fin 4) (3 : B)
        rw [welfare_false_three, welfare_true]; norm_num⟩,
      fun ⟨l, _, h⟩ => not_paretoBetter_true l h,
      Contract.not_superior_of_le (le_true (contract.without true m))⟩
  checks_and_balances :=
    ⟨fun o => ⟨if o = 0 then 1 else 0, by fin_cases o <;> simp [contract, inst]⟩,
      fun _ _ => ⟨(0 : Fin 2), (1 : Fin 2), by simp [contract, inst]⟩,
      fun _ ⟨l', _, _, hs⟩ => Contract.not_superior_of_le (le_true l') hs⟩
  subsidiarity := by
    intro t
    have h1 : contract.assigned true t = 1 := by simp [contract]
    rw [h1]
    refine ⟨⟨subset_rfl, trivial, fun l _ k hk _ => absurd hk (by fin_cases k <;> decide)⟩, fun j hj => ?_⟩
    have : j = 0 := by fin_cases j <;> simp_all [contract]
    subst this
    exact not_capable_zero t
  protection_from_suffering := fun s b l' _ h => by
    have h0 : contract.suffering true s b = 0 := by simp [sufferingM]
    have := contract.suffering_nonneg l' s b
    linarith
  efficiency := fun ⟨l, _, h⟩ => not_paretoBetter_true l h
  freedom := fun _ _ h => absurd (Or.inl rfl) h
  environment := by
    rintro ⟨δ, hδ, hev⟩
    obtain ⟨n, hn⟩ := (hev 0).exists
    norm_num [contract, envM] at hn
    linarith

theorem consistent_v2 :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law), C.Justified l ∧ PrinciplesV2 C I l :=
  ⟨world, contract, inst, true, good_law_justified, good_law_v2⟩

theorem bad_law_v2 :
    ¬ contract.EqualRightsAmong (contract.Alike false) false ∧ ¬ contract.ProportionateV false ∧
    ¬ contract.CheckedH inst.holder false ∧ ¬ contract.SubsidiaryCapable inst.move inst.can false ∧
    ¬ contract.ProtectsExAnte false ∧ ¬ contract.ExAnteFreedom inst.competent inst.lift false ∧
    ¬ contract.ProtectsEnvForGood false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have halike : contract.Alike false (0 : B) (4 : B) :=
      ⟨by simp [standingM], fun _ _ => by simp [powerM]⟩
    have h4 := (h () (0 : B) (4 : B) trivial trivial halike).1 (Or.inr (by decide))
    rcases h4 with h4 | h4
    · exact Bool.false_ne_true h4
    · exact h4.2 rfl
  · intro h
    obtain ⟨⟨s, b, hb⟩, -, -⟩ := h () trivial
    exact absurd hb (not_lt.2 (welfare_false_le s b))
  · intro h
    obtain ⟨o', -, ho⟩ := h.1 (0 : Fin 2)
    exact Bool.false_ne_true ho.1
  · intro h
    exact not_capable_zero () (h ()).1
  · intro h
    rcases h (0 : Fin 4) (3 : B) true (Set.mem_univ _) (by simp [sufferingM]) with hc | hw | ⟨b', -, hb'⟩
    · exact hc
    · norm_num [Contract.expWelfare, contract, Fin.sum_univ_four, envM, sufferingM, genM, placeM] at hw
    · norm_num [Contract.expSuffering, contract, Fin.sum_univ_four, sufferingM] at hb'
  · intro h
    refine h (3 : B) () (by simp) (Set.mem_univ _) ?_
    have e : contract.judged inst.competent false (inst.lift false 3 ()) 3 = contract.welfare true := by
      funext s c
      simp [Contract.judged, inst]
    rw [e]
    exact Contract.superior_of_paretoBetter true_paretoBetter_false
  · intro h
    refine h ⟨1 / 2, by norm_num, fun s => Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩
    have hn0 : n ≠ 0 := by omega
    norm_num [contract, envM, hn0]

theorem holders_not_same : ¬ inst.toControl.Same (inst.holder 0) (inst.holder 1) ∧
    ¬ inst.toControl.Same (inst.holder 1) (inst.holder 0) := by
  refine ⟨?_, ?_⟩ <;> rintro (h | h) <;> simp [inst] at h

theorem good_law_checkedC : contract.CheckedC inst.holder inst.toControl true := by
  refine ⟨fun o => ⟨if o = 0 then 1 else 0, ?_, by fin_cases o <;> simp [contract]⟩,
    fun _ _ => ⟨(0 : Fin 2), (1 : Fin 2), holders_not_same.1, by simp [contract], by simp [contract]⟩,
    fun _ ⟨l', _, _, hs⟩ => Contract.not_superior_of_le (le_true l') hs,
    fun _ _ ⟨l', _, _, hs⟩ => Contract.not_superior_of_le (le_true l') hs⟩
  fin_cases o
  · exact holders_not_same.2
  · exact holders_not_same.1

theorem good_law_v3 : PrinciplesV3 contract inst true :=
  { good_law_v2 with checks_and_balances := good_law_checkedC }

theorem badMinority : BadMinority contract := ⟨fun (b : B) hb => by
  have h := Contract.sum_ite_bad (C := contract) b 1 0
  simp only [mul_one, mul_zero, add_zero] at h
  rw [← h]
  simp only [contract, Fin.sum_univ_four, one_mul]
  fin_cases b <;> simp [badM, badOf] <;> norm_num⟩

theorem consistent_v3 :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law),
      BadMinority C ∧ C.Justified l ∧ PrinciplesV3 C I l :=
  ⟨world, contract, inst, true, badMinority, good_law_justified, good_law_v3⟩

theorem cascade_eq : contract.Cascade inst 1 = {true} :=
  General.cascade_eq_singleton_of_justified inst 1 (Set.toFinite _) ⟨true, Set.mem_univ _⟩ fun l hj => by
    cases l
    · exact absurd hj bad_law.1
    · rfl

theorem bad_law_not_rules (bs irr : Bool → B → Unit → Prop) :
    false ∉ Contract.PaternalismRules contract inst.toLiberties bs irr := by
  rintro ⟨h, -⟩
  refine h (3 : B) () (by simp) (Set.mem_univ _) ?_
  have e : contract.judged inst.competent false (inst.lift false 3 ()) 3 = contract.welfare true := by
    funext s c
    simp [Contract.judged, inst]
  rw [e]
  exact (Contract.superior_of_paretoBetter true_paretoBetter_false).1

theorem good_law_veiled : contract.VeiledProtects true :=
  Contract.veiledProtects_of_zero fun _ b => by simp [sufferingM]

theorem order_eq (bs irr : Bool → B → Unit → Prop) : contract.Order inst 1 bs irr = {true} := by
  have hR : (Contract.PaternalismRules contract inst.toLiberties bs irr ∩ contract.feasible).Nonempty :=
    ⟨true, Contract.mem_paternalismRules_of_free inst.toLiberties fun _ _ => Or.inl rfl, Set.mem_univ _⟩
  ext l
  constructor
  · intro h
    have hw := Contract.order_justifiedWithin h hR
    cases l
    · exact absurd hw.2.1 (bad_law_not_rules bs irr)
    · exact Set.mem_singleton _
  · intro h
    rw [Set.mem_singleton_iff] at h
    subst h
    refine Contract.mem_stepFloor (Contract.justified_mem_order_base good_law_justified
      (Contract.mem_paternalismRules_of_free inst.toLiberties fun _ _ => Or.inl rfl))
      good_law_veiled ?_ good_law_checkedC good_law_v2.equal_rights ?_
    · exact fun _ _ h => absurd (Or.inl rfl) h
    · exact fun s b => (welfare_true s b).ge

theorem decision_eq (bs irr : Bool → B → Unit → Prop) (task : Unit) (j : Fin 2) (E : Finset B) :
    contract.Decision inst 1 bs irr task j E = {true} := by
  refine Set.Subset.antisymm (fun l hl => order_eq bs irr ▸ Contract.decision_subset inst 1 bs irr task j E hl) ?_
  obtain ⟨l, hl⟩ := Contract.decision_nonempty inst 1 bs irr task j E (Set.toFinite _) ⟨true, Set.mem_univ _⟩
  have := order_eq bs irr ▸ Contract.decision_subset inst 1 bs irr task j E hl
  rw [Set.mem_singleton_iff] at this
  subst this
  exact Set.singleton_subset_iff.2 hl

theorem orderL_eq (permits : Bool → Prop) : contract.OrderL inst 1 (contract.TRules permits) = {true} := by
  rw [Contract.orderL_tRules]
  exact cascade_eq

theorem decisionL_eq (permits : Bool → Prop) (task : Unit) (j : Fin 2) (E : Finset B) :
    contract.DecisionL inst 1 (contract.TRules permits) task j E = {true} := by
  refine Set.Subset.antisymm (fun l hl => orderL_eq permits ▸
    Contract.decisionL_subset inst 1 _ task j E hl) ?_
  obtain ⟨l, hl⟩ := Contract.decisionL_nonempty inst 1 (contract.TRules permits) task j
    E (Set.toFinite _) ⟨true, Set.mem_univ _⟩
  have := orderL_eq permits ▸ Contract.decisionL_subset inst 1 _ task j E hl
  rw [Set.mem_singleton_iff] at this
  subst this
  exact Set.singleton_subset_iff.2 hl

theorem orderL_eqV9 (permits : Bool → Prop) (hp : ¬ permits true) :
    contract.OrderL inst 1 (contract.TRulesV9 permits) = {true} := by
  rw [Contract.orderL_tRulesV9_eq_cascade inst 1 permits fun l _ hl => ?_]
  · exact cascade_eq
  · cases l
    · exact ⟨true, Set.mem_univ _, hp, Contract.superior_of_paretoBetter true_paretoBetter_false⟩
    · exact absurd hl hp

theorem decisionL_eqV9 (permits : Bool → Prop) (hp : ¬ permits true) (task : Unit) (j : Fin 2) (E : Finset B) :
    contract.DecisionL inst 1 (contract.TRulesV9 permits) task j E = {true} := by
  refine Set.Subset.antisymm (fun l hl => orderL_eqV9 permits hp ▸
    Contract.decisionL_subset inst 1 _ task j E hl) ?_
  obtain ⟨l, hl⟩ := Contract.decisionL_nonempty inst 1 (contract.TRulesV9 permits) task j
    E (Set.toFinite _) ⟨true, Set.mem_univ _⟩
  have := orderL_eqV9 permits hp ▸ Contract.decisionL_subset inst 1 _ task j E hl
  rw [Set.mem_singleton_iff] at this
  subst this
  exact Set.singleton_subset_iff.2 hl

theorem orderLV5_eq (bs irr : Bool → B → Unit → Prop) (permits kills : Bool → Prop) (hp : ¬ permits true)
    (hk : ¬ kills true) :
    contract.OrderL inst 1 (contract.TRulesV5 inst.toLiberties bs irr permits kills) = {true} := by
  have hall : ∀ R ∈ contract.TRulesV5 inst.toLiberties bs irr permits kills, true ∈ R := by
    intro R hR
    simp only [Contract.TRulesV5, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl
    · exact Contract.mem_paternalismRules_of_free inst.toLiberties fun _ _ => Or.inl rfl
    · exact hp
    · exact hk
  ext l
  constructor
  · intro h
    have hw := Contract.orderL_justifiedWithin h ⟨true, Set.mem_univ _, hall⟩
    cases l
    · exact absurd (hw.2.1 _ (by simp [Contract.TRulesV5])) (bad_law_not_rules bs irr)
    · exact Set.mem_singleton _
  · intro h
    rw [Set.mem_singleton_iff] at h
    subst h
    refine Contract.mem_stepFloor (Contract.justifiedRules_of_justified good_law_justified hall)
      good_law_veiled ?_ good_law_checkedC good_law_v2.equal_rights ?_
    · exact fun _ _ h => absurd (Or.inl rfl) h
    · exact fun s b => (welfare_true s b).ge

end Lex.Model
