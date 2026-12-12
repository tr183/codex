/-
Lex: a model of the axiom system.

A world with an individual, an AI in a robot, a merged being in cyberspace and a dolphin, all on Earth now, and an
individual of the next generation in a colony; one legal entity; two states of the world, which differ in which
actors are bad (the dolphin is not an actor); two feasible laws. The law `true` is justified and
satisfies every principle, so the axioms and the principles are consistent together. The law `false` breaks each of them, so none holds vacuously.
-/
import Lex.Axioms

namespace Lex.Model

/-- The five beings: 0 an individual, 1 an AI in a robot, 2 a merged being in cyberspace, 3 a dolphin (all on Earth,
present generation), 4 an individual of the next generation in a colony. -/
abbrev B := Fin 5

def kindM : B → Kind := ![.human, .ai, .merged, .animal, .human]
def substrateM : B → Substrate := ![.body, .robot, .cyber, .body, .body]
def placeM : B → Place := ![.earth, .earth, .earth, .earth, .colony 0]
def genM : B → ℕ := ![0, 0, 0, 0, 1]

/-- The model's world. Its one legal entity is a company of the individual and the AI; the AI is not sentient. -/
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

/-- Under the bad law the dolphin suffers. -/
def sufferingM (l : Bool) (b : B) : ℝ := if l = false ∧ b = 3 then 1 else 0

/-- Under the good law each place's environment stays as it is; under the bad law it is used up in one
generation. -/
def envM (l : Bool) (_ : Place) (n : ℕ) : ℝ := if l = true ∨ n = 0 then 1 else 0

def useM (l : Bool) (_ : Place) (n : ℕ) : ℝ := if l = true then 1 else if n = 0 then 2 else 1

/-- The actor who is bad in each of the four states (one bad actor per state, so each of the four actors is
bad with chance 1/4 and bad actors are a minority, G3): the individual, the AI, the merged being, the colonist. -/
def badOf : Fin 4 → B := ![0, 1, 2, 4]

/-- In state `s` the actor `badOf s` is bad, and no other being. -/
def badM (s : Fin 4) (b : B) : Prop := b = badOf s

/-- Power under the good law is spread evenly over the six holders (five beings, one company); under the bad law
the company holds all of it. -/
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

/-- Standing: 1 for the individuals, the AI and the merged being; 1/2 for the dolphin. -/
noncomputable def standingM (b : B) : ℝ := if b = 3 then 1 / 2 else 1

theorem useM_nonneg (l : Bool) (p : Place) (n : ℕ) : 0 ≤ useM l p n := by
  unfold useM; split_ifs <;> norm_num

/-- The model's contract: two feasible laws, `true` (good) and `false` (bad). -/
noncomputable abbrev contract : Contract world where
  Law := Bool
  feasible := Set.univ
  State := Fin 4
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := badM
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
  bad_chance_eq := fun (b b' : B) hb hb' => by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp_all [badM, badOf, Fin.sum_univ_four]
  chance b := standingM b
  chance_pos b := by unfold standingM; split_ifs <;> norm_num
  standing := standingM
  standing_split := fun L => by
    have : (Set.toFinite {b : B | b = L}).toFinset = {L} := by ext; simp
    simp
  copies_equal := fun b b' h => by rw [show b = b' from h]
  persons_equal := fun (b b' : B) hb hb' => by
    fin_cases b <;> fin_cases b' <;> simp_all [kindM, standingM]
  animal_lower := fun (b b' : B) hb hb' => by
    fin_cases b <;> fin_cases b' <;> simp_all [kindM, standingM] <;> norm_num
  welfare l _ b := 0 + envM l (placeM b) (genM b) - sufferingM l b
  suffering l _ b := sufferingM l b
  share _ _ _ := 0
  good _ s e := s + e
  env l _ := envM l
  use l _ := useM l
  regen _ x := x + 1
  suffering_nonneg := fun l _ b => by unfold sufferingM; split_ifs <;> norm_num
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  suffering_sentient := fun l _ b hb => by
    have h1 : b = 1 := by by_contra h; exact hb h
    subst h1; simp [sufferingM]
  welfare_eq := fun _ _ _ => rfl
  good_mono_share := fun _ _ _ _ h => by simpa using h
  good_mono_env := fun _ _ _ _ h => by simpa using h
  use_nonneg := fun l _ => useM_nonneg l
  env_nonneg := fun l _ p n => by unfold envM; split_ifs <;> norm_num
  env_step := fun l _ p n => by cases l <;> cases n <;> norm_num [envM, useM]
  regen_mono := fun _ _ _ h => by simpa using h
  share_nonneg := fun _ _ _ => le_rfl
  budget := fun l _ p n g _ => by simpa using useM_nonneg l p n
  Action := Unit
  act _ _ _ := ()
  payoffIf l _ b _ := 0 + envM l (placeM b) (genM b) - sufferingM l b
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun _ _ _ => (add_zero _).symm
  selfish _ _ := True
  self_interest := fun _ _ _ _ _ _ => le_rfl
  mostly_selfish := fun _ _ => by simp
  holds l b _ := l = true ∨ (b ≠ 3 ∧ b ≠ 4)
  free l b _ := l = true ∨ b ≠ 3
  Measure := Unit
  inForce _ _ := True
  without l _ := !l
  without_feasible := fun _ _ _ _ => Set.mem_univ _
  Office := Fin 2
  Act := Unit
  coercive _ := True
  checks l o' o := l = true ∧ o' ≠ o
  needs l _ := if l = true then Set.univ else {0}
  power l _ _ := powerM l
  power_nonneg := fun l _ _ h => by unfold powerM; split_ifs <;> norm_num
  power_total := fun l _ _ H => powerM_total l H
  Level := Fin 2
  Task := Unit
  smaller j k := j < k
  scope _ := Set.univ
  affected _ := Set.univ
  able j _ := j = 1
  assigned l _ := if l = true then 1 else 0
  smaller_scope := fun _ _ _ => subset_rfl
  smaller_irrefl := fun j => lt_irrefl j
  able_scope := fun _ _ _ => subset_rfl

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

/-- The good law is justified: the contract under the veil does not reject it. -/
theorem good_law_justified : contract.Justified true :=
  ⟨Set.mem_univ _, fun l _ => Contract.not_superior_of_le (le_true l)⟩

/-- **Consistency.** The good law satisfies every principle. -/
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

/-- The axioms and principles are consistent together: some world and contract have a justified law that satisfies
every principle. -/
theorem consistent : ∃ (W : World) (C : Contract W) (l : C.Law), C.Justified l ∧ Principles C l :=
  ⟨world, contract, true, good_law_justified, good_law⟩

/-- **No axiom holds vacuously.** The bad law breaks each of them. -/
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
    rcases h (0 : Fin 4) (3 : B) true (Set.mem_univ _) (by simp [sufferingM]) with hc | hw | ⟨b', hb'⟩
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

/-- The model has a being of every kind named in the axioms, an AI in a robot, a merged being in cyberspace and a being of a
later generation in a colony. -/
theorem covers :
    (∀ k : Kind, ∃ b : B, kindM b = k) ∧ substrateM 1 = .robot ∧ substrateM 2 = .cyber ∧
    placeM 4 = .colony 0 ∧ genM 4 = 1 := by
  refine ⟨fun k => ?_, rfl, rfl, rfl, rfl⟩
  cases k
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]


/-! ## Version 2: institutions, `PrinciplesV2`, and the cascade -/

/-- **The model's institutions.** The lift of any curtailment is the good law (it frees everything and keeps every
liberty); the dolphin cannot judge its own good, every other being can; office 0 is held by the individual and office 1
by the AI (both actors); `move l t j` is the law that puts the task at level `j`; every level can do the task; both
levels sit on Earth; the announced rules are the law itself; every being controls itself, and the individual controls
the company. -/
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

/-- Not every chooser weakly prefers the bad law to the good one. -/
theorem not_prefers_false_true : ¬ contract.Prefers false true :=
  Contract.not_prefers_of_superior (Contract.superior_of_paretoBetter true_paretoBetter_false)

/-- **Level 0 is not capable of the task** (the reading of "able"): handing the task to it gives the bad law, which
the larger level 1, which can do the task, beats. -/
theorem not_capable_zero (t : Unit) : ¬ contract.Capable inst.move inst.can 0 t := by
  rintro ⟨-, -, h⟩
  exact not_prefers_false_true (h true (Set.mem_univ _) 1 (show (0 : Fin 2) < 1 by decide) trivial)

/-- **Consistency of version 2.** The good law satisfies every principle in its derived form. -/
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

/-- **Version 2 is consistent**: some world, contract and institutions have a justified law that satisfies every
principle in its derived form. -/
theorem consistent_v2 :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law), C.Justified l ∧ PrinciplesV2 C I l :=
  ⟨world, contract, inst, true, good_law_justified, good_law_v2⟩

/-- **No derived form holds vacuously.** The bad law breaks each of them (P6 is unchanged: `bad_law`). For P1 the
witnesses are the individual and the colonist, alike in standing and (under the bad law, which gives all power to
the company) in power. -/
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
    rcases h (0 : Fin 4) (3 : B) true (Set.mem_univ _) (by simp [sufferingM]) with hc | hw | ⟨b', hb'⟩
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

/-- **The checks of the model come from holders under different control**: the individual and the AI are
different lineages, each its own controller. -/
theorem holders_not_same : ¬ inst.toControl.Same (inst.holder 0) (inst.holder 1) ∧
    ¬ inst.toControl.Same (inst.holder 1) (inst.holder 0) := by
  refine ⟨?_, ?_⟩ <;> rintro (h | h) <;> simp [inst] at h

/-- **P3 with common control** holds of the good law. -/
theorem good_law_checkedC : contract.CheckedC inst.holder inst.toControl true := by
  refine ⟨fun o => ⟨if o = 0 then 1 else 0, ?_, by fin_cases o <;> simp [contract]⟩,
    fun _ _ => ⟨(0 : Fin 2), (1 : Fin 2), holders_not_same.1, by simp [contract], by simp [contract]⟩,
    fun _ ⟨l', _, _, hs⟩ => Contract.not_superior_of_le (le_true l') hs,
    fun _ _ ⟨l', _, _, hs⟩ => Contract.not_superior_of_le (le_true l') hs⟩
  fin_cases o
  · exact holders_not_same.2
  · exact holders_not_same.1

/-- **Consistency of version 3.** The good law satisfies every principle in the form of version 3 (P3 with common
control). -/
theorem good_law_v3 : PrinciplesV3 contract inst true :=
  { good_law_v2 with checks_and_balances := good_law_checkedC }

/-- **G3 holds in the model**: each of the four actors is bad in exactly one of the four states, with chance 1/4. -/
theorem badMinority : BadMinority contract := ⟨fun (b : B) hb => by
  have h := Contract.sum_ite_bad (C := contract) b 1 0
  simp only [mul_one, mul_zero, add_zero] at h
  rw [← h]
  simp only [contract, Fin.sum_univ_four, one_mul]
  fin_cases b <;> simp [badM, badOf] <;> norm_num⟩

/-- **Version 3 is consistent, with G3**: some world, contract and institutions have bad actors a minority and a
justified law satisfying every principle in the form of version 3. -/
theorem consistent_v3 :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law),
      BadMinority C ∧ C.Justified l ∧ PrinciplesV3 C I l :=
  ⟨world, contract, inst, true, badMinority, good_law_justified, good_law_v3⟩

/-- **The cascade in the model** (version 3: steps 0–4) admits exactly the good law, for the sustainable level 1 (what
the good law gives every being). -/
theorem cascade_eq : contract.Cascade inst 1 = {true} := by
  ext l
  constructor
  · intro h
    have hj := Contract.cascade_justified h
    cases l
    · exact absurd hj bad_law.1
    · exact Set.mem_singleton _
  · intro h
    rw [Set.mem_singleton_iff] at h
    subst h
    refine Contract.mem_cascade good_law_justified good_law_v2.protection_from_suffering ?_ good_law_checkedC
      good_law_v2.equal_rights ?_
    · exact fun _ _ h => absurd (Or.inl rfl) h
    · exact fun s b => (welfare_true s b).ge

/-- The bad law breaks the paternalism rules: it curtails the dolphin's liberty, and lifting the curtailment is
weakly preferred by every chooser. -/
theorem bad_law_not_rules (bs irr : Bool → B → Unit → Prop) :
    false ∉ Contract.PaternalismRules contract inst.toLiberties bs irr := by
  rintro ⟨h, -⟩
  refine h (3 : B) () (by simp) (Set.mem_univ _) ?_
  have e : contract.judged inst.competent false (inst.lift false 3 ()) 3 = contract.welfare true := by
    funext s c
    simp [Contract.judged, inst]
  rw [e]
  exact (Contract.superior_of_paretoBetter true_paretoBetter_false).1

/-- **The order of decision in the model** (the paternalism rules, the veil, steps 0–4) admits exactly the good law, whatever
counts as a surrender and as irreversible. -/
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
      good_law_v2.protection_from_suffering ?_ good_law_checkedC good_law_v2.equal_rights ?_
    · exact fun _ _ h => absurd (Or.inl rfl) h
    · exact fun s b => (welfare_true s b).ge

/-- **Step 5 in the model** keeps the good law, for any task, level and roll of voters. -/
theorem decision_eq (bs irr : Bool → B → Unit → Prop) (task : Unit) (j : Fin 2) (E : Finset B) :
    contract.Decision inst 1 bs irr task j E = {true} := by
  refine Set.Subset.antisymm (fun l hl => order_eq bs irr ▸ Contract.decision_subset inst 1 bs irr task j E hl) ?_
  obtain ⟨l, hl⟩ := Contract.decision_nonempty inst 1 bs irr task j E (Set.toFinite _) ⟨true, Set.mem_univ _⟩
  have := order_eq bs irr ▸ Contract.decision_subset inst 1 bs irr task j E hl
  rw [Set.mem_singleton_iff] at this
  subst this
  exact Set.singleton_subset_iff.2 hl


/-! ## Versions 4 and 5: the order of decision with the list of priority rules -/

/-- **The order of decision with all three of the priority rules** (version 5: the paternalism rules, the rule against
torture, the rule against killing an innocent) admits exactly the good law, whatever
counts as a surrender, as irreversible, as permitting torture and as killing an innocent, as long as the good law does
neither. -/
theorem orderL_eq (bs irr : Bool → B → Unit → Prop) (permits kills : Bool → Prop) (hp : ¬ permits true)
    (hk : ¬ kills true) :
    contract.OrderL inst 1 (contract.TRules inst.toLiberties bs irr permits kills) = {true} := by
  have hall : ∀ R ∈ contract.TRules inst.toLiberties bs irr permits kills, true ∈ R := by
    intro R hR
    simp only [Contract.TRules, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl
    · exact Contract.mem_paternalismRules_of_free inst.toLiberties fun _ _ => Or.inl rfl
    · exact hp
    · exact hk
  ext l
  constructor
  · intro h
    have hw := Contract.orderL_justifiedWithin h ⟨true, Set.mem_univ _, hall⟩
    cases l
    · exact absurd (hw.2.1 _ (by simp [Contract.TRules])) (bad_law_not_rules bs irr)
    · exact Set.mem_singleton _
  · intro h
    rw [Set.mem_singleton_iff] at h
    subst h
    refine Contract.mem_stepFloor (Contract.justifiedRules_of_justified good_law_justified hall)
      good_law_v2.protection_from_suffering ?_ good_law_checkedC good_law_v2.equal_rights ?_
    · exact fun _ _ h => absurd (Or.inl rfl) h
    · exact fun s b => (welfare_true s b).ge

/-- **Step 5 with all three of the priority rules** keeps the good law, for any task, level and roll of voters. -/
theorem decisionL_eq (bs irr : Bool → B → Unit → Prop) (permits kills : Bool → Prop) (hp : ¬ permits true)
    (hk : ¬ kills true) (task : Unit) (j : Fin 2) (E : Finset B) :
    contract.DecisionL inst 1 (contract.TRules inst.toLiberties bs irr permits kills) task j E = {true} := by
  refine Set.Subset.antisymm (fun l hl => orderL_eq bs irr permits kills hp hk ▸
    Contract.decisionL_subset inst 1 _ task j E hl) ?_
  obtain ⟨l, hl⟩ := Contract.decisionL_nonempty inst 1 (contract.TRules inst.toLiberties bs irr permits kills) task j
    E (Set.toFinite _) ⟨true, Set.mem_univ _⟩
  have := orderL_eq bs irr permits kills hp hk ▸ Contract.decisionL_subset inst 1 _ task j E hl
  rw [Set.mem_singleton_iff] at this
  subst this
  exact Set.singleton_subset_iff.2 hl

end Lex.Model
