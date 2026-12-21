import Lex.Assemble
import Lex.JointSociety

open Finset Filter

namespace Lex.FourLimits

open JointSociety

structure CourtLaw where
  right : Fin 4 → Bool
  leave : Fin 4 → Bool
  leaveMerits : Bool
  reasons : Bool
  waits : Bool
  accused : Bool
  artificial : Bool
  denies : Bool
  summary : Bool

def humanPart (k : Kind) : Prop := k = .human ∨ k = .merged

def stands (k : CourtLaw) (a : Kind) : Prop :=
  (humanPart a ∧ k.denies = false) ∨ (¬ humanPart a ∧ k.artificial = true)

def Boundary (k : CourtLaw) : Prop := ∀ a, stands k a ↔ humanPart a

def AppealLimit (k : CourtLaw) : Prop :=
  (∀ i, k.right i = true) ∧ (∀ i : Fin 4, 2 ≤ i.val → k.leave i = true) ∧ k.leaveMerits = true ∧ k.reasons = true ∧
    k.waits = true

def BurdenLimit (k : CourtLaw) : Prop := k.accused = false

def Meets (k : CourtLaw) : Prop := Boundary k ∧ AppealLimit k ∧ BurdenLimit k

theorem boundary_iff (k : CourtLaw) : Boundary k ↔ k.denies = false ∧ k.artificial = false := by
  constructor
  · intro h
    have h1 := (h .human).2 (Or.inl rfl)
    have h2 := (h .ai)
    have hn : ¬ humanPart .ai := by simp [humanPart]
    refine ⟨h1.elim (fun x => x.2) fun x => absurd (Or.inl rfl) x.1, ?_⟩
    by_contra ha
    exact hn (h2.1 (Or.inr ⟨hn, by simpa using ha⟩))
  · rintro ⟨h1, h2⟩ a
    simp [stands, h1, h2]

def judge (i : Fin 4) : ℕ × Fin 3 := (i.val, 0)

def reviewer (i : Fin 4) : ℕ × Fin 3 := (i.val + 1, 0)

def hearings (i : Fin 4) : List (Fin 4) := ![[1, 2, 3], [2, 3], [3], [3]] i

theorem hearings_end (i : Fin 4) :
    hearings i ≠ [] ∧ (hearings i).length ≤ 3 ∧ (hearings i).Pairwise (· < ·) ∧ ∀ j ∈ hearings i, i < j ∨ (i = 3 ∧ j = 3) := by
  fin_cases i <;> decide

theorem reviewer_good (i : Fin 4) (s : Fin 3) (h : C₁.bad s (judge i)) : ¬ C₁.bad s (reviewer i) := by
  rw [bad_iff] at h ⊢
  simp only [judge, reviewer] at h ⊢
  omega

theorem reviewer_independent (i : Fin 4) : ¬ instS.toControl.Same (reviewer i) (judge i) := fun h => by
  rcases h with h | h
  · fin_cases i <;> simp [linS, judge, reviewer] at h
  · fin_cases i <;> simp [instS, ownerS, judge, reviewer] at h

def finalWrong (k : CourtLaw) (i : Fin 4) (s : Fin 3) : Prop :=
  C₁.bad s (judge i) ∧ ¬ (k.right i = true ∧ ¬ C₁.bad s (reviewer i))

theorem no_final_error {k : CourtLaw} (h : AppealLimit k) (i : Fin 4) (s : Fin 3) : ¬ finalWrong k i s :=
  fun hw => hw.2 ⟨h.1 i, reviewer_good i s hw.1⟩

def trial (s : Fin 3) : Prop := s ≠ 2

def defended (s : Fin 3) : Prop := s = 0

instance : DecidablePred trial := fun s => inferInstanceAs (Decidable (s ≠ 2))
instance : DecidablePred defended := fun s => inferInstanceAs (Decidable (s = 0))

noncomputable def weightFor : ℝ := ∑ s ∈ C₁.states.filter (fun s => trial s ∧ defended s), C₁.prob s
noncomputable def weightAgainst : ℝ := ∑ s ∈ C₁.states.filter (fun s => trial s ∧ ¬ defended s), C₁.prob s

theorem evidence_balanced : weightFor = 1 ∧ weightAgainst = 1 := by
  unfold weightFor weightAgainst
  rw [Finset.sum_filter, Finset.sum_filter]
  simp only [Fin.sum_univ_three, trial, defended]
  norm_num

def Convicts (k : CourtLaw) (s : Fin 3) : Prop :=
  trial s ∧ if k.accused then ¬ weightAgainst < weightFor else weightFor < weightAgainst

theorem convicts_iff (k : CourtLaw) (s : Fin 3) : Convicts k s ↔ trial s ∧ k.accused = true := by
  unfold Convicts
  rw [evidence_balanced.1, evidence_balanced.2]
  cases k.accused <;> simp

theorem acquitted {k : CourtLaw} (h : BurdenLimit k) (s : Fin 3) : ¬ Convicts k s := fun hc => by
  have := ((convicts_iff k s).1 hc).2
  rw [h] at this
  exact Bool.false_ne_true this

theorem convicted_innocent {k : CourtLaw} (h : k.accused = true) : Convicts k 0 ∧ defended 0 :=
  ⟨(convicts_iff k 0).2 ⟨by simp [trial], h⟩, rfl⟩

open Classical in

noncomputable def gain (k : CourtLaw) : ℝ :=
  (if ∀ i, k.right i = true then 0 else 1 / 3) + (if ∀ i : Fin 4, 2 ≤ i.val → k.leave i = true then 0 else 1 / 3) +
    (if k.accused then 1 / 3 else 0)

noncomputable def courtCost (k : CourtLaw) : ℝ := 1 - gain k

theorem gain_nonneg (k : CourtLaw) : 0 ≤ gain k := by unfold gain; split_ifs <;> norm_num
theorem gain_le (k : CourtLaw) : gain k ≤ 1 := by unfold gain; split_ifs <;> norm_num

open Classical in

noncomputable def loss (k : CourtLaw) (s : Fin 3) (b : ℕ × Fin 3) : ℝ :=
  (if b = (2, 0) ∧ finalWrong k 0 s then 1 / 2 else 0) + (if b = (3, 0) ∧ Convicts k s ∧ defended s then 3 / 2 else 0)

theorem loss_nonneg (k : CourtLaw) (s : Fin 3) (b : ℕ × Fin 3) : 0 ≤ loss k s b := by
  unfold loss; split_ifs <;> norm_num

noncomputable def bonus (p : LawS × CourtLaw) (n : ℕ) : ℝ := if n = 1 ∧ p.1.check = true then gain p.2 else 0

theorem bonus_nonneg (p : LawS × CourtLaw) (n : ℕ) : 0 ≤ bonus p n := by
  unfold bonus; split_ifs
  · exact gain_nonneg _
  · exact le_rfl

noncomputable def envF (p : LawS × CourtLaw) : Place → ℕ → ℝ
  | .earth, n => envS p.1.check p.1.animal p.1.sustain n + bonus p n
  | .colony _, _ => 3

noncomputable def useF (p : LawS × CourtLaw) : Place → ℕ → ℝ
  | .earth, n => useS p.1.check p.1.animal p.1.sustain n - bonus p (n + 1)
  | .colony _, _ => 0

theorem useF_nonneg (p : LawS × CourtLaw) (q : Place) (n : ℕ) : 0 ≤ useF p q n := by
  cases q with
  | colony _ => exact le_rfl
  | earth =>
    show 0 ≤ useS p.1.check p.1.animal p.1.sustain n - bonus p (n + 1)
    have h0 := useS_nonneg p.1.check p.1.animal p.1.sustain n
    unfold bonus
    split_ifs with h
    · have hn : n = 0 := by omega
      subst hn
      have := gain_le p.2
      simp only [useS, h.2, ite_true]
      split_ifs <;> linarith
    · linarith

theorem envF_nonneg (p : LawS × CourtLaw) (q : Place) (n : ℕ) : 0 ≤ envF p q n := by
  cases q with
  | colony _ => show (0 : ℝ) ≤ 3; norm_num
  | earth => exact add_nonneg (envS_nonneg _ _ _ _) (bonus_nonneg _ _)

theorem envF_step (p : LawS × CourtLaw) (q : Place) (n : ℕ) : envF p q (n + 1) = 3 - useF p q n := by
  cases q with
  | colony _ => show (3 : ℝ) = 3 - 0; norm_num
  | earth =>
    show 3 - useS p.1.check p.1.animal p.1.sustain n + bonus p (n + 1) =
      3 - (useS p.1.check p.1.animal p.1.sustain n - bonus p (n + 1))
    ring

theorem gain_meets {k : CourtLaw} (h : Meets k) : gain k = 0 := by
  have h3 : k.accused = false := h.2.2
  simp only [gain, h.2.1.1, h3, implies_true, ite_true]
  simpa using h.2.1.2.1

theorem bonus_meets {p : LawS × CourtLaw} (h : Meets p.2) (n : ℕ) : bonus p n = 0 := by
  unfold bonus; split_ifs
  · exact gain_meets h
  · rfl

theorem loss_meets {k : CourtLaw} (h : Meets k) (s : Fin 3) (b : ℕ × Fin 3) : loss k s b = 0 := by
  simp [loss, no_final_error h.2.1, acquitted h.2.2]

theorem courts_paid (p : LawS × CourtLaw) (hc : p.1.check = true) (he : p.1.sustain = true) :
    courtCost p.2 = useF p .earth 0 := by
  simp [courtCost, bonus, useF, hc, useS, he]

noncomputable def welF (p : LawS × CourtLaw) (s : Fin 3) (b : ℕ × Fin 3) : ℝ :=
  welS p.1 s (linS b) + bonus p b.1 - loss p.2 s b

noncomputable abbrev C₅ : Contract socWorld :=
  Assemble.assemble (LawS × CourtLaw) {p | p.1.animal ≠ 2 ∧ Meets p.2}
    { State := Fin 3, states := Finset.univ, mem_states := C₁.mem_states, prob := C₁.prob
      prob_pos := C₁.prob_pos, bad := C₁.bad, bad_actor := C₁.bad_actor, some_bad := C₁.some_bad
      some_good := C₁.some_good, bad_possible := C₁.bad_possible
      chance := C₁.chance, chance_pos := C₁.chance_pos, standing := C₁.standing
      standing_split := C₁.standing_split, copies_equal := C₁.copies_equal, persons_equal := C₁.persons_equal
      animal_lower := C₁.animal_lower }
    { welfare := welF, suffering := fun p s b => sufS p.1 s (linS b) + loss p.2 s b, share := fun _ _ _ => 0
      good := fun _ _ e => e, env := fun p _ q n => envF p q n, use := fun p _ q n => useF p q n
      regen := C₁.regen, suffering_nonneg := fun p s b => add_nonneg (sufS_nonneg _ _ _) (loss_nonneg _ _ _)
      welfare_eq := fun p s b => by
        show welS p.1 s (linS b) + bonus p b.1 - loss p.2 s b =
          envS p.1.check p.1.animal p.1.sustain b.1 + bonus p b.1 - (sufS p.1 s (linS b) + loss p.2 s b)
        simp only [welS, linS]
        ring
      good_mono_share := fun _ _ _ _ _ => le_rfl, good_mono_env := fun _ _ _ _ h => h
      use_nonneg := fun p _ q n => useF_nonneg p q n, env_nonneg := fun p _ q n => envF_nonneg p q n
      env_step := fun p _ q n => envF_step p q n, regen_mono := C₁.regen_mono
      budget := fun p _ q n _ _ => by simp [useF_nonneg] }
    (N := { holds := fun p => C₁.holds p.1, free := fun p => C₁.free p.1, inForce := fun p => C₁.inForce p.1
            without := fun p m => (C₁.without p.1 m, p.2), without_feasible := fun _ _ h _ => h
            Office := Fin 2, coercive := fun _ => True, checks := fun p => C₁.checks p.1
            needs := fun p => C₁.needs p.1, Level := Fin 2, smaller := fun j k => j < k
            assigned := fun p => C₁.assigned p.1, smaller_scope := fun _ _ _ => subset_rfl
            smaller_irrefl := fun j => lt_irrefl j })

theorem welfare_meets {p : LawS × CourtLaw} (h : Meets p.2) (s : Fin 3) (b : ℕ × Fin 3) :
    C₅.welfare p s b = C₁.welfare p.1 s b := by
  show welF p s b = welS p.1 s (linS b)
  rw [welF, bonus_meets h, loss_meets h]; ring

theorem value_meets {p : LawS × CourtLaw} (h : Meets p.2) (T : ℕ) (φ : ℝ → ℝ) :
    C₅.value T φ p = C₁.value T φ p.1 := by
  unfold Contract.value
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by rw [welfare_meets h]

theorem superior_iff {p q : LawS × CourtLaw} (hp : Meets p.2) (hq : Meets q.2) :
    C₅.Superior p q ↔ C₁.Superior p.1 q.1 := by
  unfold Contract.Superior Contract.Prefers
  simp only [value_meets hp, value_meets hq]

theorem justified_iff {p : LawS × CourtLaw} (hp : Meets p.2) : C₅.Justified p ↔ C₁.Justified p.1 := by
  constructor
  · intro h
    refine ⟨h.1.1, fun l hl hs => ?_⟩
    have h1 := superior_iff (p := (l, p.2)) (q := p) hp hp
    exact h.2 (l, p.2) ⟨hl, hp⟩ (h1.2 hs)
  · intro h
    refine ⟨⟨h.1, hp⟩, fun q hq hs => ?_⟩
    have h1 := superior_iff (p := q) (q := p) hq.2 hp
    exact h.2 q.1 hq.1 (h1.1 hs)

def kStar : CourtLaw := ⟨fun _ => true, fun _ => true, true, true, true, false, false, false, true⟩

theorem meets_star : Meets kStar :=
  ⟨(boundary_iff _).2 ⟨rfl, rfl⟩, ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩, rfl⟩

def pStar : LawS × CourtLaw := (lStar, kStar)

theorem star_eligible : pStar ∈ C₅.feasible := ⟨star_feasible, meets_star⟩

theorem justified_pStar : C₅.Justified pStar := (justified_iff meets_star).2 justified_star

theorem floor_pStar : C₅.Floor 2 pStar := fun s b => by
  rw [welfare_meets (p := pStar) meets_star]; exact floor_star s b

noncomputable def instF : Institutions C₅ where
  lift p b x := (instS.lift p.1 b x, p.2)
  isLift := ⟨fun p b x => instS.isLift.1 p.1 b x, fun p b x => instS.isLift.2 p.1 b x⟩
  exact p b x hx hf := by
    have h := instS.exact p.1 b x hx hf.1
    exact ⟨h.frees, h.free_else, h.holds_eq, h.checks_eq, h.needs_eq, h.assigned_eq, h.inForce_eq⟩
  feasible_of_exact _ _ _ hp _ _ _ _ := hp
  competent _ _ := True
  holder := instS.holder
  holder_actor := instS.holder_actor
  move p t j := (instS.move p.1 t j, p.2)
  move_assigned _ _ _ := rfl
  can _ _ := True
  seat := instS.seat
  Ann := LawS
  ann p := p.1
  owner := instS.owner
  owner_member := instS.owner_member

noncomputable def liftRemedy {l l' : LawS} {k : CourtLaw} (hk : Meets k) (R : Checks.Remedy C₁ instS.holder l l') :
    Checks.Remedy C₅ instF.holder (l, k) (l', k) where
  acting := R.acting
  checking := R.checking
  distinct := R.distinct
  affected := R.affected
  harm := R.harm
  cost := R.cost
  harm_nonneg := R.harm_nonneg
  cost_nonneg := R.cost_nonneg
  harm_out := R.harm_out
  cost_out := R.cost_out
  welfare_eq s b := by
    rw [welfare_meets (p := (l', k)) hk, welfare_meets (p := (l, k)) hk]
    exact R.welfare_eq s b

theorem lift_worth {l l' : LawS} {k : CourtLaw} (hk : Meets k) {R : Checks.Remedy C₁ instS.holder l l'}
    (h : R.Worth) : (liftRemedy hk R).Worth := h

theorem lift_progressive {l l' : LawS} {k : CourtLaw} (hk : Meets k) {R : Checks.Remedy C₁ instS.holder l l'}
    (h : R.Progressive) : (liftRemedy hk R).Progressive := by
  intro s b s' b' hp hc
  have := h s b s' b' hp hc
  have e1 : C₅.welfare (l, k) s b = C₁.welfare l s b := welfare_meets hk s b
  have e2 : C₅.welfare (l', k) s' b' = C₁.welfare l' s' b' := welfare_meets hk s' b'
  have e3 : C₅.welfare (l, k) s' b' = C₁.welfare l s' b' := welfare_meets hk s' b'
  refine ⟨e1.le.trans (this.1.trans e2.ge), ?_⟩
  show C₅.welfare (l, k) s b + R.prevented s b ≤ C₅.welfare (l, k) s' b' + R.prevented s' b'
  rw [e1, e3]
  exact this.2

theorem checkPremiseF : Checks.CheckPremiseC C₅ instF.holder instF.toControl where
  holder_actor := checkPremiseS.holder_actor
  office p hp o hn := by
    obtain ⟨l', hl', R, h1, h2, h3, h4⟩ := checkPremiseS.office p.1 hp.1 o hn
    exact ⟨(l', p.2), ⟨hl', hp.2⟩, liftRemedy hp.2 R, h1, h2, lift_worth hp.2 h3, lift_progressive hp.2 h4⟩
  act p hp a ha hn := by
    obtain ⟨l', hl', R, h1, h2, h3, h4⟩ := checkPremiseS.act p.1 hp.1 a ha hn
    exact ⟨(l', p.2), ⟨hl', hp.2⟩, liftRemedy hp.2 R, h1, h2, lift_worth hp.2 h3, lift_progressive hp.2 h4⟩

theorem premiseAmongF (alike : ℕ × Fin 3 → ℕ × Fin 3 → Prop) : EqualRights.PremiseAmong C₅ alike :=
  ⟨fun r => Or.inl ⟨fun p hp b hb hn => by
    obtain ⟨l', hl', h1, h2, s, h3⟩ := (nonRival r).grant p.1 hp.1 b hb hn
    refine ⟨(l', p.2), ⟨hl', hp.2⟩, fun s c hc => ?_, fun s => ?_, s, ?_⟩
    · rw [welfare_meets hp.2, welfare_meets (p := (l', p.2)) hp.2]; exact h1 s c hc
    · rw [welfare_meets hp.2, welfare_meets (p := (l', p.2)) hp.2]; exact h2 s
    · rw [welfare_meets hp.2, welfare_meets (p := (l', p.2)) hp.2]; exact h3⟩⟩

theorem measuresMatterF : Proportionality.MeasuresMatter C₅ :=
  ⟨fun p m hm hidle => measuresMatter.not_idle p.1 m hm fun s b => by
    have h := hidle s b
    have e : bonus (C₁.without p.1 m, p.2) b.1 = bonus p b.1 := rfl
    change welF (C₁.without p.1 m, p.2) s b = welF p s b at h
    unfold welF at h
    rw [e] at h
    show welS (C₁.without p.1 m) s (linS b) = welS p.1 s (linS b)
    simp only at h
    linarith⟩

theorem capableF (j : Fin 2) (t : Unit) : Contract.Capable C₅ instF.move instF.can j t := by
  refine ⟨fun _ _ => trivial, trivial, fun p hp k hjk _ => ?_⟩
  obtain ⟨rfl, rfl⟩ := Joint.smaller_eq (show j < k from hjk)
  exact Contract.prefers_of_le fun s b => by
    rw [welfare_meets (p := instF.move p t 1) hp.2, welfare_meets (p := instF.move p t 0) hp.2]
    exact (level_paretoBetter p.1 t).1 s b

theorem not_sparesF (p : LawS × CourtLaw) : ¬ Suffering.Spares C₅ p pStar := by
  rintro ⟨-, s, b, h⟩
  have h0 : C₅.suffering pStar s b = 0 := by
    show sufS lStar s (linS b) + loss kStar s b = 0
    rw [sufS_star, loss_meets meets_star, add_zero]
  rw [h0] at h
  exact absurd h (not_lt.2 (C₅.suffering_nonneg p s b))

theorem triageF : Suffering.TriageAt C₅ pStar where
  goods_fixed l' h := absurd h (not_sparesF l')
  stateless s s' b := by
    show sufS lStar s (linS b) + loss kStar s b = sufS lStar s' (linS b) + loss kStar s' b
    rw [sufS_star, sufS_star, loss_meets meets_star, loss_meets meets_star]
  stateless_sparing l' h := absurd h (not_sparesF l')
  one_victim s b _ h := by
    change 0 < sufS lStar s (linS b) + loss kStar s b at h
    rw [sufS_star, loss_meets meets_star, add_zero] at h
    exact absurd h (lt_irrefl 0)
  one_victim_sparing l' h := absurd h (not_sparesF l')
  victims_equal l' h := absurd h (not_sparesF l')
  suffering_first l' h := absurd h (not_sparesF l')

theorem premisesF : Derived.PremisesV3 C₅ instF pStar where
  equal_rights := premiseAmongF _
  measures_matter := measuresMatterF
  checks := checkPremiseF
  reassign :=
    { feasible := fun _ hp _ _ _ => hp
      assigned := fun _ _ _ => rfl
      self := fun _ _ _ _ => rfl
      twice := fun _ _ _ _ _ _ => rfl }
  devolution := ⟨fun p hp t j k hjk _ _ => by
    obtain ⟨rfl, rfl⟩ := Joint.smaller_eq (show j < k from hjk)
    obtain ⟨φ, hφ, h⟩ := (Contract.superior_of_paretoBetter (level_paretoBetter p.1 t)).2
    refine ⟨φ, hφ, h.mono fun T hT => ?_⟩
    rw [value_meets (p := instF.move p t 1) hp.2, value_meets (p := instF.move p t 0) hp.2]
    exact hT⟩
  unable := ⟨fun _ _ t hn => absurd (capableF _ t) hn⟩
  triage := triageF
  sovereign := ⟨fun p b x s hp _ _ _ => by
    rw [welfare_meets hp.2, welfare_meets (p := instF.lift p b x) hp.2]
    exact le_liberty p.1 s b⟩
  one_earth := oneEarthGen.rec fun h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩
  environment := ⟨2, 2, 0, 1, 0, ⟨fun p _ => by
      show (2 : ℝ) + bonus p 0 = 2
      simp [bonus]⟩,
    { tangents :=
        { a_nonneg := le_rfl
          good_le := fun _ x e _ _ => by
            show e ≤ 2 + 0 * (x - (3 - 2)) + 1 * (e - 2)
            linarith
          regen_le := fun e _ => by
            show (3 : ℝ) ≤ 3 + 0 * (e - 2)
            linarith }
      margin := by norm_num }, pStar, star_eligible, floor_pStar⟩

theorem badMinorityF : BadMinority C₅ := ⟨badMinority.lt_half⟩

def permitsF (p : LawS × CourtLaw) : Prop := permitsS p.1
def killsF (p : LawS × CourtLaw) : Prop := killsS p.1

noncomputable abbrev rulesF : List (Set (LawS × CourtLaw)) :=
  C₅.TRulesV5 instF.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permitsF killsF

theorem star_meets_rulesF : ∀ R ∈ rulesF, pStar ∈ R := by
  intro R hR
  simp only [rulesF, Contract.TRulesV5, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact Contract.mem_paternalismRules_of_free instF.toLiberties fun _ _ => Or.inl rfl
  · show ¬ permitsS lStar
    simp [permitsS, lStar]
  · show ¬ killsS lStar
    simp [killsS, lStar]

theorem star_mem_orderF : pStar ∈ C₅.OrderL instF 2 rulesF := by
  have hP := Derived.justified_principlesV3 instF justified_pStar premisesF
  exact Contract.mem_stepFloor (Contract.justifiedRules_of_justified justified_pStar star_meets_rulesF)
    (Derived.justified_veiledV3 instF justified_pStar premisesF) (Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl)
    hP.checks_and_balances hP.equal_rights floor_pStar

def kNoAppeal : CourtLaw := {kStar with right := fun _ => false}
def kClosed : CourtLaw := {kStar with leave := fun _ => false}
def kAccused : CourtLaw := {kStar with accused := true}
def kArtificial : CourtLaw := {kStar with artificial := true}

theorem excluded : ¬ AppealLimit kNoAppeal ∧ ¬ AppealLimit kClosed ∧ ¬ BurdenLimit kAccused ∧ ¬ Boundary kArtificial :=
  ⟨fun h => by simpa [kNoAppeal] using h.1 0, fun h => by simpa [kClosed] using h.2.1 3 (by decide),
    fun h => by simp [BurdenLimit, kAccused] at h, fun h => by simpa [kArtificial] using ((boundary_iff _).1 h).2⟩

theorem gain_noAppeal : gain kNoAppeal = 1 / 3 := by simp [gain, kNoAppeal, kStar]
theorem gain_closed : gain kClosed = 1 / 3 := by
  have : ¬ ∀ i : Fin 4, 2 ≤ i.val → kClosed.leave i = true := fun h => by simpa [kClosed] using h 3 (by decide)
  unfold gain
  simp only [this, ite_false]
  simp [kClosed, kStar]
theorem gain_accused : gain kAccused = 1 / 3 := by simp [gain, kAccused, kStar]

theorem loss_closed (s : Fin 3) (b : ℕ × Fin 3) : loss kClosed s b = 0 := by
  have h1 : ∀ i s, ¬ finalWrong kClosed i s := fun i s hw => hw.2 ⟨rfl, reviewer_good i s hw.1⟩
  have h2 : BurdenLimit kClosed := rfl
  simp [loss, h1, acquitted h2]

theorem closed_superior : C₅.Superior (lStar, kClosed) pStar := by
  refine Contract.superior_of_paretoBetter ⟨fun s b => ?_, 0, (1, 0), ?_⟩
  · rw [welfare_meets (p := pStar) meets_star]
    show welS lStar s (linS b) ≤ welF (lStar, kClosed) s b
    have := bonus_nonneg (lStar, kClosed) b.1
    simp only [welF, loss_closed]
    linarith
  · rw [welfare_meets (p := pStar) meets_star]
    show welS lStar 0 (linS (1, 0)) < welF (lStar, kClosed) 0 (1, 0)
    simp only [welF, loss_closed, bonus, gain_closed]
    simp [lStar]

theorem wrong_noAppeal : finalWrong kNoAppeal 0 0 :=
  ⟨by rw [bad_iff]; simp [judge], fun h => by simpa [kNoAppeal] using h.1⟩

theorem loss_noAppeal (s : Fin 3) (b : ℕ × Fin 3) : loss kNoAppeal s b = if s = 0 ∧ b = (2, 0) then 1 / 2 else 0 := by
  have h2 : BurdenLimit kNoAppeal := rfl
  have h1 : finalWrong kNoAppeal 0 s ↔ s = 0 := by
    constructor
    · intro h
      have := h.1
      rw [bad_iff] at this
      exact Fin.ext (by simpa [judge] using this.2.symm)
    · rintro rfl; exact wrong_noAppeal
  simp only [loss, acquitted h2, h1, false_and, and_false, ite_false, add_zero]
  by_cases hs : s = 0 <;> by_cases hb : b = (2, 0) <;> simp [hs, hb]

theorem loss_accused (s : Fin 3) (b : ℕ × Fin 3) : loss kAccused s b = if s = 0 ∧ b = (3, 0) then 3 / 2 else 0 := by
  have h1 : ∀ i s, ¬ finalWrong kAccused i s := fun i s hw => hw.2 ⟨rfl, reviewer_good i s hw.1⟩
  have h2 : (Convicts kAccused s ∧ defended s) ↔ s = 0 := by
    constructor
    · exact fun h => h.2
    · rintro rfl; exact convicted_innocent rfl
  simp only [loss, h1, h2, and_false, ite_false, zero_add]
  by_cases hs : s = 0 <;> by_cases hb : b = (3, 0) <;> simp [hs, hb]

theorem split_of {k : CourtLaw} (hg : gain k = 1 / 3) {m : ℕ} (hm1 : m ≠ 1) {L : ℝ} (hL : L < 2)
    (hl : ∀ s b, loss k s b = if s = 0 ∧ b = (m, 0) then L else 0) (hf : welS lStar 0 (linS (m, 0)) - L < 2) :
    ¬ C₅.Superior (lStar, k) pStar ∧ ¬ C₅.Superior pStar (lStar, k) := by
  have hw : ∀ s b, C₅.welfare (lStar, k) s b =
      C₅.welfare pStar s b + (if b.1 = 1 then 1 / 3 else 0) - if s = 0 ∧ b = (m, 0) then L else 0 := fun s b => by
    rw [welfare_meets (p := pStar) meets_star]
    show welF (lStar, k) s b = _
    simp only [welF, hl, bonus, hg]
    simp [pStar, lStar]
  constructor
  · refine Contract.not_superior_of_floor floor_pStar ⟨0, (m, 0), ?_⟩
    rw [hw, welfare_meets (p := pStar) meets_star]
    simp only [hm1, ite_false, and_self, ite_true]
    show welS lStar 0 (linS (m, 0)) + 0 - L < 2
    linarith
  · intro hs
    obtain ⟨T, hT, hTm⟩ := (hs.1.and (Filter.eventually_ge_atTop (m + 1))).exists
    have h2 := hT id chooser_id
    have hmT : ((m, 0) : ℕ × Fin 3) ∈ socWorld.upto T := socWorld.mem_upto.2 (by show m ≤ T; omega)
    have hsub : ({(1, 0), (1, 1), (1, 2)} : Finset (ℕ × Fin 3)) ⊆ socWorld.upto T := fun b hb => by
      refine socWorld.mem_upto.2 ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> (show 1 ≤ T; omega)
    have e : ∀ s : Fin 3, ∑ b ∈ socWorld.upto T, C₅.prob s * C₅.chance b * id (C₅.welfare (lStar, k) s b) =
        ∑ b ∈ socWorld.upto T, C₅.prob s * C₅.chance b * id (C₅.welfare pStar s b) + 1 / 3 -
          if s = 0 then L / 2 else 0 := fun s => by
      have a1 : ∑ b ∈ socWorld.upto T, C₅.prob s * C₅.chance b * (if b.1 = 1 then (1 / 3 : ℝ) else 0) = 1 / 3 := by
        rw [← Finset.sum_subset hsub fun b _ hb => ?_]
        · show ∑ b ∈ ({(1, 0), (1, 1), (1, 2)} : Finset (ℕ × Fin 3)), (1 : ℝ) * chS b * _ = _
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          norm_num [chS]
        · have : b.1 ≠ 1 := fun h => hb (by
            obtain ⟨n, i⟩ := b
            simp only at h
            subst h
            fin_cases i <;> simp)
          simp [this]
      have a2 : ∑ b ∈ socWorld.upto T, C₅.prob s * C₅.chance b *
          (if s = 0 ∧ b = (m, 0) then L else 0) = if s = 0 then L / 2 else 0 := by
        rw [Finset.sum_eq_single_of_mem _ hmT fun b _ hb => by simp [hb]]
        show (1 : ℝ) * chS (m, 0) * _ = _
        by_cases hs0 : s = 0
        · simp [chS, hs0]
          ring
        · simp [chS, hs0]
      rw [← a1, ← a2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [hw]; simp only [id]; ring
    have e2 : C₅.value T id (lStar, k) = C₅.value T id pStar + (1 - L / 2) := by
      unfold Contract.value
      rw [Finset.sum_congr rfl fun s _ => e s]
      show ∑ s : Fin 3, _ = ∑ s : Fin 3, _ + (1 - L / 2)
      simp only [Fin.sum_univ_three]
      norm_num
      ring
    linarith

theorem split_noAppeal : ¬ C₅.Superior (lStar, kNoAppeal) pStar ∧ ¬ C₅.Superior pStar (lStar, kNoAppeal) :=
  split_of gain_noAppeal (by norm_num) (by norm_num) loss_noAppeal (by
    show envS true 1 true 2 - sufS lStar 0 (linS (2, 0)) - 1 / 2 < 2
    rw [sufS_star]; norm_num [envS, useS])

theorem welS_three : welS lStar 0 (linS (3, 0)) = 3 := by
  show envS true 1 true 3 - sufS lStar 0 (linS (3, 0)) = 3
  rw [sufS_star]; norm_num [envS, useS]

theorem split_accused : ¬ C₅.Superior (lStar, kAccused) pStar ∧ ¬ C₅.Superior pStar (lStar, kAccused) :=
  split_of gain_accused (by norm_num) (by norm_num) loss_accused (by rw [welS_three]; norm_num)

theorem ban_excluded : (lBan, kStar) ∉ C₅.feasible ∧ bansUse lBan :=
  ⟨fun h => h.1 rfl, rfl⟩

theorem fourLimits_consistent :
    C₅.Justified pStar ∧ Derived.PremisesV3 C₅ instF pStar ∧ BadMinority C₅ ∧
      pStar ∈ C₅.OrderL instF 2 rulesF ∧ (∀ R ∈ rulesF, pStar ∈ R) ∧

      (∀ a : socWorld.Being, humanPart (socWorld.kind a)) ∧

      (∀ p ∈ C₅.feasible, Boundary p.2 ∧ ¬ bansUse p.1 ∧ AppealLimit p.2 ∧ BurdenLimit p.2 ∧
        (∀ i s, ¬ finalWrong p.2 i s) ∧ ∀ s, ¬ Convicts p.2 s) ∧

      (∀ i, hearings i ≠ [] ∧ (hearings i).length ≤ 3) ∧
      (∀ i, ¬ instS.toControl.Same (reviewer i) (judge i) ∧ ∀ s, C₁.bad s (judge i) → ¬ C₁.bad s (reviewer i)) ∧
      weightFor = weightAgainst ∧ courtCost kStar = C₅.use pStar 0 .earth 0 ∧

      (lStar, kArtificial) ∉ C₅.feasible ∧ (lBan, kStar) ∉ C₅.feasible ∧ (lStar, kClosed) ∉ C₅.feasible ∧
      (lStar, kNoAppeal) ∉ C₅.feasible ∧ (lStar, kAccused) ∉ C₅.feasible ∧

      C₅.Superior (lStar, kClosed) pStar ∧
      (¬ C₅.Superior (lStar, kNoAppeal) pStar ∧ ¬ C₅.Superior pStar (lStar, kNoAppeal)) ∧
      (¬ C₅.Superior (lStar, kAccused) pStar ∧ ¬ C₅.Superior pStar (lStar, kAccused)) :=
  ⟨justified_pStar, premisesF, badMinorityF, star_mem_orderF, star_meets_rulesF, kind_all,
    fun _ hp => ⟨hp.2.1, hp.1, hp.2.2.1, hp.2.2.2, no_final_error hp.2.2.1, acquitted hp.2.2.2⟩,
    fun i => ⟨(hearings_end i).1, (hearings_end i).2.1⟩, fun i => ⟨reviewer_independent i, reviewer_good i⟩,
    evidence_balanced.1.trans evidence_balanced.2.symm, courts_paid pStar rfl rfl,
    fun h => excluded.2.2.2 h.2.1, ban_excluded.1, fun h => excluded.2.1 h.2.2.1, fun h => excluded.1 h.2.2.1,
    fun h => excluded.2.2.1 h.2.2.2, closed_superior, split_noAppeal, split_accused⟩

end Lex.FourLimits
