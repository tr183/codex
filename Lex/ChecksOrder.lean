/-
Lex.ChecksOrder: checks by bodies, the order of checks and caps, assignment by lot against an assigning official,
the checks and suffering steps on benches and layers of review, and the level of review above a polity.

**What this module adds.**

1. **A check whose success is any event** (`EventRemedy`). Lex.Checks' `Checks.Remedy` stops an act exactly when the
   acting holder is bad and the checking holder is good. Here the event in which the check stops the act is arbitrary,
   so a check by a body (which errs when its bad members alone can carry its acts, `Bodies.Errs`) is covered. The exact
   conditions of Lex.Checks carry over: the utilitarian value is the expected harm prevented less the expected cost
   (`EventRemedy.value_id_sub`), every chooser weakly prefers a progressive check worth its cost
   (`EventRemedy.prefers`), and it is superior (`EventRemedy.superior`).
2. **Checks by bodies, derived from the veil** (Const. Art. 67(4), Market failures Art. M5(4)). Under a premise of
   checks for bodies (`CheckPremiseBodies`: wherever a feasible law leaves an office without a check by a body under
   separate control, or a coercive act without two such bodies, a feasible law adds a check by bodies worth its cost
   with progressive cost), every justified law meets `Bodies.CheckedBodies` (`justified_checkedBodies`, every chooser).
   The premise with single holders follows from Lex.Checks' premise (`checkPremiseBodies_ofHolders`), so it is
   consistent (`Models.checkPremiseBodies_consistent`).
3. **A panel against a single checker.** Replacing one checker by a body (a panel drawn by lot) changes the
   utilitarian value by the extra harm stopped less the extra cost (`upgrade_value_id_sub`); where the panel stops
   every act the single checker would and more, and the extra cost is progressive and worth it, the law with the
   panel is superior for every chooser (`upgrade_superior`). Under G3 a panel of three drawn by lot stops a bad act
   more often than a single checker drawn independently (`lot_panel_stops_more`).
4. **Checks before caps** (Const. Art. 74). In Lex.Concentration's two-outcome model (premise X): a check that cuts a
   bad holder's harm to what a lower cap would leave is weakly preferred by every chooser to the lower cap iff its
   cost is at most the gains of scale (and freedom) the lower cap gives up (`harmCut_check_prefers_iff`), superior
   where below (`harmCut_check_superior`), and the cap superior where above (`harmCut_cap_superior`). A check that
   only stops a bad holder with some chance (`Concentration.stopValue_eq`) is preferred by every chooser where it
   leaves no outcome worse (`stop_check_prefers`), but where its bad outcome is worse than the cap's, the cautious
   chooser prefers the cap, so the check is not superior (`stop_check_not_prefers`): the order of Article 74 is a
   theorem for checks that cut harm, and not for every chooser for checks that only stop with a chance.
5. **Assignment by lot against an assigning official** (Courts Art. K8). An official who assigns cases is an actor,
   bad with some chance `q`; a bad official steers the case to a judge who errs more. Assignment by lot saves
   `q (e_s − e_L)` of the rate of wrong decisions (`official_rates`) and is superior where its cost is below that times
   the stake (`lot_beats_official`); with the official steering the case to the judge with a stake, and `q = p` (G2),
   the saving is `p · p (1 − 1/N)(1 − e₀)` (`lot_beats_official_G`).
6. **Benches and layers: the checks and suffering steps** (Courts Arts K11, K15). Where the rungs of a ladder (benches of
   different sizes, numbers of layers of review) have the same checks and concurrences, P3 with common control holds
   for all justified rungs or none (`checkedC_congr`), so the checks step of the cascade keeps every rung the freedom
   step keeps (`ladder_stepChecks_eq`). Where the rungs cause the same suffering, every rung protects ex ante and the
   suffering step keeps every justified rung (`ladder_cascadeSuffering_eq`); where more judges or layers never add
   suffering, the largest rung always protects ex ante (`ladder_top_protects`).
7. **Review at the level above** (International Arts I45, I5(2)). A level that does not reach a being the task affects
   is never the level a subsidiary law assigns it to (`not_assigned_of_not_reach`): review of a polity's acts never
   goes to a neighbouring polity's level, and a dispute between two polities to neither's own level
   (`dispute_level`); it goes to a level that reaches every being affected.
-/
import Lex.Checks
import Lex.Concentration
import Lex.Courts
import Lex.Joint

open Finset

namespace Lex.ChecksOrder

open Contract (superior_irrefl)

variable {W : World} {C : Contract W}

/-! ## 1. A check whose success is any event -/

open Classical in
/-- **A check whose success is an event.** The law `l'` adds to `l` a check that stops a bad act in the states
`stops` (for a check by one holder: the acting holder is bad and the checking holder good; for a check by bodies: the
acting body errs and the checking body does not). Where it stops the act, each being `b` is spared the harm `harm b`;
the check costs `cost s b`. Both are confined to a finite set of beings. All else is equal. -/
structure EventRemedy (C : Contract W) (l l' : C.Law) where
  stops : C.State → Prop
  affected : Finset W.Being
  harm : W.Being → ℝ
  cost : C.State → W.Being → ℝ
  harm_nonneg : ∀ b, 0 ≤ harm b
  cost_nonneg : ∀ s b, 0 ≤ cost s b
  harm_out : ∀ b, b ∉ affected → harm b = 0
  cost_out : ∀ s b, b ∉ affected → cost s b = 0
  welfare_eq : ∀ s b, C.welfare l' s b = C.welfare l s b + (if stops s then harm b else 0) - cost s b

namespace EventRemedy

variable {l l' : C.Law} (R : EventRemedy C l l')

open Classical in
/-- The harm the check prevents for the being `b` in the state `s`. -/
noncomputable def prevented (s : C.State) (b : W.Being) : ℝ := if R.stops s then R.harm b else 0

theorem welfare_eq' (s : C.State) (b : W.Being) :
    C.welfare l' s b = C.welfare l s b + R.prevented s b - R.cost s b :=
  R.welfare_eq s b

theorem prevented_nonneg (s : C.State) (b : W.Being) : 0 ≤ R.prevented s b := by
  unfold prevented; split_ifs
  · exact R.harm_nonneg b
  · exact le_rfl

theorem prevented_out (s : C.State) {b : W.Being} (hb : b ∉ R.affected) : R.prevented s b = 0 := by
  unfold prevented; split_ifs
  · exact R.harm_out b hb
  · rfl

/-- The expected harm prevented, behind the veil (unnormalized). -/
noncomputable def gain : ℝ := ∑ s ∈ C.states, ∑ b ∈ R.affected, C.prob s * C.chance b * R.prevented s b

/-- The expected cost, behind the veil (unnormalized). -/
noncomputable def burden : ℝ := ∑ s ∈ C.states, ∑ b ∈ R.affected, C.prob s * C.chance b * R.cost s b

/-- The harm weighted by the chance of being each being acted on. -/
noncomputable def harmMass : ℝ := ∑ b ∈ R.affected, C.chance b * R.harm b

/-- The check is worth its cost. -/
def Worth : Prop := R.burden < R.gain

/-- The check's cost is progressive (as `Checks.Remedy.Progressive`): whoever it spares stays no better off than
whoever pays for it. -/
def Progressive : Prop :=
  ∀ s b s' b', 0 < R.prevented s b → 0 < R.cost s' b' →
    C.welfare l s b ≤ C.welfare l' s' b' ∧
      C.welfare l s b + R.prevented s b ≤ C.welfare l s' b' + R.prevented s' b'

theorem eventually_affected : ∀ᶠ T in Filter.atTop, R.affected ⊆ W.upto T :=
  Filter.eventually_atTop.2 ⟨R.affected.sup W.gen, fun _ hT _ hb =>
    W.mem_upto.2 ((Finset.le_sup hb).trans hT)⟩

theorem gain_upto {T : ℕ} (hT : R.affected ⊆ W.upto T) :
    R.gain = ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * R.prevented s b :=
  Finset.sum_congr rfl fun s _ => Finset.sum_subset hT fun b _ hb => by rw [R.prevented_out s hb, mul_zero]

theorem burden_upto {T : ℕ} (hT : R.affected ⊆ W.upto T) :
    R.burden = ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * R.cost s b :=
  Finset.sum_congr rfl fun s _ => Finset.sum_subset hT fun b _ hb => by rw [R.cost_out s b hb, mul_zero]

/-- **The utilitarian value of the check** is the expected harm it prevents less its expected cost. -/
theorem value_id_sub {T : ℕ} (hT : R.affected ⊆ W.upto T) :
    C.value T id l' - C.value T id l = R.gain - R.burden := by
  rw [R.gain_upto hT, R.burden_upto hT]
  unfold Contract.value
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [id_eq, R.welfare_eq']
  ring

/-- **Every chooser weakly prefers a progressive check that prevents at least its cost.** -/
theorem prefers (hp : R.Progressive) (hw : R.burden ≤ R.gain) : C.Prefers l' l := by
  intro φ hφ
  filter_upwards [R.eventually_affected] with T hT
  have key := Checks.transfer (C.states ×ˢ W.upto T) hφ (fun i => C.prob i.1 * C.chance i.2)
    (fun i => C.welfare l i.1 i.2) (fun i => R.prevented i.1 i.2) (fun i => R.cost i.1 i.2)
    (fun i _ => (Contract.weight_pos i.1 i.2).le) (fun i _ => R.prevented_nonneg i.1 i.2)
    (fun i _ => R.cost_nonneg i.1 i.2)
    (by simp only [Finset.sum_product]; rw [← R.gain_upto hT, ← R.burden_upto hT]; exact hw)
    (fun i _ j _ hi hj => by
      have := hp i.1 i.2 j.1 j.2 hi hj
      rw [R.welfare_eq'] at this
      exact this)
  simp only [Finset.sum_product] at key
  simp only [Contract.value, R.welfare_eq']
  exact key

/-- **A progressive check worth its cost is superior** (every chooser weakly, the utilitarian strictly). -/
theorem superior (hp : R.Progressive) (hw : R.Worth) : C.Superior l' l := by
  refine ⟨R.prefers hp hw.le, id, chooser_id, ?_⟩
  filter_upwards [R.eventually_affected] with T hT
  have := R.value_id_sub hT
  unfold Worth at hw
  linarith

/-- **The harm prevented is the chance that the check stops the act times the weighted harm.** -/
theorem gain_eq : R.gain = Checks.mass C R.stops * R.harmMass := by
  classical
  unfold gain Checks.mass harmMass
  rw [Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : R.stops s
  · rw [ite_eq_left hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold prevented
    rw [ite_eq_left hs]
    ring
  · rw [ite_eq_right hs, zero_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    unfold prevented
    rw [ite_eq_right hs, mul_zero]

/-- **A check by one holder is a check whose success is an event** (`Checks.Remedy`): it stops the act exactly when
the acting holder is bad and the checking holder good. -/
noncomputable def ofRemedy {holder : C.Office → W.Being} (R : Checks.Remedy C holder l l') : EventRemedy C l l' where
  stops := R.stops
  affected := R.affected
  harm := R.harm
  cost := R.cost
  harm_nonneg := R.harm_nonneg
  cost_nonneg := R.cost_nonneg
  harm_out := R.harm_out
  cost_out := R.cost_out
  welfare_eq s b := by
    classical
    rw [R.welfare_eq s b]
    congr 2
    exact if_congr Iff.rfl rfl rfl

theorem ofRemedy_prevented {holder : C.Office → W.Being} (R : Checks.Remedy C holder l l') (s : C.State)
    (b : W.Being) : (ofRemedy R).prevented s b = R.prevented s b := by
  classical
  unfold prevented Checks.Remedy.prevented
  exact if_congr Iff.rfl rfl rfl

theorem ofRemedy_worth {holder : C.Office → W.Being} {R : Checks.Remedy C holder l l'} (h : R.Worth) :
    (ofRemedy R).Worth := by
  unfold Worth gain burden
  simp only [ofRemedy_prevented]
  exact h

theorem ofRemedy_progressive {holder : C.Office → W.Being} {R : Checks.Remedy C holder l l'}
    (h : R.Progressive) : (ofRemedy R).Progressive := by
  intro s b s' b' h1 h2
  rw [ofRemedy_prevented, ofRemedy_prevented]
  rw [ofRemedy_prevented] at h1
  exact h s b s' b' h1 h2

end EventRemedy

/-! ## 2. Checks by bodies, derived from the veil (Const. Art. 67(4), Art. M5(4)) -/

/-- The check `R` is **a check by the body of the office `checking` on the body of the office `acting`**: it stops
an act exactly when the acting body errs (its bad members alone can carry its acts) and the checking body does not. -/
def EventRemedy.ByBodies {l l' : C.Law} (R : EventRemedy C l l') (B : Bodies C) (acting checking : C.Office) :
    Prop :=
  ∀ s, R.stops s ↔ B.Errs acting s ∧ ¬ B.Errs checking s

/-- **The premise of checks and balances, for bodies.** As Lex.Checks' `Checks.CheckPremiseC`, with each office held
by a body: wherever a feasible law leaves an office without a check by a body under separate control
(`Bodies.Separate`), a feasible law adds a check by bodies on it, worth its cost and with progressive cost; and
likewise wherever a coercive act lacks the concurrence of two bodies under separate control. -/
structure CheckPremiseBodies (C : Contract W) (B : Bodies C) (K : Control C) : Prop where
  office : ∀ l ∈ C.feasible, ∀ o, (¬ ∃ o', B.Separate K o' o ∧ C.checks l o' o) →
    ∃ l' ∈ C.feasible, ∃ o', ∃ R : EventRemedy C l l',
      R.ByBodies B o o' ∧ C.checks l' o' o ∧ R.Worth ∧ R.Progressive
  act : ∀ l ∈ C.feasible, ∀ a, C.coercive a →
    (¬ ∃ o o', B.Separate K o o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) →
    ∃ l' ∈ C.feasible, ∃ o o', ∃ R : EventRemedy C l l',
      R.ByBodies B o o' ∧ o ∈ C.needs l' a ∧ o' ∈ C.needs l' a ∧ R.Worth ∧ R.Progressive

/-- **Checks by bodies, derived from the veil (every chooser; Const. Art. 67(4), Art. M5(4)).** Under the premise of
checks for bodies, a law the contract does not reject lets every office, held by a body, be stopped by an office whose
body is under separate control, and makes every coercive act need the concurrence of two offices whose bodies are under
separate control: `Bodies.CheckedBodies`. -/
theorem justified_checkedBodies {B : Bodies C} {K : Control C} {l : C.Law} (h : C.Justified l)
    (P : CheckPremiseBodies C B K) : B.CheckedBodies K l := by
  refine ⟨fun o => ?_, fun a ha => ?_⟩
  · by_contra hn
    obtain ⟨l', hl', -, R, -, -, hw, hp⟩ := P.office l h.1 o hn
    exact h.2 l' hl' (R.superior hp hw)
  · by_contra hn
    obtain ⟨l', hl', -, -, R, -, -, -, hw, hp⟩ := P.act l h.1 a ha hn
    exact h.2 l' hl' (R.superior hp hw)

/-- With single holders, a check by one holder is a check by bodies of one. -/
theorem byBodies_ofHolders (H : Holders C) {l l' : C.Law} (R : Checks.Remedy C H.holder l l') :
    (EventRemedy.ofRemedy R).ByBodies (Bodies.ofHolders H) R.acting R.checking := fun s => by
  rw [Bodies.ofHolders_errs_iff, Bodies.ofHolders_errs_iff]
  exact Iff.rfl

/-- **With single holders, Lex.Checks' premise gives the premise for bodies** (bodies of one, `Bodies.ofHolders`). -/
theorem checkPremiseBodies_ofHolders (H : Holders C) {K : Control C} (P : Checks.CheckPremiseC C H.holder K) :
    CheckPremiseBodies C (Bodies.ofHolders H) K where
  office l hl o hn := by
    have hsep : ∀ o', (Bodies.ofHolders H).Separate K o' o ↔ ¬ K.Same (H.holder o') (H.holder o) :=
      fun o' => by simp [Bodies.Separate, Bodies.ofHolders]
    obtain ⟨l', hl', R, hR, hc, hw, hp⟩ := P.office l hl o fun ⟨o', h1, h2⟩ => hn ⟨o', (hsep o').2 h1, h2⟩
    refine ⟨l', hl', R.checking, EventRemedy.ofRemedy R, ?_, hc, EventRemedy.ofRemedy_worth hw,
      EventRemedy.ofRemedy_progressive hp⟩
    rw [← hR]
    exact byBodies_ofHolders H R
  act l hl a ha hn := by
    have hsep : ∀ o o', (Bodies.ofHolders H).Separate K o o' ↔ ¬ K.Same (H.holder o) (H.holder o') :=
      fun o o' => by simp [Bodies.Separate, Bodies.ofHolders]
    obtain ⟨l', hl', R, h1, h2, hw, hp⟩ :=
      P.act l hl a ha fun ⟨o, o', h0, h1, h2⟩ => hn ⟨o, o', (hsep o o').2 h0, h1, h2⟩
    exact ⟨l', hl', R.acting, R.checking, EventRemedy.ofRemedy R, byBodies_ofHolders H R, h1, h2,
      EventRemedy.ofRemedy_worth hw, EventRemedy.ofRemedy_progressive hp⟩

/-! ## 3. A panel against a single checker -/

namespace EventRemedy

variable {l lS lP : C.Law}

/-- **Upgrading a check.** Two checks on the same act, adding to the law `l` the same harm prevented where they stop
it: `RS` (say a single checker) and `RP` (say a panel). Where the second stops every act the first would
(`hnest`) and costs each being at least as much in every state (`hcost`), going from the first to the second is
itself a check: it stops the act where the second does and the first does not, and costs the difference. -/
noncomputable def upgrade (RS : EventRemedy C l lS) (RP : EventRemedy C l lP) (haff : RS.affected = RP.affected)
    (hharm : ∀ b, RS.harm b = RP.harm b) (hnest : ∀ s, RS.stops s → RP.stops s)
    (hcost : ∀ s b, RS.cost s b ≤ RP.cost s b) : EventRemedy C lS lP where
  stops s := RP.stops s ∧ ¬ RS.stops s
  affected := RP.affected
  harm := RP.harm
  cost s b := RP.cost s b - RS.cost s b
  harm_nonneg := RP.harm_nonneg
  cost_nonneg s b := sub_nonneg.2 (hcost s b)
  harm_out := RP.harm_out
  cost_out s b hb := by rw [RP.cost_out s b hb, RS.cost_out s b (haff ▸ hb), sub_self]
  welfare_eq s b := by
    classical
    rw [RP.welfare_eq s b, RS.welfare_eq s b, hharm b]
    by_cases hS : RS.stops s
    · rw [ite_eq_left hS, ite_eq_left (hnest s hS), ite_eq_right (fun h => h.2 hS)]
      ring
    · rw [ite_eq_right hS]
      by_cases hP : RP.stops s
      · rw [ite_eq_left hP, ite_eq_left ⟨hP, hS⟩]; ring
      · rw [ite_eq_right hP, ite_eq_right (fun h => hP h.1)]; ring

/-- **A panel that stops every act a single checker would, and more, is superior where the extra cost is worth it**
(every chooser weakly, the utilitarian strictly), when the extra cost is progressive. -/
theorem upgrade_superior (RS : EventRemedy C l lS) (RP : EventRemedy C l lP) (haff : RS.affected = RP.affected)
    (hharm : ∀ b, RS.harm b = RP.harm b) (hnest : ∀ s, RS.stops s → RP.stops s)
    (hcost : ∀ s b, RS.cost s b ≤ RP.cost s b) (hp : (upgrade RS RP haff hharm hnest hcost).Progressive)
    (hw : (upgrade RS RP haff hharm hnest hcost).Worth) : C.Superior lP lS :=
  (upgrade RS RP haff hharm hnest hcost).superior hp hw

/-- **The utilitarian value of replacing one check by another** on the same act with the same harm: the extra harm
stopped, `(m_P − m_S) H̄`, less the extra expected cost. No nesting is needed. -/
theorem upgrade_value_id_sub (RS : EventRemedy C l lS) (RP : EventRemedy C l lP)
    (haff : RS.affected = RP.affected) (hharm : ∀ b, RS.harm b = RP.harm b) {T : ℕ}
    (hT : RP.affected ⊆ W.upto T) :
    C.value T id lP - C.value T id lS =
      (Checks.mass C RP.stops - Checks.mass C RS.stops) * RP.harmMass - (RP.burden - RS.burden) := by
  have h1 := RP.value_id_sub hT
  have h2 := RS.value_id_sub (haff ▸ hT)
  have hm : RS.harmMass = RP.harmMass := by
    unfold harmMass; rw [haff]; exact Finset.sum_congr rfl fun b _ => by rw [hharm b]
  rw [RP.gain_eq] at h1
  rw [RS.gain_eq, hm] at h2
  linarith

/-- **The utilitarian prefers the panel strictly** wherever its extra cost is below the extra harm it stops. -/
theorem upgrade_util_better (RS : EventRemedy C l lS) (RP : EventRemedy C l lP)
    (haff : RS.affected = RP.affected) (hharm : ∀ b, RS.harm b = RP.harm b)
    (hlt : RP.burden - RS.burden < (Checks.mass C RP.stops - Checks.mass C RS.stops) * RP.harmMass) :
    ∀ᶠ T in Filter.atTop, C.value T id lS < C.value T id lP := by
  filter_upwards [RP.eventually_affected] with T hT
  have := upgrade_value_id_sub RS RP haff hharm hT
  linarith

end EventRemedy

/-- **Under G3 a panel of three drawn by lot stops a bad act more often than one checker** (rates; independent
draws). The acting holder is bad with chance `p`, the share of an actor's chance of being bad (G2); a single checker
drawn independently stops the act with chance `p (1 − p)`, a panel of three drawn independently by lot, deciding by
majority, with chance `p (1 − (3p² − 2p³))`. Under G3, `p < 1/2`, so the panel stops strictly more: the difference is
`p (p − (3p² − 2p³)) > 0` (`Majority.lot_panel_of_badMinority`). -/
theorem lot_panel_stops_more (hG : BadMinority C) {j : W.Being} (hj : W.actor j) :
    let p := C.pBad j / ∑ s ∈ C.states, C.prob s
    p * (1 - p) < p * (1 - Majority.panelErr p) := by
  intro p
  have hpos : 0 < p := by
    have h1 : 0 < C.pBad j := Contract.pBad_pos hj
    obtain ⟨s₀, -⟩ := Contract.exists_bad (C := C) hj
    have hm : 0 < ∑ s ∈ C.states, C.prob s :=
      Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩
    exact div_pos h1 hm
  have hlt : Majority.panelErr p < p := Majority.lot_panel_of_badMinority hG hj
  have := mul_lt_mul_of_pos_left hlt hpos
  linarith

/-! ## 4. Checks before caps (Const. Art. 74) -/

section CapsAndChecks

open Concentration

/-- **A check that cuts harm, against a lower cap (every chooser, exactly).** Premise X (`Concentration.Exposure`):
every position is exposed to a bad holder of the power with the same chance `p`. The lower cap `lX` gives the gains of
scale `Gc` and, under a bad holder, `Gc − D`. The check `lK` keeps the higher cap, with gains `Gx`, and cuts a bad
holder's harm to the same `D` the lower cap leaves, at the cost `κ`. Every chooser weakly prefers the check iff its
cost is at most the gains (of scale, and of the freedom the lower cap curtails) that the lower cap gives up:
`κ ≤ Gx − Gc`. -/
theorem harmCut_check_prefers_iff (E : Exposure C) {lK lX : C.Law} {Gx Gc D κ : ℝ}
    (hK : E.Gives lK (Gx - κ) (Gx - κ - D)) (hX : E.Gives lX Gc (Gc - D)) :
    C.Prefers lK lX ↔ κ ≤ Gx - Gc := by
  rw [E.prefers_iff hK hX]
  constructor
  · intro h
    have := h id chooser_id
    simp only [lv, id] at this
    linarith
  · intro h φ hφ
    exact lv_mono hφ.1 E.p_mem.1 E.p_mem.2 (by linarith) (by linarith)

/-- **Checks before caps, where the check costs less than the cap gives up**: the law with the check is superior to
the law with the lower cap (every chooser weakly, the utilitarian strictly), so the lower cap is not justified. -/
theorem harmCut_check_superior (E : Exposure C) {lK lX : C.Law} {Gx Gc D κ : ℝ}
    (hK : E.Gives lK (Gx - κ) (Gx - κ - D)) (hX : E.Gives lX Gc (Gc - D)) (hlt : κ < Gx - Gc) :
    C.Superior lK lX := by
  rw [E.superior_iff hK hX]
  refine ⟨fun φ hφ => lv_mono hφ.1 E.p_mem.1 E.p_mem.2 (by linarith) (by linarith), id, chooser_id, ?_⟩
  simp only [lv, id]
  linarith

/-- **Caps before checks, where the check costs more than the cap gives up**: then the lower cap is superior. The
order of Article 74 holds exactly where checks are the cheaper way to the same protection. -/
theorem harmCut_cap_superior (E : Exposure C) {lK lX : C.Law} {Gx Gc D κ : ℝ}
    (hK : E.Gives lK (Gx - κ) (Gx - κ - D)) (hX : E.Gives lX Gc (Gc - D)) (hlt : Gx - Gc < κ) :
    C.Superior lX lK := by
  rw [E.superior_iff hX hK]
  refine ⟨fun φ hφ => lv_mono hφ.1 E.p_mem.1 E.p_mem.2 (by linarith) (by linarith), id, chooser_id, ?_⟩
  simp only [lv, id]
  linarith

/-- **A check that stops with a chance, against a lower cap: every chooser, where no outcome is worse.** The check
`lK` keeps the higher cap and stops a bad holder with some chance, so a position is exposed with the chance `E'.p`
(`p (1 − k)` by `Concentration.stopValue_eq`), no more than under the lower cap, `E.p`. If, net of its cost, the check
leaves the good outcome and the bad outcome no worse than the cap does, every chooser weakly prefers the check. -/
theorem stop_check_prefers (E E' : Exposure C) {lK lX : C.Law} {Gx Gc Dx Dc κ : ℝ}
    (hK : E'.Gives lK (Gx - κ) (Gx - κ - Dx)) (hX : E.Gives lX Gc (Gc - Dc)) (hp : E'.p ≤ E.p)
    (hD : 0 ≤ Dx) (hg : Gc ≤ Gx - κ) (hw : Gc - Dc ≤ Gx - κ - Dx) : C.Prefers lK lX :=
  prefers_of_lv E' E hK hX fun φ hφ =>
    lv_dominance hφ.1 E'.p_mem.1 hp E.p_mem.2 (by linarith) hg hw

/-- **But not every chooser prefers a check that only stops with a chance.** Where the check leaves a bad holder's
harm, when it fails to stop it, larger than the lower cap would (`Gx − κ − Dx < Gc − Dc`), and fails with positive
chance, the cautious chooser `min (·) (Gc − Dc)` strictly prefers the lower cap: the law with the check is not weakly
preferred by every chooser, so it is not superior. This holds even when the check's expected harm and cost equal the
cap's, so the order of Article 74 is not a theorem for checks that only stop with a chance. -/
theorem stop_check_not_prefers (E E' : Exposure C) {lK lX : C.Law} {Gx Gc Dx Dc κ : ℝ}
    (hK : E'.Gives lK (Gx - κ) (Gx - κ - Dx)) (hX : E.Gives lX Gc (Gc - Dc)) (hDc : 0 ≤ Dc)
    (hp' : 0 < E'.p) (hw : Gx - κ - Dx < Gc - Dc) : ¬ C.Prefers lK lX := by
  intro h
  set t := Gc - Dc
  have hlt : lv (fun x => min x t) E'.p (Gx - κ) (Gx - κ - Dx) < lv (fun x => min x t) E.p Gc t := by
    unfold lv
    beta_reduce
    have h1 : min Gc t = t := min_eq_right (by simp only [t]; linarith)
    have h2 : min t t = t := min_self t
    have h3 : min (Gx - κ - Dx) t = Gx - κ - Dx := min_eq_left hw.le
    have h4 : min (Gx - κ) t ≤ t := min_le_right _ _
    rw [h1, h2, h3]
    have := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 E'.p_mem.2)
    have := mul_lt_mul_of_pos_left hw hp'
    nlinarith
  obtain ⟨T, hT, hpos⟩ := ((h _ (chooser_min t)).and E.eventually_weight_pos).exists
  rw [E.value_eq hX, E'.value_eq hK] at hT
  have := mul_lt_mul_of_pos_left hlt hpos
  linarith

end CapsAndChecks

/-! ## 5. Assignment by lot against an assigning official (Courts Art. K8) -/

/-- **What an assigning official costs, in rates.** The official is an actor, bad with chance `q` (G). A good official
assigns as impartially as the lot, with the rate of wrong decisions `e_L`; a bad one steers the case to a judge who
decides it wrongly more often, `e_s`. The rate is `(1 − q) e_L + q e_s`, and the lot saves `q (e_s − e_L)`. -/
theorem official_rates (q eL eS : ℝ) : ((1 - q) * eL + q * eS) - eL = q * (eS - eL) := by ring

/-- **Assignment by lot beats an assigning official (every chooser).** A progressively funded reform from assignment
by an official to assignment by lot is superior when its cost is below `q (e_s − e_L)` times the stake. -/
theorem lot_beats_official {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {q eL eS : ℝ} (hq : 0 ≤ q) (he : eL ≤ eS)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = ((1 - q) * eL + q * eS) * case b ∧
      Courts.mass C R.wrong' b = eL * case b)
    (hlt : R.burden < q * (eS - eL) * R.stake case) : C.Superior l' l := by
  refine R.superior_rates hp h ?_ hc (by rw [official_rates]; exact hlt)
  have := mul_nonneg hq (sub_nonneg.2 he)
  linarith

/-- **The saving with the official bad as often as a judge** (G2: every actor has the same chance `p`), steering the
case to the judge with a stake, who decides it wrongly when bad (Lex.Courts' rates, `Courts.assignment_rates`): the
lot's rate is `p/N + (1 − p/N) e₀`, the official's is `(1 − p)` times that plus `p (p + (1 − p) e₀)`, and the lot
saves `p · p (1 − 1/N)(1 − e₀)`. -/
theorem official_rates_G (p e₀ : ℝ) {N : ℝ} (hN : N ≠ 0) :
    ((1 - p) * (p / N + (1 - p / N) * e₀) + p * (p + (1 - p) * e₀)) - (p / N + (1 - p / N) * e₀) =
      p * (p * (1 - 1 / N) * (1 - e₀)) := by
  rw [official_rates, (Courts.assignment_rates p e₀ hN).1]

/-- **Assignment by lot beats an official as likely to be bad as a judge (every chooser)**, when its cost is below
`p · p (1 − 1/N)(1 − e₀)` times the stake, with `N ≥ 1` judges, `0 ≤ p` and `e₀ ≤ 1`. -/
theorem lot_beats_official_G {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p e₀ N : ℝ} (hp0 : 0 ≤ p) (he₀ : e₀ ≤ 1) (hN : 1 ≤ N)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b =
        ((1 - p) * (p / N + (1 - p / N) * e₀) + p * (p + (1 - p) * e₀)) * case b ∧
      Courts.mass C R.wrong' b = (p / N + (1 - p / N) * e₀) * case b)
    (hlt : R.burden < p * (p * (1 - 1 / N) * (1 - e₀)) * R.stake case) : C.Superior l' l := by
  have hN0 : (0 : ℝ) < N := by linarith
  have k1 : 0 ≤ 1 - 1 / N := by rw [sub_nonneg, div_le_one hN0]; exact hN
  refine R.superior_rates hp h ?_ hc (by rw [official_rates_G p e₀ hN0.ne']; exact hlt)
  have := official_rates_G p e₀ hN0.ne'
  have := mul_nonneg hp0 (mul_nonneg (mul_nonneg hp0 k1) (sub_nonneg.2 he₀))
  linarith

/-! ## 6. Benches and layers of review: the checks and suffering steps (Courts Arts K11, K15) -/

/-- **A cascade step keeps every law where its test does not separate them**: if the property holds of all the laws
of `S` or of none, the step keeps `S`. -/
theorem filterOr_eq_of_const {S : Set C.Law} {P : C.Law → Prop} (h : ∀ l ∈ S, ∀ l' ∈ S, P l → P l') :
    Contract.filterOr C S P = S := by
  ext l
  refine ⟨fun hl => hl.1, fun hl => ⟨hl, ?_⟩⟩
  by_cases hP : P l
  · exact Or.inl hP
  · exact Or.inr fun l' hl' hP' => hP (h l' hl' l hl hP')

/-- **P3 with common control depends on a justified law only through its checks and concurrences.** If a law is
checked, so is every justified law with the same checks and the same offices needed for each act. -/
theorem checkedC_congr {holder : C.Office → W.Being} {K : Control C} {l l' : C.Law} (hl' : C.Justified l') (hc : C.checks l = C.checks l') (hn : C.needs l = C.needs l') :
    C.CheckedC holder K l → C.CheckedC holder K l' := by
  intro h
  refine ⟨?_, ?_, (Contract.Justified.not_too_concentratedC (K := K) hl').1,
    (Contract.Justified.not_too_concentratedC (K := K) hl').2⟩
  · rw [← hc]; exact h.1
  · rw [← hn]; exact h.2.1

/-- **The checks step does not choose among benches or numbers of layers.** For a ladder of laws (Lex.Courts'
`Courts.Ladder`: benches of different sizes, or different numbers of layers of review, which are all the feasible
laws), suppose the rungs from `n₀` up have the same checks and concurrences (more judges, or more layers above the
first, change no office's checks), and that every justified rung is at or above `n₀` (benches: `n₀ = 0`; layers:
`n₀ = 1`, the justified numbers being `n ≥ min k K` with `min k K ≥ 1`). Then the cascade's checks step keeps every rung
that its freedom step keeps: P3 with common control narrows neither the bench nor the number of layers. -/
theorem ladder_stepChecks_eq (Lad : Courts.Ladder C) (I : Institutions C) {n₀ : ℕ}
    (hJ : ∀ n ≤ Lad.K, C.Justified (Lad.lay n) → n₀ ≤ n)
    (hc : ∀ n m, n₀ ≤ n → n₀ ≤ m → n ≤ Lad.K → m ≤ Lad.K → C.checks (Lad.lay n) = C.checks (Lad.lay m))
    (hn : ∀ n m, n₀ ≤ n → n₀ ≤ m → n ≤ Lad.K → m ≤ Lad.K → C.needs (Lad.lay n) = C.needs (Lad.lay m)) :
    Contract.cascadeChecks C I = Contract.cascadeFreedom C I := by
  unfold Contract.cascadeChecks Contract.cascadeFreedom Contract.stepChecks
  refine filterOr_eq_of_const fun l hl l' hl' hP => ?_
  have j : C.Justified l := Contract.filterOr_subset _ _ (Contract.filterOr_subset _ _ hl)
  have j' : C.Justified l' := Contract.filterOr_subset _ _ (Contract.filterOr_subset _ _ hl')
  obtain ⟨n, hnK, rfl⟩ := Lad.only_lay l j.1
  obtain ⟨m, hmK, rfl⟩ := Lad.only_lay l' j'.1
  exact checkedC_congr j' (hc n m (hJ n hnK j) (hJ m hmK j') hnK hmK)
    (hn n m (hJ n hnK j) (hJ m hmK j') hnK hmK) hP

/-- **Where the rungs cause the same suffering, every rung protects ex ante**: no feasible law spares any being any
suffering. -/
theorem ladder_protects_of_eq (Lad : Courts.Ladder C)
    (hs : ∀ n m, n ≤ Lad.K → m ≤ Lad.K → C.suffering (Lad.lay n) = C.suffering (Lad.lay m)) {n : ℕ}
    (hn : n ≤ Lad.K) : Contract.ProtectsExAnte C (Lad.lay n) := by
  intro s b l' hl' hlt
  obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'
  rw [hs m n hm hn] at hlt
  exact absurd hlt (lt_irrefl _)

/-- **The suffering step does not choose among benches or numbers of layers where they cause the same suffering**:
it keeps every justified rung. -/
theorem ladder_cascadeSuffering_eq (Lad : Courts.Ladder C)
    (hs : ∀ n m, n ≤ Lad.K → m ≤ Lad.K → C.suffering (Lad.lay n) = C.suffering (Lad.lay m)) :
    Contract.cascadeSuffering C = {l | C.Justified l} := by
  unfold Contract.cascadeSuffering Contract.stepSuffering
  refine filterOr_eq_of_const fun l hl l' hl' _ => ?_
  obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'.1
  exact ladder_protects_of_eq Lad hs hm

/-- **Where more judges or layers never add suffering, the largest rung protects ex ante**: no feasible rung spares any
being suffering the largest one imposes. So the suffering step keeps the largest feasible bench, or number of layers,
whenever it is justified (`Courts.Ladder.justified_iff`: it always is under that theorem's premises); whether it also
keeps the smaller justified rungs depends on consent and on the comparison of expected suffering, and is not settled
here. -/
theorem ladder_top_protects (Lad : Courts.Ladder C)
    (hs : ∀ n m, n ≤ m → m ≤ Lad.K → ∀ s b, C.suffering (Lad.lay m) s b ≤ C.suffering (Lad.lay n) s b) :
    Contract.ProtectsExAnte C (Lad.lay Lad.K) := by
  intro s b l' hl' hlt
  obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'
  exact absurd hlt (not_lt.2 (hs m Lad.K hm le_rfl s b))

/-! ## 7. Review at the level above (International Arts I45, I5(2)) -/

/-- **A level that does not reach a being the task affects is never assigned the task** by a subsidiary law (L1: a
level can handle a task only if it reaches everyone the task affects). -/
theorem not_assigned_of_not_reach {l : C.Law} (hS : C.Subsidiary l) {t : C.Task} {j : C.Level} {b : W.Being}
    (hb : b ∈ C.affected t) (hj : b ∉ C.scope j) : C.assigned l t ≠ j := by
  intro h
  have := C.able_scope _ _ (hS t).1
  rw [h] at this
  exact hj (this hb)

/-- **Review of a polity's acts goes to a level that reaches every being affected, and is the smallest able** (Art.
I45). Under a subsidiary law the review task is assigned to a level whose scope contains every being the reviewed acts
affect, no smaller level being able; a neighbouring polity's level, which misses some of them, is never assigned it.
Combined with the checks step (`HumanRights.justified_review_outside`: the reviewing office is not under the reviewed
government's control), the review sits at a level above the polity, not beside it. -/
theorem review_level {l : C.Law} (hS : C.Subsidiary l) (t : C.Task) :
    C.affected t ⊆ C.scope (C.assigned l t) ∧ (∀ j, C.smaller j (C.assigned l t) → ¬ C.able j t) ∧
      ∀ N : C.Level, (∃ b ∈ C.affected t, b ∉ C.scope N) → C.assigned l t ≠ N :=
  ⟨C.able_scope _ _ (hS t).1, (hS t).2, fun _ ⟨_, hb, hN⟩ => not_assigned_of_not_reach hS hb hN⟩

/-- **A dispute between two polities goes to neither's own level** (Art. I5(2), with Courts Art. K81(1)). If the
dispute affects a being outside each polity's level, a subsidiary law assigns it to a third level, which reaches every
being affected, both polities' included, and is the smallest able. -/
theorem dispute_level {l : C.Law} (hS : C.Subsidiary l) {t : C.Task} {A B : C.Level} {a b : W.Being}
    (ha : a ∈ C.affected t) (haB : a ∉ C.scope B) (hb : b ∈ C.affected t) (hbA : b ∉ C.scope A) :
    C.assigned l t ≠ A ∧ C.assigned l t ≠ B ∧ C.affected t ⊆ C.scope (C.assigned l t) ∧
      ∀ j, C.smaller j (C.assigned l t) → ¬ C.able j t :=
  ⟨not_assigned_of_not_reach hS hb hbA, not_assigned_of_not_reach hS ha haB, C.able_scope _ _ (hS t).1, (hS t).2⟩

/-! ## 8. Models: the premises are not vacuous -/

namespace Models

/-- **The premise of checks for bodies is consistent** (bodies of one): Lex.Joint's world with two offices, whose
check premise with common control holds (`Joint.V3.checkPremiseC`), meets it. -/
theorem checkPremiseBodies_consistent :
    CheckPremiseBodies Joint.V3.contractV (Bodies.ofHolders Joint.V3.instV.toHolders) Joint.V3.instV.toControl :=
  checkPremiseBodies_ofHolders Joint.V3.instV.toHolders Joint.V3.checkPremiseC

/-- **In that world every justified law is checked by bodies under separate control.** -/
theorem checkedBodies_of_justified {l : Joint.V3.contractV.Law} (h : Joint.V3.contractV.Justified l) :
    (Bodies.ofHolders Joint.V3.instV.toHolders).CheckedBodies Joint.V3.instV.toControl l :=
  justified_checkedBodies h checkPremiseBodies_consistent

/-- The model of checks before caps: law `true` keeps the higher cap with a check (gains 3, cost 1, a bad holder's
harm cut to 1), law `false` lowers the cap (gains 1, the same harm 1); a bad holder holds the power with chance 1/2. -/
noncomputable abbrev capModel : Contract Concentration.Models.world :=
  Concentration.Models.contract (Set.univ : Set Bool) (fun l => if l then 2 else 1) (fun l => if l then 1 else 0)
    (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (1 / 2) ⟨by norm_num, by norm_num⟩

/-- **In the model the check is superior to the lower cap, which is not justified, and the check is.** -/
theorem check_before_cap_model :
    capModel.Superior true false ∧ ¬ capModel.Justified false ∧ capModel.Justified true := by
  let E := Concentration.Models.exposure (Set.univ : Set Bool) (fun l => if l then 2 else 1)
    (fun l => if l then 1 else 0) (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (1 / 2) ⟨by norm_num, by norm_num⟩
  have gives := Concentration.Models.gives (Set.univ : Set Bool) (fun l => if l then 2 else 1)
    (fun l => if l then 1 else 0) (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (1 / 2) ⟨by norm_num, by norm_num⟩
  have hK : E.Gives true ((3 : ℝ) - 1) (3 - 1 - 1) := by
    have := gives true; simp only [ite_true] at this; norm_num; exact this
  have hX : E.Gives false (1 : ℝ) (1 - 1) := by
    have := gives false; simp only [Bool.false_eq_true, ite_false] at this; norm_num; exact this
  have hs : capModel.Superior true false := harmCut_check_superior E hK hX (by norm_num)
  refine ⟨hs, fun hJ => hJ.2 true (Set.mem_univ _) hs, Set.mem_univ _, fun l' _ hl' => ?_⟩
  cases l'
  · exact Contract.superior_asymm hs hl'
  · exact superior_irrefl _ hl'

end Models

end Lex.ChecksOrder
