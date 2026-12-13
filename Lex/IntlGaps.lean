/-
Lex.IntlGaps: results for the international chapter that the Codex had marked as not yet derived.

Every chooser means every increasing concave `φ` (`Chooser`). "Clean" means a model without the veil.

**1. The beings a task affects, from welfare (Articles I4(7), I6(2)).** The core gives `Contract.affected t` as a
datum. Here it is defined from welfare, without changing the core: `TaskVariants` says which feasible laws differ only
in what they decide on a task, and `affectedW V t` is the set of beings whose welfare some such pair of laws makes
different in some state.
- `mover_affectedW`: a mover whom a movement rule binds (the mover fares better, in some state, under the variant that
  does not restrict it) is among the beings the rule's task affects; `not_affectedW_iff`: a being is not affected
  exactly when every variant leaves its welfare unchanged.
- `colonist_not_affectedW`: a being whose share, suffering, place's starting environment and use of its place no
  variant changes is not affected (E1, E2 through `International.colonist_unaffected`); so a colony's environmental
  task, which leaves the beings elsewhere as they are, affects only the colony (`affectedW_sub_place`).
- `Covers V` (every being whose welfare the task can change is among `affected t`) and `OnlyWelfare V` (only those)
  are the two halves of reading `affected` as welfare-based. Under `Covers`, a subsidiary law makes a movement rule at
  a level that reaches every mover it binds (`movers_in_scope`); under `OnlyWelfare` and territorial jurisdiction, a
  colony's environmental task is one the colony's level reaches (`colony_task_reached`).
- `withAffectedW`: every contract can be given the welfare-based reading without changing anything the veil
  compares, so the reading is always available (`withAffectedW_affected`, `withAffectedW_covers`,
  `withAffectedW_onlyWelfare`) and justification is unchanged (`withAffectedW_justified_iff`).

**2. Misattributed operations (Article I33(3)).** Where a polity's countermeasure falls on a being wrongly held
responsible, a law that compensates it, at a cost spread over the payers (`Misattributed`), is weakly preferred by every
chooser (`Misattributed.prefers`) and superior when the loss is positive (`Misattributed.superior`); spreading never
lowers a concave chooser's value (`spread_le`). Consistent: `Models.mis_premise`, `Models.mis_superior`.

**3. A being that moves faster than a decision (Article I6).** `MovingGeo`: hardware whose site depends on time. The
polity of the hardware at the decision cannot enforce when the decision takes effect if the hardware has moved
(`decision_unreached`); no polity reaches every move between two polities (`no_polity_reaches_every_move`); a level
whose territory holds every reachable site does (`cover_reaches`); the hardware rule read at the decision is not
justified against it (`hardware_at_decision_rejected`).

**4. Indivisible stakes and courts (Article I5(2)).** `indivisible_settlement_iff`, `indivisible_no_settlement`: with an
indivisible stake no settlement may be preferred by both to war; a court (a lottery over the stake) is, exactly in a
band (`court_band_iff`, `court_exists`, `court_worth`); where the stake is divisible bargaining beats any costly court
(`bargain_beats_court`).

**5. Border adjustments and large coalitions (Article I71).** In Barrett's model with the export part of the cost
removed (`ba_stable_iff`), a stable coalition of all members gains each less than one polity's own benefit
(`ba_large_gain_small`), and the adjustment does not enlarge the stable coalition (`ba_not_larger`).

**6. Force on a host's territory (Article I17).** If some harmed being starts no higher than every gainer, a shift is
not every chooser's rule (`Shift.not_prefers_of_low_loser`, `force_on_host_not_every_chooser`); a willing and able host
that harms fewer is preferred (`host_action_preferred`).

**7. Extinction (Article I9).** Under premise NC, the worth of keeping a species is the critical-level sum over its
future members plus the cost bearers' change (`extinction_value_sub`); losing a species whose members would live above
the level, at no cost to others, is not justified (`extinction_rejected`). The value of a species to humans is not
derived.
-/
import Lex.International
import Lex.Worlds
import Lex.Cyberspace
import Lex.GlobalGoods
import Lex.Bridges
import Lex.Population

open Finset Filter

namespace Lex.IntlGaps

open Contract

/-! ## 1. The beings a task affects, from welfare -/

section Affected

variable {W : World} {C : Contract W}

/-- **Variants of a task.** `differ t l l'`: the laws `l` and `l'` differ only in what they decide on the task `t`
(a movement rule, a colony's environmental policy). -/
structure TaskVariants (C : Contract W) where
  differ : C.Task → C.Law → C.Law → Prop

/-- **The beings a task affects, from welfare**: those whose welfare, in some state, differs between two feasible laws
that differ only in what they decide on the task. -/
def affectedW (V : TaskVariants C) (t : C.Task) : Set W.Being :=
  {b | ∃ l ∈ C.feasible, ∃ l' ∈ C.feasible, V.differ t l l' ∧ ∃ s, C.welfare l s b ≠ C.welfare l' s b}

/-- A being is not affected by a task exactly when every pair of its feasible variants gives it the same welfare in
every state. -/
theorem not_affectedW_iff (V : TaskVariants C) (t : C.Task) (b : W.Being) :
    b ∉ affectedW V t ↔
      ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, V.differ t l l' → ∀ s, C.welfare l s b = C.welfare l' s b := by
  simp only [affectedW, Set.mem_ofPred_eq, not_exists, not_and, ne_eq, not_not]

/-- **A mover whom a movement rule binds is affected by it** (Article I4(7)). If the movement rule is the task `t`,
`lR` restricts and `lF` does not, both feasible and differing only on `t`, and in some state the mover `m` fares
better under `lF`, then `m` is among the beings `t` affects. -/
theorem mover_affectedW (V : TaskVariants C) {t : C.Task} {lR lF : C.Law} (hR : lR ∈ C.feasible)
    (hF : lF ∈ C.feasible) (hd : V.differ t lR lF) {m : W.Being} {s : C.State}
    (hbind : C.welfare lR s m < C.welfare lF s m) : m ∈ affectedW V t :=
  ⟨lR, hR, lF, hF, hd, s, hbind.ne⟩

/-- **A being no variant reaches is not affected** (Article I6(2); E1, E2). If every pair of feasible variants of `t`
gives the being `b` the same share and suffering in every state, starts its place from the same environment and takes
the same from its place in every generation, then `b` is not among the beings `t` affects. -/
theorem colonist_not_affectedW (V : TaskVariants C) {t : C.Task} {b : W.Being}
    (h : ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, V.differ t l l' → ∀ s,
      C.share l s b = C.share l' s b ∧ C.suffering l s b = C.suffering l' s b ∧
      C.env l s (W.place b) 0 = C.env l' s (W.place b) 0 ∧
      ∀ n, C.use l s (W.place b) n = C.use l' s (W.place b) n) : b ∉ affectedW V t := by
  rw [not_affectedW_iff]
  intro l hl l' hl' hd s
  obtain ⟨h1, h2, h3, h4⟩ := h l hl l' hl' hd s
  exact International.colonist_unaffected h1 h2 h3 h4

/-- **A colony's environmental task affects only the colony** (Article I6(2); E1, E2). If the variants of `t` leave
every being outside the place `p` with the same share and suffering, and leave the starting environment and the use of
every place other than `p` unchanged, every being `t` affects is at `p`. -/
theorem affectedW_sub_place (V : TaskVariants C) {t : C.Task} {p : Place}
    (hsh : ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, V.differ t l l' → ∀ s b, W.place b ≠ p →
      C.share l s b = C.share l' s b ∧ C.suffering l s b = C.suffering l' s b)
    (henv : ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, V.differ t l l' → ∀ s q, q ≠ p →
      C.env l s q 0 = C.env l' s q 0 ∧ ∀ n, C.use l s q n = C.use l' s q n) :
    affectedW V t ⊆ {b | W.place b = p} := by
  intro b hb
  by_contra hp
  refine colonist_not_affectedW V (fun l hl l' hl' hd s => ?_) hb
  obtain ⟨h1, h2⟩ := hsh l hl l' hl' hd s b hp
  obtain ⟨h3, h4⟩ := henv l hl l' hl' hd s (W.place b) hp
  exact ⟨h1, h2, h3, h4⟩

/-- **The core's affected beings include every being whose welfare the task can change.** One half of the
welfare-based reading of `Contract.affected`. -/
def Covers (V : TaskVariants C) : Prop := ∀ t, affectedW V t ⊆ C.affected t

/-- **The core's affected beings are only beings whose welfare the task can change.** The other half. -/
def OnlyWelfare (V : TaskVariants C) : Prop := ∀ t, C.affected t ⊆ affectedW V t

/-- **A movement rule is made at a level that reaches every mover it binds** (Article I4(7); P4 in its derived
form). Under `Covers`, a subsidiary law assigns the movement task `t` to a level whose scope contains every mover that
some feasible restriction of `t` binds. -/
theorem movers_in_scope (V : TaskVariants C) (hV : Covers V) (Lv : Levels C) {l : C.Law}
    (hP4 : C.SubsidiaryCapable Lv.move Lv.can l) {t : C.Task} {M : Set W.Being}
    (hM : ∀ m ∈ M, ∃ lR ∈ C.feasible, ∃ lF ∈ C.feasible, V.differ t lR lF ∧
      ∃ s, C.welfare lR s m < C.welfare lF s m) :
    M ⊆ C.scope (C.assigned l t) := by
  refine International.planetary_of_global_v2 Lv hP4 (fun m hm => hV t ?_)
  obtain ⟨lR, hR, lF, hF, hd, s, hs⟩ := hM m hm
  exact mover_affectedW V hR hF hd hs

/-- **A colony's environmental task is one the colony's level reaches** (Article I6(2)). Under `OnlyWelfare` and
territorial jurisdiction, if the variants of `t` change nothing for beings outside the colony `p` (as in
`affectedW_sub_place`), every level whose territory contains `p` reaches every being `t` affects: a level of the
colony is not ruled out for lack of reach, and the subsidiarity results of Lex.International apply to it. -/
theorem colony_task_reached (V : TaskVariants C) (hV : OnlyWelfare V) {terr : C.Level → Set Place}
    (hT : International.Territorial C terr) {t : C.Task} {p : Place}
    (hsh : ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, V.differ t l l' → ∀ s b, W.place b ≠ p →
      C.share l s b = C.share l' s b ∧ C.suffering l s b = C.suffering l' s b)
    (henv : ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, V.differ t l l' → ∀ s q, q ≠ p →
      C.env l s q 0 = C.env l' s q 0 ∧ ∀ n, C.use l s q n = C.use l' s q n)
    {j : C.Level} (hj : p ∈ terr j) : C.affected t ⊆ C.scope j := by
  intro b hb
  have hp : W.place b = p := affectedW_sub_place V hsh henv (hV t hb)
  rw [hT.scope_eq, hp]
  exact hj

/-- **The welfare-based reading is always available.** The contract `C` with `affected` read from welfare and each
level able to handle a task only if it reaches every being the task affects in that sense (and `C` lets it). Nothing
the veil compares changes. -/
def withAffectedW (C : Contract W) (V : TaskVariants C) : Contract W :=
  { C with
    affected := affectedW V
    able := fun j t => C.able j t ∧ affectedW V t ⊆ C.scope j
    able_scope := fun _ _ h => h.2 }

/-- In `withAffectedW`, the affected beings are those whose welfare the task can change. -/
theorem withAffectedW_affected (V : TaskVariants C) (t : C.Task) :
    (withAffectedW C V).affected t = affectedW V t := rfl

/-- **Justification does not change** under the welfare-based reading. -/
theorem withAffectedW_justified_iff (V : TaskVariants C) (l : C.Law) :
    (withAffectedW C V).Justified l ↔ C.Justified l := Iff.rfl

/-- The variants of `C`, read in `withAffectedW`. -/
def TaskVariants.lift (V : TaskVariants C) : TaskVariants (withAffectedW C V) := ⟨V.differ⟩

/-- **Both halves of the reading hold in `withAffectedW`.** -/
theorem withAffectedW_covers (V : TaskVariants C) : Covers V.lift := fun _ => subset_rfl

theorem withAffectedW_onlyWelfare (V : TaskVariants C) : OnlyWelfare V.lift := fun _ => subset_rfl

end Affected

/-! ## 2. Compensation for misattributed operations (Article I33(3)) -/

section Misattribution

/-- **Spreading a loss over those at least as well off** (clean). For a chooser `φ`, a being at `x` raised by `L ≥ 0`,
and `n ≥ 1` beings each lowered by `L / n` from levels at least `x + L`: the gain to the first at least matches the
loss to the others. -/
theorem spread_le {ι : Type*} {φ : ℝ → ℝ} (hφ : Chooser φ) {P : Finset ι} {y : ι → ℝ} {x L : ℝ}
    (hn : 0 < P.card) (hL : 0 ≤ L) (hy : ∀ i ∈ P, x + L ≤ y i) :
    ∑ i ∈ P, (φ (y i) - φ (y i - L / P.card)) ≤ φ (x + L) - φ x := by
  have hn' : (0 : ℝ) < P.card := by exact_mod_cast hn
  set n : ℝ := (P.card : ℝ)
  set d := L / n
  have hd : 0 ≤ d := div_nonneg hL hn'.le
  set c := x + L
  have hterm : ∀ i ∈ P, φ (y i) - φ (y i - d) ≤ φ c - φ (c - d) := by
    intro i hi
    have k := two_contract (p := 1) (q := 1) hφ zero_le_one zero_le_one (c := c - d) (a := y i) (x := c)
      (y := y i - d) (by linarith) (hy i hi) (by linarith [hy i hi]) (by linarith) (by linarith)
    linarith
  have hsum : ∑ i ∈ P, (φ (y i) - φ (y i - d)) ≤ n * (φ c - φ (c - d)) := by
    calc ∑ i ∈ P, (φ (y i) - φ (y i - d)) ≤ ∑ _i ∈ P, (φ c - φ (c - d)) := Finset.sum_le_sum hterm
      _ = n * (φ c - φ (c - d)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hconc : n * (φ c - φ (c - d)) ≤ φ c - φ x := by
    have h1 : (1 : ℝ) ≤ n := by simp only [n]; exact_mod_cast hn
    have ha : 0 ≤ (n - 1) / n := div_nonneg (by linarith) hn'.le
    have hb : 0 ≤ 1 / n := div_nonneg zero_le_one hn'.le
    have hab : (n - 1) / n + 1 / n = 1 := by field_simp; ring
    have k := hφ.2.2 (Set.mem_univ c) (Set.mem_univ x) ha hb hab
    simp only [smul_eq_mul] at k
    have e : (n - 1) / n * c + 1 / n * x = c - d := by
      simp only [c, d]; field_simp; ring
    rw [e] at k
    have k2 : (n - 1) * φ c + φ x ≤ n * φ (c - d) := by
      have := mul_le_mul_of_nonneg_left k hn'.le
      have e2 : n * ((n - 1) / n * φ c + 1 / n * φ x) = (n - 1) * φ c + φ x := by field_simp
      linarith
    linarith
  linarith

variable {W : World} {C : Contract W}

/-- Weak preference from a group's part of each state (every chooser): the weak half of
`Contract.superior_of_groupState`. -/
theorem prefers_of_groupState {G : Finset W.Being} {l l' : C.Law}
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hle : ∀ φ, Chooser φ → ∀ s, ∑ b ∈ G, C.chance b * φ (C.welfare l s b) ≤
      ∑ b ∈ G, C.chance b * φ (C.welfare l' s b)) : C.Prefers l' l := by
  have hsub : ∀ T, G.sup W.gen ≤ T → G ⊆ W.upto T := fun T hT b hb =>
    W.mem_upto.2 ((Finset.le_sup (f := W.gen) hb).trans hT)
  intro φ hφ
  refine Filter.eventually_atTop.2 ⟨G.sup W.gen, fun T hT => ?_⟩
  unfold Contract.value
  refine Finset.sum_le_sum fun s _ => ?_
  have hd := Contract.state_compare (hsub T hT) (l := l) (l' := l') s φ (hout s)
  nlinarith [mul_le_mul_of_nonneg_left (hle φ hφ s) (C.prob_pos s).le]

/-- **Premise M (a misattributed operation and its compensation).** In each state the being `v` is struck by an
operation wrongly attributed to its polity and loses `L s ≥ 0` (zero in the states where no misattribution occurs).
Under `lC` the polity that conducted the operation compensates `v` in full, its members `P` (to which `v` does not
belong) each paying an equal part `L s / |P|`; under `lN` the loss lies where it falls. Nothing else differs, and the
victim made whole is no better off than any member before paying. -/
structure Misattributed (C : Contract W) (lN lC : C.Law) (v : W.Being) (P : Finset W.Being) (L : C.State → ℝ) :
    Prop where
  v_not : v ∉ P
  payers : 0 < P.card
  loss_nonneg : ∀ s, 0 ≤ L s
  victim : ∀ s, C.welfare lC s v = C.welfare lN s v + L s
  payer : ∀ s, ∀ b ∈ P, C.welfare lC s b = C.welfare lN s b - L s / P.card
  others : ∀ s b, b ≠ v → b ∉ P → C.welfare lC s b = C.welfare lN s b
  no_overshoot : ∀ s, ∀ b ∈ P, C.welfare lN s v + L s ≤ C.welfare lN s b

open Classical in
/-- The group's part of a state, compared: under M, with equal chances, every chooser values it at least as much under
compensation. -/
theorem Misattributed.state_le {lN lC : C.Law} {v : W.Being} {P : Finset W.Being} {L : C.State → ℝ}
    (h : Misattributed C lN lC v P L) {w0 : ℝ} (hw0 : 0 < w0) (hch : ∀ b ∈ insert v P, C.chance b = w0)
    {φ : ℝ → ℝ} (hφ : Chooser φ) (s : C.State) :
    ∑ b ∈ insert v P, C.chance b * φ (C.welfare lN s b) ≤ ∑ b ∈ insert v P, C.chance b * φ (C.welfare lC s b) := by
  have eN : ∑ b ∈ P, C.chance b * φ (C.welfare lN s b) = ∑ b ∈ P, w0 * φ (C.welfare lN s b) :=
    Finset.sum_congr rfl fun b hb => by rw [hch b (Finset.mem_insert_of_mem hb)]
  have eC : ∑ b ∈ P, C.chance b * φ (C.welfare lC s b) =
      ∑ b ∈ P, w0 * φ (C.welfare lN s b - L s / P.card) :=
    Finset.sum_congr rfl fun b hb => by rw [hch b (Finset.mem_insert_of_mem hb), h.payer s b hb]
  rw [Finset.sum_insert h.v_not, Finset.sum_insert h.v_not, hch v (Finset.mem_insert_self v P), eN, eC,
    h.victim s]
  have k := spread_le hφ (P := P) (y := fun b => C.welfare lN s b) (x := C.welfare lN s v) (L := L s)
    h.payers (h.loss_nonneg s) (h.no_overshoot s)
  have e : ∑ b ∈ P, w0 * φ (C.welfare lN s b) - ∑ b ∈ P, w0 * φ (C.welfare lN s b - L s / P.card) =
      w0 * ∑ b ∈ P, (φ (C.welfare lN s b) - φ (C.welfare lN s b - L s / P.card)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  nlinarith [mul_le_mul_of_nonneg_left k hw0.le]

open Classical in
/-- **Compensation for a misattributed operation, from the veil** (Article I33(3); every chooser weakly). Under M, with
the victim and the members of the conducting polity of equal chance (individuals), every chooser weakly prefers the law
under which the polity that conducted the operation compensates the being wrongly struck. -/
theorem Misattributed.prefers {lN lC : C.Law} {v : W.Being} {P : Finset W.Being} {L : C.State → ℝ}
    (h : Misattributed C lN lC v P L) {w0 : ℝ} (hw0 : 0 < w0) (hch : ∀ b ∈ insert v P, C.chance b = w0) :
    C.Prefers lC lN := by
  refine prefers_of_groupState (G := insert v P) (fun s b hb => ?_) fun φ hφ s => h.state_le hw0 hch hφ s
  simp only [Finset.mem_insert, not_or] at hb
  exact h.others s b hb.1 hb.2

open Classical in
/-- **... and superior** (Article I33(3); every chooser weakly, a cautious chooser strictly) where in some state the
loss is positive and every member still stands, after paying, at or above the victim made whole. -/
theorem Misattributed.superior {lN lC : C.Law} {v : W.Being} {P : Finset W.Being} {L : C.State → ℝ}
    (h : Misattributed C lN lC v P L) {w0 : ℝ} (hw0 : 0 < w0) (hch : ∀ b ∈ insert v P, C.chance b = w0)
    {s₀ : C.State} (hL : 0 < L s₀)
    (hrest : ∀ b ∈ P, C.welfare lN s₀ v + L s₀ ≤ C.welfare lN s₀ b - L s₀ / P.card) :
    C.Superior lC lN := by
  refine superior_of_groupState (G := insert v P) (fun s b hb => ?_)
    (fun φ hφ s => h.state_le hw0 hch hφ s) ⟨fun z => min z (C.welfare lN s₀ v + L s₀), chooser_min _, s₀, ?_⟩
  · simp only [Finset.mem_insert, not_or] at hb
    exact h.others s b hb.1 hb.2
  · show ∑ b ∈ insert v P, C.chance b * min (C.welfare lN s₀ b) (C.welfare lN s₀ v + L s₀) <
      ∑ b ∈ insert v P, C.chance b * min (C.welfare lC s₀ b) (C.welfare lN s₀ v + L s₀)
    rw [Finset.sum_insert h.v_not, Finset.sum_insert h.v_not, h.victim s₀]
    have e : ∀ b ∈ P, C.chance b * min (C.welfare lN s₀ b) (C.welfare lN s₀ v + L s₀) =
        C.chance b * min (C.welfare lC s₀ b) (C.welfare lN s₀ v + L s₀) := by
      intro b hb
      rw [h.payer s₀ b hb, min_eq_right (h.no_overshoot s₀ b hb), min_eq_right (hrest b hb)]
    rw [Finset.sum_congr rfl e, min_self, min_eq_left (by linarith)]
    have := mul_lt_mul_of_pos_left (show C.welfare lN s₀ v < C.welfare lN s₀ v + L s₀ by linarith)
      (C.chance_pos v)
    linarith

/-- **The conducting polity bears the loss: its care is then the world's** (clean; Article I33(3)). A polity chooses
the care `x` it takes in attribution at cost `c x`; misattribution then strikes with chance `p x` and costs the beings
struck `L`. If the polity bears the loss (`I33(3)`), its own cost is the world's cost, so a care level it finds best is
best for the world. If it does not, it takes the care `x₀` that is cheapest to it, and the world's cost there is at
least the world's cost at the liable polity's choice, strictly unless `x₀` is itself best for the world. -/
theorem liability_aligns {X : Type*} {c p : X → ℝ} {L : ℝ} {xL x₀ : X}
    (hL : ∀ x, c xL + p xL * L ≤ c x + p x * L) :
    (∀ x, c xL + p xL * L ≤ c x + p x * L) ∧ c xL + p xL * L ≤ c x₀ + p x₀ * L ∧
      ((∃ x, c x + p x * L < c x₀ + p x₀ * L) → c xL + p xL * L < c x₀ + p x₀ * L) := by
  refine ⟨hL, hL x₀, fun ⟨x, hx⟩ => lt_of_le_of_lt (hL x) hx⟩

end Misattribution

/-! ## 3. A cyber being that moves faster than a decision (Article I6) -/

section FastMover

/-- **Hardware that moves.** As `Cyberspace.Geography`, but where each being's hardware runs depends on the time:
`hwAt τ b`. The hardware stays at the being's place (a move between polities of one place). -/
structure MovingGeo (W : World) where
  Site : Type
  Polity : Type
  hwAt : ℝ → W.Being → Set Site
  terr : Polity → Set Site
  placeOf : Site → Place
  refines : ∀ τ b, ∀ x ∈ hwAt τ b, placeOf x = W.place b

variable {W : World}

/-- The geography at the time `τ`. -/
def MovingGeo.at (M : MovingGeo W) (τ : ℝ) : Cyberspace.Geography W :=
  ⟨M.Site, M.Polity, M.hwAt τ, M.terr, M.placeOf, M.refines τ⟩

/-- The territorial map, fixed in time. -/
theorem MovingGeo.partition (M : MovingGeo W) {pol : M.Site → M.Polity} (h : ∀ x j, x ∈ M.terr j ↔ pol x = j)
    (τ : ℝ) : (M.at τ).Partition pol := ⟨h⟩

/-- **A decision taken by the polity of the hardware may not reach it when executed** (clean; Article I6). A decision
taken at time `τ` takes effect at `τ + δ` (`δ` at least the light delay between the deciding seat and the hardware).
If by then the hardware has moved, from the site `x` to the site `y` of another polity, the polity of the hardware at
the decision cannot enforce on the being when its decision takes effect. -/
theorem decision_unreached (M : MovingGeo W) {pol : M.Site → M.Polity} (h : ∀ x j, x ∈ M.terr j ↔ pol x = j)
    {k : W.Being} {τ δ : ℝ} {x y : M.Site} (hx : M.hwAt τ k = {x}) (hy : M.hwAt (τ + δ) k = {y})
    (hxy : pol y ≠ pol x) : (∃ x' ∈ M.hwAt τ k, pol x' = pol x) ∧ ¬ (M.at (τ + δ)).Enforceable (pol x) k := by
  refine ⟨⟨x, by rw [hx]; rfl, rfl⟩, fun he => hxy ?_⟩
  exact ((Cyberspace.Geography.enforceable_single_iff (M.partition h (τ + δ)) hy).1 he).symm

/-- **No polity reaches every move** (clean; Article I6). If within the delay the hardware could be at either of two
sites of different polities, then for every polity there is one of the two moves after which it cannot enforce on the
being when its decision takes effect. -/
theorem no_polity_reaches_every_move (M : MovingGeo W) {pol : M.Site → M.Polity}
    (h : ∀ x j, x ∈ M.terr j ↔ pol x = j) {y₁ y₂ : M.Site} (hd : pol y₁ ≠ pol y₂) (j : M.Polity) :
    ∃ y ∈ ({y₁, y₂} : Set M.Site), ∀ t k, M.hwAt t k = {y} → ¬ (M.at t).Enforceable j k := by
  have key : ∀ y, pol y ≠ j → ∀ t k, M.hwAt t k = {y} → ¬ (M.at t).Enforceable j k := fun y hy t k hk he =>
    hy ((Cyberspace.Geography.enforceable_single_iff (M.partition h t) hk).1 he).symm
  by_cases h1 : pol y₁ = j
  · exact ⟨y₂, Or.inr rfl, key y₂ fun h2 => hd (h1.trans h2.symm)⟩
  · exact ⟨y₁, Or.inl rfl, key y₁ h1⟩

/-- **A level whose territory holds every site the hardware can reach within the delay reaches it** (clean; Article
I6). If at the time the decision takes effect all of the being's hardware is at sites in the territory of `j` (and it
runs somewhere), `j` can enforce. -/
theorem cover_reaches (M : MovingGeo W) {k : W.Being} {t : ℝ} {j : M.Polity} (hne : (M.hwAt t k).Nonempty)
    (hsub : M.hwAt t k ⊆ M.terr j) : (M.at t).Enforceable j k := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, hx, hsub hx⟩

variable {C : Contract W}

/-- **The hardware rule read at the decision is rejected for a being that moves faster than the decision** (Article
I6; every chooser). Where the being's hardware, at one site `x` when the decision is taken, is at a site `y` of another
polity when it takes effect, the law governing the being by the polity of its hardware at the decision is not justified
wherever, unreached, a bad actor harms (`Contract.HarmInBadHands`) and a law governing it by a jurisdiction that reaches
it when decisions take effect (a level whose territory holds the sites it can move to, `cover_reaches`) is feasible. -/
theorem hardware_at_decision_rejected (M : MovingGeo W) {pol : M.Site → M.Polity}
    (h : ∀ x j, x ∈ M.terr j ↔ pol x = j) {k t : W.Being} {τ δ : ℝ} {x y : M.Site} (hy : M.hwAt (τ + δ) k = {y})
    (hxy : pol y ≠ pol x) {lU lH : C.Law} {jH : M.Polity} (hreach : (M.at (τ + δ)).Enforceable jH k)
    (harm : Contract.HarmInBadHands C lU lH k t) (hf : lH ∈ C.feasible) : ¬ C.Justified lU := by
  have hun : ¬ (M.at (τ + δ)).Enforceable (pol x) k := fun he =>
    hxy ((Cyberspace.Geography.enforceable_single_iff (M.partition h (τ + δ)) hy).1 he).symm
  exact (⟨harm, hun, hreach⟩ : Cyberspace.Escape C (M.at (τ + δ)) lU lH (pol x) jH k t).not_justified hf

end FastMover

/-! ## 4. Indivisible stakes and the worth of a court (Article I5(2)) -/

section Settlement

/-- **With an indivisible stake, a settlement both prefer may not exist** (clean; Article I5(2)). Two polities contest
a good worth 1 that cannot be divided, with no side payments: the settlement gives it to A (`x = 1`) or to B
(`x = 0`). A wins a war with chance `p` at cost `cA`, B pays `cB`. A settlement both strictly prefer to war exists
exactly when `p < cA` (A accepts losing it) or `1 < p + cB` (B accepts losing it). -/
theorem indivisible_settlement_iff {p cA cB : ℝ} (hA : p < 1 + cA) (hB : 0 < p + cB) :
    (∃ x ∈ ({0, 1} : Set ℝ), p - cA < x ∧ (1 - p) - cB < 1 - x) ↔ (p < cA ∨ 1 < p + cB) := by
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    rcases hx with rfl | rfl
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · exact ⟨0, Or.inl rfl, by linarith, by linarith⟩
    · exact ⟨1, Or.inr rfl, by linarith, by linarith⟩

/-- **So war can be the only outcome without a lottery or a court** (clean): with `p = 1/2` and war costs `1/4` each,
no indivisible settlement is preferred by both. -/
theorem indivisible_no_settlement :
    ¬ ∃ x ∈ ({0, 1} : Set ℝ), (1 / 2 : ℝ) - 1 / 4 < x ∧ (1 - 1 / 2) - 1 / 4 < 1 - x := by
  rw [indivisible_settlement_iff (by norm_num) (by norm_num)]
  norm_num

/-- **A court is a lottery over the stake; both prefer it to war exactly in a band** (clean; Article I5(2)). A court
that awards the indivisible stake to A with chance `q ∈ [0, 1]`, at costs `kA`, `kB` to the parties, is strictly
preferred to war by both (risk-neutral parties) exactly when `p − cA + kA < q < p + cB − kB`; such a `q` exists exactly
when the band is nonempty and meets `[0, 1]`. -/
theorem court_band_iff {p cA cB kA kB : ℝ} :
    (∃ q, 0 ≤ q ∧ q ≤ 1 ∧ p - cA < q - kA ∧ (1 - p) - cB < (1 - q) - kB) ↔
      (p - cA + kA < p + cB - kB ∧ p - cA + kA < 1 ∧ 0 < p + cB - kB) := by
  constructor
  · rintro ⟨q, h0, h1, ha, hb⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    set lo := p - cA + kA
    set hi := p + cB - kB
    have hm : max lo 0 < min hi 1 := by
      rcases le_total lo 0 with a | a <;> rcases le_total hi 1 with b | b
      · rw [max_eq_right a, min_eq_left b]; exact h3
      · rw [max_eq_right a, min_eq_right b]; norm_num
      · rw [max_eq_left a, min_eq_left b]; exact h1
      · rw [max_eq_left a, min_eq_right b]; exact h2
    refine ⟨(max lo 0 + min hi 1) / 2, ?_, ?_, ?_, ?_⟩
    · have := le_max_right lo 0; linarith
    · have := min_le_right hi 1; linarith
    · have := le_max_left lo 0; simp only [lo] at this ⊢; linarith
    · have := min_le_left hi 1; simp only [hi] at this ⊢; linarith

/-- **A court whose costs are below war's settles every contest of chance within the stake** (clean; Article I5(2)).
With `0 ≤ p ≤ 1`, costs `kA ≤ cA`, `kB ≤ cB`, and the court cheaper than war in total (`kA + kB < cA + cB`), and the
court strictly cheaper than war for one side at least where `p` is at an end (`p − cA + kA < 1`, `0 < p + cB − kB`), a
court both prefer to war exists. -/
theorem court_exists {p cA cB kA kB : ℝ} (hcost : kA + kB < cA + cB) (h1 : p - cA + kA < 1)
    (h0 : 0 < p + cB - kB) :
    ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ p - cA < q - kA ∧ (1 - p) - cB < (1 - q) - kB :=
  court_band_iff.2 ⟨by linarith, h1, h0⟩

/-- **Where the stake can be divided, bargaining beats any costly court** (clean; Article I5(2)). For every court
outcome (the stake to A with chance `q`, costs `kA + kB > 0`), a division of the stake with side payments gives both
strictly more: so a court is worth having only where the stake cannot be divided (or no agreement is reached). -/
theorem bargain_beats_court {q kA kB : ℝ} (hk : 0 < kA + kB) :
    ∃ x, q - kA < x ∧ (1 - q) - kB < 1 - x :=
  ⟨q - kA + (kA + kB) / 2, by linarith, by linarith⟩

/-- **The court's worth, in one example** (clean; Article I5(2)): with `p = 1/2`, war costs `1/4` each and a costless
court deciding by even chance, no indivisible settlement is preferred by both (`indivisible_no_settlement`) while the
court is. -/
theorem court_worth :
    (¬ ∃ x ∈ ({0, 1} : Set ℝ), (1 / 2 : ℝ) - 1 / 4 < x ∧ (1 - 1 / 2) - 1 / 4 < 1 - x) ∧
      (1 / 2 : ℝ) - 1 / 4 < 1 / 2 - 0 ∧ (1 - 1 / 2 : ℝ) - 1 / 4 < (1 - 1 / 2) - 0 :=
  ⟨indivisible_no_settlement, by norm_num, by norm_num⟩

end Settlement

/-! ## 5. Whether a border adjustment alone stabilizes a large coalition (Article I71) -/

section BorderCoalition

/-- **With a border adjustment, stability turns on the domestic cost alone** (clean; Article I71). In Barrett's binary
model (Lex.GlobalGoods) let the cost of abating be `cD + cX`: a domestic part `cD` and an export part `cX`, the market
share a member's exporters lose to outsiders who do not charge the harm. A border adjustment charges outsiders'
exports the same, so it removes `cX`; the coalition of `k + 1` is then stable exactly when `k b < cD ≤ (k + 1) b`. -/
theorem ba_stable_iff {b cD : ℝ} (hbc : b < cD) (k : ℕ) :
    (cD ≤ ((k + 1 : ℕ) : ℝ) * b ∧ GlobalGoods.outsiderPay b cD k ≤ GlobalGoods.memberPay b cD (k + 1)) ↔
      ((k : ℝ) * b < cD ∧ cD ≤ ((k : ℝ) + 1) * b) :=
  GlobalGoods.stable_iff hbc k

/-- **A border adjustment alone stabilizes a coalition of all `N` only where cooperation gains little** (clean;
Article I71). If, with the export part removed, the coalition of all `N = k + 1` polities is stable while abating still
costs more than its own benefit (`b < cD`), the gain of full cooperation to each polity, `N b − cD`, is below `b`, one
polity's own benefit: Barrett's paradox with the domestic cost. Where the gain is larger, the adjustment does not keep
the coalition together; the enforced treaty does (Article I40(1)). -/
theorem ba_large_gain_small {b cD : ℝ} (hbc : b < cD) {k : ℕ}
    (hstable : cD ≤ ((k + 1 : ℕ) : ℝ) * b ∧ GlobalGoods.outsiderPay b cD k ≤ GlobalGoods.memberPay b cD (k + 1)) :
    (((k + 1 : ℕ) : ℝ)) * b - cD < b := by
  obtain ⟨h1, -⟩ := (ba_stable_iff hbc k).1 hstable
  push_cast
  linarith

/-- **The adjustment does not enlarge the stable coalition in this model** (clean; Article I71). Removing the export
part of the cost (`cX ≥ 0`) never raises the size `k + 1` of the stable coalition: if `k + 1` is stable with the cost
`cD` and `k' + 1` with the cost `cD + cX`, then `k ≤ k'`. -/
theorem ba_not_larger {b cD cX : ℝ} (hb : 0 < b) (hcX : 0 ≤ cX) {k k' : ℕ} (hk : (k : ℝ) * b < cD)
    (hk' : cD + cX ≤ ((k' : ℝ) + 1) * b) : k ≤ k' := by
  have : (k : ℝ) * b < ((k' : ℝ) + 1) * b := by linarith
  have h2 : (k : ℝ) < (k' : ℝ) + 1 := lt_of_mul_lt_mul_right this hb.le
  have : (k : ℝ) < ((k' + 1 : ℕ) : ℝ) := by push_cast; exact h2
  exact Nat.lt_succ_iff.1 (by exact_mod_cast this)

end BorderCoalition

/-! ## 6. Force in a third polity and the harm to its members (Article I17) -/

section UnwillingUnable

variable {W : World} {C : Contract W}

open Bridges

open Classical in
/-- **A loser no better off than every gainer defeats "every chooser"** (Article I17; any number of beings, any
starting levels). If two laws shift welfare by fixed amounts (`Bridges.Shift`) and some being that loses starts no
higher than every being that gains, the cautious chooser at that being's level strictly prefers the unshifted law: not
every chooser weakly prefers the shift. -/
theorem Shift.not_prefers_of_low_loser [Nonempty C.State] {l l' : C.Law} (H : Shift C l l') {j : W.Being}
    (hj : j ∈ H.G) (hloss : H.gain j < 0) (hlow : ∀ i ∈ H.G, 0 ≤ H.gain i → H.base j ≤ H.base i) :
    ¬ C.Prefers l l' := by
  intro hp
  have k := (H.thresholds hp).1 (H.base j)
  have hterm : ∀ i ∈ H.G, C.chance i * (min (H.base i + H.gain i) (H.base j) - min (H.base i) (H.base j)) ≤
      if i = j then C.chance j * H.gain j else 0 := by
    intro i hi
    split_ifs with hij
    · subst hij
      rw [min_eq_left (by linarith), min_self]
      ring_nf; exact le_rfl
    · rcases le_or_gt 0 (H.gain i) with hg | hg
      · rw [min_eq_right (by linarith [hlow i hi hg]), min_eq_right (hlow i hi hg), sub_self, mul_zero]
      · have : min (H.base i + H.gain i) (H.base j) - min (H.base i) (H.base j) ≤ 0 :=
          sub_nonpos.2 (min_le_min_right _ (by linarith))
        exact mul_nonpos_of_nonneg_of_nonpos (C.chance_pos i).le this
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_ite_eq' H.G j, ite_eq_left hj] at hsum
  have : C.chance j * H.gain j < 0 := mul_neg_of_pos_of_neg (C.chance_pos j) hloss
  linarith

/-- **Force on a host's territory that harms its members** (Article I17; "unwilling or unable"). Let the force spare
the defended beings (gainers) and cost the attackers and some members of the host polity (bystanders); nothing else
differs. If a harmed bystander starts no higher than every defended being, the force is not every chooser's rule: the
harm to the host polity's members is not outweighed for the cautious chooser, whatever the gain to the defended. -/
theorem force_on_host_not_every_chooser [Nonempty C.State] {lF lN : C.Law} (H : Shift C lF lN) {h : W.Being}
    (hh : h ∈ H.G) (harm : H.gain h < 0) (hpoor : ∀ i ∈ H.G, 0 ≤ H.gain i → H.base h ≤ H.base i) :
    ¬ C.Prefers lF lN :=
  Shift.not_prefers_of_low_loser H hh harm hpoor

/-- **A willing and able host is preferred** (Article I17; every chooser). If the host polity's own action stops the
attackers with no being worse off than under force from outside, and some being better off (fewer bystanders harmed),
force from outside is not justified where the host's action is feasible. -/
theorem host_action_preferred {lF lH : C.Law} (hf : lH ∈ C.feasible)
    (hle : ∀ s b, C.welfare lF s b ≤ C.welfare lH s b) (hlt : ∃ s b, C.welfare lF s b < C.welfare lH s b) :
    ¬ C.Justified lF :=
  Contract.not_justified_of_better hf hle hlt

end UnwillingUnable

/-! ## 7. Extinction as a change in who will exist (Article I9) -/

section Extinction

variable {W : World} {C : Contract W}

open Classical in
/-- **The veil's value of keeping a species, against losing it** (Article I9; every chooser). Under premise NC
(`Population.NeverCreated`: a being never created counts at the level `z`), let the law `lE` (extinction) create none
of the species' future members `S`, and `lK` (keeping it) differ from `lE` only on `S` and on the beings `R` who bear the
cost. Over every horizon reaching them, the difference of worth is the members' value above the level, `φ (welfare) −
φ z`, plus the change for the cost bearers: the critical-level principle applied to a species. -/
theorem extinction_value_sub {z : ℝ} (N : Population.NeverCreated C z) {lK lE : C.Law} {S R : Finset W.Being}
    (hSR : Disjoint S R) (hE : ∀ b ∈ S, ¬ N.created lE b)
    (hout : ∀ s b, b ∉ S ∪ R → C.welfare lK s b = C.welfare lE s b) (φ : ℝ → ℝ) :
    ∀ᶠ T in atTop, C.value T φ lK - C.value T φ lE =
      ∑ s ∈ C.states, (∑ b ∈ S, C.prob s * C.chance b * (φ (C.welfare lK s b) - φ z) +
        ∑ b ∈ R, C.prob s * C.chance b * (φ (C.welfare lK s b) - φ (C.welfare lE s b))) := by
  refine (RetreatRegion.value_sub_local (fun _ => S ∪ R) hout φ).mono fun T hT => ?_
  rw [hT]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_union hSR]
  congr 1
  exact Finset.sum_congr rfl fun b hb => by rw [N.absent lE s b (hE b hb)]

/-- **Losing a species whose members would live above the level is rejected** (Article I9; every chooser weakly, the
utilitarian strictly). Under NC, if keeping the species creates its future members at welfare at least `z` in every
state and above it in some, and no other being is worse off for keeping it, extinction is not justified where keeping
the species is feasible. Where the keeping has costs, `extinction_value_sub` gives the exact weighing; the value of the
species to humans (premise AW) enters only through the welfare of the beings who gain from it. -/
theorem extinction_rejected {z : ℝ} (N : Population.NeverCreated C z) {lK lE : C.Law} {S : Finset W.Being}
    (hK : lK ∈ C.feasible) (hE : ∀ b ∈ S, ¬ N.created lE b) (hge : ∀ s, ∀ b ∈ S, z ≤ C.welfare lK s b)
    (hgt : ∃ s, ∃ b ∈ S, z < C.welfare lK s b) (hrest : ∀ s b, b ∉ S → C.welfare lE s b ≤ C.welfare lK s b) :
    ¬ C.Justified lE := by
  refine Contract.not_justified_of_better hK (fun s b => ?_) ?_
  · by_cases hb : b ∈ S
    · rw [N.absent lE s b (hE b hb)]; exact hge s b hb
    · exact hrest s b hb
  · obtain ⟨s, b, hb, h⟩ := hgt
    exact ⟨s, b, by rw [N.absent lE s b (hE b hb)]; exact h⟩

end Extinction

/-! ## Models -/

namespace Models

open Worlds.Tab3

/-- Welfare in the model of a misattributed operation: three individuals; under the law `false` being 0 is struck and
falls to `-4` while beings 1 and 2, the members of the conducting polity, stay at `-1`; under `true` the polity
compensates: everyone at `-2`. -/
noncomputable def misW (l : Bool) (_ : Fin 3) (b : Fin 3) : ℝ := if l then -2 else if b = 0 then -4 else -1

theorem misW_nonpos (l : Bool) (s b : Fin 3) : misW l s b ≤ 0 := by
  unfold misW; split_ifs <;> norm_num

/-- The model contract (G3 holds: `Worlds.Tab3.badMinority_mk3`). -/
noncomputable abbrev misC : Contract (Worlds.humans 3) := mk3 Bool misW misW_nonpos

/-- **Premise M holds in the model**, with the loss `2` spread over two members. -/
theorem mis_premise : Misattributed misC false true 0 {1, 2} (fun _ => 2) where
  v_not := by decide
  payers := by decide
  loss_nonneg := fun _ => by norm_num
  victim := fun s => by simp only [misW]; norm_num
  payer := fun s b hb => by
    have hc : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rw [welfare_mk3, welfare_mk3, hc]
    rcases hb with rfl | rfl <;> norm_num [misW]
  others := fun s b h1 h2 => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
    fin_cases b <;> simp_all
  no_overshoot := fun s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rw [welfare_mk3, welfare_mk3]
    rcases hb with rfl | rfl <;> norm_num [misW]

open Classical in
/-- **In the model, compensation by the conducting polity is superior** (every chooser weakly, a cautious chooser
strictly): the premises of `Misattributed.superior` are not vacuous. -/
theorem mis_superior : misC.Superior true false := by
  refine Misattributed.superior mis_premise one_pos (fun b _ => chance_mk3 b) (s₀ := 0) (by norm_num) ?_
  intro b hb
  have hc : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rw [welfare_mk3, welfare_mk3, hc]
  rcases hb with rfl | rfl <;> norm_num [misW]

end Models

end Lex.IntlGaps
