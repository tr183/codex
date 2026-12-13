/-
Lex.Review4.RestrictedTrial: a trial in which only admissible verdict rules are feasible (an outside review's
domain limit on the burden of persuasion).

`DueProcess.Trial` makes every verdict rule `Finset E` a feasible law (`law_feasible : ∀ r, law r ∈ C.feasible`). The
Codex does not permit every rule: a rule that convicts on a record where a raised defence was not disproved, say, is
not on its menu. The outside review of 13 December 2026 asked that the favourable balanced-verdict comparison
(`StandardsBurdens.balanced_acquits`: the prosecution bears the burden of persuasion) be re-proved where feasibility
is required only of admissible rules, with the closure property the proof uses stated as a premise.

`RTrial`: the data of `DueProcess.Trial`, with an admissibility predicate `adm` on verdict rules.
- The evidence `E` is the record the court sees; it may include whether a defence was raised and what was shown on
  it. A verdict rule `r` convicts exactly on the records in `r`.
- `adm r` says that the rule `r` is on the permitted-law menu (it respects the chosen prosecution burden and the
  defences raised). Only admissible rules need be feasible (`law_feasible`); every rule still has a welfare (the
  welfare premises are those of `Trial`, for every rule).
- Closure: removing a conviction from an admissible rule leaves it admissible (`adm_erase`). Adding a conviction
  generally does not, and is not assumed.

Results, each for every increasing concave chooser:
- `value_eq`, `superior_iff`: the value of a rule is the value of acquitting always plus its gain, as in `Trial`.
- `floor`: where a wrongful conviction is the more severe loss (`Severe`), a justified admissible rule convicts on no
  evidence where convicting loses for the utilitarian. Its proof removes that conviction, which `adm_erase` keeps on
  the menu.
- `balanced_acquits`: the favourable balanced-verdict result, re-proved here. On evidence as likely under guilt as
  under innocence, where a wrongful conviction is the more severe loss and costs the utilitarian more, a justified
  admissible rule acquits.
- `ceiling_of_adm`, `balanced_convicts_of_adm`: the mirror results need the rule WITH the added conviction to be
  admissible, an explicit hypothesis (`hins`); without it they are not claimed.
- `justified_iff_rules`: the bridge to the permitted-law menu. Where every feasible law is an admissible rule
  (`hall`), a rule is justified exactly when it is feasible and no admissible rule is superior to it.
- `ofTrial`: every `Trial` is an `RTrial` with every rule admissible, and the results there are the unrestricted
  ones (`ofTrial_adm`).

Not claimed: that a pointwise verdict result justifies an institutional allocation of the burden of persuasion; that
bridge is a separate argument, which the review raises as well.
-/
import Lex.DueProcess

open Finset

namespace Lex.Review4.RestrictedTrial

open DueProcess
open Contract (superior_irrefl)

variable {W : World} {C : Contract W}

open Classical in
/-- **A trial restricted to admissible verdict rules.** As `DueProcess.Trial`, except that only the rules `r` with
`adm r` need be feasible, and admissibility survives removing a conviction. -/
structure RTrial (C : Contract W) (E : Type) [DecidableEq E] where
  /-- What the court sees in each state (the record). -/
  ev : C.State → E
  accused : W.Being
  victim : W.Being
  accused_actor : W.actor accused
  accused_ne_victim : accused ≠ victim
  /-- The legal order that convicts exactly on the records in `r`, all else equal. -/
  law : Finset E → C.Law
  /-- The rules on the permitted-law menu. -/
  adm : Finset E → Prop
  /-- Only admissible rules need be feasible. -/
  law_feasible : ∀ r, adm r → law r ∈ C.feasible
  /-- Removing a conviction keeps a rule admissible. -/
  adm_erase : ∀ r e, adm r → adm (r.erase e)
  wA : ℝ
  pen : ℝ
  wV : ℝ
  harm : ℝ
  pen_pos : 0 < pen
  harm_pos : 0 < harm
  welfare_accused : ∀ r s, C.welfare (law r) s accused = wA - if ev s ∈ r then pen else 0
  welfare_victim : ∀ r s, C.welfare (law r) s victim =
    wV - if C.bad s accused ∧ ev s ∉ r then harm else 0
  welfare_other : ∀ r s b, b ≠ accused → b ≠ victim → C.welfare (law r) s b = C.welfare (law ∅) s b

namespace RTrial

variable {E : Type} [DecidableEq E] (T : RTrial C E)

open Classical in
/-- The chance that the accused is guilty and the court sees `e`. -/
noncomputable def pG (e : E) : ℝ :=
  ∑ s ∈ C.states, if T.ev s = e ∧ C.bad s T.accused then C.prob s else 0

open Classical in
/-- The chance that the accused is innocent and the court sees `e`. -/
noncomputable def pI (e : E) : ℝ :=
  ∑ s ∈ C.states, if T.ev s = e ∧ ¬ C.bad s T.accused then C.prob s else 0

theorem pG_nonneg (e : E) : 0 ≤ T.pG e :=
  sum_nonneg fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]

/-- For `φ`, the cost of a wrongful conviction. -/
noncomputable def cost₁ (φ : ℝ → ℝ) : ℝ := C.chance T.accused * (φ T.wA - φ (T.wA - T.pen))

/-- For `φ`, the cost of a wrongful acquittal, less the sanction the guilty escapes. -/
noncomputable def cost₂ (φ : ℝ → ℝ) : ℝ := C.chance T.victim * (φ T.wV - φ (T.wV - T.harm)) - T.cost₁ φ

/-- For `φ`, the net gain of convicting on `e`. -/
noncomputable def net (φ : ℝ → ℝ) (e : E) : ℝ := T.cost₂ φ * T.pG e - T.cost₁ φ * T.pI e

/-- For `φ`, what the rule `r` gains over acquitting always. -/
noncomputable def gain (φ : ℝ → ℝ) (r : Finset E) : ℝ := ∑ e ∈ r, T.net φ e

/-- **What a rule is worth** (as `Trial.value_eq`): the value of acquitting always plus the rule's gain. -/
theorem value_eq (φ : ℝ → ℝ) {n : ℕ} (hA : W.gen T.accused ≤ n) (hV : W.gen T.victim ≤ n)
    (r : Finset E) : C.value n φ (T.law r) = C.value n φ (T.law ∅) + T.gain φ r := by
  classical
  have hAm : T.accused ∈ W.upto n := W.mem_upto.2 hA
  have hVm : T.victim ∈ W.upto n := W.mem_upto.2 hV
  set X : C.State → ℝ := fun s =>
    if C.bad s T.accused then T.cost₂ φ * C.prob s else -(T.cost₁ φ * C.prob s) with hX
  have key : ∀ s, (∑ b ∈ W.upto n, C.prob s * C.chance b * φ (C.welfare (T.law r) s b)) -
      ∑ b ∈ W.upto n, C.prob s * C.chance b * φ (C.welfare (T.law ∅) s b) =
      if T.ev s ∈ r then X s else 0 := by
    intro s
    rw [← sum_sub_distrib, sum_eq_add_of_mem T.accused T.victim hAm hVm T.accused_ne_victim]
    · simp only [T.welfare_accused, T.welfare_victim]
      by_cases he : T.ev s ∈ r <;> by_cases hb : C.bad s T.accused <;>
        simp [he, hb, hX, cost₁, cost₂] <;> ring
    · intro b _ hb
      simp only [T.welfare_other r s b hb.1 hb.2, sub_self]
  have hnet : ∀ e, T.net φ e = ∑ s ∈ C.states, if T.ev s = e then X s else 0 := by
    intro e
    simp only [net, pG, pI, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases h1 : T.ev s = e <;> by_cases h2 : C.bad s T.accused <;> simp [h1, h2, hX]
  have hgain : T.gain φ r = ∑ s ∈ C.states, if T.ev s ∈ r then X s else 0 := by
    simp only [gain, hnet]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_ite_eq r (T.ev s) fun _ => X s
  have hdiff : C.value n φ (T.law r) - C.value n φ (T.law ∅) = T.gain φ r := by
    rw [hgain]
    unfold Contract.value
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun s _ => key s
  linarith

theorem eventually_value_eq (φ : ℝ → ℝ) :
    ∀ᶠ n in Filter.atTop, ∀ r, C.value n φ (T.law r) = C.value n φ (T.law ∅) + T.gain φ r :=
  Filter.eventually_atTop.2 ⟨max (W.gen T.accused) (W.gen T.victim), fun _ hn r =>
    T.value_eq φ (le_of_max_le_left hn) (le_of_max_le_right hn) r⟩

theorem eventually_le_iff (φ : ℝ → ℝ) (r r' : Finset E) :
    (∀ᶠ n in Filter.atTop, C.value n φ (T.law r') ≤ C.value n φ (T.law r)) ↔
      T.gain φ r' ≤ T.gain φ r := by
  constructor
  · intro h
    obtain ⟨n, h1, h2⟩ := (h.and (T.eventually_value_eq φ)).exists
    rw [h2 r, h2 r'] at h1
    linarith
  · intro h
    filter_upwards [T.eventually_value_eq φ] with n hn
    rw [hn r, hn r']
    linarith

theorem eventually_lt_iff (φ : ℝ → ℝ) (r r' : Finset E) :
    (∀ᶠ n in Filter.atTop, C.value n φ (T.law r') < C.value n φ (T.law r)) ↔ T.gain φ r' < T.gain φ r := by
  constructor
  · intro h
    obtain ⟨n, h1, h2⟩ := (h.and (T.eventually_value_eq φ)).exists
    rw [h2 r, h2 r'] at h1
    linarith
  · intro h
    filter_upwards [T.eventually_value_eq φ] with n hn
    rw [hn r, hn r']
    linarith

/-- **Superiority between rules is a comparison of gains** (as `Trial.superior_iff`). -/
theorem superior_iff (r r' : Finset E) :
    C.Superior (T.law r) (T.law r') ↔
      (∀ φ, Chooser φ → T.gain φ r' ≤ T.gain φ r) ∧ ∃ φ, Chooser φ ∧ T.gain φ r' < T.gain φ r := by
  have hp : C.Prefers (T.law r) (T.law r') ↔ ∀ φ, Chooser φ → T.gain φ r' ≤ T.gain φ r := by
    constructor
    · intro h φ hφ
      exact (T.eventually_le_iff φ r r').1 (h.apply φ hφ)
    · intro h
      refine Contract.Prefers.of_ge (max (W.gen T.accused) (W.gen T.victim)) fun n hn φ hφ => ?_
      rw [T.value_eq φ (le_of_max_le_left hn) (le_of_max_le_right hn) r,
        T.value_eq φ (le_of_max_le_left hn) (le_of_max_le_right hn) r']
      linarith [h φ hφ]
  simp only [Contract.Superior, hp, T.eventually_lt_iff]

/-- **The bridge to the permitted-law menu.** Where every feasible law is an admissible rule, a rule is justified
exactly when it is feasible and no admissible rule is superior to it. -/
theorem justified_iff_rules (hall : ∀ l ∈ C.feasible, ∃ r, T.adm r ∧ l = T.law r) (r : Finset E) :
    C.Justified (T.law r) ↔ T.law r ∈ C.feasible ∧ ∀ r', T.adm r' → ¬ C.Superior (T.law r') (T.law r) := by
  constructor
  · exact fun hj => ⟨hj.1, fun r' ha => hj.2 _ (T.law_feasible r' ha)⟩
  · rintro ⟨hf, h⟩
    refine ⟨hf, fun l hl hsup => ?_⟩
    obtain ⟨r', ha, rfl⟩ := hall l hl
    exact h r' ha hsup

/-- A wrongful conviction is the more severe loss (as `Trial.Severe`). -/
structure Severe : Prop where
  start : T.wA ≤ T.wV
  finish : T.wA - T.pen ≤ T.wV - T.harm

/-- The unpunished offence is the more severe loss (as `Trial.VictimSevere`). -/
structure VictimSevere : Prop where
  start : T.wV ≤ T.wA
  finish : T.wV - T.harm ≤ T.wA - T.pen

theorem lossA_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ φ T.wA - φ (T.wA - T.pen) :=
  sub_nonneg.2 (hφ.1 (by linarith [T.pen_pos]))

theorem net_compare (φ : ℝ → ℝ) (e : E) :
    T.pen * T.net φ e - (φ T.wA - φ (T.wA - T.pen)) * T.net id e =
      C.chance T.victim * T.pG e *
        (T.pen * (φ T.wV - φ (T.wV - T.harm)) - T.harm * (φ T.wA - φ (T.wA - T.pen))) := by
  simp only [net, cost₁, cost₂, id]
  ring

theorem severe_net {φ : ℝ → ℝ} (hφ : Chooser φ) (hS : T.Severe) (e : E) :
    T.pen * T.net φ e ≤ (φ T.wA - φ (T.wA - T.pen)) * T.net id e := by
  have hch := chord_le hφ T.pen_pos T.harm_pos hS.finish hS.start
  have h0 : 0 ≤ C.chance T.victim * T.pG e := mul_nonneg (C.chance_pos _).le (T.pG_nonneg e)
  have := mul_nonpos_of_nonneg_of_nonpos h0 (by linarith : T.pen * (φ T.wV - φ (T.wV - T.harm)) -
    T.harm * (φ T.wA - φ (T.wA - T.pen)) ≤ 0)
  linarith [T.net_compare φ e]

theorem victimSevere_net {φ : ℝ → ℝ} (hφ : Chooser φ) (hS : T.VictimSevere) (e : E) :
    (φ T.wA - φ (T.wA - T.pen)) * T.net id e ≤ T.pen * T.net φ e := by
  have hch := chord_le hφ T.harm_pos T.pen_pos hS.finish hS.start
  have h0 : 0 ≤ C.chance T.victim * T.pG e := mul_nonneg (C.chance_pos _).le (T.pG_nonneg e)
  have := mul_nonneg h0 (by linarith : 0 ≤ T.pen * (φ T.wV - φ (T.wV - T.harm)) -
    T.harm * (φ T.wA - φ (T.wA - T.pen)))
  linarith [T.net_compare φ e]

/-- **The floor, over admissible rules** (every chooser). Where a wrongful conviction is the more severe loss, a
justified admissible rule convicts on no evidence on which convicting loses for the utilitarian: removing that
conviction gives a rule that is still admissible (`adm_erase`), hence feasible, and superior. -/
theorem floor (hS : T.Severe) {r : Finset E} (hadm : T.adm r) (hj : C.Justified (T.law r)) {e : E}
    (he : e ∈ r) : 0 ≤ T.net id e := by
  by_contra hneg
  rw [not_le] at hneg
  have hsplit : ∀ φ, T.gain φ r = T.gain φ (r.erase e) + T.net φ e := fun φ =>
    (sum_erase_add r _ he).symm
  refine hj.2 (T.law (r.erase e)) (T.law_feasible _ (T.adm_erase r e hadm))
    ((T.superior_iff _ _).2 ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩)
  · have h1 := T.severe_net hφ hS e
    have h2 := mul_nonpos_of_nonneg_of_nonpos (T.lossA_nonneg hφ) hneg.le
    have h3 : T.net φ e ≤ 0 := by nlinarith [T.pen_pos]
    rw [hsplit φ]
    linarith
  · rw [hsplit id]
    linarith

/-- **The prosecution bears the burden of persuasion, over admissible rules** (every chooser; the favourable
balanced-verdict result of `StandardsBurdens.balanced_acquits`, re-proved where only admissible rules are feasible).
Where a wrongful conviction is the more severe loss and costs the utilitarian more than a wrongful acquittal, a
justified admissible rule acquits on evidence as likely under guilt as under innocence. -/
theorem balanced_acquits (hS : T.Severe) (hc : T.cost₂ id < T.cost₁ id) {r : Finset E} (hadm : T.adm r)
    (hj : C.Justified (T.law r)) {e : E} (hbal : T.pG e = T.pI e) (hpos : 0 < T.pG e) : e ∉ r := by
  intro he
  have h := T.floor hS hadm hj he
  unfold net at h
  rw [← hbal] at h
  nlinarith

/-- **The ceiling, where adding the conviction stays admissible** (every chooser). Where the unpunished offence is the
more severe loss, a justified rule convicts on evidence where convicting gains for the utilitarian, PROVIDED the rule
with that conviction added is admissible (`hins`). Admissibility is not assumed closed under adding a conviction. -/
theorem ceiling_of_adm (hS : T.VictimSevere) {r : Finset E} (hj : C.Justified (T.law r)) {e : E}
    (hins : T.adm (insert e r)) (hpos : 0 < T.net id e) : e ∈ r := by
  by_contra he
  have hsplit : ∀ φ, T.gain φ (insert e r) = T.gain φ r + T.net φ e := fun φ => by
    unfold gain
    rw [sum_insert he, add_comm]
  refine hj.2 (T.law (insert e r)) (T.law_feasible _ hins)
    ((T.superior_iff _ _).2 ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩)
  · have h1 := T.victimSevere_net hφ hS e
    have h2 := mul_nonneg (T.lossA_nonneg hφ) hpos.le
    have h3 : 0 ≤ T.net φ e := by nlinarith [T.pen_pos]
    rw [hsplit φ]
    linarith
  · rw [hsplit id]
    linarith

/-- **The accused bears it, where the added conviction is admissible** (every chooser): the mirror of
`balanced_acquits`, with the explicit hypothesis `hins`. -/
theorem balanced_convicts_of_adm (hS : T.VictimSevere) (hc : T.cost₁ id < T.cost₂ id) {r : Finset E}
    (hj : C.Justified (T.law r)) {e : E} (hins : T.adm (insert e r)) (hbal : T.pG e = T.pI e)
    (hpos : 0 < T.pG e) : e ∈ r :=
  T.ceiling_of_adm hS hj hins (by unfold net; rw [← hbal]; nlinarith)

end RTrial

/-- **Every `Trial` is an `RTrial` with every rule admissible.** -/
def ofTrial {E : Type} [DecidableEq E] (T : Trial C E) : RTrial C E where
  ev := T.ev
  accused := T.accused
  victim := T.victim
  accused_actor := T.accused_actor
  accused_ne_victim := T.accused_ne_victim
  law := T.law
  adm _ := True
  law_feasible r _ := T.law_feasible r
  adm_erase _ _ _ := trivial
  wA := T.wA
  pen := T.pen
  wV := T.wV
  harm := T.harm
  pen_pos := T.pen_pos
  harm_pos := T.harm_pos
  welfare_accused := T.welfare_accused
  welfare_victim := T.welfare_victim
  welfare_other := T.welfare_other

/-- In `ofTrial T` every rule is admissible, and the restricted net gain is `Trial`'s. -/
theorem ofTrial_adm {E : Type} [DecidableEq E] (T : Trial C E) (r : Finset E) :
    (ofTrial T).adm r ∧ ∀ φ e, (ofTrial T).net φ e = T.net φ e :=
  ⟨trivial, fun _ _ => rfl⟩

/-- The unrestricted `StandardsBurdens.balanced_acquits` follows from the restricted one with every rule admissible
(stated on `ofTrial`). -/
theorem balanced_acquits_unrestricted {E : Type} [DecidableEq E] (T : Trial C E)
    (hS : (ofTrial T).Severe) (hc : (ofTrial T).cost₂ id < (ofTrial T).cost₁ id) {r : Finset E}
    (hj : C.Justified (T.law r)) {e : E} (hbal : (ofTrial T).pG e = (ofTrial T).pI e)
    (hpos : 0 < (ofTrial T).pG e) : e ∉ r :=
  (ofTrial T).balanced_acquits hS hc trivial hj hbal hpos

end Lex.Review4.RestrictedTrial
