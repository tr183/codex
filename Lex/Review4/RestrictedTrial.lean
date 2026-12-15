import Lex.DueProcess

open Finset

namespace Lex.Review4.RestrictedTrial

open DueProcess
open Contract (superior_irrefl)

variable {W : World} {C : Contract W}

open Classical in

structure RTrial (C : Contract W) (E : Type) [DecidableEq E] where

  ev : C.State → E
  accused : W.Being
  victim : W.Being
  accused_actor : W.actor accused
  accused_ne_victim : accused ≠ victim

  law : Finset E → C.Law

  adm : Finset E → Prop

  law_feasible : ∀ r, adm r → law r ∈ C.feasible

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

noncomputable def pG (e : E) : ℝ :=
  ∑ s ∈ C.states, if T.ev s = e ∧ C.bad s T.accused then C.prob s else 0

open Classical in

noncomputable def pI (e : E) : ℝ :=
  ∑ s ∈ C.states, if T.ev s = e ∧ ¬ C.bad s T.accused then C.prob s else 0

theorem pG_nonneg (e : E) : 0 ≤ T.pG e :=
  sum_nonneg fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]

noncomputable def cost₁ (φ : ℝ → ℝ) : ℝ := C.chance T.accused * (φ T.wA - φ (T.wA - T.pen))

noncomputable def cost₂ (φ : ℝ → ℝ) : ℝ := C.chance T.victim * (φ T.wV - φ (T.wV - T.harm)) - T.cost₁ φ

noncomputable def net (φ : ℝ → ℝ) (e : E) : ℝ := T.cost₂ φ * T.pG e - T.cost₁ φ * T.pI e

noncomputable def gain (φ : ℝ → ℝ) (r : Finset E) : ℝ := ∑ e ∈ r, T.net φ e

theorem value_eq (φ : ℝ → ℝ) {n : ℕ} (hA : W.gen T.accused ≤ n) (hV : W.gen T.victim ≤ n)
    (r : Finset E) : C.value n φ (T.law r) = C.value n φ (T.law ∅) + T.gain φ r := by
  refine verdict_value_eq T.ev (C.bad · T.accused) T.law T.accused_ne_victim T.welfare_other φ (T.cost₁ φ)
    (T.cost₂ φ) (fun r s => ?_) hA hV r
  simp only [T.welfare_accused, T.welfare_victim]
  by_cases he : T.ev s ∈ r <;> by_cases hb : C.bad s T.accused <;> simp [he, hb, cost₁, cost₂] <;> ring

theorem value_eq_max (φ : ℝ → ℝ) (n : ℕ) (hn : max (W.gen T.accused) (W.gen T.victim) ≤ n) (r : Finset E) :
    C.value n φ (T.law r) = C.value n φ (T.law ∅) + ∑ e ∈ r, T.net φ e :=
  T.value_eq φ (le_of_max_le_left hn) (le_of_max_le_right hn) r

theorem eventually_value_eq (φ : ℝ → ℝ) :
    ∀ᶠ n in Filter.atTop, ∀ r, C.value n φ (T.law r) = C.value n φ (T.law ∅) + T.gain φ r :=
  Filter.eventually_atTop.2 ⟨_, T.value_eq_max φ⟩

theorem eventually_le_iff (φ : ℝ → ℝ) (r r' : Finset E) :
    (∀ᶠ n in Filter.atTop, C.value n φ (T.law r') ≤ C.value n φ (T.law r)) ↔
      T.gain φ r' ≤ T.gain φ r :=
  gain_eventually_le_iff T.value_eq_max φ r r'

theorem eventually_lt_iff (φ : ℝ → ℝ) (r r' : Finset E) :
    (∀ᶠ n in Filter.atTop, C.value n φ (T.law r') < C.value n φ (T.law r)) ↔ T.gain φ r' < T.gain φ r :=
  gain_eventually_lt_iff T.value_eq_max φ r r'

theorem superior_iff (r r' : Finset E) :
    C.Superior (T.law r) (T.law r') ↔
      (∀ φ, Chooser φ → T.gain φ r' ≤ T.gain φ r) ∧ ∃ φ, Chooser φ ∧ T.gain φ r' < T.gain φ r :=
  gain_superior_iff T.value_eq_max r r'

theorem justified_iff_rules (hall : ∀ l ∈ C.feasible, ∃ r, T.adm r ∧ l = T.law r) (r : Finset E) :
    C.Justified (T.law r) ↔ T.law r ∈ C.feasible ∧ ∀ r', T.adm r' → ¬ C.Superior (T.law r') (T.law r) := by
  constructor
  · exact fun hj => ⟨hj.1, fun r' ha => hj.2 _ (T.law_feasible r' ha)⟩
  · rintro ⟨hf, h⟩
    refine ⟨hf, fun l hl hsup => ?_⟩
    obtain ⟨r', ha, rfl⟩ := hall l hl
    exact h r' ha hsup

structure Severe : Prop where
  start : T.wA ≤ T.wV
  finish : T.wA - T.pen ≤ T.wV - T.harm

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
    T.pen * T.net φ e ≤ (φ T.wA - φ (T.wA - T.pen)) * T.net id e :=
  crim_severe_net hφ T.pen_pos T.harm_pos hS.finish hS.start (C.chance_pos _).le (T.pG_nonneg e)

theorem victimSevere_net {φ : ℝ → ℝ} (hφ : Chooser φ) (hS : T.VictimSevere) (e : E) :
    (φ T.wA - φ (T.wA - T.pen)) * T.net id e ≤ T.pen * T.net φ e :=
  crim_victimSevere_net hφ T.pen_pos T.harm_pos hS.finish hS.start (C.chance_pos _).le (T.pG_nonneg e)

theorem floor (hS : T.Severe) {r : Finset E} (hadm : T.adm r) (hj : C.Justified (T.law r)) {e : E}
    (he : e ∈ r) : 0 ≤ T.net id e :=
  gain_floor T.value_eq_max hj he (T.law_feasible _ (T.adm_erase r e hadm)) fun hneg φ hφ => by
    have h1 := T.severe_net hφ hS e
    have h2 := mul_nonpos_of_nonneg_of_nonpos (T.lossA_nonneg hφ) hneg.le
    nlinarith [T.pen_pos]

theorem balanced_acquits (hS : T.Severe) (hc : T.cost₂ id < T.cost₁ id) {r : Finset E} (hadm : T.adm r)
    (hj : C.Justified (T.law r)) {e : E} (hbal : T.pG e = T.pI e) (hpos : 0 < T.pG e) : e ∉ r := by
  intro he
  have h := T.floor hS hadm hj he
  unfold net at h
  rw [← hbal] at h
  nlinarith

theorem ceiling_of_adm (hS : T.VictimSevere) {r : Finset E} (hj : C.Justified (T.law r)) {e : E}
    (hins : T.adm (insert e r)) (hpos : 0 < T.net id e) : e ∈ r :=
  gain_ceiling T.value_eq_max hj (T.law_feasible _ hins) (fun hpos φ hφ => by
    have h1 := T.victimSevere_net hφ hS e
    have h2 := mul_nonneg (T.lossA_nonneg hφ) hpos.le
    nlinarith [T.pen_pos]) hpos

theorem balanced_convicts_of_adm (hS : T.VictimSevere) (hc : T.cost₁ id < T.cost₂ id) {r : Finset E}
    (hj : C.Justified (T.law r)) {e : E} (hins : T.adm (insert e r)) (hbal : T.pG e = T.pI e)
    (hpos : 0 < T.pG e) : e ∈ r :=
  T.ceiling_of_adm hS hj hins (by unfold net; rw [← hbal]; nlinarith)

end RTrial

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

theorem ofTrial_adm {E : Type} [DecidableEq E] (T : Trial C E) (r : Finset E) :
    (ofTrial T).adm r ∧ ∀ φ e, (ofTrial T).net φ e = T.net φ e :=
  ⟨trivial, fun _ _ => rfl⟩

theorem balanced_acquits_unrestricted {E : Type} [DecidableEq E] (T : Trial C E)
    (hS : (ofTrial T).Severe) (hc : (ofTrial T).cost₂ id < (ofTrial T).cost₁ id) {r : Finset E}
    (hj : C.Justified (T.law r)) {e : E} (hbal : (ofTrial T).pG e = (ofTrial T).pI e)
    (hpos : 0 < (ofTrial T).pG e) : e ∉ r :=
  (ofTrial T).balanced_acquits hS hc trivial hj hbal hpos

end Lex.Review4.RestrictedTrial
