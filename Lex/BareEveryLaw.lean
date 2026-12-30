import Lex.BareAcrossModels
import Lex.BareLifeCases
import Lex.PremiseUT
import Lex.CoreOD
import Lex.WithinAveraged

namespace Lex.BareEveryLaw

open Finset Filter Contract BareAnyTwo BareLifeFacts BareAcrossModels
open BareLifeBans (massOf massOf_nonneg)
open SanctionCost (costT sparedT Repaid)
open APGRowsII (JustifiedWithinG)

variable {W : World} {C : Contract W}

def NoneKept (C : Contract W) (bad : C.Law → Prop) : Prop :=
  (∀ l, C.Justified l → ¬ bad l) ∧ (∀ (I : Institutions C) (t : ℝ), ∀ l ∈ C.Cascade I t, ¬ bad l) ∧
    ∀ (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law) (compt : C.State → W.Being → Prop) (t : ℝ),
      (∀ l ∈ S, C.Justified l) → ∀ l ∈ OrderOfDecision C A S compt t, ¬ bad l

def NoneKeptAveraged (C : Contract W) (cap : W.Being → Prop) (bad : C.Law → Prop) : Prop :=
  (∀ l, C.JustifiedAPG cap l → ¬ bad l) ∧
    ∀ (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law) (compt : C.State → W.Being → Prop) (t : ℝ),
      (∀ l ∈ S, C.JustifiedAPG cap l) → ∀ l ∈ OrderOfDecision C A S compt t, ¬ bad l

def RuleIdle (C : Contract W) (bad : C.Law → Prop) : Prop :=
  (∀ l, C.JustifiedWithin {l | ¬ bad l} l ↔ C.Justified l) ∧
    (∀ (I : Institutions C) (t : ℝ), OrderL C I t [{l | ¬ bad l}] = C.Cascade I t) ∧
    ∀ (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (compt : C.State → W.Being → Prop) (t : ℝ),
      OrderOfDecision C A {l | C.JustifiedWithin {l | ¬ bad l} l} compt t = OrderOfDecision C A {l | C.Justified l} compt t

def RuleIdleAveraged (C : Contract W) (cap : W.Being → Prop) (bad : C.Law → Prop) : Prop :=
  (∀ l, JustifiedWithinG C cap {l | ¬ bad l} l ↔ C.JustifiedAPG cap l) ∧
    ∀ (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (compt : C.State → W.Being → Prop) (t : ℝ),
      OrderOfDecision C A {l | JustifiedWithinG C cap {l | ¬ bad l} l} compt t = OrderOfDecision C A {l | C.JustifiedAPG cap l} compt t

theorem none_of_beaten {bad : C.Law → Prop} (h : ∀ l ∈ C.feasible, bad l → ∃ l' ∈ C.feasible, C.Superior l' l) :
    NoneKept C bad := by
  have h1 : ∀ l, C.Justified l → ¬ bad l := fun l hj hb => let ⟨l', hl', hs⟩ := h l hj.1 hb; hj.2 l' hl' hs
  exact ⟨h1, fun I t l hl => h1 l (cascade_justified hl), fun A S compt t hS l hl => h1 l (hS l hl.1)⟩

theorem none_of_beaten_averaged {cap : W.Being → Prop} {bad : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, bad l → ∃ l' ∈ C.feasible, C.SuperiorAPG cap l' l) : NoneKeptAveraged C cap bad := by
  have h1 : ∀ l, C.JustifiedAPG cap l → ¬ bad l := fun l hj hb => let ⟨l', hl', hs⟩ := h l hj.1 hb; hj.2 l' hl' hs
  exact ⟨h1, fun A S compt t hS l hl => h1 l (hS l hl.1)⟩

theorem rule_idle_of_beaten {bad : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, bad l → ∃ l' ∈ C.feasible, ¬ bad l' ∧ C.Superior l' l) : RuleIdle C bad := by
  have h0 : NoneKept C bad := none_of_beaten fun l hl hb => let ⟨l', hl', _, hs⟩ := h l hl hb; ⟨l', hl', hs⟩
  have h1 : ∀ l, C.JustifiedWithin {l | ¬ bad l} l ↔ C.Justified l := fun l =>
    (rule_idle_of_each h).trans ⟨fun hj => hj.1, fun hj => ⟨hj, h0.1 l hj⟩⟩
  refine ⟨h1, fun I t => orderL_tRulesV9_eq_cascade I t bad h, fun A compt t => ?_⟩
  rw [show {l | C.JustifiedWithin {l | ¬ bad l} l} = {l | C.Justified l} from Set.ext h1]

theorem rule_idle_of_beaten_averaged {cap : W.Being → Prop} {bad : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, bad l → ∃ l' ∈ C.feasible, ¬ bad l' ∧ C.SuperiorAPG cap l' l) : RuleIdleAveraged C cap bad := by
  have h0 : NoneKeptAveraged C cap bad :=
    none_of_beaten_averaged fun l hl hb => let ⟨l', hl', _, hs⟩ := h l hl hb; ⟨l', hl', hs⟩
  have h1 : ∀ l, JustifiedWithinG C cap {l | ¬ bad l} l ↔ C.JustifiedAPG cap l := fun l => by
    rw [WithinAveraged.withinG_iff]
    refine ⟨fun ⟨hf, _, hno⟩ => ⟨hf, fun l' hl' hs => ?_⟩, fun hj => ⟨hj.1, h0.1 l hj, fun l' hl' _ => hj.2 l' hl'⟩⟩
    by_cases hb : bad l'
    · obtain ⟨l'', hl'', hn, hs'⟩ := h l' hl' hb
      exact hno l'' hl'' hn (CoreOD.superiorP_trans hs' hs)
    · exact hno l' hl' hb hs
  refine ⟨h1, fun A compt t => ?_⟩
  rw [show {l | JustifiedWithinG C cap {l | ¬ bad l} l} = {l | C.JustifiedAPG cap l} from Set.ext h1]

open Classical in

def SanctionFacts (C : Contract W) (lR lT : C.Law) : Prop :=
  ∃ (off : C.State → W.Being → Prop) (m : ℝ) (D S S' : W.Being → Finset C.State) (z a r : W.Being → ℝ),
    (∀ s b, off s b ↔ s ∈ D b) ∧ (∀ b, S b ⊆ D b) ∧ (∀ b, S' b ⊆ D b) ∧
    (∀ b, ∀ s ∈ D b, C.welfare lT s b = if s ∈ S b then z b - a b else z b) ∧
    (∀ b, ∀ s ∈ D b, C.welfare lR s b = if s ∈ S' b then z b - r b else z b) ∧ (∀ b, 0 ≤ r b) ∧ (∀ b, r b ≤ a b) ∧
    (∀ b, (∑ s ∈ S' b, C.prob s) * r b ≤ (∑ s ∈ S b, C.prob s) * a b) ∧
    (∀ s b, ¬ off s b → C.welfare lR s b < C.welfare lT s b → m ≤ C.welfare lR s b) ∧
    (∀ᶠ T in atTop, costT C (C.welfare lR) (C.welfare lT) off T ≤ sparedT C (C.welfare lR) (C.welfare lT) off m T) ∧
    ∃ s b, ¬ off s b ∧ C.welfare lT s b < C.welfare lR s b

def SanctionFactsAveraged (C : Contract W) (cap : W.Being → Prop) (lR lT : C.Law) : Prop :=
  ∃ m : ℝ, (∀ s b, C.apgProfile cap (C.welfare lR) s b < C.apgProfile cap (C.welfare lT) s b → m ≤ C.apgProfile cap (C.welfare lR) s b) ∧
    (∀ᶠ T in atTop, costT C (C.apgProfile cap (C.welfare lR)) (C.apgProfile cap (C.welfare lT)) (fun _ _ => False) T ≤
      sparedT C (C.apgProfile cap (C.welfare lR)) (C.apgProfile cap (C.welfare lT)) (fun _ _ => False) m T) ∧
    ∃ s b, C.apgProfile cap (C.welfare lT) s b < C.apgProfile cap (C.welfare lR) s b

theorem SanctionFacts.superior {lR lT : C.Law} (F : SanctionFacts C lR lT) : C.Superior lR lT := by
  obtain ⟨off, m, D, S, S', z, a, r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := F
  exact (sanction_facts h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11).1

theorem SanctionFactsAveraged.superior {cap : W.Being → Prop} {lR lT : C.Law} (F : SanctionFactsAveraged C cap lR lT) :
    C.SuperiorAPG cap lR lT := by
  obtain ⟨m, h1, h2, h3⟩ := F
  exact (sanction_facts_averaged h1 h2 h3).1

theorem no_lasting_sanction {permits : C.Law → Prop}
    (h : ∀ lT ∈ C.feasible, permits lT → ∃ lR ∈ C.feasible, SanctionFacts C lR lT) : NoneKept C permits :=
  none_of_beaten fun l hl hp => let ⟨l', hl', F⟩ := h l hl hp; ⟨l', hl', F.superior⟩

theorem no_lasting_sanction_averaged {cap : W.Being → Prop} {permits : C.Law → Prop}
    (h : ∀ lT ∈ C.feasible, permits lT → ∃ lR ∈ C.feasible, SanctionFactsAveraged C cap lR lT) :
    NoneKeptAveraged C cap permits :=
  none_of_beaten_averaged fun l hl hp => let ⟨l', hl', F⟩ := h l hl hp; ⟨l', hl', F.superior⟩

theorem lasting_sanction_rule_idle {permits : C.Law → Prop}
    (h : ∀ lT ∈ C.feasible, permits lT → ∃ lR ∈ C.feasible, ¬ permits lR ∧ SanctionFacts C lR lT) : RuleIdle C permits :=
  rule_idle_of_beaten fun l hl hp => let ⟨l', hl', hn, F⟩ := h l hl hp; ⟨l', hl', hn, F.superior⟩

theorem lasting_sanction_rule_idle_averaged {cap : W.Being → Prop} {permits : C.Law → Prop}
    (h : ∀ lT ∈ C.feasible, permits lT → ∃ lR ∈ C.feasible, ¬ permits lR ∧ SanctionFactsAveraged C cap lR lT) :
    RuleIdleAveraged C cap permits :=
  rule_idle_of_beaten_averaged fun l hl hp => let ⟨l', hl', hn, F⟩ := h l hl hp; ⟨l', hl', hn, F.superior⟩

theorem no_deepSplit_of_facts {M : RulesAbove.PairModel} (F : ActFacts M.C M.lB M.lP (· ≤ ·)) :
    M.C.Prefers M.lB M.lP ∧ ¬ M.DeepSplit :=
  ⟨F.prefers, fun ⟨_, _, _, _, _, hnet⟩ => RulesAbove.PairModel.not_prefers_of_net hnet F.prefers⟩

theorem act_le {lB lP : C.Law} (F : ActFacts C lB lP (· < ·)) : ActFacts C lB lP (· ≤ ·) := by
  obtain ⟨G, v, l, lo, h, D, k, b, h1, h2, h3, h4, h5, h6, h7, h8⟩ := F
  exact ⟨G, v, l, lo, h, D, k, b, h1, h2, h3, h4, h5, h6, h7, le_of_lt h8⟩

theorem torture_every_law {permits : C.Law → Prop}
    (h : ∀ lP ∈ C.feasible, permits lP → ∃ lB ∈ C.feasible, ¬ permits lB ∧ ActFacts C lB lP (· < ·)) :
    NoneKept C permits ∧ RuleIdle C permits ∧ ∀ lP ∈ C.feasible, permits lP → ∃ lB ∈ C.feasible, ¬ permits lB ∧
      C.Superior lB lP ∧ C.Prefers lB lP ∧ ¬ RulesAbove.PairModel.DeepSplit ⟨W, C, lP, lB⟩ :=
  ⟨none_of_beaten fun l hl hp => let ⟨l', hl', _, F⟩ := h l hl hp; ⟨l', hl', F.superior⟩,
    rule_idle_of_beaten fun l hl hp => let ⟨l', hl', hn, F⟩ := h l hl hp; ⟨l', hl', hn, F.superior⟩,
    fun l hl hp => let ⟨l', hl', hn, F⟩ := h l hl hp
      ⟨l', hl', hn, F.superior, F.superior.1, (no_deepSplit_of_facts (M := ⟨W, C, l, l'⟩) (act_le F)).2⟩⟩

theorem torture_across_models {S : Set RulesAbove.PairModel} (each : ∀ M ∈ S, ActFacts M.C M.lB M.lP (· ≤ ·))
    (one : ∃ M ∈ S, ActFacts M.C M.lB M.lP (· < ·)) :
    RulesAbove.PairModel.PermRejected S ∧ ¬ RulesAbove.PairModel.BanRejected S ∧
      ∀ M ∈ S, M.C.Prefers M.lB M.lP ∧ ¬ M.DeepSplit :=
  ⟨(permRejected_of_ban each one).1, (permRejected_of_ban each one).2, fun M hM => no_deepSplit_of_facts (each M hM)⟩

def ActLevels (C : Contract W) (u v : C.State → W.Being → ℝ) (r : ℝ → ℝ → Prop) : Prop :=
  ∃ (G : Finset W.Being) (victim left : C.State → W.Being → Prop) (lo h D k b : ℝ), 0 < h ∧ 0 ≤ D ∧ 0 ≤ b ∧
    (∀ s x, victim s x → x ∈ G ∧ v s x ≤ lo ∧ v s x + h ≤ u s x) ∧
    (∀ s x, u s x < v s x → left s x ∧ x ∈ G ∧ lo ≤ u s x ∧ v s x ≤ u s x + D ∧ lo + h ≤ u s x + D) ∧
    (∃ s x, victim s x) ∧ (1 + b) * massOf C G left ≤ k * massOf C G victim ∧ r (k * D) ((1 + b) * h)

theorem actFacts_iff {lB lP : C.Law} {r : ℝ → ℝ → Prop} :
    ActFacts C lB lP r ↔ ActLevels C (C.welfare lB) (C.welfare lP) r := Iff.rfl

theorem ActLevels.superior {u v : C.State → W.Being → ℝ} (F : ActLevels C u v (· < ·)) : SuperiorP C u v := by
  classical
  obtain ⟨G, victim, left, lo, h, D, k, b, hh, hD, hb, hV, hE, ⟨s, x, hx⟩, hk, stake⟩ := F
  have hm : 0 < massOf C G victim := by
    unfold BareLifeBans.massOf
    have nn : ∀ s x, 0 ≤ C.prob s * C.chance x * (if victim s x then (1 : ℝ) else 0) := fun s x =>
      mul_nonneg (C.weight_pos s x).le (by split_ifs <;> norm_num)
    exact Finset.sum_pos' (fun s _ => Finset.sum_nonneg fun x _ => nn s x) ⟨s, C.mem_states s,
      Finset.sum_pos' (fun x _ => nn s x) ⟨x, (hV s x hx).1, by rw [ite_eq_left hx, mul_one]; exact C.weight_pos s x⟩⟩
  refine many_spared hh hD (fun s x h => (hV s x h).2) hE ?_
  have e1 := mul_le_mul_of_nonneg_right hk hD
  have e2 := mul_lt_mul_of_pos_right stake hm
  refine lt_of_mul_lt_mul_left (a := 1 + b) ?_ (by linarith)
  calc (1 + b) * (massOf C G left * D) = (1 + b) * massOf C G left * D := by ring
    _ ≤ k * massOf C G victim * D := e1
    _ = k * D * massOf C G victim := by ring
    _ < (1 + b) * h * massOf C G victim := e2
    _ = _ := by ring

theorem act_averaged {cap : W.Being → Prop} {lB lP : C.Law}
    (F : ActLevels C (C.apgProfile cap (C.welfare lB)) (C.apgProfile cap (C.welfare lP)) (· < ·)) :
    C.SuperiorAPG cap lB lP ∧ (lB ∈ C.feasible → ¬ C.JustifiedAPG cap lP) :=
  have h : C.SuperiorAPG cap lB lP := F.superior
  ⟨h, fun hf hj => hj.2 lB hf h⟩

theorem torture_every_law_averaged {cap : W.Being → Prop} {permits : C.Law → Prop}
    (h : ∀ lP ∈ C.feasible, permits lP → ∃ lB ∈ C.feasible, ¬ permits lB ∧
      ActLevels C (C.apgProfile cap (C.welfare lB)) (C.apgProfile cap (C.welfare lP)) (· < ·)) :
    NoneKeptAveraged C cap permits ∧ RuleIdleAveraged C cap permits :=
  ⟨none_of_beaten_averaged fun l hl hp => let ⟨l', hl', _, F⟩ := h l hl hp; ⟨l', hl', F.superior⟩,
    rule_idle_of_beaten_averaged fun l hl hp => let ⟨l', hl', hn, F⟩ := h l hl hp; ⟨l', hl', hn, F.superior⟩⟩

def ExemptionFacts (C : Contract W) (lBan lPerm : C.Law) : Prop :=
  Borne (C := C) (C.welfare lPerm) (C.welfare lBan) ∧ (∀ᶠ T in atTop, netGain C lBan lPerm T ≤ 0) ∧
    ∃ k : ℝ, (∀ s b, C.welfare lPerm s b < C.welfare lBan s b → k ≤ C.welfare lPerm s b) ∧
      ∃ s b, C.welfare lBan s b < C.welfare lPerm s b ∧ C.welfare lBan s b < k

theorem net_of_finite {l l' : C.Law} {G : Finset W.Being} (out : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b)
    (sum : ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * (C.welfare l s b - C.welfare l' s b) ≤ 0) :
    ∀ᶠ T in atTop, netGain C l l' T ≤ 0 := by
  filter_upwards [eventually_ge_atTop (G.sup W.gen)] with T hT
  have hsub : G ⊆ W.upto T := fun b hb => W.mem_upto.2 ((Finset.le_sup (f := W.gen) hb).trans hT)
  refine le_trans (le_of_eq ?_) sum
  unfold netGain
  exact Finset.sum_congr rfl fun s _ => (Finset.sum_subset hsub fun b _ hb => by rw [out s b hb, sub_self, mul_zero]).symm

theorem animal_limit_idle {totalBan : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, totalBan l → ∃ l' ∈ C.feasible, ¬ totalBan l' ∧ ExemptionFacts C l l') :
    NoneKept C totalBan ∧ RuleIdle C totalBan := by
  have key : ∀ l ∈ C.feasible, totalBan l → ∃ l' ∈ C.feasible, ¬ totalBan l' ∧ C.Superior l' l := fun l hl hb => by
    obtain ⟨l', hl', hn, h1, h2, k, h3, h4⟩ := h l hl hb
    exact ⟨l', hl', hn, BareLifeCases.beaten_of_borne h1 h2 h3 h4⟩
  exact ⟨none_of_beaten fun l hl hb => let ⟨l', hl', _, hs⟩ := key l hl hb; ⟨l', hl', hs⟩, rule_idle_of_beaten key⟩

def CostlyBanFacts (C : Contract W) (v u : C.State → W.Being → ℝ) : Prop :=
  ∃ (G : Finset W.Being) (payers harmed : C.State → W.Being → Prop) (lo d e : ℝ), 0 < d ∧ 0 ≤ e ∧
    (∀ s b, payers s b → v s b ≤ lo ∧ v s b + d ≤ u s b) ∧
    (∀ s b, u s b < v s b → harmed s b ∧ b ∈ G ∧ lo ≤ u s b ∧ v s b ≤ u s b + e ∧ lo + d ≤ u s b + e) ∧
    massOf C G harmed * e < massOf C G payers * d

theorem CostlyBanFacts.superior {v u : C.State → W.Being → ℝ} (F : CostlyBanFacts C v u) : SuperiorP C u v := by
  obtain ⟨G, payers, harmed, lo, d, e, h1, h2, h3, h4, h5⟩ := F
  exact many_spared h1 h2 h3 h4 h5

theorem animal_limit_idle_counted {totalBan : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, totalBan l → ∃ l' ∈ C.feasible, ¬ totalBan l' ∧ CostlyBanFacts C (C.welfare l) (C.welfare l')) :
    NoneKept C totalBan ∧ RuleIdle C totalBan :=
  ⟨none_of_beaten fun l hl hb => let ⟨l', hl', _, F⟩ := h l hl hb; ⟨l', hl', F.superior⟩,
    rule_idle_of_beaten fun l hl hb => let ⟨l', hl', hn, F⟩ := h l hl hb; ⟨l', hl', hn, F.superior⟩⟩

theorem animal_limit_idle_averaged {cap : W.Being → Prop} {totalBan : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, totalBan l → ∃ l' ∈ C.feasible, ¬ totalBan l' ∧
      CostlyBanFacts C (C.apgProfile cap (C.welfare l)) (C.apgProfile cap (C.welfare l'))) :
    NoneKeptAveraged C cap totalBan ∧ RuleIdleAveraged C cap totalBan :=
  ⟨none_of_beaten_averaged fun l hl hb => let ⟨l', hl', _, F⟩ := h l hl hb; ⟨l', hl', F.superior⟩,
    rule_idle_of_beaten_averaged fun l hl hb => let ⟨l', hl', hn, F⟩ := h l hl hb; ⟨l', hl', hn, F.superior⟩⟩

section Numbers

open SmallTable CoreOD

theorem table_sep {Law : Type} (w : Law → Fin 3 → Fin 5 → ℝ) : (mk w).Separating := by
  intro s s' h
  have hb : ∀ b : Fin 5, GroupLift.Example.badE s b ↔ GroupLift.Example.badE s' b := fun b => by
    have := congrFun h b
    simpa [Contract.conduct] using this
  have h0 := hb 0
  have h2 := hb 2
  change Fin 3 at s s'
  fin_cases s <;> fin_cases s' <;> first | rfl | (exfalso; revert h0 h2; decide)

open SanctionCost.Example (cA wA payersA repaidA) in

theorem lasting_facts : SanctionFacts cA false true := by
  classical
  have hw : ∀ l s b, cA.welfare l s b = wA l s b := fun _ _ _ => rfl
  refine ⟨fun _ b => b = (4 : Fin 5), 1, fun b => if b = (4 : Fin 5) then Finset.univ else ∅,
    fun b => if b = (4 : Fin 5) then ({0} : Finset (Fin 3)) else ∅, fun b => if b = (4 : Fin 5) then ({0, 1} : Finset (Fin 3)) else ∅,
    fun _ => 5, fun _ => 4, fun _ => 2, fun s b => ?_, fun b => ?_, fun b => ?_, fun b s hs => ?_, fun b s hs => ?_,
    fun _ => by norm_num, fun _ => by norm_num, fun b => ?_, payersA, repaidA.repaid, repaidA.someone⟩
  · by_cases h : b = (4 : Fin 5) <;> simp [h]
  · by_cases h : b = (4 : Fin 5) <;> simp [h]
  · by_cases h : b = (4 : Fin 5) <;> simp [h]
  · by_cases h : b = (4 : Fin 5)
    · rw [hw]; simp [h, wA]
    · simp [h] at hs
  · by_cases h : b = (4 : Fin 5)
    · rw [hw]; simp [h, wA]
    · simp [h] at hs
  · by_cases h : b = (4 : Fin 5)
    · simp only [h, ite_true]
      rw [Finset.sum_singleton, Finset.sum_pair (by decide)]
      show ((1 : ℝ) + 1) * 2 ≤ 1 * 4
      norm_num
    · simp [h]

example : NoneKept SanctionCost.Example.cA (fun l => l = true) :=
  no_lasting_sanction fun l _ hl => by
    subst hl
    exact ⟨false, Set.mem_univ _, lasting_facts⟩

def undoTable (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then 0 else 2) else if b = 1 then (if l then 4 else 3) else 5

example (cap : Fin 5 → Prop) : NoneKeptAveraged (mk undoTable) cap (fun l => l = true) :=
  no_lasting_sanction_averaged fun l _ hl => by
    classical
    subst hl
    refine ⟨false, Set.mem_univ _, 3, ?_, ?_, ?_⟩
    all_goals rw [apgProfile_of_sep (table_sep undoTable), apgProfile_of_sep (table_sep undoTable)]
    · intro s b h
      have h : undoTable false s b < undoTable true s b := h
      show 3 ≤ undoTable false s b
      unfold undoTable at *
      split_ifs at * <;> norm_num at *
    · refine Eventually.of_forall fun T => ?_
      have hu : Checks.TwoOffices.world.upto T = Finset.univ := Checks.TwoOffices.upto_eq T
      have e1 : costT (mk undoTable) ((mk undoTable).welfare false) ((mk undoTable).welfare true) (fun _ _ => False) T =
          ∑ s : Fin 3, ∑ b : Fin 5, (1 : ℝ) * 1 * max (undoTable true s b - undoTable false s b) 0 := by
        unfold SanctionCost.costT
        rw [hu]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ite_eq_right not_false
      have e2 : sparedT (mk undoTable) ((mk undoTable).welfare false) ((mk undoTable).welfare true) (fun _ _ => False) 3 T =
          ∑ s : Fin 3, ∑ b : Fin 5, if undoTable false s b ≤ 3 then (1 : ℝ) * 1 * max (undoTable false s b - undoTable true s b) 0 else 0 := by
        unfold SanctionCost.sparedT
        rw [hu]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases hc : undoTable false s b ≤ 3
        · rw [ite_eq_left hc]; exact ite_eq_left ⟨not_false, hc⟩
        · rw [ite_eq_right hc]; exact ite_eq_right fun h => hc h.2
      rw [e1, e2]
      simp only [Fin.sum_univ_three, Fin.sum_univ_five]
      norm_num [undoTable]
    · refine ⟨(0 : Fin 3), (0 : Fin 5), ?_⟩
      show undoTable true 0 0 < undoTable false 0 0
      norm_num [undoTable]

example : NoneKept (mk bomb) (fun l => l = false) ∧ RuleIdle (mk bomb) (fun l => l = false) := by
  have h := torture_every_law (C := mk bomb) (permits := fun l => l = false) fun l _ hl => by
    subst hl
    exact ⟨true, Set.mem_univ _, by decide, bomb_facts⟩
  exact ⟨h.1, h.2.1⟩

example : ¬ RulesAbove.PairModel.DeepSplit ⟨_, mk bomb, false, true⟩ :=
  ((torture_across_models (S := {⟨_, mk bomb, false, true⟩}) (fun _ hM => by subst hM; exact act_le bomb_facts)
    ⟨_, rfl, bomb_facts⟩).2.2 _ rfl).2

example (cap : Fin 5 → Prop) : (mk bomb).SuperiorAPG cap true false ∧ ¬ (mk bomb).JustifiedAPG cap false := by
  have h := act_averaged (C := mk bomb) (cap := cap) (lB := true) (lP := false) (by
    rw [apgProfile_of_sep (table_sep bomb), apgProfile_of_sep (table_sep bomb)]
    exact actFacts_iff.1 bomb_facts)
  exact ⟨h.1, h.2 (Set.mem_univ _)⟩

example (cap : Fin 5 → Prop) : NoneKeptAveraged (mk bomb) cap (fun l => l = false) :=
  (torture_every_law_averaged fun l _ hl => by
    subst hl
    refine ⟨true, Set.mem_univ _, by decide, ?_⟩
    rw [apgProfile_of_sep (table_sep bomb), apgProfile_of_sep (table_sep bomb)]
    exact actFacts_iff.1 bomb_facts).1

def useTable (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 2 then (if l then 1 else 3) else if b = 3 then (if l then 8 else 7) else 5

theorem use_facts : ExemptionFacts (mk useTable) true false := by
  classical
  refine ⟨fun s b s' b' h1 h2 => ?_, net_of_finite (G := Finset.univ) (fun s b hb => absurd (Finset.mem_univ b) hb) ?_, 7,
    fun s b h => ?_, (0 : Fin 3), (2 : Fin 5), ?_, ?_⟩
  · have h1 : useTable true s b < useTable false s b := h1
    have h2 : useTable false s' b' < useTable true s' b' := h2
    show useTable true s b ≤ useTable false s' b' ∧ useTable false s b ≤ useTable true s' b'
    unfold useTable at *
    split_ifs at * <;> norm_num at *
  · refine le_trans (le_of_eq (b := ∑ s : Fin 3, ∑ b : Fin 5, (1 : ℝ) * 1 * (useTable true s b - useTable false s b)) rfl) ?_
    simp only [Fin.sum_univ_three, Fin.sum_univ_five]
    norm_num [useTable]
  · have h : useTable false s b < useTable true s b := h
    show 7 ≤ useTable false s b
    unfold useTable at *
    split_ifs at * <;> norm_num at *
  · show useTable true 0 2 < useTable false 0 2
    norm_num [useTable]
  · show useTable true 0 2 < 7
    norm_num [useTable]

example : NoneKept (mk useTable) (fun l => l = true) ∧ RuleIdle (mk useTable) (fun l => l = true) :=
  animal_limit_idle fun l _ hl => by
    subst hl
    exact ⟨false, Set.mem_univ _, by decide, use_facts⟩

theorem use_counted : CostlyBanFacts (mk useTable) (useTable true) (useTable false) := by
  classical
  refine ⟨Finset.univ, fun (_ : Fin 3) (b : Fin 5) => b = 2, fun (_ : Fin 3) (b : Fin 5) => b = 3, 1, 2, 1, by norm_num, by norm_num,
    fun s b h => ?_, fun s b h => ?_, ?_⟩
  · subst h
    show useTable true s 2 ≤ 1 ∧ useTable true s 2 + 2 ≤ useTable false s 2
    norm_num [useTable]
  · have h : useTable false s b < useTable true s b := h
    show b = 3 ∧ b ∈ Finset.univ ∧ 1 ≤ useTable false s b ∧ useTable true s b ≤ useTable false s b + 1 ∧ 1 + 2 ≤ useTable false s b + 1
    fin_cases b <;> first | (exfalso; revert h; norm_num [useTable]; done) | norm_num [useTable]
  · rw [mass_eq, mass_eq]
    simp only [Fin.sum_univ_three, Fin.sum_univ_five]
    norm_num

example : NoneKept (mk useTable) (fun l => l = true) ∧ RuleIdle (mk useTable) (fun l => l = true) :=
  animal_limit_idle_counted fun l _ hl => by
    subst hl
    exact ⟨false, Set.mem_univ _, by decide, use_counted⟩

example (cap : Fin 5 → Prop) : NoneKeptAveraged (mk useTable) cap (fun l => l = true) :=
  (animal_limit_idle_averaged fun l _ hl => by
    subst hl
    refine ⟨false, Set.mem_univ _, by decide, ?_⟩
    rw [apgProfile_of_sep (table_sep useTable), apgProfile_of_sep (table_sep useTable)]
    exact use_counted).1

end Numbers

end Lex.BareEveryLaw
