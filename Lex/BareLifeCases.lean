import Lex.BareLosses
import Lex.RankedRules
import Lex.PremiseUT
import Lex.TRulesCut
import Lex.CriminalGeneral
import Lex.Defences
import Lex.Family
import Lex.PersonalRights
import Lex.HumansOnly
import Lex.VeilAnimals
import Lex.AnimalsII
import Lex.ConstGaps

namespace Lex.BareLifeCases

open Finset Filter Contract RankedRules
open BareAnyTwo (Borne)

variable {W : World} {C : Contract W}

theorem torture_iff [Nonempty C.State] {lT lB : C.Law} : Nonempty (Torture C lT lB) ↔ lT ≠ lB := by
  classical
  constructor
  · rintro ⟨M⟩ rfl
    obtain ⟨s, b, hp⟩ := M.pain_some
    have h1 := M.welfare_T s b
    have h2 := M.welfare_B s b
    linarith
  · intro hne
    obtain ⟨s₀⟩ := ‹Nonempty C.State›
    obtain ⟨b₀, -⟩ := C.some_bad s₀
    refine ⟨⟨fun l _ => if l = lT then 1 else 0, fun s b => C.welfare lB s b,
      fun s b i => i * (C.welfare lT s b - C.welfare lB s b + (|C.welfare lT s b - C.welfare lB s b| + 1)),
      fun s b i j hij => ?_, fun s b => |C.welfare lT s b - C.welfare lB s b| + 1, fun s b => by positivity,
      ⟨s₀, b₀, by positivity⟩, fun s b => ?_, fun s b => ?_⟩⟩
    · refine mul_le_mul_of_nonneg_right hij ?_
      linarith [neg_abs_le (C.welfare lT s b - C.welfare lB s b)]
    · simp only [ite_true, one_mul]; ring
    · simp only [hne.symm, ite_false, zero_mul, add_zero]

theorem unreliable_iff {lT lB : C.Law} : (∃ M : Torture C lT lB, M.Unreliable) ↔ C.ParetoBetter lB lT := by
  constructor
  · rintro ⟨M, hU⟩
    refine ⟨fun s b => ?_, ?_⟩
    · rw [M.welfare_T, M.welfare_B]
      linarith [M.avert_mono s b (hU s), M.pain_nonneg s b]
    · obtain ⟨s, b, h⟩ := M.pain_some
      refine ⟨s, b, ?_⟩
      rw [M.welfare_T, M.welfare_B]
      linarith [M.avert_mono s b (hU s)]
  · rintro ⟨hle, s, b, hlt⟩
    exact ⟨⟨fun _ _ => 0, fun s b => C.welfare lB s b, fun _ _ _ => 0, fun _ _ _ _ _ => le_rfl,
      fun s b => C.welfare lB s b - C.welfare lT s b, fun s b => sub_nonneg.2 (hle s b), ⟨s, b, sub_pos.2 hlt⟩,
      fun s b => by ring, fun s b => by ring⟩, fun _ => le_rfl⟩

theorem verification_iff {lT lV : C.Law} : Nonempty (PremiseUT.Verification C lT lV) ↔ C.ParetoBetter lV lT := by
  constructor
  · rintro ⟨M⟩
    refine ⟨fun s b => ?_, ?_⟩
    · rw [M.welfare_T, M.welfare_V]
      linarith [M.avert_mono s b (M.reveals s), M.cost_le s b]
    · obtain ⟨s, b, h⟩ := M.cost_lt
      refine ⟨s, b, ?_⟩
      rw [M.welfare_T, M.welfare_V]
      linarith [M.avert_mono s b (M.reveals s)]
  · rintro ⟨hle, s, b, hlt⟩
    exact ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ _ => le_rfl, fun s b => - C.welfare lT s b,
      fun s b => - C.welfare lV s b, fun s b => neg_le_neg (hle s b), ⟨s, b, neg_lt_neg hlt⟩, fun _ => le_rfl,
      fun s b => by ring, fun s b => by ring⟩⟩

theorem spares_iff {l l' : C.Law} : (∃ d, Contract.Spares C l l' d) ↔ C.ParetoBetter l' l := by
  constructor
  · rintro ⟨d, h⟩; exact h.paretoBetter
  · rintro ⟨hle, s, b, hlt⟩
    exact ⟨fun s b => C.welfare l' s b - C.welfare l s b, fun s b => by ring, fun s b => sub_nonneg.2 (hle s b),
      s, b, sub_pos.2 hlt⟩

theorem dt_iff {permits : C.Law → Prop} : TRulesCut.DT C permits ↔
    ∀ lT ∈ C.feasible, permits lT → ∃ lR ∈ C.feasible, ¬ permits lR ∧ C.ParetoBetter lR lT := by
  constructor
  · rintro ⟨h⟩ lT hT hp
    obtain ⟨lR, hR, hn, R, h0, s, b, hg⟩ := h lT hT hp
    refine ⟨lR, hR, hn, fun s b => ?_, s, b, ?_⟩
    · rw [R.welfare_eq, (h0 s b).1, (h0 s b).2]
      linarith [R.err_nonneg s b, R.abu_nonneg s b, R.dread_nonneg s b]
    · have : R.gain s b = R.err s b + R.abu s b + R.dread s b := rfl
      rw [R.welfare_eq, (h0 s b).1, (h0 s b).2]
      linarith
  · refine fun h => ⟨fun lT hT hp => ?_⟩
    obtain ⟨lR, hR, hn, hle, s, b, hlt⟩ := h lT hT hp
    refine ⟨lR, hR, hn, ⟨fun s b => C.welfare lR s b - C.welfare lT s b, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
      fun _ _ => 0, fun s b => sub_nonneg.2 (hle s b), fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl,
      fun _ _ => le_rfl, fun s b => by ring⟩, fun _ _ => ⟨rfl, rfl⟩, s, b, ?_⟩
    show 0 < C.welfare lR s b - C.welfare lT s b + 0 + 0
    linarith

theorem exit_iff {lE lN : C.Law} {b cp : W.Being} : Nonempty (Exit C lE lN b cp) ↔
    (∀ s c, C.welfare lE s c ≤ C.welfare lN s c) ∧ ∃ s, C.welfare lE s b < C.welfare lN s b := by
  constructor
  · rintro ⟨M⟩
    refine ⟨fun s c => ?_, ?_⟩
    · by_cases h1 : c = b
      · rw [h1, M.welfare_E_b, M.welfare_N_b]; exact le_max_left _ _
      · by_cases h2 : c = cp
        · rw [h2]; exact M.whole s
        · exact M.third s c h1 h2
    · obtain ⟨s, h⟩ := M.leaves
      exact ⟨s, by rw [M.welfare_E_b, M.welfare_N_b]; exact lt_max_of_lt_right h⟩
  · rintro ⟨hle, s, hlt⟩
    exact ⟨⟨fun s => C.welfare lE s b, fun s => C.welfare lN s b, fun _ => 0, fun _ => rfl,
      fun s => by rw [sub_zero, max_eq_right (hle s b)], fun s => hle s cp, fun s c _ _ => hle s c,
      s, by rw [sub_zero]; exact hlt⟩⟩

theorem selfKnowledge_iff {lC lL : C.Law} {b : W.Being} : Nonempty (SelfKnowledge C lC lL b) ↔
    (∀ s c, C.welfare lC s c ≤ C.welfare lL s c) ∧ ∃ s, C.welfare lC s b < C.welfare lL s b := by
  classical
  constructor
  · rintro ⟨M⟩
    refine ⟨fun s c => ?_, ?_⟩
    · by_cases h1 : c = b
      · rw [h1, M.ownC, M.ownL]; exact M.best s _ (M.sub (M.pick_mem s))
      · exact M.others s c h1
    · obtain ⟨s, o, ho, h⟩ := M.worth
      exact ⟨s, by rw [M.ownC, M.ownL]; exact h.trans_le (M.best s o ho)⟩
  · rintro ⟨hle, s, hlt⟩
    have hne : lL ≠ lC := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    refine ⟨⟨Bool, fun l => if l = lC then {false} else Set.univ, fun l _ => decide (l ≠ lC),
      fun s o => if o then C.welfare lL s b else C.welfare lC s b, fun s => by simp, by simp [hne],
      fun s o _ => ?_, fun s => by simp, fun s => by simp [hne], fun s c _ => hle s c, s, true, by simp [hne], ?_⟩⟩
    · cases o <;> simp [hne, hle s b]
    · simpa using hlt

theorem lesserEvil_iff {lP lN : C.Law} : (∃ saved, Defences.LesserEvil C lP lN saved) ↔ C.ParetoBetter lN lP := by
  classical
  constructor
  · rintro ⟨x, h⟩
    refine ⟨fun s b => ?_, let ⟨s, hs⟩ := h.gain; ⟨s, _, hs⟩⟩
    by_cases hb : b = x s
    · rw [hb]; exact h.saved_le s
    · exact h.others s b hb
  · rintro ⟨hle, s, b, hlt⟩
    exact ⟨fun _ => b, fun s c _ => hle s c, fun s => hle s b, s, hlt⟩

theorem guardianCheck_better {k t : W.Being} {lU lC : C.Law} (h : Contract.GuardianCheck C k t lU lC)
    (hk : W.actor k) : C.ParetoBetter lC lU := by
  refine ⟨fun s b => ?_, let ⟨s, hs⟩ := Contract.exists_bad (C := C) hk; ⟨s, t, h.ward_lt s hs⟩⟩
  by_cases hb : b = t
  · rw [hb]; exact h.ward_le s
  · exact h.others s b hb

theorem incapableUnion_better {k t : W.Being} {lA lB : C.Law} (h : Family.IncapableUnion C k t lA lB)
    (hk : W.actor k) : C.ParetoBetter lB lA := by
  refine ⟨fun s b => ?_, let ⟨s, hs⟩ := Contract.exists_bad (C := C) hk; ⟨s, t, h.harm s hs⟩⟩
  by_cases hb : b = t
  · rw [hb]; exact h.ward_le s
  · by_cases hb' : b = k
    · rw [hb']; exact h.no_gain s
    · exact h.rest s b hb' hb

theorem runsOn_better {lP lB : C.Law} {k b : W.Being} {damaged : C.State → Prop}
    (h : PersonalRights.RunsOn C lP lB k b damaged) : C.ParetoBetter lB lP := by
  refine ⟨fun s c => ?_, let ⟨s, hs⟩ := Contract.exists_bad (C := C) h.actor; ⟨s, b, h.harm s (h.damage_when_bad s hs)⟩⟩
  by_cases hc : c = b
  · rw [hc]; exact h.no_gain s
  · exact h.others s c hc

theorem conductSuffices_better {lF lK : C.Law} {b : W.Being} (h : PersonalRights.ConductSuffices C lF lK b) :
    C.ParetoBetter lK lF := by
  refine ⟨fun s c => ?_, let ⟨s, hs⟩ := Contract.exists_good (C := C) h.actor; ⟨s, b, h.holder_lt_good s hs⟩⟩
  by_cases hc : c = b
  · rw [hc]; exact h.holder_le s
  · exact h.others s c hc

theorem sameStarts_better {L : Contract.Ledger C} {lN lD : C.Law} {att : C.State → W.Being}
    (h : CriminalGeneral.SameStarts L lN lD att) : C.ParetoBetter lD lN := by
  refine ⟨fun s b => ?_, h.some⟩
  by_cases hb : b = att s
  · subst hb
    rw [L.welfare_eq, L.welfare_eq, h.malice s]
    linarith [h.lighter s, h.receipt s]
  · exact h.spares s b hb

theorem not_justified_of_worse {l l' : C.Law} (hf : l' ∈ C.feasible) (h : C.ParetoBetter l' l) : ¬ C.Justified l :=
  Contract.not_justified_of_superior hf (superior_of_paretoBetter h)

theorem exists_animalConcern (lP lN : C.Law) : ∃ cost concern : C.State → W.Being → ℝ,
    (∀ s b, 0 ≤ cost s b) ∧ (∀ s b, 0 ≤ concern s b) ∧ HumansOnly.AnimalConcern C lP lN cost concern :=
  ⟨fun s b => max (C.welfare lN s b - C.welfare lP s b) 0, fun s b => max (C.welfare lP s b - C.welfare lN s b) 0,
    fun _ _ => le_max_right _ _, fun _ _ => le_max_right _ _, ⟨fun s b => by
      rcases le_total (C.welfare lN s b) (C.welfare lP s b) with h | h
      · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
      · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]; ring⟩⟩

theorem protects_iff {unprot : C.Law → Prop} {lift : C.Law → C.Law} :
    (∃ cost concern, ConstGaps.ProtectsEverywhere C unprot lift cost concern) ↔
      ∀ l ∈ C.feasible, unprot l → lift l ∈ C.feasible ∧ C.ParetoBetter (lift l) l := by
  constructor
  · rintro ⟨cost, concern, h⟩ l hl hu
    obtain ⟨hf, hA, hle, s, b, hlt⟩ := h l hl hu
    refine ⟨hf, fun s b => ?_, s, b, ?_⟩
    · rw [hA.welfare_eq]; linarith [hle s b]
    · rw [hA.welfare_eq]; linarith
  · intro h
    refine ⟨fun l s b => C.welfare l s b, fun l s b => C.welfare (lift l) s b, fun l hl hu => ?_⟩
    obtain ⟨hf, hle, s, b, hlt⟩ := h l hl hu
    exact ⟨hf, ⟨fun s b => by ring⟩, hle, s, b, hlt⟩

theorem awl_borne {lBan lPerm : C.Law} {cost concern : C.State → W.Being → ℝ}
    (h : VeilAnimals.AWL C lBan lPerm cost concern) : Borne (C := C) (C.welfare lPerm) (C.welfare lBan) := by
  intro s b s' b' h1 h2
  have e1 := h.aw.welfare_eq s b
  have e2 := h.aw.welfare_eq s' b'
  have := h.bottom s' b' s b (by linarith) (by linarith)
  exact ⟨by linarith, by linarith⟩

theorem useV_borne {lB lP : C.Law} {d : C.State → W.Being → ℝ} {c m : ℝ} (h : AnimalsII.UseV C lB lP d c m) :
    Borne (C := C) (C.welfare lP) (C.welfare lB) := by
  intro s b s' b' h1 h2
  have e1 := h.eq s b
  have e2 := h.eq s' b'
  obtain ⟨h3, h4⟩ := h.lose s b (by linarith)
  obtain ⟨h5, h6⟩ := h.gain s' b' (by linarith)
  exact ⟨by linarith, by linarith⟩

theorem beaten_of_borne {lBan lPerm : C.Law} (hb : Borne (C := C) (C.welfare lPerm) (C.welfare lBan))
    (hnet : ∀ᶠ T in atTop, netGain C lBan lPerm T ≤ 0) {k : ℝ}
    (hpay : ∀ s b, C.welfare lPerm s b < C.welfare lBan s b → k ≤ C.welfare lPerm s b)
    (hsome : ∃ s b, C.welfare lBan s b < C.welfare lPerm s b ∧ C.welfare lBan s b < k) : C.Superior lPerm lBan := by
  obtain ⟨s₀, b₀, h1, h2⟩ := hsome
  refine ⟨(BareLosses.prefers_iff_net_of_borne hb).2 hnet, fun x => min x k, chooser_min k, ?_⟩
  filter_upwards [eventually_ge_atTop (W.gen b₀)] with T hT
  have hle : ∀ s b, min (C.welfare lBan s b) k ≤ min (C.welfare lPerm s b) k := fun s b => by
    rcases le_or_gt (C.welfare lBan s b) (C.welfare lPerm s b) with h | h
    · exact min_le_min_right k h
    · rw [min_eq_right (hpay s b h)]; exact min_le_right _ _
  unfold Contract.value
  refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hle s b) (weight_pos s b).le) ⟨s₀, C.mem_states s₀, ?_⟩
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle s₀ b) (weight_pos s₀ b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (weight_pos s₀ b₀)⟩
  exact lt_min ((min_le_left _ _).trans_lt h1) ((min_le_left _ _).trans_lt h2)

theorem counts_all {lBan lPerm : C.Law} (h : ∃ᶠ T in atTop, 0 < netGain C lBan lPerm T) : ¬ C.Prefers lPerm lBan := by
  intro hp
  have hp' : ∀ᶠ T in atTop, C.value T id lBan ≤ C.value T id lPerm := by
    unfold Contract.Prefers at hp; exact hp.mono fun T hT => hT id chooser_id
  refine h (hp'.mono fun T hT => ?_)
  rw [not_lt, netGain]
  unfold Contract.value at hT
  have e : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare lBan s b - C.welfare lPerm s b) =
      (∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * id (C.welfare lBan s b)) -
        ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * id (C.welfare lPerm s b) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by simp only [id]; ring
  linarith [e]

theorem beaten_of_awl {lBan lPerm : C.Law} {cost concern : C.State → W.Being → ℝ}
    (h : VeilAnimals.AWL C lBan lPerm cost concern) : C.Superior lPerm lBan := by
  obtain ⟨s₀, -, b₀, h₀⟩ := h.loser
  have e₀ := h.aw.welfare_eq s₀ b₀
  refine beaten_of_borne (awl_borne h) (h.aggregate.mono fun T hT => ?_) (k := C.welfare lPerm s₀ b₀)
    (fun s b hs => ?_) ⟨s₀, b₀, by linarith, by linarith⟩
  · unfold netGain
    refine le_trans (le_of_eq ?_) hT
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by rw [h.aw.welfare_eq]; ring
  · have e := h.aw.welfare_eq s b
    exact h.bottom s b s₀ b₀ (by linarith) h₀

section Numbers

open SmallTable

def small (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ := if s = 0 ∧ b = 2 ∧ l = false then 4 else 5

theorem small_better : (mk small).ParetoBetter true false := by
  refine ⟨fun s b => ?_, (0 : Fin 3), (2 : Fin 5), ?_⟩
  · show small false s b ≤ small true s b
    unfold small; split_ifs <;> norm_num at *
  · show small false 0 2 < small true 0 2
    norm_num [small]

example : (∃ M : Torture (mk small) false true, M.Unreliable) ∧ (∃ d, Contract.Spares (mk small) false true d) ∧
    (∃ x, Defences.LesserEvil (mk small) false true x) ∧
    Nonempty (Exit (mk small) false true (2 : Fin 5) (3 : Fin 5)) ∧
    Nonempty (SelfKnowledge (mk small) false true (2 : Fin 5)) ∧
    TRulesCut.DT (mk small) (fun l => l = false) := by
  have h2 : ∃ s, (mk small).welfare false s (2 : Fin 5) < (mk small).welfare true s (2 : Fin 5) :=
    ⟨(0 : Fin 3), show small false 0 2 < small true 0 2 by norm_num [small]⟩
  refine ⟨unreliable_iff.2 small_better, spares_iff.2 small_better, lesserEvil_iff.2 small_better,
    exit_iff.2 ⟨small_better.1, h2⟩, selfKnowledge_iff.2 ⟨small_better.1, h2⟩, dt_iff.2 fun l _ hl => ?_⟩
  subst hl
  exact ⟨true, trivial, by simp, small_better⟩

end Numbers

end Lex.BareLifeCases
