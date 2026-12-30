import Lex.BareGroups
import Lex.BareOldCases
import Lex.ChecksOrder
import Lex.WithinRules
import Lex.APGRowsIIHyp
import Lex.Speech

namespace Lex.BareRungs

open Finset Contract Filter BareVerdicts

variable {W : World} {C : Contract W} {l k : C.Law}

theorem least_suffering (h : ∀ k ∈ C.feasible, ∀ s b, C.suffering l s b ≤ C.suffering k s b) : VeiledProtects C l :=
  veiledProtects_of_le h

theorem keeps_all (h : ∀ a, C.Justified a → ∀ b ∈ C.feasible, ¬ VSuperior C b a) :
    cascadeSuffering C = {l | C.Justified l} := by
  ext a
  unfold cascadeSuffering stepSuffering filterOr
  exact ⟨fun h' => h'.1, fun hj => ⟨hj, Or.inl (veiledProtects_of_not (h a hj))⟩⟩

theorem keeps_all_same (h : ∀ a ∈ C.feasible, ∀ b ∈ C.feasible, C.suffering a = C.suffering b) :
    cascadeSuffering C = {l | C.Justified l} :=
  keeps_all fun a ha b hb => not_vSuperior_of_eq fun s x => by rw [h a ha.1 b hb]

theorem keeps_one (hK : C.Justified l) (htop : VeiledProtects C l) (hnot : ∀ a, C.Justified a → a ≠ l → ¬ VeiledProtects C a) :
    cascadeSuffering C = {l} := by
  ext a
  unfold cascadeSuffering stepSuffering filterOr
  constructor
  · rintro ⟨hj, hP | hno⟩
    · by_contra ha
      exact hnot a hj ha hP
    · exact absurd htop (hno _ hK)
  · intro ha
    rw [Set.mem_singleton_iff.1 ha]
    exact ⟨hK, Or.inl htop⟩

open Classical in

theorem exists_state {A B : C.State → Prop} (h : pr C A < pr C B) : ∃ s, B s ∧ ¬ A s := by
  by_contra hno
  push Not at hno
  refine absurd h (not_lt.2 ?_)
  unfold pr
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
  by_cases h1 : B s
  · rw [ite_eq_left h1, ite_eq_left (hno s h1)]
  · rw [ite_eq_right h1]; split_ifs <;> norm_num

open Classical in

theorem fails_where_spared (hk : k ∈ C.feasible) {b₀ : W.Being} {A B : C.State → Prop} {σ : C.State → ℝ} {L : ℝ} (hL : 0 < L)
    (h1 : ∀ s, C.suffering l s b₀ = σ s + if B s then L else 0) (h2 : ∀ s, C.suffering k s b₀ = σ s + if A s then L else 0)
    (hp : pr C A < pr C B) (hnest : ∀ s b, C.suffering k s b ≤ C.suffering l s b) (hcons : ∀ s, ¬ C.consents l s b₀) :
    ¬ VeiledProtects C l := by
  obtain ⟨s₀, hw, hnw⟩ := exists_state hp
  refine not_veiledProtects_of_lt hk hnest (s₀ := s₀) (x := b₀) ?_ (hcons s₀)
  rw [h1, h2, ite_eq_left hw, ite_eq_right hnw]
  linarith

open Classical in

theorem not_protects (hk : k ∈ C.feasible) {b₀ : W.Being} {A B : C.State → Prop} {σ : C.State → ℝ} {L : ℝ} (hL : 0 < L)
    (h1 : ∀ s, C.suffering l s b₀ = σ s + if B s then L else 0) (h2 : ∀ s, C.suffering k s b₀ = σ s + if A s then L else 0)
    (hp : pr C A < pr C B) (hcons : ∀ s, ¬ C.consents l s b₀) (hw : C.expWelfare l b₀ < C.expWelfare k b₀)
    (hmax : ∀ b, expSuffering C k b < expSuffering C l b₀) : ¬ ProtectsExAnte C l := by
  intro hP
  obtain ⟨s₀, hB, hA⟩ := exists_state hp
  have hlt : C.suffering k s₀ b₀ < C.suffering l s₀ b₀ := by
    rw [h1, h2, ite_eq_left hB, ite_eq_right hA]
    linarith
  rcases hP s₀ b₀ k hk hlt with h | h | ⟨b', -, hb'⟩
  · exact hcons s₀ h
  · linarith
  · linarith [hmax b']

theorem protects_excused (h : ∀ k ∈ C.feasible, (∃ s b, C.suffering k s b < C.suffering l s b) →
    ∃ x, expSuffering C l x < expSuffering C k x ∧ ∀ b, expSuffering C l b ≤ expSuffering C k x) : ProtectsExAnte C l := by
  intro s b k hk hlt
  obtain ⟨x, h1, h2⟩ := h k hk ⟨s, b, hlt⟩
  exact Or.inr (Or.inr ⟨x, h1, h2 b⟩)

theorem checks_silent (I : Institutions C) (hc : ∀ a b, C.Justified a → C.Justified b → C.checks a = C.checks b)
    (hn : ∀ a b, C.Justified a → C.Justified b → C.needs a = C.needs b) : cascadeChecks C I = cascadeFreedom C I := by
  unfold cascadeChecks cascadeFreedom stepChecks
  refine ChecksOrder.filterOr_eq_of_const fun a ha b hb hP => ?_
  have ja : C.Justified a := filterOr_subset _ _ (filterOr_subset _ _ ha)
  have jb : C.Justified b := filterOr_subset _ _ (filterOr_subset _ _ hb)
  exact ChecksOrder.checkedC_congr jb (hc a b ja jb) (hn a b ja jb) hP

open Classical in

theorem floor_averaged {cap : W.Being → Prop} {l' : C.Law} {a vic : W.Being} {wA wV pen harm : ℝ} {cv cv' h h' : C.State → Prop}
    (hne : a ≠ vic) (h1 : ∀ s, C.welfare l s a = wA - if cv s then pen else 0)
    (h2 : ∀ s, C.welfare l' s a = wA - if cv' s then pen else 0) (h3 : ∀ s, C.welfare l s vic = wV - if h s then harm else 0)
    (h4 : ∀ s, C.welfare l' s vic = wV - if h' s then harm else 0)
    (ho : ∀ s x, x ≠ a → x ≠ vic → C.welfare l' s x = C.welfare l s x) (hpen : 0 ≤ pen) (hh : 0 < harm)
    (hle : pr C cv' ≤ pr C cv) (hend : wA - pen ≤ wV - harm) (hc : APGRowsIIHyp.Carry C cap l' l)
    (hj : APCommonFactor.JustifiedF C cap (APCommonFactor.kG C) l) (hf : l' ∈ C.feasible) :
    C.chance a * (min wA wV - (wA - pen)) * (pr C cv - pr C cv') ≤ C.chance vic * harm * (pr C h' - pr C h) := by
  by_contra hcon
  push Not at hcon
  refine hj.2 _ hf (APGRowsIIHyp.superiorFL_of_carry hc ?_)
  exact BareGroups.pair_superior hne h1 h2 h3 h4 ho hpen hh hle hend hcon

section Within

variable {S : Set C.Law}

theorem proportionate_within {m : C.Measure} (h : C.JustifiedWithin S l) (hm : C.inForce l m) (hmS : C.without l m ∈ S)
    (hb : ∃ s b, C.welfare l s b < C.welfare (C.without l m) s b) :
    Suitable C l m ∧ (¬ ∃ k ∈ C.feasible, k ∈ S ∧ C.ParetoBetter k l) ∧ NotRejected C l m := by
  obtain ⟨h1, h2, h3⟩ := ReadingsDerived.proportionateB_of_justified (C := WithinRules.restrict C S)
    (WithinRules.justified_restrict_iff.2 h) m ⟨hm, hmS⟩ hb
  exact ⟨h1, fun ⟨k, hf, hS, hpb⟩ => h2 ⟨k, ⟨hf, hS⟩, hpb⟩, h3⟩

theorem principles_within (J : Institutions (WithinRules.restrict C S)) (h : C.JustifiedWithin S l)
    (h1 : EqualRights.PremiseAmong (WithinRules.restrict C S) (WithinRules.restrict C S).AlikeV)
    (h3 : Checks.CheckPremiseC (WithinRules.restrict C S) J.holder J.toControl)
    (h4 : Subsidiarity.Reassign (WithinRules.restrict C S) J.move J.can)
    (h5 : Subsidiarity.DevolutionC (WithinRules.restrict C S) J.move J.can)
    (h6 : Subsidiarity.UnableC (WithinRules.restrict C S) J.move J.can) (h7 : Suffering.TriageAt (WithinRules.restrict C S) l)
    (h8 : Freedom.Sovereign (WithinRules.restrict C S) J.competent J.lift) :
    (WithinRules.restrict C S).EqualRightsAmong (WithinRules.restrict C S).AlikeV l ∧
      ReadingsDerived.ProportionateB (WithinRules.restrict C S) l ∧ (WithinRules.restrict C S).CheckedC J.holder J.toControl l ∧
      (WithinRules.restrict C S).SubsidiaryCapable J.move J.can l ∧ (WithinRules.restrict C S).ProtectsExAnte l ∧
      (WithinRules.restrict C S).Efficient l ∧ (WithinRules.restrict C S).ExAnteFreedom J.competent J.lift l :=
  BareOldCases.principles_burdens J (WithinRules.justified_restrict_iff.2 h) h1 h3 h4 h5 h6 h7 h8

theorem kept_justifiedWithin {I : Institutions C} {t : ℝ} {rules : List (Set C.Law)} (h : l ∈ OrderL C I t rules) :
    C.JustifiedWithin (ruleBase C rules) l := orderL_subset I t rules h

end Within

open Classical in

theorem deterred_iff {g p : ℝ} {X Y : Prop} (hg : 0 < g) (hp : 0 < p) :
    (g - if X then p else 0) ≤ -(if Y then p else 0) ↔ X ∧ ¬ Y ∧ g ≤ p := by
  by_cases hX : X <;> by_cases hY : Y <;> simp only [hX, hY, ite_true, ite_false, not_true, not_false_iff, true_and, false_and,
    and_false, iff_false, not_le] <;> first | linarith | constructor <;> intro h <;> linarith

theorem least_rises {A : Type*} {h g L : A → ℝ} (hL : ∀ a, L a = g a) :
    (Proportionality.IncreasingInHarm h L ↔ Proportionality.IncreasingInHarm h g) ∧
      (Proportionality.IncreasingInHarm h g → Proportionality.MarginalDeterrence h L) := by
  have : L = g := funext hL
  subst this
  exact ⟨Iff.rfl, (Proportionality.marginalDeterrence_iff _ _).2⟩

theorem exposure_of_loss {lD lS : C.Law} {a d : W.Being} (ha : W.actor a) (hle : ∀ s, C.welfare lD s d ≤ C.welfare lS s d)
    (hbad : ∀ s, C.bad s a → C.welfare lD s d < C.welfare lS s d) : Speech.Exposure C lD lS a d := ⟨ha, hle, hbad⟩

open Classical in

theorem mostly_where_selfish {j : W.Being} (hj : W.actor j) {P : C.State → Prop} (h : ∀ s, C.selfish s j → P s) :
    ∑ s ∈ C.states, C.prob s < 2 * ∑ s ∈ C.states.filter P, C.prob s := by
  have h1 := C.mostly_selfish j hj
  have h2 : ∑ s ∈ C.states.filter (C.selfish · j), C.prob s ≤ ∑ s ∈ C.states.filter P, C.prob s :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun s hs => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, h s (Finset.mem_filter.1 hs).2⟩)
      fun s _ _ => (C.prob_pos s).le
  linarith

example : ((3 : ℝ) - if True then 5 else 0) ≤ -(if False then 5 else 0) ∧ ¬ ((3 : ℝ) - if True then 5 else 0) ≤ -(if True then 5 else 0) := by
  norm_num

example : Proportionality.MarginalDeterrence (![1, 2, 4] : Fin 3 → ℝ) ![1, 3, 5] := by
  refine (least_rises (h := (![1, 2, 4] : Fin 3 → ℝ)) (g := ![1, 3, 5]) fun _ => rfl).2 fun a b hab => ?_
  revert hab
  fin_cases a <;> fin_cases b <;> norm_num

end Lex.BareRungs
