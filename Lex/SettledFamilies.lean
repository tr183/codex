import Lex.ChoicesSettled
import Lex.FoundationAxioms

namespace Lex
namespace SettledFamilies

open Contract Filter ChoicesSettled VeilRanked Simplicity

section Steps

variable {W : World} {C : Contract W}

alias filterOr_pair := General.filterOr_pair

alias filterOr_eq_singleton := General.filterOr_eq_singleton

alias filterOr_singleton := General.filterOr_singleton

theorem mem_filterOr_congr {S : Set C.Law} {P : C.Law → Prop} {a b : C.Law} (hS : a ∈ S ↔ b ∈ S)
    (hP : P a ↔ P b) : a ∈ filterOr C S P ↔ b ∈ filterOr C S P := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hS.1 h1, h2.imp hP.1 id⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hS.2 h1, h2.imp hP.2 id⟩

theorem cascade_of_rights {I : Institutions C} {t : ℝ} {l : C.Law}
    (h : stepRights C I {l | C.Justified l} = {l}) : C.Cascade I t = {l} := by
  show filterOr C (stepRights C I {l | C.Justified l}) (Floor C t) = {l}
  rw [h, filterOr_singleton]

theorem cascade_of_checks {I : Institutions C} {t : ℝ} {l : C.Law}
    (h : stepChecks C I {l | C.Justified l} = {l}) : C.Cascade I t = {l} := by
  refine cascade_of_rights ?_
  show filterOr C (stepChecks C I {l | C.Justified l}) (fun l => EqualRightsAmong C (Alike C l) l) = {l}
  rw [h, filterOr_singleton]

alias cascade_of_suffering := General.cascade_of_suffering

end Steps

section Tie

variable {W : World} {C : Contract W}

theorem cascade_eq_of_alike {I : Institutions C} {t : ℝ}
    (h0 : ∀ l l', C.Justified l → C.Justified l' → (VeiledProtects C l ↔ VeiledProtects C l'))
    (h1 : ∀ l l', C.Justified l → C.Justified l' →
      (WeighedFreedomStrict C I.competent I.lift l ↔ WeighedFreedomStrict C I.competent I.lift l'))
    (h2 : ∀ l l', C.Justified l → C.Justified l' →
      (CheckedC C I.holder I.toControl l ↔ CheckedC C I.holder I.toControl l'))
    (h3 : ∀ l l', C.Justified l → C.Justified l' →
      (EqualRightsAmong C (Alike C l) l ↔ EqualRightsAmong C (Alike C l') l'))
    (h4 : ∀ l l', C.Justified l → C.Justified l' → (Floor C t l ↔ Floor C t l')) :
    C.Cascade I t = {l | C.Justified l} :=
  Bridges.cascade_eq_of_const (fun l l' hl hl' => (h0 l l' hl hl').1) (fun l l' hl hl' => (h1 l l' hl hl').1)
    (fun l l' hl hl' => (h2 l l' hl hl').1) (fun l l' hl hl' => (h3 l l' hl hl').1)
    (fun l l' hl hl' => (h4 l l' hl hl').1)

theorem mem_cascade_congr {I : Institutions C} {t : ℝ} {l l' : C.Law} (hJ : C.Justified l ↔ C.Justified l')
    (h0 : VeiledProtects C l ↔ VeiledProtects C l')
    (h1 : WeighedFreedomStrict C I.competent I.lift l ↔ WeighedFreedomStrict C I.competent I.lift l')
    (h2 : CheckedC C I.holder I.toControl l ↔ CheckedC C I.holder I.toControl l')
    (h3 : EqualRightsAmong C (Alike C l) l ↔ EqualRightsAmong C (Alike C l') l')
    (h4 : Floor C t l ↔ Floor C t l') : l ∈ C.Cascade I t ↔ l' ∈ C.Cascade I t :=
  mem_filterOr_congr (mem_filterOr_congr (mem_filterOr_congr (mem_filterOr_congr (mem_filterOr_congr hJ h0) h1) h2)
    h3) h4

theorem tie_pair {I : Institutions C} {t : ℝ} {l l' : C.Law} (hJ : {k | C.Justified k} = {l, l'})
    (h0 : VeiledProtects C l ↔ VeiledProtects C l')
    (h1 : WeighedFreedomStrict C I.competent I.lift l ↔ WeighedFreedomStrict C I.competent I.lift l')
    (h2 : CheckedC C I.holder I.toControl l ↔ CheckedC C I.holder I.toControl l')
    (h3 : EqualRightsAmong C (Alike C l) l ↔ EqualRightsAmong C (Alike C l') l')
    (h4 : Floor C t l ↔ Floor C t l') : C.Cascade I t = {l, l'} := by
  have pair : ∀ {P : C.Law → Prop}, (P l ↔ P l') → ∀ k k', C.Justified k → C.Justified k' → (P k ↔ P k') := by
    intro P hP k k' hk hk'
    have hk2 : k ∈ ({l, l'} : Set C.Law) := hJ ▸ hk
    have hk2' : k' ∈ ({l, l'} : Set C.Law) := hJ ▸ hk'
    rcases hk2 with rfl | hk2 <;> rcases hk2' with rfl | hk2'
    · exact Iff.rfl
    · rw [Set.mem_singleton_iff] at hk2'; subst hk2'; exact hP
    · rw [Set.mem_singleton_iff] at hk2; subst hk2; exact hP.symm
    · rw [Set.mem_singleton_iff] at hk2 hk2'; subst hk2 hk2'; exact Iff.rfl
  rw [cascade_eq_of_alike (pair h0) (pair h1) (pair h2) (pair (P := fun k => EqualRightsAmong C (Alike C k) k) h3)
    (pair h4), hJ]

theorem decision_of_common_gain {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {task : C.Task} {j : C.Level}
    {E : Finset W.Being} {l l' : C.Law} (hO : Order C I t bySurrender irreversible = {l, l'})
    (hne : (electorate C task j E).Nonempty)
    (hgain : ∀ b ∈ electorate C task j E, C.expWelfare l' b < C.expWelfare l b) :
    Decision C I t bySurrender irreversible task j E = {l} := by
  have hm : 0 < margin C (electorate C task j E) l l' := by
    unfold margin
    have e1 : (electorate C task j E).filter (fun b => C.expWelfare l' b < C.expWelfare l b) =
        electorate C task j E := Finset.filter_true_of_mem hgain
    have e2 : (electorate C task j E).filter (fun b => C.expWelfare l b < C.expWelfare l' b) = ∅ :=
      Finset.filter_false_of_mem fun b hb h => lt_asymm h (hgain b hb)
    rw [e1, e2, Finset.sum_empty, sub_zero]
    exact Finset.sum_pos (fun b _ => C.chance_pos b) hne
  refine decision_eq_of_winner (by rw [hO]; exact Or.inl rfl) fun k hk hkl => ?_
  rw [hO] at hk
  rcases hk with rfl | hk
  · exact absurd rfl hkl
  · rw [Set.mem_singleton_iff] at hk
    subst hk
    exact hm

theorem reciprocal_decides {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {task : C.Task} {j : C.Level}
    {E : Finset W.Being} {l l' : C.Law} (hO : Order C I t bySurrender irreversible = {l, l'})
    (hne : (electorate C task j E).Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (hrec : ∀ b, C.expWelfare l b - C.expWelfare l' b = δ) :
    Decision C I t bySurrender irreversible task j E = {l} :=
  decision_of_common_gain hO hne fun b _ => by linarith [hrec b]

end Tie

section Step1

variable {W : World} {C : Contract W}

alias step1_settles := General.step1_settles

alias step1_settles_pair := General.step1_settles_pair

def stepP5 (C : Contract W) : Set C.Law := filterOr C {l | C.Justified l} (ProtectsExAnte C)

theorem p5_settles {lA : C.Law} (hA : C.Justified lA) (hP : ProtectsExAnte C lA)
    (hN : ∀ l, C.Justified l → ProtectsExAnte C l → l = lA) : stepP5 C = {lA} :=
  filterOr_eq_singleton hA hP hN

alias cascade_of_justified_singleton := General.Cascade.cascade_of_justified_singleton

theorem expSuffering_le {l l' : C.Law} {b : W.Being} (h : ∀ s, C.suffering l s b ≤ C.suffering l' s b) :
    expSuffering C l b ≤ expSuffering C l' b :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (C.prob_pos s).le

theorem protective_end_passes {lK : C.Law}
    (hmin : ∀ l ∈ C.feasible, ∀ s b, C.suffering lK s b ≤ C.suffering l s b) : ProtectsAffected C lK :=
  fun s b l' hl' hlt => absurd (hmin l' hl' s b) (not_le.2 hlt)

theorem protective_end_fails {lK l : C.Law} (hK : lK ∈ C.feasible)
    (hle : ∀ s b, C.suffering lK s b ≤ C.suffering l s b) {s : C.State} {x : W.Being}
    (hs : C.suffering lK s x < C.suffering l s x) (hc : ¬ C.consents l s x)
    (hw : C.expWelfare l x < C.expWelfare lK x) : ¬ ProtectsAffected C l :=
  affected_fails hK hs hc hw fun y hy => absurd hy (not_lt.2 (expSuffering_le fun s => hle s y))

theorem protective_end {S : Set C.Law} {lK : C.Law} (hKS : lK ∈ S) (hK : lK ∈ C.feasible)
    (hmin : ∀ l ∈ C.feasible, ∀ s b, C.suffering lK s b ≤ C.suffering l s b)
    (hother : ∀ l ∈ S, l ≠ lK → ∃ s x, C.suffering lK s x < C.suffering l s x ∧ ¬ C.consents l s x ∧
      C.expWelfare l x < C.expWelfare lK x)
    (hle : ∀ l ∈ S, ∀ s b, C.suffering lK s b ≤ C.suffering l s b) :
    filterOr C S (ProtectsAffected C) = {lK} := by
  refine filterOr_eq_singleton hKS (protective_end_passes hmin) fun l hl hP => ?_
  by_contra hne
  obtain ⟨s, x, hs, hc, hw⟩ := hother l hl hne
  exact protective_end_fails hK (hle l hl) hs hc hw hP

theorem protective_end_passes_veiled {lK : C.Law}
    (hmin : ∀ l ∈ C.feasible, ∀ s b, C.suffering lK s b ≤ C.suffering l s b) : VeiledProtects C lK :=
  veiledProtects_of_le hmin

theorem protective_end_fails_veiled {lK l : C.Law} (hK : lK ∈ C.feasible)
    (hle : ∀ s b, C.suffering lK s b ≤ C.suffering l s b) {s : C.State} {x : W.Being}
    (hs : C.suffering lK s x < C.suffering l s x) (hc : ¬ C.consents l s x) : ¬ VeiledProtects C l :=
  not_veiledProtects_of_lt hK hle hs hc

theorem protective_end_veiled {S : Set C.Law} {lK : C.Law} (hKS : lK ∈ S) (hK : lK ∈ C.feasible)
    (hmin : ∀ l ∈ C.feasible, ∀ s b, C.suffering lK s b ≤ C.suffering l s b)
    (hother : ∀ l ∈ S, l ≠ lK → ∃ s x, C.suffering lK s x < C.suffering l s x ∧ ¬ C.consents l s x)
    (hle : ∀ l ∈ S, ∀ s b, C.suffering lK s b ≤ C.suffering l s b) :
    filterOr C S (VeiledProtects C) = {lK} := by
  refine filterOr_eq_singleton hKS (protective_end_passes_veiled hmin) fun l hl hP => ?_
  by_contra hne
  obtain ⟨s, x, hs, hc⟩ := hother l hl hne
  exact protective_end_fails_veiled hK (hle l hl) hs hc hP

theorem protective_end_cascade {I : Institutions C} {t : ℝ} {lK : C.Law} (hKJ : C.Justified lK)
    (hmin : ∀ l ∈ C.feasible, ∀ s b, C.suffering lK s b ≤ C.suffering l s b)
    (hother : ∀ l, C.Justified l → l ≠ lK → ∃ s x, C.suffering lK s x < C.suffering l s x ∧ ¬ C.consents l s x) :
    C.Cascade I t = {lK} := by
  refine cascade_of_suffering ?_
  show filterOr C {l | C.Justified l} (VeiledProtects C) = {lK}
  refine filterOr_eq_singleton hKJ (protective_end_passes_veiled hmin) fun l hl hP => ?_
  by_contra hne
  obtain ⟨s, x, hs, hc⟩ := hother l hl hne
  exact protective_end_fails_veiled hKJ.1 (fun s b => hmin l hl.1 s b) hs hc hP

theorem suffering_beats_money {l l' : C.Law} (hl : l ∈ C.feasible) (hzero : ∀ s b, C.suffering l s b = 0)
    {s : C.State} {x : W.Being} (hs : 0 < C.suffering l' s x) (hc : ¬ C.consents l' s x)
    (hw : C.expWelfare l' x < C.expWelfare l x) : ProtectsAffected C l ∧ ¬ ProtectsAffected C l' := by
  have hmin : ∀ k ∈ C.feasible, ∀ s b, C.suffering l s b ≤ C.suffering k s b := fun k _ s b => by
    rw [hzero]; exact C.suffering_nonneg k s b
  exact ⟨protective_end_passes hmin,
    protective_end_fails hl (fun s b => by rw [hzero]; exact C.suffering_nonneg l' s b) (by rw [hzero]; exact hs)
      hc hw⟩

theorem split_by_deprivation {lU lM : C.Law} (hf : ∀ k ∈ C.feasible, k = lU ∨ k = lM) (hU : lU ∈ C.feasible)
    (hM : lM ∈ C.feasible) {σ : ℝ → ℝ} (hσ : Antitone σ) {θ : ℝ} (hθ : ∀ w, θ ≤ w → σ w = 0)
    (hsU : ∀ s b, C.suffering lU s b = σ (C.welfare lU s b))
    (hsM : ∀ s b, C.suffering lM s b = σ (C.welfare lM s b))
    (hsafe : ∀ s b, C.welfare lM s b < C.welfare lU s b → θ ≤ C.welfare lM s b)
    {s : C.State} {x : W.Being} (hs : C.suffering lM s x < C.suffering lU s x) (hc : ¬ C.consents lU s x)
    (hw : C.expWelfare lU x < C.expWelfare lM x) : ProtectsAffected C lM ∧ ¬ ProtectsAffected C lU := by
  have hle : ∀ s b, C.suffering lM s b ≤ C.suffering lU s b := fun s b => by
    rcases lt_or_ge (C.welfare lM s b) (C.welfare lU s b) with h | h
    · rw [hsM, hθ _ (hsafe s b h)]
      exact C.suffering_nonneg lU s b
    · rw [hsM, hsU]
      exact hσ h
  have hmin : ∀ k ∈ C.feasible, ∀ s b, C.suffering lM s b ≤ C.suffering k s b := fun k hk s b => by
    rcases hf k hk with rfl | rfl
    · exact hle s b
    · exact le_rfl
  exact ⟨protective_end_passes hmin, protective_end_fails hM hle hs hc hw⟩

theorem suffering_beats_money_veiled {l l' : C.Law} (hl : l ∈ C.feasible) (hzero : ∀ s b, C.suffering l s b = 0)
    {s : C.State} {x : W.Being} (hs : 0 < C.suffering l' s x) (hc : ¬ C.consents l' s x) :
    VeiledProtects C l ∧ ¬ VeiledProtects C l' :=
  ⟨veiledProtects_of_zero hzero, not_veiledProtects_of_lt hl (fun s b => by rw [hzero]; exact C.suffering_nonneg l' s b)
    (by rw [hzero]; exact hs) hc⟩

theorem split_by_deprivation_veiled {lU lM : C.Law} (hf : ∀ k ∈ C.feasible, k = lU ∨ k = lM) (hU : lU ∈ C.feasible)
    (hM : lM ∈ C.feasible) {σ : ℝ → ℝ} (hσ : Antitone σ) {θ : ℝ} (hθ : ∀ w, θ ≤ w → σ w = 0)
    (hsU : ∀ s b, C.suffering lU s b = σ (C.welfare lU s b))
    (hsM : ∀ s b, C.suffering lM s b = σ (C.welfare lM s b))
    (hsafe : ∀ s b, C.welfare lM s b < C.welfare lU s b → θ ≤ C.welfare lM s b)
    {s : C.State} {x : W.Being} (hs : C.suffering lM s x < C.suffering lU s x) (hc : ¬ C.consents lU s x) :
    VeiledProtects C lM ∧ ¬ VeiledProtects C lU := by
  have hle : ∀ s b, C.suffering lM s b ≤ C.suffering lU s b := fun s b => by
    rcases lt_or_ge (C.welfare lM s b) (C.welfare lU s b) with h | h
    · rw [hsM, hθ _ (hsafe s b h)]
      exact C.suffering_nonneg lU s b
    · rw [hsM, hsU]
      exact hσ h
  have hmin : ∀ k ∈ C.feasible, ∀ s b, C.suffering lM s b ≤ C.suffering k s b := fun k hk s b => by
    rcases hf k hk with rfl | rfl
    · exact hle s b
    · exact le_rfl
  exact ⟨protective_end_passes_veiled hmin, protective_end_fails_veiled hM hle hs hc⟩

theorem pair_threshold_affected {lA lN : C.Law} (hf : ∀ k ∈ C.feasible, k = lA ∨ k = lN) (hN : lN ∈ C.feasible)
    {a v : W.Being} (hother : ∀ s b, b ≠ a → C.suffering lA s b ≤ C.suffering lN s b)
    (hv : ∀ s b, b ≠ v → C.suffering lN s b ≤ C.suffering lA s b)
    (ha : ∃ s, C.suffering lN s a < C.suffering lA s a) (hc : ∀ s, ¬ C.consents lA s a)
    (hw : C.expWelfare lA a < C.expWelfare lN a) :
    ProtectsAffected C lA ↔ expSuffering C lA v < expSuffering C lN v ∧ expSuffering C lA a ≤ expSuffering C lN v := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := ha
    rcases h s a lN hN hs with h | h | ⟨b', h1, h2⟩
    · exact absurd h (hc s)
    · linarith
    · by_cases hb' : b' = v
      · subst hb'; exact ⟨h1, h2⟩
      · exact absurd h1 (not_lt.2 (expSuffering_le fun s => hv s b' hb'))
  · rintro ⟨h1, h2⟩ s b k hk hlt
    rcases hf k hk with rfl | rfl
    · exact absurd hlt (lt_irrefl _)
    · by_cases hb : b = a
      · subst hb; exact Or.inr (Or.inr ⟨v, h1, h2⟩)
      · exact absurd (hother s b hb) (not_le.2 hlt)

theorem case_threshold_affected {lA lN : C.Law} (hf : ∀ k ∈ C.feasible, k = lA ∨ k = lN) (hN : lN ∈ C.feasible)
    {a v : W.Being} (hother : ∀ s b, b ≠ a → C.suffering lA s b ≤ C.suffering lN s b)
    (hv : ∀ s b, b ≠ v → C.suffering lN s b ≤ C.suffering lA s b)
    (ha : ∃ s, C.suffering lN s a < C.suffering lA s a) (hc : ∀ s, ¬ C.consents lA s a)
    (hw : C.expWelfare lA a < C.expWelfare lN a) {q D H : ℝ} (hq : 0 < q) (hD : 0 < D) (hH : 0 < H)
    (hEa : expSuffering C lA a = (1 - q) * D) (hEv : expSuffering C lN v = q * H) (hEv0 : expSuffering C lA v = 0) :
    ProtectsAffected C lA ↔ D / (D + H) ≤ q := by
  rw [pair_threshold_affected hf hN hother hv ha hc hw, hEa, hEv, hEv0, div_le_iff₀ (by linarith)]
  constructor
  · rintro ⟨-, h⟩; nlinarith
  · intro h; exact ⟨mul_pos hq hH, by nlinarith⟩

theorem step1_pair_affected {lA lB : C.Law} (hf : ∀ k ∈ C.feasible, k = lA ∨ k = lB) (hA : lA ∈ C.feasible)
    (ha : ∀ s x, C.suffering lB s x < C.suffering lA s x → C.expWelfare lB x ≤ C.expWelfare lA x ∨
      ∃ y, expSuffering C lA y < expSuffering C lB y ∧ expSuffering C lA x ≤ expSuffering C lB y)
    {s : C.State} {x : W.Being} (hs : C.suffering lA s x < C.suffering lB s x) (hc : ¬ C.consents lB s x)
    (hw : C.expWelfare lB x < C.expWelfare lA x)
    (hall : ∀ y, expSuffering C lB y < expSuffering C lA y → expSuffering C lA y < expSuffering C lB x) :
    ProtectsAffected C lA ∧ ¬ ProtectsAffected C lB := by
  refine ⟨fun s' b k hk hlt => ?_, affected_fails hA hs hc hw hall⟩
  rcases hf k hk with rfl | rfl
  · exact absurd hlt (lt_irrefl _)
  · exact Or.inr (ha s' b hlt)

end Step1

section Step2

variable {W : World} {C : Contract W}

theorem step2_settles {I : Institutions C} {t : ℝ} {lK lF : C.Law}
    (h1 : stepSuffering C {l | C.Justified l} = {lK, lF}) (hK : ¬ WeighedFreedomStrict C I.competent I.lift lK)
    (hF : WeighedFreedomStrict C I.competent I.lift lF) : C.Cascade I t = {lF} := by
  refine cascade_of_two_steps ?_
  show filterOr C (stepSuffering C {l | C.Justified l}) (WeighedFreedomStrict C I.competent I.lift) = {lF}
  rw [h1, Set.pair_comm]
  exact filterOr_pair hF hK

theorem freedom_settles {I : Institutions C} {t : ℝ} {lK lF : C.Law} {b : W.Being} {x : W.Liberty}
    (hJ : {l | C.Justified l} = {lK, lF}) (hx : ¬ C.free lK b x) (hlift : I.lift lK b x = lF)
    (hfeas : lF ∈ C.feasible) (hu : ∀ᶠ T in atTop, C.value T id lK ≤ C.value T id lF)
    (hF : WeighedFreedomStrict C I.competent I.lift lF) :
    (VeiledProtects C lK ∧ ¬ VeiledProtects C lF → C.Cascade I t = {lK}) ∧
      (¬ (VeiledProtects C lK ∧ ¬ VeiledProtects C lF) → C.Cascade I t = {lF}) := by
  have hK := weighing_fails (compt := I.competent) hx hlift hfeas hu
  have h2 := two_steps hJ (VeiledProtects C) (WeighedFreedomStrict C I.competent I.lift) hK hF
  exact ⟨fun h => cascade_of_two_steps (h2.1 h), fun h => cascade_of_two_steps (h2.2 h)⟩

theorem freedom_settles_alike {I : Institutions C} {t : ℝ} {lK lF : C.Law} {b : W.Being} {x : W.Liberty}
    (hJ : {l | C.Justified l} = {lK, lF}) (hx : ¬ C.free lK b x) (hlift : I.lift lK b x = lF)
    (hfeas : lF ∈ C.feasible) (hu : ∀ᶠ T in atTop, C.value T id lK ≤ C.value T id lF)
    (hF : WeighedFreedomStrict C I.competent I.lift lF) (hP : VeiledProtects C lK ↔ VeiledProtects C lF) :
    C.Cascade I t = {lF} :=
  (freedom_settles hJ hx hlift hfeas hu hF).2 fun h => h.2 (hP.1 h.1)

theorem freedom_keeps_both {I : Institutions C} {lK lF : C.Law}
    (h1 : stepSuffering C {l | C.Justified l} = {lK, lF})
    (hW : WeighedFreedomStrict C I.competent I.lift lK ↔ WeighedFreedomStrict C I.competent I.lift lF) :
    stepFreedom C I {l | C.Justified l} = {lK, lF} := by
  show filterOr C (stepSuffering C {l | C.Justified l}) (WeighedFreedomStrict C I.competent I.lift) = {lK, lF}
  rw [h1]
  refine ChecksOrder.filterOr_eq_of_const fun l hl l' hl' h => ?_
  rcases hl with rfl | hl <;> rcases hl' with rfl | hl'
  · exact h
  · rw [Set.mem_singleton_iff] at hl'; subst hl'; exact hW.1 h
  · rw [Set.mem_singleton_iff] at hl; subst hl; exact hW.2 h
  · rw [Set.mem_singleton_iff] at hl hl'; subst hl hl'; exact h

theorem cascade_util_keeps {I : Institutions C} {t : ℝ}
    (hF : ∃ lF ∈ stepSuffering C {l | C.Justified l}, WeighedFreedomStrict C I.competent I.lift lF)
    {l : C.Law} (hl : l ∈ C.Cascade I t) {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x)
    (hf : I.lift l b x ∈ C.feasible) :
    ∀ᶠ T in atTop, valueP C T id (judged C I.competent l (I.lift l b x) b) < C.value T id l :=
  stepFloor_freedom hF hl b x hx hf

end Step2

section Later

variable {W : World} {C : Contract W}

theorem checks_settles {I : Institutions C} {t : ℝ} {lC lU : C.Law}
    (h2 : stepFreedom C I {l | C.Justified l} = {lC, lU}) (hC : CheckedC C I.holder I.toControl lC)
    (hU : ¬ CheckedC C I.holder I.toControl lU) : C.Cascade I t = {lC} := by
  refine cascade_of_checks ?_
  show filterOr C (stepFreedom C I {l | C.Justified l}) (CheckedC C I.holder I.toControl) = {lC}
  rw [h2]
  exact filterOr_pair hC hU

theorem not_checkedC_of_common_control {holder : C.Office → W.Being} {K : Control C} {l : C.Law} {a : C.Act}
    (ha : C.coercive a)
    (hU : ∀ o o', o ∈ C.needs l a → o' ∈ C.needs l a → K.Same (holder o) (holder o')) :
    ¬ CheckedC C holder K l := fun h => by
  obtain ⟨o, o', hn, ho, ho'⟩ := h.2.1 a ha
  exact hn (hU o o' ho ho')

theorem checks_settle_unilateral {I : Institutions C} {t : ℝ} {lC lU : C.Law} {a : C.Act}
    (h2 : stepFreedom C I {l | C.Justified l} = {lC, lU}) (hC : CheckedC C I.holder I.toControl lC)
    (ha : C.coercive a)
    (hU : ∀ o o', o ∈ C.needs lU a → o' ∈ C.needs lU a → I.toControl.Same (I.holder o) (I.holder o')) :
    C.Cascade I t = {lC} :=
  checks_settles h2 hC (not_checkedC_of_common_control ha hU)

theorem rights_settles {I : Institutions C} {t : ℝ} {lE lU : C.Law}
    (h3 : stepChecks C I {l | C.Justified l} = {lE, lU}) (hE : EqualRightsAmong C (Alike C lE) lE)
    (hU : ¬ EqualRightsAmong C (Alike C lU) lU) : C.Cascade I t = {lE} := by
  refine cascade_of_rights ?_
  show filterOr C (stepChecks C I {l | C.Justified l}) (fun l => EqualRightsAmong C (Alike C l) l) = {lE}
  rw [h3]
  exact filterOr_pair (P := fun l => EqualRightsAmong C (Alike C l) l) hE hU

theorem floor_settles {I : Institutions C} {t : ℝ} {lA lB : C.Law}
    (h4 : stepRights C I {l | C.Justified l} = {lA, lB}) (hA : Floor C t lA) (hB : ¬ Floor C t lB) :
    C.Cascade I t = {lA} := by
  show filterOr C (stepRights C I {l | C.Justified l}) (Floor C t) = {lA}
  rw [h4]
  exact filterOr_pair hA hB

end Later

section Numbers

theorem concave_min_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    min (f x) (f z) ≤ f y := by
  rcases hxy.eq_or_lt with rfl | hxy'
  · exact min_le_left _ _
  rcases hyz.eq_or_lt with rfl | hyz'
  · exact min_le_right _ _
  have hxz : 0 < z - x := by linarith
  have hne : z - x ≠ 0 := hxz.ne'
  set a := (z - y) / (z - x) with ha_def
  set b := (y - x) / (z - x) with hb_def
  have ha : 0 ≤ a := div_nonneg (by linarith) hxz.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hxz.le
  have hab : a + b = 1 := by rw [ha_def, hb_def, ← add_div]; field_simp; ring
  have h := hf.2 (Set.mem_univ x) (Set.mem_univ z) ha hb hab
  have hy : a • x + b • z = y := by
    simp only [smul_eq_mul, ha_def, hb_def]; field_simp; ring
  rw [hy] at h
  simp only [smul_eq_mul] at h
  calc min (f x) (f z) = a * min (f x) (f z) + b * min (f x) (f z) := by
        rw [← add_mul, hab, one_mul]
    _ ≤ a * f x + b * f z :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha) (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
    _ ≤ f y := h

theorem singlePeaked_of_concave {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f) {opt : ℝ}
    (hopt : ∀ D, f D ≤ f opt) : General.SinglePeaked f opt :=
  ⟨fun x _ _ hy hxy => (le_min le_rfl (hopt x)).trans (concave_min_le hf hxy (Set.mem_Iic.1 hy)),
    fun _ hx y _ hxy => (le_min (hopt y) le_rfl).trans (concave_min_le hf (Set.mem_Ici.1 hx) hxy)⟩

theorem bound_default {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f) {opt : ℝ} (hopt : ∀ D, f D ≤ f opt) {d D : ℝ}
    (hd : d ≤ opt) (hD : D ≤ d) : f D ≤ f d :=
  (General.default_level d).1 f opt D (singlePeaked_of_concave hf hopt) hd hD

theorem bound_default_upper {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f) {opt : ℝ} (hopt : ∀ D, f D ≤ f opt) {d D : ℝ}
    (hd : opt ≤ d) (hD : d ≤ D) : f D ≤ f d :=
  (singlePeaked_of_concave hf hopt).2 (Set.mem_Ici.2 hd) (Set.mem_Ici.2 (hd.trans hD)) hD

theorem lt_of_strict_max {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ Set.univ f) {opt : ℝ} (hopt : ∀ D, f D ≤ f opt)
    {D : ℝ} (hD : D ≠ opt) : f D < f opt := by
  rcases (hopt D).eq_or_lt with h | h
  · exfalso
    have hm := hf.2 (Set.mem_univ D) (Set.mem_univ opt) hD (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hm
    have := hopt ((1 / 2) * D + (1 / 2) * opt)
    rw [h] at hm
    linarith
  · exact h

theorem bound_default_tight {Θ : Type*} (f : Θ → ℝ → ℝ) (opt : Θ → ℝ) (A : Set Θ)
    (hf : ∀ θ ∈ A, ConcaveOn ℝ Set.univ (f θ)) (hopt : ∀ θ ∈ A, ∀ D, f θ D ≤ f θ (opt θ)) {d : ℝ}
    (hd : ∀ θ ∈ A, d ≤ opt θ)
    (htight : ∃ θ ∈ A, opt θ = d ∧ StrictConcaveOn ℝ Set.univ (f θ)) :
    (∀ θ ∈ A, ∀ D ≤ d, f θ D ≤ f θ d) ∧ ∀ D, d < D → ∃ θ ∈ A, f θ D < f θ d := by
  refine ⟨fun θ hθ D hD => bound_default (hf θ hθ) (hopt θ hθ) (hd θ hθ) hD, fun D hD => ?_⟩
  obtain ⟨θ, hθ, he, hs⟩ := htight
  refine ⟨θ, hθ, ?_⟩
  have := lt_of_strict_max hs (hopt θ hθ) (D := D) (by rw [he]; exact hD.ne')
  rwa [he] at this

theorem default_band {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f) {opt d₁ d₂ : ℝ} (hopt : ∀ D, f D ≤ f opt)
    (h₁ : d₁ ≤ opt) (h₂ : opt ≤ d₂) :
    (∀ D ≤ d₁, f D ≤ f d₁) ∧ ∀ D, d₂ ≤ D → f D ≤ f d₂ :=
  ⟨fun _ hD => bound_default hf hopt h₁ hD, fun _ hD => bound_default_upper hf hopt h₂ hD⟩

theorem cap_default {Θ : Type*} (g : Θ → ℝ → ℝ) (Dstar : Θ → ℝ) (A : Set Θ) {d : ℝ}
    (hd : ∀ θ ∈ A, Dstar θ ≤ d) :
    (∀ θ ∈ A, g θ (min (Dstar θ) d) = g θ (Dstar θ)) ∧
      ∀ d' < d, (∃ θ ∈ A, Dstar θ = d ∧ StrictMonoOn (g θ) (Set.Iic d)) →
        ∃ θ ∈ A, g θ (min (Dstar θ) d') < g θ (min (Dstar θ) d) := by
  refine ⟨fun θ hθ => by rw [min_eq_left (hd θ hθ)], fun d' hd' ⟨θ, hθ, he, hm⟩ => ⟨θ, hθ, ?_⟩⟩
  rw [he, min_self, min_eq_right hd'.le]
  exact hm (Set.mem_Iic.2 hd'.le) (Set.mem_Iic.2 le_rfl) hd'

theorem threshold_strict_util {w q H c : ℝ} (hH : 0 < H) (hq : c / H < q) :
    valFines id w q H < valConf id w c := by
  rw [div_lt_iff₀ hH] at hq
  simp only [valFines, valConf, id]
  nlinarith

theorem burden_on_less_likely {q L₁ L₂ : ℝ} (hL : 0 < L₁ + L₂) :
    (1 - q) * L₂ ≤ q * L₁ ↔ L₂ / (L₁ + L₂) ≤ q := by
  rw [add_comm L₁ L₂]
  exact Chooser.two_error_le_iff (by linarith)

theorem least_sufficient {cost : ℝ → ℝ} (hc : Monotone cost) {θ θ' w : ℝ} (h : θ ≤ θ') {φ : ℝ → ℝ}
    (hφ : Chooser φ) : φ (w - cost θ') ≤ φ (w - cost θ) :=
  hφ.1 (by linarith [hc h])

theorem least_deterrent {k q e w f : ℝ} (hq : 0 < q) (he : 0 ≤ e) (hdet : k ≤ q * f) {φ : ℝ → ℝ}
    (hφ : Chooser φ) : k ≤ q * (k / q) ∧ φ (w - e * f) ≤ φ (w - e * (k / q)) := by
  refine ⟨by rw [mul_div_cancel₀ _ hq.ne'], hφ.1 ?_⟩
  have : k / q ≤ f := by rw [div_le_iff₀ hq]; linarith
  nlinarith

theorem least_sufficient_law {W : World} {C : Contract W} {l₀ l : C.Law} (h₀ : l₀ ∈ C.feasible)
    (hle : ∀ s b, C.welfare l s b ≤ C.welfare l₀ s b) (hlt : ∃ s b, C.welfare l s b < C.welfare l₀ s b) :
    C.Superior l₀ l ∧ ¬ C.Justified l :=
  ⟨superior_of_paretoBetter ⟨hle, hlt⟩, fun hj => hj.2 l₀ h₀ (superior_of_paretoBetter ⟨hle, hlt⟩)⟩

end Numbers

section Laws

variable {W : World} {C : Contract W}

theorem record_duty_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) (δ : W.Being → ℝ)
    (hδ : ∀ b ∈ R.parties, Courts.mass C R.wrong' b = Courts.mass C R.wrong b - δ b)
    (hδ0 : ∀ b ∈ R.parties, 0 ≤ δ b)
    (hk : R.burden < ∑ b ∈ R.parties, C.chance b * R.L b * δ b) : C.Superior l' l := by
  refine R.superior hp (fun b hb => by rw [hδ b hb]; linarith [hδ0 b hb]) ?_
  have hg : R.gain = ∑ b ∈ R.parties, C.chance b * R.L b * δ b := by
    unfold Courts.Reform.gain
    exact Finset.sum_congr rfl fun b hb => by rw [hδ b hb]; ring
  rw [hg]
  exact hk

theorem option_prefers {lOpt lNone : C.Law} (h k : W.Being → ℝ)
    (hw : ∀ s b, C.welfare lOpt s b = C.welfare lNone s b + max (h b - k b) 0) : C.Prefers lOpt lNone :=
  prefers_of_le fun s b => by rw [hw]; linarith [le_max_right (h b - k b) 0]

theorem option_superior {lOpt lNone : C.Law} (h k : W.Being → ℝ)
    (hw : ∀ s b, C.welfare lOpt s b = C.welfare lNone s b + max (h b - k b) 0) {i : W.Being} (hi : k i < h i)
    (s : C.State) (hOpt : lOpt ∈ C.feasible) : C.Superior lOpt lNone ∧ ¬ C.Justified lNone :=
  least_sufficient_law hOpt (fun s b => by rw [hw]; linarith [le_max_right (h b - k b) 0])
    ⟨s, i, by rw [hw, max_eq_left (by linarith)]; linarith⟩

theorem cheaper_same_distribution {r r' : C.Law} (hr' : r' ∈ C.feasible) {cost cost' : ℝ} (hc : cost' < cost)
    (share : C.State → W.Being → ℝ) (hs : ∀ s b, 0 ≤ share s b)
    (hw : ∀ s b, C.welfare r' s b = C.welfare r s b + share s b * (cost - cost'))
    (hpos : ∃ s b, 0 < share s b) : ¬ C.Justified r :=
  (least_sufficient_law hr' (fun s b => by rw [hw]; nlinarith [hs s b])
    (by obtain ⟨s, b, hb⟩ := hpos; exact ⟨s, b, by rw [hw]; nlinarith⟩)).2

end Laws

section Transfers

variable {W : World} {C : Contract W}

theorem value_le_of_group (G : Finset W.Being) {l l' : C.Law} (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    {φ : ℝ → ℝ} (hG : ∀ s, ∑ b ∈ G, C.chance b * φ (C.welfare l s b) ≤ ∑ b ∈ G, C.chance b * φ (C.welfare l' s b))
    {T : ℕ} (hT : G ⊆ W.upto T) : C.value T φ l ≤ C.value T φ l' := by
  classical
  unfold Contract.value
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← Finset.sum_sdiff hT, ← Finset.sum_sdiff hT (f := fun b => C.prob s * C.chance b * φ (C.welfare l' s b))]
  refine add_le_add (le_of_eq (Finset.sum_congr rfl fun b hb => ?_)) ?_
  · rw [hout s b (Finset.mem_sdiff.1 hb).2]
  · have := mul_le_mul_of_nonneg_left (hG s) (C.prob_pos s).le
    rw [Finset.mul_sum, Finset.mul_sum] at this
    refine le_of_eq_of_le ?_ (this.trans_eq ?_) <;>
      exact Finset.sum_congr rfl fun b _ => by ring

theorem prefers_of_group (G : Finset W.Being) {l l' : C.Law}
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hG : ∀ φ, Chooser φ → ∀ s,
      ∑ b ∈ G, C.chance b * φ (C.welfare l s b) ≤ ∑ b ∈ G, C.chance b * φ (C.welfare l' s b)) :
    C.Prefers l' l :=
  (Courts.eventually_subset G).mono fun _ hT φ hφ => value_le_of_group G hout (hG φ hφ) hT

theorem concave_pull {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {a b d : ℝ} (hd : 0 ≤ d) (hab : b + d ≤ a - d) :
    φ a + φ b ≤ φ (a - d) + φ (b + d) := by
  rcases hd.eq_or_lt with rfl | hd'
  · simp only [sub_zero, add_zero, le_refl]
  have := Chooser.secant_le'_of_concave hφ (x₁ := b) (y₁ := b + d) (x₂ := a - d) (y₂ := a) (by linarith)
    (by linarith) (by linarith) (by linarith)
  rw [show b + d - b = d by ring, show a - (a - d) = d by ring] at this
  linarith [le_of_mul_le_mul_right this hd']

theorem pigou_dalton {l l' : C.Law} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y) {s₀ : C.State}
    {d : ℝ} (hd : 0 ≤ d) (hno : C.welfare l s₀ y + d ≤ C.welfare l s₀ x - d)
    (hx : C.welfare l' s₀ x = C.welfare l s₀ x - d) (hy : C.welfare l' s₀ y = C.welfare l s₀ y + d)
    (hrest : ∀ s b, (s ≠ s₀ ∨ (b ≠ x ∧ b ≠ y)) → C.welfare l' s b = C.welfare l s b) : C.Prefers l' l := by
  classical
  refine prefers_of_group {x, y} (fun s b hb => hrest s b (Or.inr ?_)) fun φ hφ s => ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb; exact hb
  · rw [Finset.sum_pair hxy, Finset.sum_pair hxy]
    by_cases hs : s = s₀
    · subst hs
      rw [hx, hy, hch, ← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (concave_pull hφ.2 hd hno) (C.chance_pos y).le
    · rw [hrest s x (Or.inl hs), hrest s y (Or.inl hs)]

theorem equalize_prefers (G : Finset W.Being) (hG : G.Nonempty) {c : ℝ} (hc : ∀ b ∈ G, C.chance b = c)
    {lS lW : C.Law}
    (hmean : ∀ s, ∀ b ∈ G, C.welfare lS s b = (∑ b' ∈ G, C.welfare lW s b') / G.card)
    (hout : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lW s b) : C.Prefers lS lW := by
  refine prefers_of_group G hout fun φ hφ s => ?_
  have hn : (0 : ℝ) < G.card := Nat.cast_pos.2 hG.card_pos
  set m := (∑ b' ∈ G, C.welfare lW s b') / G.card with hm
  have hJ := hφ.2.le_map_sum (t := G) (w := fun _ => (G.card : ℝ)⁻¹) (p := fun b => C.welfare lW s b)
    (fun _ _ => (inv_pos.2 hn).le) (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne'])
    fun _ _ => Set.mem_univ _
  simp only [smul_eq_mul] at hJ
  rw [← Finset.mul_sum, ← Finset.mul_sum, inv_mul_eq_div] at hJ
  have hc0 : 0 ≤ c := by obtain ⟨b, hb⟩ := hG; rw [← hc b hb]; exact (C.chance_pos b).le
  have e1 : ∑ b ∈ G, C.chance b * φ (C.welfare lW s b) = c * ∑ b ∈ G, φ (C.welfare lW s b) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b hb => by rw [hc b hb]
  have e2 : ∑ b ∈ G, C.chance b * φ (C.welfare lS s b) = c * (G.card * φ m) := by
    rw [Finset.sum_congr rfl fun b hb => by rw [hc b hb, hmean s b hb], Finset.sum_const, nsmul_eq_mul]; ring
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ hc0
  have := mul_le_mul_of_nonneg_left hJ hn.le
  rw [mul_div_assoc', mul_div_cancel_left₀ _ hn.ne'] at this
  rwa [hm, div_eq_inv_mul]

end Transfers

section Idle

variable {W : World} {C : Contract W}

theorem value_eq_of_welfare_eq {l l' : C.Law} (h : ∀ s b, C.welfare l s b = C.welfare l' s b) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l = C.value T φ l' := by
  unfold Contract.value
  simp only [h]

theorem justified_iff_of_welfare_eq {l l' : C.Law} (hl : l ∈ C.feasible ↔ l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l s b = C.welfare l' s b) : C.Justified l ↔ C.Justified l' := by
  have hv := value_eq_of_welfare_eq h
  have hsup : ∀ k, C.Superior k l ↔ C.Superior k l' := fun k => by
    unfold Contract.Superior Contract.Prefers
    simp only [hv]
  unfold Contract.Justified
  rw [hl]
  simp only [hsup]

theorem value_perm {l l' : C.Law} (σ : W.Being ≃ W.Being) (ι : C.State ≃ C.State)
    (hprob : ∀ s, C.prob (ι s) = C.prob s) (hch : ∀ b, C.chance (σ b) = C.chance b)
    (hup : ∀ T b, σ b ∈ W.upto T ↔ b ∈ W.upto T) (hw : ∀ s b, C.welfare l' s b = C.welfare l (ι s) (σ b))
    (T : ℕ) (φ : ℝ → ℝ) : C.value T φ l' = C.value T φ l := by
  unfold Contract.value
  refine Finset.sum_equiv ι (fun s => by simp [C.mem_states]) fun s _ => ?_
  refine Finset.sum_equiv σ (fun b => (hup T b).symm) fun b _ => ?_
  rw [hw, hprob, hch]

theorem justified_iff_of_perm {l l' : C.Law} (hl : l ∈ C.feasible ↔ l' ∈ C.feasible) (σ : W.Being ≃ W.Being)
    (ι : C.State ≃ C.State) (hprob : ∀ s, C.prob (ι s) = C.prob s) (hch : ∀ b, C.chance (σ b) = C.chance b)
    (hup : ∀ T b, σ b ∈ W.upto T ↔ b ∈ W.upto T) (hw : ∀ s b, C.welfare l' s b = C.welfare l (ι s) (σ b)) :
    C.Justified l ↔ C.Justified l' := by
  have hv : ∀ T φ, C.value T φ l' = C.value T φ l := value_perm σ ι hprob hch hup hw
  have hsup : ∀ k, C.Superior k l ↔ C.Superior k l' := fun k => by
    unfold Contract.Superior Contract.Prefers
    simp only [hv]
  unfold Contract.Justified
  rw [hl]
  simp only [hsup]

theorem simpler_not_justified {K : Complexity C} {l l' : C.Law} (h : SimplerSame K l' l) (hl' : l' ∈ C.feasible) :
    ¬ C.Justified l :=
  fun hj => hj.2 l' hl' h.superior

end Idle

section Choosers

variable {W : World} {C : Contract W}

theorem two_point_eq (φ : ℝ → ℝ) {lo hi w : ℝ} (hne : lo < hi) (hw : w = lo ∨ w = hi) :
    φ w = φ lo + (φ hi - φ lo) / (hi - lo) * (w - lo) := by
  have : hi - lo ≠ 0 := by linarith
  rcases hw with rfl | rfl
  · ring
  · field_simp; ring

theorem two_point_value {l : C.Law} {lo hi : ℝ} (hne : lo < hi)
    (hl : ∀ s b, C.welfare l s b = lo ∨ C.welfare l s b = hi) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l = C.value T (fun _ => φ lo) l + (φ hi - φ lo) / (hi - lo) * (C.value T id l -
      C.value T (fun _ => lo) l) := by
  unfold Contract.value
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [two_point_eq φ hne (hl s b)]
  simp only [id]
  ring

theorem two_point_agreement {l l' : C.Law} {lo hi : ℝ} (hne : lo < hi)
    (hl : ∀ s b, C.welfare l s b = lo ∨ C.welfare l s b = hi)
    (hl' : ∀ s b, C.welfare l' s b = lo ∨ C.welfare l' s b = hi) {T : ℕ}
    (hu : C.value T id l ≤ C.value T id l') {φ : ℝ → ℝ} (hφ : Monotone φ) : C.value T φ l ≤ C.value T φ l' := by
  rw [two_point_value hne hl T φ, two_point_value hne hl' T φ]
  have hc : ∀ (k : ℝ), C.value T (fun _ => k) l = C.value T (fun _ => k) l' := fun k => by
    unfold Contract.value; rfl
  rw [hc (φ lo), hc lo]
  have hk : 0 ≤ (φ hi - φ lo) / (hi - lo) := div_nonneg (sub_nonneg.2 (hφ hne.le)) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hu (C.value T (fun _ => lo) l')) hk]

theorem two_point_prefers {l l' : C.Law} {lo hi : ℝ} (hne : lo < hi)
    (hl : ∀ s b, C.welfare l s b = lo ∨ C.welfare l s b = hi)
    (hl' : ∀ s b, C.welfare l' s b = lo ∨ C.welfare l' s b = hi)
    (hu : ∀ᶠ T in atTop, C.value T id l ≤ C.value T id l') : C.Prefers l' l :=
  hu.mono fun _ hT _ hφ => two_point_agreement hne hl hl' hT hφ.1

theorem unshown_condition {ι : Type*} (t : Finset ι) (p g : ι → ℝ) (hp : ∀ i ∈ t, 0 ≤ p i)
    (h1 : ∑ i ∈ t, p i = 1) {w c : ℝ} (hg : ∑ i ∈ t, p i * g i ≤ c) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ i ∈ t, p i * φ (w - c + g i) ≤ φ w := by
  have hJ := hφ.2.le_map_sum (t := t) (w := p) (p := fun i => w - c + g i) hp h1 fun _ _ => Set.mem_univ _
  simp only [smul_eq_mul] at hJ
  refine hJ.trans (hφ.1 ?_)
  have : ∑ i ∈ t, p i * (w - c + g i) = (w - c) * ∑ i ∈ t, p i + ∑ i ∈ t, p i * g i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, h1]
  linarith

theorem majority_default {p w k : ℝ} (hp : 1 / 2 ≤ p) (hk : 0 ≤ k) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    (1 - p) * φ w + p * φ (w - k) ≤ p * φ w + (1 - p) * φ (w - k) := by
  have : φ (w - k) ≤ φ w := hφ (by linarith)
  nlinarith

theorem symmetric_zero (L : ℝ → C.Law) {τ : ℝ}
    (hsym : ∀ T φ, C.value T φ (L (-τ)) = C.value T φ (L τ))
    (hmid : ∀ s b, (C.welfare (L τ) s b + C.welfare (L (-τ)) s b) / 2 ≤ C.welfare (L 0) s b) :
    C.Prefers (L 0) (L τ) := by
  refine Prefers.of_forall fun T φ hφ => ?_
  have key : C.value T φ (L τ) + C.value T φ (L (-τ)) ≤ 2 * C.value T φ (L 0) := by
    unfold Contract.value
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have hc := hφ.2.2 (Set.mem_univ (C.welfare (L τ) s b)) (Set.mem_univ (C.welfare (L (-τ)) s b))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    have hm := hφ.1 (show 1 / 2 * C.welfare (L τ) s b + 1 / 2 * C.welfare (L (-τ)) s b ≤ C.welfare (L 0) s b by
      linarith [hmid s b])
    have hw := (Contract.weight_pos s b).le
    nlinarith [mul_le_mul_of_nonneg_left (hc.trans hm) hw]
  rw [hsym] at key
  linarith

end Choosers

end SettledFamilies
end Lex
