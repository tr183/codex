import Lex.SettledFamilies
import Lex.TieBreaks

namespace Lex.CascadePlain

open Contract MinCascade

variable {W : World} {C : Contract W}

theorem veiledProtects_of_justified_welfare_neg (hw : ∀ l s b, C.welfare l s b = -C.suffering l s b) {l : C.Law}
    (h : C.Justified l) : VeiledProtects C l := by
  refine veiledProtects_of_not fun l' hl' hs => ?_
  have e : ∀ k, negS C k = C.welfare k := fun k => funext fun s => funext fun b => by simp [negS, hw]
  unfold VSuperior at hs
  rw [e, e] at hs
  exact h.2 l' hl' hs

theorem veiledProtects_of_suffering_zero {l : C.Law} (h : ∀ s b, C.suffering l s b = 0) : VeiledProtects C l :=
  veiledProtects_of_le fun l' _ s b => by rw [h s b]; exact C.suffering_nonneg l' s b

theorem equalRights_of_holds {l : C.Law} (h : ∀ b r, C.holds l b r) (alike : W.Being → W.Being → Prop) :
    EqualRightsAmong C alike l :=
  fun r b b' _ _ _ => iff_of_true (h b r) (h b' r)

theorem floor_iff_of_min {l : C.Law} {m : ℝ} (hle : ∀ s b, m ≤ C.welfare l s b) (s₀ : C.State) (b₀ : W.Being)
    (he : C.welfare l s₀ b₀ = m) (t : ℝ) : Floor C t l ↔ t ≤ m :=
  ⟨fun h => he ▸ h s₀ b₀, fun h s b => h.trans (hle s b)⟩

theorem filterOr_eq_self {S : Set C.Law} {P : C.Law → Prop} (h : ∀ a ∈ S, ∀ b ∈ S, (P a ↔ P b)) :
    filterOr C S P = S := by
  ext l
  refine ⟨fun hl => hl.1, fun hl => ⟨hl, ?_⟩⟩
  by_cases hp : P l
  · exact Or.inl hp
  · exact Or.inr fun l' hl' hp' => hp ((h l hl l' hl').2 hp')

theorem pair_iff {a b : C.Law} {P : C.Law → Prop} (h : P a ↔ P b) :
    ∀ x ∈ ({a, b} : Set C.Law), ∀ y ∈ ({a, b} : Set C.Law), (P x ↔ P y) := by
  rintro x (rfl | hx) y (rfl | hy)
  · exact Iff.rfl
  · rw [Set.mem_singleton_iff] at hy; subst hy; exact h
  · rw [Set.mem_singleton_iff] at hx; subst hx; exact h.symm
  · rw [Set.mem_singleton_iff] at hx hy; subst hx; subst hy; exact Iff.rfl

structure Plain (C : Contract W) : Prop where
  free : ∀ l b x, C.free l b x
  holds : ∀ l b r, C.holds l b r
  checks : ∀ l l', C.checks l = C.checks l'
  needs : ∀ l l', C.needs l = C.needs l'

namespace Plain

variable (hP : Plain C)
include hP

theorem wfs (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) :
    WeighedFreedomStrict C compt lift l :=
  weighedFreedomStrict_of_free fun b x => hP.free l b x

theorem rights (l : C.Law) : EqualRightsAmong C (AlikeV C) l :=
  equalRights_of_holds (hP.holds l) _

theorem checkedC_iff (holder : C.Office → W.Being) (K : Control C) {l l' : C.Law} (hl : C.Justified l)
    (hl' : C.Justified l') : CheckedC C holder K l ↔ CheckedC C holder K l' := by
  have key : ∀ {a b : C.Law}, C.Justified b → CheckedC C holder K a → CheckedC C holder K b := by
    intro a b hb h
    obtain ⟨n3, n4⟩ := Justified.not_too_concentratedC (K := K) hb
    refine ⟨fun o => ?_, fun x hx => ?_, n3, n4⟩
    · rw [← hP.checks a b]; exact h.1 o
    · rw [← hP.needs a b]; exact h.2.1 x hx
  exact ⟨key hl', key hl⟩

theorem stepRights_pair (I : Institutions C) {a b : C.Law} (hJ : {k | C.Justified k} = {a, b})
    (h0 : VeiledProtects C a ↔ VeiledProtects C b) : stepRights C I {k | C.Justified k} = {a, b} := by
  have ja : C.Justified a := by rw [Set.ext_iff] at hJ; exact (hJ a).2 (Or.inl rfl)
  have jb : C.Justified b := by rw [Set.ext_iff] at hJ; exact (hJ b).2 (Or.inr rfl)
  unfold stepRights stepChecks stepFreedom stepSuffering
  rw [hJ, filterOr_eq_self (pair_iff h0),
    filterOr_eq_self (pair_iff (iff_of_true (hP.wfs _ _ a) (hP.wfs _ _ b))),
    filterOr_eq_self (pair_iff (hP.checkedC_iff I.holder I.toControl ja jb)),
    filterOr_eq_self (P := fun l => EqualRightsAmong C (AlikeV C) l) (pair_iff (iff_of_true (hP.rights a) (hP.rights b)))]

theorem cascade_pair_tie (I : Institutions C) (t : ℝ) {a b : C.Law} (hJ : {k | C.Justified k} = {a, b})
    (h0 : VeiledProtects C a ↔ VeiledProtects C b) (h4 : Floor C t a ↔ Floor C t b) : C.Cascade I t = {a, b} := by
  have ja : C.Justified a := by rw [Set.ext_iff] at hJ; exact (hJ a).2 (Or.inl rfl)
  have jb : C.Justified b := by rw [Set.ext_iff] at hJ; exact (hJ b).2 (Or.inr rfl)
  exact SettledFamilies.tie_pair hJ h0 (iff_of_true (hP.wfs _ _ a) (hP.wfs _ _ b))
    (hP.checkedC_iff I.holder I.toControl ja jb) (iff_of_true (hP.rights a) (hP.rights b)) h4

theorem cascade_pair_floor (I : Institutions C) (t : ℝ) {a b : C.Law} (hJ : {k | C.Justified k} = {a, b})
    (h0 : VeiledProtects C a ↔ VeiledProtects C b) (ha : Floor C t a) (hb : ¬ Floor C t b) :
    C.Cascade I t = {a} :=
  SettledFamilies.floor_settles (hP.stepRights_pair I hJ h0) ha hb

theorem cascade_pair_band (I : Institutions C) {a b : C.Law} (hJ : {k | C.Justified k} = {a, b})
    (h0 : VeiledProtects C a ↔ VeiledProtects C b) {ma mb : ℝ} (hfa : ∀ t, Floor C t a ↔ t ≤ ma)
    (hfb : ∀ t, Floor C t b ↔ t ≤ mb) (hlt : ma < mb) :
    (∀ t, t ≤ ma → C.Cascade I t = {a, b}) ∧ (∀ t, mb < t → C.Cascade I t = {a, b}) ∧
      (∀ t, ma < t → t ≤ mb → C.Cascade I t = {b}) := by
  refine ⟨fun t ht => hP.cascade_pair_tie I t hJ h0 ?_, fun t ht => hP.cascade_pair_tie I t hJ h0 ?_,
    fun t h1 h2 => ?_⟩
  · rw [hfa, hfb]; exact iff_of_true ht (by linarith)
  · rw [hfa, hfb]; exact iff_of_false (by linarith) (by linarith)
  · have hJ' : {k | C.Justified k} = {b, a} := by rw [hJ, Set.pair_comm]
    exact hP.cascade_pair_floor I t hJ' h0.symm ((hfb t).2 h2) fun h => absurd ((hfa t).1 h) (by linarith)

theorem cascade_pair_same (I : Institutions C) (t : ℝ) {a b : C.Law} (hJ : {k | C.Justified k} = {a, b})
    (h0 : VeiledProtects C a ↔ VeiledProtects C b) {m : ℝ} (hfa : ∀ t, Floor C t a ↔ t ≤ m)
    (hfb : ∀ t, Floor C t b ↔ t ≤ m) : C.Cascade I t = {a, b} :=
  hP.cascade_pair_tie I t hJ h0 (by rw [hfa, hfb])

theorem tests_iff (I : Institutions C) (t : ℝ) {a b : C.Law} (ja : C.Justified a) (jb : C.Justified b)
    (h0 : VeiledProtects C a ↔ VeiledProtects C b) (h4 : Floor C t a ↔ Floor C t b) :
    ∀ P ∈ TieBreaks.tests C I t, (P a ↔ P b) := by
  intro P hP
  simp only [TieBreaks.tests, List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact iff_of_true (hP.wfs _ _ a) (hP.wfs _ _ b)
  · exact iff_of_true (justified_checkedWorth ja) (justified_checkedWorth jb)
  · exact iff_of_true (equalRights_of_holds (hP.holds a) _) (equalRights_of_holds (hP.holds b) _)
  · exact h4

theorem undom_pair_tie (I : Institutions C) (t : ℝ) {a b : C.Law} (ja : C.Justified a) (jb : C.Justified b)
    (h0 : VeiledProtects C a ↔ VeiledProtects C b) (h4 : Floor C t a ↔ Floor C t b) :
    undom (TieBreaks.tests C I t) {a, b} = {a, b} :=
  TieBreaks.tied_row I t (hP.tests_iff I t ja jb h0 h4)

theorem undom_pair_floor (I : Institutions C) (t : ℝ) {a b : C.Law} (ja : C.Justified a) (jb : C.Justified b)
    (h0 : VeiledProtects C a ↔ VeiledProtects C b) (ha : ¬ Floor C t a) (hb : Floor C t b) :
    undom (TieBreaks.tests C I t) {a, b} = {b} := by
  have same : ∀ P ∈ TieBreaks.tests C I t, P ≠ Floor C t → (P a ↔ P b) := by
    intro P hP hne
    simp only [TieBreaks.tests, List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact iff_of_true (hP.wfs _ _ a) (hP.wfs _ _ b)
    · exact iff_of_true (justified_checkedWorth ja) (justified_checkedWorth jb)
    · exact iff_of_true (equalRights_of_holds (hP.holds a) _) (equalRights_of_holds (hP.holds b) _)
    · exact absurd rfl hne
  have hmem : Floor C t ∈ TieBreaks.tests C I t := by simp [TieBreaks.tests]
  have dom : Dom (TieBreaks.tests C I t) a b := by
    refine ⟨fun P hP hPa => ?_, Floor C t, hmem, hb, ha⟩
    by_cases e : P = Floor C t
    · subst e; exact hb
    · exact (same P hP e).1 hPa
  have ndom : ¬ Dom (TieBreaks.tests C I t) b a := fun ⟨h, _⟩ => ha (h _ hmem hb)
  ext l
  simp only [undom, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨rfl | rfl, hnd⟩
    · exact absurd dom (hnd _ (Or.inr rfl))
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, ?_⟩
    rintro c (rfl | rfl)
    · exact ndom
    · rintro ⟨-, P, -, hP, hn⟩; exact hn hP

end Plain

end Lex.CascadePlain
