import Lex.Step1Veiled

namespace Lex
namespace Step1Goods

open Contract Filter Finset

section Decides

variable {W : World} {C : Contract W}

def VeiledProtectsIn (C : Contract W) (F : Set C.Law) (l : C.Law) : Prop :=
  ∀ l' ∈ F, VSuperior C l' l → ConsentExcused C l l'

theorem veiledProtects_iff_in {l : C.Law} : VeiledProtects C l ↔ VeiledProtectsIn C C.feasible l := Iff.rfl

theorem veiledProtectsIn_anti {F F' : Set C.Law} (hFF : F ⊆ F') {l : C.Law} (h : VeiledProtectsIn C F' l) :
    VeiledProtectsIn C F l :=
  fun l' hl' hs => h l' (hFF hl') hs

theorem exists_witness_of_not_in {F : Set C.Law} {l : C.Law} (h : ¬ VeiledProtectsIn C F l) :
    ∃ l' ∈ F, VSuperior C l' l := by
  by_contra hc
  push_neg at hc
  exact h fun l' hl' hs => (hc l' hl' hs).elim

theorem not_veiledProtects_iff {l : C.Law} :
    ¬ VeiledProtects C l ↔ ∃ l' ∈ C.feasible, VSuperior C l' l ∧
      ∃ s b, C.suffering l' s b < C.suffering l s b ∧ ¬ C.consents l s b := by
  constructor
  · intro h
    unfold VeiledProtects ConsentExcused at h
    push_neg at h
    obtain ⟨l', hl', hs, s, b, hlt, hc⟩ := h
    exact ⟨l', hl', hs, s, b, hlt, hc⟩
  · rintro ⟨l', hl', hs, s, b, hlt, hc⟩
    exact not_veiledProtects hl' hs hlt hc

theorem veiledProtects_of_superior_infeasible {l : C.Law} (h : ∀ l', VSuperior C l' l → l' ∉ C.feasible) :
    VeiledProtects C l :=
  veiledProtects_of_not fun l' hl' hs => h l' hs hl'

theorem witness_costs_goods (g : C.Law → C.State → W.Being → ℝ) {l : C.Law}
    (hcost : ∀ l' ∈ C.feasible, (∃ s b, C.suffering l' s b < C.suffering l s b) → ∃ s b, g l' s b < g l s b)
    (h : ¬ VeiledProtects C l) :
    ∃ l' ∈ C.feasible, VSuperior C l' l ∧ ∃ s b, g l' s b < g l s b := by
  obtain ⟨l', hl', hs, s, b, hlt, -⟩ := not_veiledProtects_iff.1 h
  exact ⟨l', hl', hs, hcost l' hl' ⟨s, b, hlt⟩⟩

theorem step1_against_justified {l : C.Law} (hJ : C.Justified l) (h : ¬ VeiledProtects C l) :
    ∃ l' ∈ C.feasible, VSuperior C l' l ∧ ¬ C.Superior l' l := by
  obtain ⟨l', hl', hs, -⟩ := not_veiledProtects_iff.1 h
  exact ⟨l', hl', hs, hJ.2 l' hl'⟩

theorem veiledProtects_iff_zero_of_free {l₀ l : C.Law} (h₀ : l₀ ∈ C.feasible) (hz : ∀ s b, C.suffering l₀ s b = 0)
    (hnc : ∀ s b, ¬ C.consents l s b) : VeiledProtects C l ↔ ∀ s b, C.suffering l s b = 0 := by
  refine ⟨fun h => ?_, veiledProtects_of_zero⟩
  by_contra hne
  push_neg at hne
  obtain ⟨s, b, hsb⟩ := hne
  have hpos : 0 < C.suffering l s b := lt_of_le_of_ne (C.suffering_nonneg l s b) (Ne.symm hsb)
  exact not_veiledProtects_of_lt h₀ (fun s' b' => by rw [hz]; exact C.suffering_nonneg l s' b')
    (by rw [hz]; exact hpos) (hnc s b) h

theorem cascadeSuffering_of_free_justified {l₀ : C.Law} (hJ : C.Justified l₀) (hz : ∀ s b, C.suffering l₀ s b = 0)
    (hnc : ∀ l s b, ¬ C.consents l s b) (l : C.Law) :
    l ∈ cascadeSuffering C ↔ C.Justified l ∧ ∀ s b, C.suffering l s b = 0 := by
  have hv : ∀ k, VeiledProtects C k ↔ ∀ s b, C.suffering k s b = 0 :=
    fun k => veiledProtects_iff_zero_of_free hJ.1 hz (hnc k)
  show l ∈ filterOr C {l | C.Justified l} (VeiledProtects C) ↔ _
  constructor
  · rintro ⟨hl, hp | hall⟩
    · exact ⟨hl, (hv l).1 hp⟩
    · exact absurd ((hv l₀).2 hz) (hall l₀ hJ)
  · rintro ⟨hl, h0⟩
    exact ⟨hl, Or.inl ((hv l).2 h0)⟩

theorem cascadeSuffering_idle_of_free_unjustified {l₀ : C.Law} (h₀ : l₀ ∈ C.feasible)
    (hz : ∀ s b, C.suffering l₀ s b = 0) (hnc : ∀ l s b, ¬ C.consents l s b)
    (hJ : ∀ l, C.Justified l → ∃ s b, C.suffering l s b ≠ 0) :
    cascadeSuffering C = {l | C.Justified l} := by
  ext l
  constructor
  · exact fun h => h.1
  · intro hl
    refine ⟨hl, Or.inr fun k hk hp => ?_⟩
    obtain ⟨s, b, hsb⟩ := hJ k hk
    exact hsb (((veiledProtects_iff_zero_of_free h₀ hz (hnc k)).1 hp) s b)

theorem not_vSuperior_of_chooser {l l' : C.Law} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : ∀ᶠ T in atTop, valueP C T φ (negS C l') < valueP C T φ (negS C l)) : ¬ VSuperior C l' l := by
  rintro ⟨hp, -⟩
  obtain ⟨T, h1, h2⟩ := ((hp.apply φ hφ).and h).exists
  linarith

theorem vSuperior_congr_left {l₁ l₂ k : C.Law} (h : ∀ s b, C.suffering l₁ s b = C.suffering l₂ s b) :
    VSuperior C l₁ k ↔ VSuperior C l₂ k := by
  have e : negS C l₁ = negS C l₂ := funext fun s => funext fun b => by simp only [negS, h s b]
  unfold VSuperior
  rw [e]

theorem vSuperior_congr_right {l₁ l₂ k : C.Law} (h : ∀ s b, C.suffering l₁ s b = C.suffering l₂ s b) :
    VSuperior C k l₁ ↔ VSuperior C k l₂ := by
  have e : negS C l₁ = negS C l₂ := funext fun s => funext fun b => by simp only [negS, h s b]
  unfold VSuperior
  rw [e]

theorem veiledProtects_congr {l₁ l₂ : C.Law} (h : ∀ s b, C.suffering l₁ s b = C.suffering l₂ s b)
    (hc : ∀ s b, C.consents l₁ s b ↔ C.consents l₂ s b) : VeiledProtects C l₁ ↔ VeiledProtects C l₂ := by
  constructor
  · intro h1 l' hl' hs s b hlt
    rw [← hc]
    exact h1 l' hl' ((vSuperior_congr_right h).2 hs) s b (by rw [h]; exact hlt)
  · intro h2 l' hl' hs s b hlt
    rw [hc]
    exact h2 l' hl' ((vSuperior_congr_right h).1 hs) s b (by rw [← h]; exact hlt)

end Decides

section Deprivation

variable {W : World} {C : Contract W}

structure Deprivation (C : Contract W) (g d : C.Law → C.State → W.Being → ℝ) (σ : ℝ → ℝ) (θ : ℝ) : Prop where
  split : ∀ l s b, C.suffering l s b = d l s b + σ (g l s b)
  anti : Antitone σ
  zero : ∀ w, θ ≤ w → σ w = 0

variable {g d : C.Law → C.State → W.Being → ℝ} {σ : ℝ → ℝ} {θ : ℝ}

theorem Deprivation.nonneg (hD : Deprivation C g d σ θ) (w : ℝ) : 0 ≤ σ w := by
  rw [← hD.zero (max w θ) (le_max_right w θ)]
  exact hD.anti (le_max_left w θ)

theorem Deprivation.suffering_eq_of_above (hD : Deprivation C g d σ θ) {l₁ l₂ : C.Law}
    (hd : ∀ s b, d l₁ s b = d l₂ s b)
    (hg : ∀ s b, g l₁ s b = g l₂ s b ∨ (θ ≤ g l₁ s b ∧ θ ≤ g l₂ s b)) :
    ∀ s b, C.suffering l₁ s b = C.suffering l₂ s b := by
  intro s b
  rw [hD.split, hD.split, hd s b]
  rcases hg s b with h | ⟨h1, h2⟩
  · rw [h]
  · rw [hD.zero _ h1, hD.zero _ h2]

theorem Deprivation.suffering_le_of_goods (hD : Deprivation C g d σ θ) {l₁ l₂ : C.Law}
    (hd : ∀ s b, d l₁ s b = d l₂ s b) (hg : ∀ s b, g l₂ s b ≤ g l₁ s b) :
    ∀ s b, C.suffering l₁ s b ≤ C.suffering l₂ s b := by
  intro s b
  rw [hD.split, hD.split, hd s b]
  linarith [hD.anti (hg s b)]

theorem Deprivation.suffering_le (hD : Deprivation C g d σ θ) {l l' : C.Law}
    (hd : ∀ s b, d l' s b ≤ d l s b) (hsafe : ∀ s b, g l' s b < g l s b → θ ≤ g l' s b) :
    ∀ s b, C.suffering l' s b ≤ C.suffering l s b := by
  intro s b
  rw [hD.split, hD.split]
  rcases lt_or_ge (g l' s b) (g l s b) with h | h
  · rw [hD.zero _ (hsafe s b h)]
    linarith [hd s b, hD.nonneg (g l s b)]
  · linarith [hd s b, hD.anti h]

theorem Deprivation.goods_ignored_only_above_floor (hD : Deprivation C g d σ θ) {l l₁ : C.Law}
    (hd : ∀ s b, d l₁ s b = d l s b)
    (hg : ∀ s b, g l₁ s b = g l s b ∨ (θ ≤ g l₁ s b ∧ θ ≤ g l s b))
    (hc : ∀ s b, C.consents l₁ s b ↔ C.consents l s b) :
    (VeiledProtects C l₁ ↔ VeiledProtects C l) ∧ ∀ l', (VSuperior C l' l₁ ↔ VSuperior C l' l) :=
  ⟨veiledProtects_congr (hD.suffering_eq_of_above hd hg) hc,
    fun _ => vSuperior_congr_right (hD.suffering_eq_of_above hd hg)⟩

end Deprivation

section Full

variable {W : World} {C : Contract W}

def FullProtects (C : Contract W) (l : C.Law) : Prop := ∀ l' ∈ C.feasible, ¬ C.Superior l' l

theorem justified_iff_fullProtects {l : C.Law} : C.Justified l ↔ l ∈ C.feasible ∧ FullProtects C l := Iff.rfl

theorem full_step_idle : filterOr C {l | C.Justified l} (FullProtects C) = {l | C.Justified l} :=
  StepOrder.filterOr_idle fun _ hl => hl.2

end Full

section Band

noncomputable abbrev bandSpec (m c G : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c) (hG : 0 ≤ G) : Suffering.Spec Unit where
  kind _ := .human
  Law := Bool
  goods l s _ := if l then 0 else if s = 0 then 0 else G
  suffering l s _ := if l then m else if s = 0 then c else 0
  animalChance := 1 / 2
  cap := G
  goods_nonneg l s _ := by split_ifs <;> first | exact le_rfl | exact hG
  suffering_nonneg l s _ := by split_ifs <;> first | exact le_rfl | exact hm | exact hc
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l s := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    split_ifs <;> first | exact le_rfl | exact hG

variable {m c G : ℝ} {hm : 0 ≤ m} {hc : 0 ≤ c} {hG : 0 ≤ G}

theorem band_sval_true (φ : ℝ → ℝ) : Suffering.sval (bandSpec m c G hm hc hG) φ true = 2 * φ (-m) := by
  simp [Suffering.sval]

theorem band_sval_false (φ : ℝ → ℝ) : Suffering.sval (bandSpec m c G hm hc hG) φ false = φ (-c) + φ 0 := by
  simp [Suffering.sval, Fin.sum_univ_two]

theorem band_veiled_iff (l : Bool) :
    VeiledProtects (Suffering.contract (bandSpec m c G hm hc hG)) l ↔
      ¬ VSuperior (Suffering.contract (bandSpec m c G hm hc hG)) (!l) l := by
  rw [veiledProtects_iff_of_noConsent fun s b h => ((Suffering.consents_iff (bandSpec m c G hm hc hG) l s b).1 h)]
  constructor
  · intro h
    exact h (!l) (Set.mem_univ _)
  · intro h l' _
    cases l <;> cases l'
    · exact vSuperior_irrefl _
    · exact h
    · exact h
    · exact vSuperior_irrefl _

theorem band_reg_superior (hcm : c ≤ m) (hm0 : 0 < m) :
    VSuperior (Suffering.contract (bandSpec m c G hm hc hG)) false true := by
  rw [Suffering.vSuperior_iff_sval]; simp only [band_sval_true, band_sval_false]
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · have h1 : φ (-m) ≤ φ (-c) := hφ.1 (by linarith)
    have h2 : φ (-m) ≤ φ 0 := hφ.1 (by linarith)
    linarith
  · simp only [id]
    linarith

theorem band_market_superior (h2 : 2 * m ≤ c) (hmc : m < c) :
    VSuperior (Suffering.contract (bandSpec m c G hm hc hG)) true false := by
  rw [Suffering.vSuperior_iff_sval]; simp only [band_sval_true, band_sval_false]
  refine ⟨fun φ hφ => ?_, fun x => min x (-m), chooser_min (-m), ?_⟩
  · have h := Step1Veiled.two_point_le hφ (x := c) (y := m) (α := 1) (β := 2) (c := 0) hm hmc.le (by linarith)
      (by norm_num) (by linarith)
    simp only [zero_sub, one_mul] at h
    linarith
  · have e1 : min (-c) (-m) = -c := min_eq_left (by linarith)
    have e2 : min (0 : ℝ) (-m) = -m := min_eq_right (by linarith)
    have e3 : min (-m) (-m) = -m := min_self _
    show min (-c) (-m) + min 0 (-m) < 2 * min (-m) (-m)
    rw [e1, e2, e3]
    linarith

theorem band_neither (h1 : m < c) (h2 : c < 2 * m) :
    ¬ VSuperior (Suffering.contract (bandSpec m c G hm hc hG)) true false ∧
      ¬ VSuperior (Suffering.contract (bandSpec m c G hm hc hG)) false true := by
  constructor
  · rw [Suffering.vSuperior_iff_sval]; simp only [band_sval_true, band_sval_false]
    rintro ⟨h, -⟩
    have := h id chooser_id
    simp only [id] at this
    linarith
  · rw [Suffering.vSuperior_iff_sval]; simp only [band_sval_true, band_sval_false]
    rintro ⟨h, -⟩
    have := h (fun x => min x (-m)) (chooser_min (-m))
    have e1 : min (-c) (-m) = -c := min_eq_left (by linarith)
    have e2 : min (0 : ℝ) (-m) = -m := min_eq_right (by linarith)
    have e3 : min (-m) (-m) = -m := min_self _
    simp only [e1, e2, e3] at this
    linarith

theorem band_kept (hcm : c ≤ m) (hm0 : 0 < m) :
    VeiledProtects (Suffering.contract (bandSpec m c G hm hc hG)) false ∧
      ¬ VeiledProtects (Suffering.contract (bandSpec m c G hm hc hG)) true := by
  refine ⟨(band_veiled_iff false).2 fun h => vSuperior_asymm h (band_reg_superior hcm hm0), ?_⟩
  rw [band_veiled_iff true]
  exact fun h => h (band_reg_superior hcm hm0)

theorem band_split (h1 : m < c) (h2 : c < 2 * m) :
    VeiledProtects (Suffering.contract (bandSpec m c G hm hc hG)) false ∧
      VeiledProtects (Suffering.contract (bandSpec m c G hm hc hG)) true :=
  ⟨(band_veiled_iff false).2 (band_neither h1 h2).1, (band_veiled_iff true).2 (band_neither h1 h2).2⟩

theorem band_fails (h2 : 2 * m ≤ c) (hmc : m < c) :
    VeiledProtects (Suffering.contract (bandSpec m c G hm hc hG)) true ∧
      ¬ VeiledProtects (Suffering.contract (bandSpec m c G hm hc hG)) false := by
  refine ⟨(band_veiled_iff true).2 fun h => vSuperior_asymm h (band_market_superior h2 hmc), ?_⟩
  rw [band_veiled_iff false]
  exact fun h => h (band_market_superior h2 hmc)

theorem band_codex (hc0 : 0 < c) :
    VeiledProtects (Suffering.contract (bandSpec 0 c G le_rfl hc hG)) true ∧
      ¬ VeiledProtects (Suffering.contract (bandSpec 0 c G le_rfl hc hG)) false :=
  band_fails (by linarith) hc0

theorem band_economic :
    VeiledProtects (Suffering.contract (bandSpec 0 0 G le_rfl le_rfl hG)) false ∧
      VeiledProtects (Suffering.contract (bandSpec 0 0 G le_rfl le_rfl hG)) true := by
  have h0 : ∀ l s b, (Suffering.contract (bandSpec 0 0 G le_rfl le_rfl hG)).suffering l s b = 0 := by
    intro l s b
    cases b with
    | inl i => rfl
    | inr x =>
      show (if l then (0 : ℝ) else if s = 0 then 0 else 0) = 0
      split_ifs <;> rfl
  exact ⟨veiledProtects_of_zero (h0 false), veiledProtects_of_zero (h0 true)⟩

end Band

section Vet

noncomputable abbrev vetSpec (α t u : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) (hu : 0 ≤ u) : Suffering.Spec Unit where
  kind _ := .animal
  Law := Bool
  goods l _ _ := if l then 0 else 1
  suffering l _ _ := if l then u else t
  animalChance := α
  cap := 1
  goods_nonneg l _ _ := by split_ifs <;> norm_num
  suffering_nonneg l _ _ := by split_ifs <;> assumption
  animalChance_pos := hα0
  animalChance_lt := hα1
  budget l s := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    split_ifs <;> norm_num

variable {α t u : ℝ} {hα0 : 0 < α} {hα1 : α < 1} {ht : 0 ≤ t} {hu : 0 ≤ u}

theorem vet_sval (φ : ℝ → ℝ) (l : Bool) :
    Suffering.sval (vetSpec α t u hα0 hα1 ht hu) φ l = 2 * α * φ (-(if l then u else t)) := by
  simp [Suffering.sval]
  ring

theorem vet_vSuperior_iff (l l' : Bool) :
    VSuperior (Suffering.contract (vetSpec α t u hα0 hα1 ht hu)) l l' ↔
      (if l then u else t) < (if l' then u else t) := by
  rw [Suffering.vSuperior_iff_sval]; simp only [vet_sval]
  have hα : 0 < 2 * α := by linarith
  constructor
  · rintro ⟨-, φ, hφ, h⟩
    by_contra hc
    push_neg at hc
    have := hφ.1 (neg_le_neg hc)
    nlinarith
  · intro h
    refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · have := hφ.1 (neg_le_neg h.le)
      nlinarith
    · simp only [id]
      nlinarith

theorem vet_verdict :
    (VeiledProtects (Suffering.contract (vetSpec α t u hα0 hα1 ht hu)) false ↔ t ≤ u) ∧
      (VeiledProtects (Suffering.contract (vetSpec α t u hα0 hα1 ht hu)) true ↔ u ≤ t) := by
  constructor
  · rw [veiledProtects_iff_of_noConsent fun s b h => ((Suffering.consents_iff (vetSpec α t u hα0 hα1 ht hu) false s b).1 h)]
    constructor
    · intro h
      have := h true (Set.mem_univ _)
      rw [vet_vSuperior_iff] at this
      simpa using this
    · intro h l' _
      rw [vet_vSuperior_iff]
      cases l' <;> simp [h]
  · rw [veiledProtects_iff_of_noConsent fun s b h => ((Suffering.consents_iff (vetSpec α t u hα0 hα1 ht hu) true s b).1 h)]
    constructor
    · intro h
      have := h false (Set.mem_univ _)
      rw [vet_vSuperior_iff] at this
      simpa using this
    · intro h l' _
      rw [vet_vSuperior_iff]
      cases l' <;> simp [h]

end Vet

section Excuse

variable {W : World} {C : Contract W}

def ExcusedOr (C : Contract W) (l l' : C.Law) : Prop := ConsentExcused C l l' ∨ C.Prefers l l'

def ProtectsOr (C : Contract W) (l : C.Law) : Prop := ∀ l' ∈ C.feasible, VSuperior C l' l → ExcusedOr C l l'

theorem protectsOr_of_veiled {l : C.Law} (h : VeiledProtects C l) : ProtectsOr C l :=
  fun l' hl' hs => Or.inl (h l' hl' hs)

theorem protectsOr_iff_veiled_of_strict {l : C.Law}
    (h : ∀ l' ∈ C.feasible, VSuperior C l' l → ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, C.value T φ l < C.value T φ l') :
    ProtectsOr C l ↔ VeiledProtects C l := by
  refine ⟨fun hp l' hl' hs => ?_, protectsOr_of_veiled⟩
  rcases hp l' hl' hs with hc | hpr
  · exact hc
  · obtain ⟨φ, hφ, hlt⟩ := h l' hl' hs
    obtain ⟨T, h1, h2⟩ := ((hpr.apply φ hφ).and hlt).exists
    exact absurd h1 (not_le.2 h2)

theorem excuse_vs_justified {l l' : C.Law} (hJ : C.Justified l') (hl : l ∈ C.feasible) (hpr : C.Prefers l l')
    {φ : ℝ → ℝ} (hφ : Chooser φ) : ¬ ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l :=
  fun hlt => hJ.2 l hl ⟨hpr, φ, hφ, hlt⟩

theorem witness_unjustified_of_strict {l l' : C.Law} (hl : l ∈ C.feasible) (hpr : C.Prefers l l') {φ : ℝ → ℝ}
    (hφ : Chooser φ) (hlt : ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l) : ¬ C.Justified l' :=
  fun hJ => excuse_vs_justified hJ hl hpr hφ hlt

theorem excused_of_superior {l l' : C.Law} (h : C.Superior l l') : ExcusedOr C l l' := Or.inr h.1

end Excuse

end Step1Goods
end Lex
