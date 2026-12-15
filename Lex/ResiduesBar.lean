import Lex.EvidenceBreakpoint
import Lex.AdmittedPriors
import Lex.UniformHorizon

open Finset Filter

namespace Lex
namespace ResiduesBar

open ModelCertify Admission EvidenceBreakpoint

section Bar

variable {Θ : Type*}

theorem holds_iff_ratio {L : Θ → ℝ} {M : ℝ} (hM : 0 < M) {θh : Θ} (hθh : L θh = M)
    {a b : Θ → (ℝ → ℝ) → ℝ} (hstr : ∃ φ, Chooser φ ∧ b θh φ < a θh φ) {α : ℝ} (hα : α ≤ 1) :
    Admission.Beats (Adm L M α) a b ↔ ∀ θ ∈ Against a b, L θ / M < α :=
  beats_adm_iff hM hθh hstr hα

theorem beats_on_range_iff {L : Θ → ℝ} {M : ℝ} (hM : 0 ≤ M) {θh : Θ} (hθh : L θh = M)
    {a b : Θ → (ℝ → ℝ) → ℝ} (hstr : ∃ φ, Chooser φ ∧ b θh φ < a θh φ) {α₁ α₂ : ℝ} (h12 : α₁ ≤ α₂)
    (h2 : α₂ ≤ 1) :
    (∀ α ∈ Set.Icc α₁ α₂, Admission.Beats (Adm L M α) a b) ↔ Admission.Beats (Adm L M α₁) a b := by
  refine ⟨fun h => h α₁ ⟨le_rfl, h12⟩, fun h α hα => ?_⟩
  exact beats_level_mono hM hθh hstr hα.1 (hα.2.trans h2) h

theorem bar_decides_iff {L : Θ → ℝ} {M : ℝ} (hM : 0 < M) {θh : Θ} (hθh : L θh = M)
    {a b : Θ → (ℝ → ℝ) → ℝ} (hstr : ∃ φ, Chooser φ ∧ b θh φ < a θh φ) {α₁ α₂ : ℝ} (h12 : α₁ ≤ α₂)
    (h2 : α₂ ≤ 1) :
    (∀ α ∈ Set.Icc α₁ α₂, ∀ α' ∈ Set.Icc α₁ α₂,
        (Admission.Beats (Adm L M α) a b ↔ Admission.Beats (Adm L M α') a b)) ↔
      ((∀ θ ∈ Against a b, L θ / M < α₁) ∨ ∃ θ ∈ Against a b, α₂ ≤ L θ / M) := by
  have hiff : ∀ α, α ≤ 1 → (Admission.Beats (Adm L M α) a b ↔ ∀ θ ∈ Against a b, L θ / M < α) :=
    fun α hα => beats_adm_iff hM hθh hstr hα
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    obtain ⟨⟨θ₁, hθ₁, h₁⟩, h₂⟩ := hc
    have hb2 : Admission.Beats (Adm L M α₂) a b := (hiff α₂ h2).2 h₂
    have hb1 := (h α₁ ⟨le_rfl, h12⟩ α₂ ⟨h12, le_rfl⟩).2 hb2
    have := (hiff α₁ (h12.trans h2)).1 hb1 θ₁ hθ₁
    linarith
  · rintro (h | ⟨θ₀, hθ₀, h₀⟩) α hα α' hα'
    · have hall : ∀ β ∈ Set.Icc α₁ α₂, Admission.Beats (Adm L M β) a b := fun β hβ =>
        (hiff β (hβ.2.trans h2)).2 fun θ hθ => lt_of_lt_of_le (h θ hθ) hβ.1
      exact ⟨fun _ => hall α' hα', fun _ => hall α hα⟩
    · have hnone : ∀ β ∈ Set.Icc α₁ α₂, ¬ Admission.Beats (Adm L M β) a b := fun β hβ hb => by
        have := (hiff β (hβ.2.trans h2)).1 hb θ₀ hθ₀
        linarith [hβ.2]
      exact ⟨fun hb => absurd hb (hnone α hα), fun hb => absurd hb (hnone α' hα')⟩

theorem adm_subset_pos {L : Θ → ℝ} {M α : ℝ} (hM : 0 < M) (hα : 0 < α) :
    Adm L M α ⊆ {θ | 0 < L θ} :=
  fun _ hθ => lt_of_lt_of_le (mul_pos hα hM) hθ

theorem weakOn_pos_iff_forall_level {L : Θ → ℝ} {M : ℝ} (hM : 0 < M) {a b : Θ → (ℝ → ℝ) → ℝ} :
    WeakOn {θ | 0 < L θ} a b ↔ ∀ α, 0 < α → WeakOn (Adm L M α) a b := by
  constructor
  · intro h α hα
    exact h.mono (adm_subset_pos hM hα)
  · intro h θ hθ φ hφ
    refine h (L θ / M) (div_pos hθ hM) θ ?_ φ hφ
    show L θ / M * M ≤ L θ
    rw [div_mul_cancel₀ _ hM.ne']

theorem posterior_nonneg_iff [DecidableEq Θ] (A : Finset Θ) {L : Θ → ℝ} (hL : ∀ θ, 0 ≤ L θ) (d : Θ → ℝ) :
    (∀ π : Θ → ℝ, (∀ θ ∈ A, 0 < π θ) → 0 ≤ ∑ θ ∈ A, π θ * L θ * d θ) ↔ ∀ θ ∈ A, 0 < L θ → 0 ≤ d θ := by
  have key := AdmittedPriors.mix_nonneg_iff A (fun θ => L θ * d θ)
  have hre : ∀ π : Θ → ℝ, ∑ θ ∈ A, π θ * L θ * d θ = ∑ θ ∈ A, π θ * (L θ * d θ) :=
    fun π => sum_congr rfl fun θ _ => by ring
  constructor
  · intro h θ hθ hLθ
    have h1 : 0 ≤ L θ * d θ := key.1 (fun π hπ => by rw [← hre]; exact h π hπ) θ hθ
    exact (mul_nonneg_iff_of_pos_left hLθ).1 h1
  · intro h π hπ
    rw [hre]
    refine key.2 (fun θ hθ => ?_) π hπ
    rcases (hL θ).lt_or_eq with hpos | hzero
    · exact mul_nonneg hpos.le (h θ hθ hpos)
    · rw [← hzero, zero_mul]

theorem posterior_weak_iff [DecidableEq Θ] (A : Finset Θ) {L : Θ → ℝ} (hL : ∀ θ, 0 ≤ L θ)
    (a b : Θ → (ℝ → ℝ) → ℝ) :
    (∀ π : Θ → ℝ, (∀ θ ∈ A, 0 < π θ) → ∀ φ, Chooser φ →
        ∑ θ ∈ A, π θ * L θ * b θ φ ≤ ∑ θ ∈ A, π θ * L θ * a θ φ) ↔
      WeakOn {θ | θ ∈ A ∧ 0 < L θ} a b := by
  constructor
  · rintro h θ ⟨hθA, hθ⟩ φ hφ
    have := (posterior_nonneg_iff A hL (fun θ => a θ φ - b θ φ)).1 (fun π hπ => by
      have h' := h π hπ φ hφ
      have e : ∑ θ ∈ A, π θ * L θ * (a θ φ - b θ φ) =
          ∑ θ ∈ A, π θ * L θ * a θ φ - ∑ θ ∈ A, π θ * L θ * b θ φ := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [e]; linarith) θ hθA hθ
    linarith
  · intro h π hπ φ hφ
    have := (posterior_nonneg_iff A hL (fun θ => a θ φ - b θ φ)).2
      (fun θ hθA hθ => by have := h θ ⟨hθA, hθ⟩ φ hφ; linarith) π hπ
    have e : ∑ θ ∈ A, π θ * L θ * (a θ φ - b θ φ) =
        ∑ θ ∈ A, π θ * L θ * a θ φ - ∑ θ ∈ A, π θ * L θ * b θ φ := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [e] at this
    linarith

theorem posterior_weak_iff_every_level [Fintype Θ] [DecidableEq Θ] {L : Θ → ℝ} (hL : ∀ θ, 0 ≤ L θ) {M : ℝ}
    (hM : 0 < M) (a b : Θ → (ℝ → ℝ) → ℝ) :
    (∀ π : Θ → ℝ, (∀ θ, 0 < π θ) → ∀ φ, Chooser φ →
        ∑ θ, π θ * L θ * b θ φ ≤ ∑ θ, π θ * L θ * a θ φ) ↔
      ∀ α, 0 < α → WeakOn (Adm L M α) a b := by
  rw [← weakOn_pos_iff_forall_level hM]
  have h := posterior_weak_iff (Finset.univ : Finset Θ) hL a b
  have hset : {θ | θ ∈ (Finset.univ : Finset Θ) ∧ 0 < L θ} = {θ | 0 < L θ} := by ext; simp
  rw [hset] at h
  rw [← h]
  exact ⟨fun h' π hπ => h' π (fun θ => hπ θ (Finset.mem_univ θ)), fun h' π hπ => h' π (fun θ _ => hπ θ)⟩

theorem levels_differ {α α' : ℝ} (_hα : 0 < α) (h : α < α') (h' : α' ≤ 1) :
    ∃ (L : Bool → ℝ) (a b : Bool → (ℝ → ℝ) → ℝ),
      Admission.Beats (Adm L 1 α') a b ∧ ¬ Admission.Beats (Adm L 1 α) a b := by
  refine ⟨fun θ => if θ then 1 else α, fun θ φ => if θ then φ 1 else φ 0, fun θ φ => if θ then φ 0 else φ 1,
    ⟨fun θ hθ φ hφ => ?_, true, ?_, id, chooser_id, by norm_num⟩, fun hb => ?_⟩
  · cases θ
    · exact absurd (show α' * 1 ≤ α from hθ) (by linarith)
    · exact hφ.1 zero_le_one
  · show α' * 1 ≤ (1 : ℝ); linarith
  · have := hb.1 false (show α * 1 ≤ α by linarith) id chooser_id
    norm_num at this

theorem true_excluded_le {k : ℕ} {p q : Fin k → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (n : ℕ) {α : ℝ}
    (hα : 0 < α) :
    ∑ ω ∈ univ.filter (fun ω : Fin n → Fin k => lik q n ω < α * lik p n ω), lik q n ω ≤
      bc p q ^ n * Real.sqrt α := by
  have hα' : 0 < 1 / α := by positivity
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => lik_nonneg hq n ω)
    ((false_admitted_le hp hq n hα').trans (le_of_eq ?_))
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hα]
    linarith
  · rw [Real.sqrt_div' 1 hα.le, Real.sqrt_one, div_div_eq_mul_div, div_one]

theorem level_consistent {k : ℕ} {p q : Fin k → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (sp : ∑ x, p x = 1) (sq : ∑ x, q x = 1) (hne : p ≠ q) {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∑ ω ∈ univ.filter (fun ω : Fin n → Fin k => α * lik q n ω ≤ lik p n ω), lik q n ω < ε ∧
      ∑ ω ∈ univ.filter (fun ω : Fin n → Fin k => lik q n ω < α * lik p n ω), lik q n ω < ε := by
  refine (false_admitted_eventually hp hq sp sq hne hα hε).and ?_
  have ht : Tendsto (fun n : ℕ => bc p q ^ n * Real.sqrt α) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (bc_nonneg p q) (bc_lt_one hp hq sp sq hne)).mul_const
      (Real.sqrt α)
  exact ((tendsto_order.1 ht).2 ε hε).mono fun n hn => lt_of_le_of_lt (true_excluded_le hp hq n hα) hn

theorem royall_ratio : Real.log 32 / Real.log 8 = 5 / 3 := by
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [h32, h8]
  field_simp

theorem torture_on_conventional_range {j : ℝ} (hj : j ∈ Set.Icc (3 / 5 : ℝ) (5 / 3)) :
    Admission.Beats (Band (1 / 2) 1 j) AdmissionPremises.ban AdmissionPremises.permit :=
  (torture_band_iff (by linarith [hj.1])).2 (by linarith [hj.2])

theorem torture_lost_in_the_limit {j : ℝ} (hj : 9 / 4 < j) :
    ¬ Admission.Beats (Band (1 / 2) 1 j) AdmissionPremises.ban AdmissionPremises.permit := fun h =>
  absurd ((torture_band_iff (by linarith)).1 h) (not_le.2 hj)

end Bar

section Horizon

variable {W : World} {C : Contract W}

def FiniteDiff (C : Contract W) (l l' : C.Law) : Prop :=
  ∃ S : Finset W.Being, ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b

theorem diff_eventually_const {l l' : C.Law} (h : FiniteDiff C l l') :
    ∃ N, ∀ T, N ≤ T → ∀ φ : ℝ → ℝ, C.value T φ l - C.value T φ l' = C.value N φ l - C.value N φ l' := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S.sup W.gen, fun T hT φ => ?_⟩
  have key : ∀ T', S.sup W.gen ≤ T' → C.value T' φ l - C.value T' φ l' =
      ∑ s ∈ C.states, ∑ b ∈ S, C.prob s * C.chance b * (φ (C.welfare l s b) - φ (C.welfare l' s b)) := by
    intro T' hT'
    rw [← AdmittedPriors.valueP_prob, AdmittedPriors.valueP_sub]
    refine sum_congr rfl fun s _ => ?_
    refine (sum_subset (fun b hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT')) fun b _ hb => ?_).symm
    rw [hS s b hb, sub_self, mul_zero]
  rw [key T hT, key _ le_rfl]

theorem prefers_iff_at {l l' : C.Law} (h : FiniteDiff C l l') :
    ∃ N, C.Prefers l l' ↔ ∀ φ, Chooser φ → C.value N φ l' ≤ C.value N φ l := by
  obtain ⟨N, hN⟩ := diff_eventually_const h
  refine ⟨N, fun hp => ?_, fun hc => Contract.Prefers.of_ge N fun T hT φ hφ => ?_⟩
  · obtain ⟨T, hT⟩ := (hp.and (eventually_ge_atTop N)).exists
    intro φ hφ
    have := hN T hT.2 φ
    linarith [hT.1 φ hφ]
  · have := hN T hT φ
    linarith [hc φ hφ]

theorem superior_iff_at {l l' : C.Law} (h : FiniteDiff C l l') :
    ∃ N, C.Superior l l' ↔ (∀ φ, Chooser φ → C.value N φ l' ≤ C.value N φ l) ∧
      ∃ φ, Chooser φ ∧ C.value N φ l' < C.value N φ l := by
  obtain ⟨N, hN⟩ := diff_eventually_const h
  have hp : C.Prefers l l' ↔ ∀ φ, Chooser φ → C.value N φ l' ≤ C.value N φ l := by
    constructor
    · intro hp
      obtain ⟨T, hT⟩ := (hp.and (eventually_ge_atTop N)).exists
      intro φ hφ
      have := hN T hT.2 φ
      linarith [hT.1 φ hφ]
    · intro hc
      exact Contract.Prefers.of_ge N fun T hT φ hφ => by have := hN T hT φ; linarith [hc φ hφ]
  refine ⟨N, ?_⟩
  unfold Contract.Superior
  rw [hp]
  refine and_congr Iff.rfl ⟨fun ⟨φ, hφ, hs⟩ => ?_, fun ⟨φ, hφ, hs⟩ => ?_⟩
  · obtain ⟨T, hT⟩ := (hs.and (eventually_ge_atTop N)).exists
    have := hN T hT.2 φ
    exact ⟨φ, hφ, by linarith [hT.1]⟩
  · exact ⟨φ, hφ, (eventually_ge_atTop N).mono fun T hT => by have := hN T hT φ; linarith⟩

theorem chooser_trichotomy {l l' : C.Law} (h : FiniteDiff C l l') (φ : ℝ → ℝ) :
    (∀ᶠ T in atTop, C.value T φ l' < C.value T φ l) ∨
      (∀ᶠ T in atTop, C.value T φ l' = C.value T φ l) ∨
      (∀ᶠ T in atTop, C.value T φ l < C.value T φ l') := by
  obtain ⟨N, hN⟩ := diff_eventually_const h
  have ev : ∀ᶠ T in atTop, C.value T φ l - C.value T φ l' = C.value N φ l - C.value N φ l' :=
    (eventually_ge_atTop N).mono fun T hT => hN T hT φ
  rcases lt_trichotomy (C.value N φ l - C.value N φ l') 0 with hlt | heq | hgt
  · exact Or.inr (Or.inr (ev.mono fun T hT => by linarith))
  · exact Or.inr (Or.inl (ev.mono fun T hT => by linarith))
  · exact Or.inl (ev.mono fun T hT => by linarith)

theorem prefers_iff_old {l l' : C.Law} (h : FiniteDiff C l l') :
    C.Prefers l l' ↔ UniformHorizon.OldPrefers C l l' := by
  obtain ⟨N, hN⟩ := diff_eventually_const h
  refine ⟨UniformHorizon.prefers_old, fun ho => Contract.Prefers.of_ge N fun T hT φ hφ => ?_⟩
  obtain ⟨T', hT'⟩ := ((ho φ hφ).and (eventually_ge_atTop N)).exists
  have h1 := hN T hT φ
  have h2 := hN T' hT'.2 φ
  linarith [hT'.1]

theorem superior_iff_old {l l' : C.Law} (h : FiniteDiff C l l') :
    C.Superior l l' ↔ UniformHorizon.OldSuperior C l l' := by
  unfold Contract.Superior UniformHorizon.OldSuperior
  rw [prefers_iff_old h]

theorem prefers_iff_tail (l l' : C.Law) :
    C.Prefers l l' ↔ ∃ N, ∀ T, N ≤ T → ∀ φ, Chooser φ → C.value T φ l' ≤ C.value T φ l :=
  eventually_atTop

theorem realised_infinite_diff {l l' : C.Law} {s₀ : C.State} {e : ℕ ↪ W.Being}
    (R : UniformHorizon.Realises C l l' s₀ e) : ¬ FiniteDiff C l l' := by
  classical
  rintro ⟨S, hS⟩
  by_cases hall : ∀ t, e (t + 1) ∈ S
  · let f : ℕ → (S : Set W.Being) := fun t => ⟨e (t + 1), hall t⟩
    have hf : Function.Injective f := fun t t' htt => by
      have := congrArg Subtype.val htt
      simpa [f] using e.injective this
    exact not_injective_infinite_finite f hf
  · push_neg at hall
    obtain ⟨t, ht⟩ := hall
    have h := hS s₀ (e (t + 1)) ht
    rw [R.hl, R.hl'] at h
    simp only [UniformHorizon.wl, UniformHorizon.wl', Nat.add_one_ne_zero, if_false] at h
    have hpos : (1 : ℝ) < ((t + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    rw [eq_div_iff (by linarith), one_mul] at h
    linarith

theorem no_uniform_infinite {l l' : C.Law} {s₀ : C.State} {e : ℕ ↪ W.Being}
    (R : UniformHorizon.Realises C l l' s₀ e) :
    (∀ T, ∃ φ, Chooser φ ∧ C.value T φ l < C.value T φ l') ∧
      ∀ᶠ T in atTop, C.value T id l' < C.value T id l :=
  ⟨fun T => ⟨_, chooser_min (UniformHorizon.wl' T), UniformHorizon.capped_prefers_l' R T⟩,
    ((UniformHorizon.gap_eventually chooser_id).2 (by norm_num)).mono fun T hT => by
      have := UniformHorizon.value_eq R T id
      have hp := C.prob_pos s₀
      nlinarith⟩

theorem realised_incomparable {l l' : C.Law} {s₀ : C.State} {e : ℕ ↪ W.Being}
    (R : UniformHorizon.Realises C l l' s₀ e) : ¬ C.Superior l l' ∧ ¬ C.Superior l' l := by
  refine ⟨UniformHorizon.not_superior R, fun h => ?_⟩
  obtain ⟨T, hT⟩ := (h.1.and (no_uniform_infinite R).2).exists
  exact absurd (hT.1 id chooser_id) (not_le.2 hT.2)

theorem realised_both_justified {l l' : C.Law} {s₀ : C.State} {e : ℕ ↪ W.Being}
    (R : UniformHorizon.Realises C l l' s₀ e) (hF : C.feasible = {l, l'}) :
    C.Justified l ∧ C.Justified l' := by
  have hinc := realised_incomparable R
  refine ⟨⟨by rw [hF]; exact Or.inl rfl, fun x hx => ?_⟩, ⟨by rw [hF]; exact Or.inr rfl, fun x hx => ?_⟩⟩
  · rw [hF] at hx
    rcases hx with rfl | rfl
    · exact C.superior_irrefl _
    · exact hinc.2
  · rw [hF] at hx
    rcases hx with rfl | rfl
    · exact hinc.1
    · exact C.superior_irrefl _

end Horizon

end ResiduesBar
end Lex
