import Lex.Axioms

open Finset Filter

namespace Lex
namespace VeilRobust

theorem exists_pos_weights {ι : Type*} (S : Finset ι) (D : ι → ℝ) {i₀ : ι} (hi₀ : i₀ ∈ S) (h₀ : 0 < D i₀) :
    ∃ ω : ι → ℝ, (∀ i, 0 < ω i) ∧ 0 < ∑ i ∈ S, ω i * D i := by
  classical
  set R := ∑ i ∈ S, D i with hR
  set ε := D i₀ / (2 * (|R| + 1)) with hε
  have hden : 0 < 2 * (|R| + 1) := by positivity
  have hεpos : 0 < ε := div_pos h₀ hden
  have hεeq : ε * (2 * (|R| + 1)) = D i₀ := div_mul_cancel₀ _ hden.ne'
  refine ⟨fun i => ε + if i = i₀ then 1 else 0, fun i => ?_, ?_⟩
  · show 0 < ε + (if i = i₀ then (1:ℝ) else 0)
    split_ifs <;> linarith
  have hsum : ∑ i ∈ S, (ε + if i = i₀ then 1 else 0) * D i = ε * R + D i₀ := by
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', hi₀, ite_true, hR]
  rw [hsum]
  have h1 : -(ε * |R|) ≤ ε * R := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le R) hεpos.le
    linarith
  nlinarith [abs_nonneg R]

theorem tie_perturb {ι : Type*} (S : Finset ι) (D c₀ : ι → ℝ) (hc₀ : ∀ i, 0 < c₀ i)
    (htie : ∑ i ∈ S, c₀ i * D i = 0) {i₀ : ι} (hi₀ : i₀ ∈ S) (hne : D i₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ (∀ i, |c i - c₀ i| ≤ ε) ∧ 0 < ∑ i ∈ S, c i * D i := by
  classical
  set δ := min ε (c₀ i₀ / 2) with hδ
  have hδpos : 0 < δ := lt_min hε (by linarith [hc₀ i₀])
  have hδε : δ ≤ ε := min_le_left _ _
  have hδc : δ ≤ c₀ i₀ / 2 := min_le_right _ _
  set t : ℝ := if 0 < D i₀ then δ else -δ with ht
  have htabs : |t| = δ := by
    rw [ht]; split_ifs
    · exact abs_of_pos hδpos
    · rw [abs_neg]; exact abs_of_pos hδpos
  have htD : 0 < t * D i₀ := by
    rw [ht]; split_ifs with h
    · exact mul_pos hδpos h
    · have : D i₀ < 0 := lt_of_le_of_ne (not_lt.1 h) hne
      nlinarith
  refine ⟨fun i => c₀ i + if i = i₀ then t else 0, fun i => ?_, fun i => ?_, ?_⟩
  · by_cases hi : i = i₀
    · subst hi
      simp only [ite_true]
      have : -δ ≤ t := by rw [← htabs]; exact neg_abs_le t
      linarith [hc₀ i]
    · simp only [hi, ite_false, add_zero]; exact hc₀ i
  · by_cases hi : i = i₀
    · simp only [hi, ite_true, add_sub_cancel_left]; rw [htabs]; exact hδε
    · simp only [hi, ite_false, add_zero, sub_self, abs_zero]; exact hε.le
  · have hsum : ∑ i ∈ S, (c₀ i + if i = i₀ then t else 0) * D i = ∑ i ∈ S, c₀ i * D i + t * D i₀ := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', hi₀, ite_true]
    rw [hsum, htie, zero_add]; exact htD

variable {W : World} (C : Contract W)

noncomputable def valueW (ω : C.State → W.Being → ℝ) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, ω s b * φ (C.welfare l s b)

def codexW : C.State → W.Being → ℝ := fun s b => C.prob s * C.chance b

def chanceW (c : W.Being → ℝ) : C.State → W.Being → ℝ := fun s b => C.prob s * c b

def PrefersW (ω : C.State → W.Being → ℝ) (l l' : C.Law) : Prop :=
  ∀ᶠ T in atTop, ∀ φ, Chooser φ → valueW C ω T φ l' ≤ valueW C ω T φ l

def SuperiorW (ω : C.State → W.Being → ℝ) (l l' : C.Law) : Prop :=
  PrefersW C ω l l' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, valueW C ω T φ l' < valueW C ω T φ l

def RobustPrefers (P : Set (C.State → W.Being → ℝ)) (l l' : C.Law) : Prop :=
  ∀ᶠ T in atTop, ∀ ω ∈ P, ∀ φ, Chooser φ → valueW C ω T φ l' ≤ valueW C ω T φ l

def RobustSuperior (P : Set (C.State → W.Being → ℝ)) (l l' : C.Law) : Prop :=
  RobustPrefers C P l l' ∧ ∃ ω ∈ P, ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, valueW C ω T φ l' < valueW C ω T φ l

noncomputable def meuV (Q : Finset (C.State → W.Being → ℝ)) (hQ : Q.Nonempty) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : ℝ :=
  Q.inf' hQ fun ω => valueW C ω T φ l

def MEUPrefers (P : Set (C.State → W.Being → ℝ)) (l l' : C.Law) : Prop :=
  ∀ᶠ T in atTop, ∀ (Q : Finset (C.State → W.Being → ℝ)) (hQ : Q.Nonempty), (↑Q ⊆ P) → ∀ φ, Chooser φ →
    meuV C Q hQ T φ l' ≤ meuV C Q hQ T φ l

def MEUSuperior (P : Set (C.State → W.Being → ℝ)) (l l' : C.Law) : Prop :=
  MEUPrefers C P l l' ∧ ∃ (Q : Finset (C.State → W.Being → ℝ)) (hQ : Q.Nonempty), ↑Q ⊆ P ∧
    ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, meuV C Q hQ T φ l' < meuV C Q hQ T φ l

noncomputable def kmmV (Q : Finset (C.State → W.Being → ℝ)) (μ : (C.State → W.Being → ℝ) → ℝ) (χ : ℝ → ℝ)
    (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : ℝ :=
  ∑ ω ∈ Q, μ ω * χ (valueW C ω T φ l)

def KMMPrefers (P : Set (C.State → W.Being → ℝ)) (l l' : C.Law) : Prop :=
  ∀ᶠ T in atTop, ∀ (Q : Finset (C.State → W.Being → ℝ)), ↑Q ⊆ P → ∀ μ : (C.State → W.Being → ℝ) → ℝ,
    (∀ ω, 0 ≤ μ ω) → ∀ χ : ℝ → ℝ, Monotone χ → ConcaveOn ℝ Set.univ χ → ∀ φ, Chooser φ →
      kmmV C Q μ χ T φ l' ≤ kmmV C Q μ χ T φ l

variable {C}

theorem valueW_codex (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : valueW C (codexW C) T φ l = C.value T φ l := rfl

theorem superiorW_codex_iff {l l' : C.Law} : SuperiorW C (codexW C) l l' ↔ C.Superior l l' := Iff.rfl

theorem robustSuperior_singleton_iff {l l' : C.Law} :
    RobustSuperior C {codexW C} l l' ↔ C.Superior l l' := by
  constructor
  · rintro ⟨h1, ω, hω, φ, hφ, h2⟩
    rw [Set.mem_singleton_iff] at hω; subst hω
    exact ⟨h1.mono fun T hT φ hφ => hT _ rfl φ hφ, φ, hφ, h2⟩
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨h1.mono fun T hT ω hω φ hφ => by rw [Set.mem_singleton_iff] at hω; subst hω; exact hT φ hφ,
      codexW C, rfl, φ, hφ, h2⟩

theorem robustPrefers_mono {P P' : Set (C.State → W.Being → ℝ)} (hPP : P ⊆ P') {l l' : C.Law}
    (h : RobustPrefers C P' l l') : RobustPrefers C P l l' :=
  h.mono fun _ hT ω hω => hT ω (hPP hω)

theorem prefers_of_robust {P : Set (C.State → W.Being → ℝ)} (hc : codexW C ∈ P) {l l' : C.Law}
    (h : RobustPrefers C P l l') : C.Prefers l l' :=
  h.mono fun _ hT φ hφ => hT _ hc φ hφ

theorem meuPrefers_iff {P : Set (C.State → W.Being → ℝ)} {l l' : C.Law} :
    MEUPrefers C P l l' ↔ RobustPrefers C P l l' := by
  constructor
  · intro h
    refine h.mono fun T hT ω hω φ hφ => ?_
    have := hT {ω} (Finset.singleton_nonempty ω) (by simpa using hω) φ hφ
    simpa [meuV] using this
  · intro h
    refine h.mono fun T hT Q hQ hQP φ hφ => ?_
    refine Finset.le_inf' hQ _ fun ω hω => ?_
    exact (Finset.inf'_le _ hω).trans (hT ω (hQP hω) φ hφ)

theorem meuSuperior_of_robust {P : Set (C.State → W.Being → ℝ)} {l l' : C.Law} (h : RobustSuperior C P l l') :
    MEUSuperior C P l l' := by
  obtain ⟨h1, ω, hω, φ, hφ, h2⟩ := h
  refine ⟨meuPrefers_iff.2 h1, {ω}, Finset.singleton_nonempty ω, by simpa using hω, φ, hφ, h2.mono fun T hT => ?_⟩
  simpa [meuV] using hT

theorem meu_strict_witness {Q : Finset (C.State → W.Being → ℝ)} (hQ : Q.Nonempty) {T : ℕ} {φ : ℝ → ℝ}
    {l l' : C.Law} (h : meuV C Q hQ T φ l' < meuV C Q hQ T φ l) :
    ∃ ω ∈ Q, valueW C ω T φ l' < valueW C ω T φ l := by
  obtain ⟨ω, hω, heq⟩ := Finset.exists_mem_eq_inf' hQ fun ω => valueW C ω T φ l'
  refine ⟨ω, hω, ?_⟩
  have h2 : meuV C Q hQ T φ l ≤ valueW C ω T φ l := Finset.inf'_le _ hω
  unfold meuV at h h2
  rw [heq] at h
  exact lt_of_lt_of_le h h2

theorem meu_lt_of_all {Q : Finset (C.State → W.Being → ℝ)} (hQ : Q.Nonempty) {T : ℕ} {φ : ℝ → ℝ} {l l' : C.Law}
    (h : ∀ ω ∈ Q, valueW C ω T φ l' < valueW C ω T φ l) : meuV C Q hQ T φ l' < meuV C Q hQ T φ l := by
  obtain ⟨ω, hω, heq⟩ := Finset.exists_mem_eq_inf' hQ fun ω => valueW C ω T φ l
  unfold meuV
  rw [heq]
  exact lt_of_le_of_lt (Finset.inf'_le _ hω) (h ω hω)

theorem kmmPrefers_iff {P : Set (C.State → W.Being → ℝ)} {l l' : C.Law} :
    KMMPrefers C P l l' ↔ RobustPrefers C P l l' := by
  constructor
  · intro h
    refine h.mono fun T hT ω hω φ hφ => ?_
    have := hT {ω} (by simpa using hω) (fun _ => 1) (fun _ => zero_le_one) id monotone_id
      (concaveOn_id convex_univ) φ hφ
    simpa [kmmV] using this
  · intro h
    refine h.mono fun T hT Q hQP μ hμ χ hχ _ φ hφ => ?_
    exact Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hχ (hT ω (hQP hω) φ hφ)) (hμ ω)

theorem kmm_lt_of_robust {P : Set (C.State → W.Being → ℝ)} {l l' : C.Law} (h : RobustPrefers C P l l')
    {Q : Finset (C.State → W.Being → ℝ)} (hQP : ↑Q ⊆ P) {μ : (C.State → W.Being → ℝ) → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    {χ : ℝ → ℝ} (hχ : StrictMono χ) {ω₀ : C.State → W.Being → ℝ} (hω₀ : ω₀ ∈ Q) (hμ₀ : 0 < μ ω₀) {φ : ℝ → ℝ}
    (hφ : Chooser φ) (hs : ∀ᶠ T in atTop, valueW C ω₀ T φ l' < valueW C ω₀ T φ l) :
    ∀ᶠ T in atTop, kmmV C Q μ χ T φ l' < kmmV C Q μ χ T φ l := by
  filter_upwards [h, hs] with T hT hsT
  exact Finset.sum_lt_sum (fun ω hω => mul_le_mul_of_nonneg_left (hχ.monotone (hT ω (hQP hω) φ hφ)) (hμ ω))
    ⟨ω₀, hω₀, mul_lt_mul_of_pos_left (hχ hsT) hμ₀⟩

theorem valueW_comb {ι : Type*} (I : Finset ι) (lam : ι → ℝ) (ω : ι → C.State → W.Being → ℝ) (T : ℕ)
    (φ : ℝ → ℝ) (l : C.Law) :
    valueW C (fun s b => ∑ i ∈ I, lam i * ω i s b) T φ l = ∑ i ∈ I, lam i * valueW C (ω i) T φ l := by
  unfold valueW
  calc ∑ s ∈ C.states, ∑ b ∈ W.upto T, (∑ i ∈ I, lam i * ω i s b) * φ (C.welfare l s b)
      = ∑ s ∈ C.states, ∑ b ∈ W.upto T, ∑ i ∈ I, lam i * (ω i s b * φ (C.welfare l s b)) := by
        simp only [Finset.sum_mul, mul_assoc]
    _ = ∑ s ∈ C.states, ∑ i ∈ I, ∑ b ∈ W.upto T, lam i * (ω i s b * φ (C.welfare l s b)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ I, ∑ s ∈ C.states, ∑ b ∈ W.upto T, lam i * (ω i s b * φ (C.welfare l s b)) := Finset.sum_comm
    _ = ∑ i ∈ I, lam i * ∑ s ∈ C.states, ∑ b ∈ W.upto T, ω i s b * φ (C.welfare l s b) := by
        simp only [Finset.mul_sum]

theorem prefersAt_comb {ι : Type*} (I : Finset ι) (lam : ι → ℝ) (hlam : ∀ i ∈ I, 0 ≤ lam i)
    (ω : ι → C.State → W.Being → ℝ) {T : ℕ} {l l' : C.Law}
    (h : ∀ i ∈ I, ∀ φ, Chooser φ → valueW C (ω i) T φ l' ≤ valueW C (ω i) T φ l) (φ : ℝ → ℝ) (hφ : Chooser φ) :
    valueW C (fun s b => ∑ i ∈ I, lam i * ω i s b) T φ l' ≤ valueW C (fun s b => ∑ i ∈ I, lam i * ω i s b) T φ l := by
  rw [valueW_comb, valueW_comb]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi φ hφ) (hlam i hi)

theorem all_weights_iff_pareto (T : ℕ) (l l' : C.Law) :
    (∀ ω : C.State → W.Being → ℝ, (∀ s b, 0 < ω s b) → ∀ φ, Chooser φ → valueW C ω T φ l' ≤ valueW C ω T φ l) ↔
      ∀ s, ∀ b ∈ W.upto T, C.welfare l' s b ≤ C.welfare l s b := by
  constructor
  · intro h
    by_contra hne
    simp only [not_forall, not_le, exists_prop] at hne
    obtain ⟨s₀, b₀, hb₀, hlt⟩ := hne
    obtain ⟨ω', hω', hpos⟩ := exists_pos_weights (C.states ×ˢ W.upto T)
      (fun x => C.welfare l' x.1 x.2 - C.welfare l x.1 x.2)
      (show (s₀, b₀) ∈ C.states ×ˢ W.upto T from Finset.mem_product.2 ⟨C.mem_states s₀, hb₀⟩)
      (show 0 < C.welfare l' s₀ b₀ - C.welfare l s₀ b₀ by linarith)
    have hle := h (fun s b => ω' (s, b)) (fun s b => hω' (s, b)) id chooser_id
    rw [Finset.sum_product] at hpos
    unfold valueW at hle
    simp only [id] at hle
    simp only [mul_sub, Finset.sum_sub_distrib] at hpos
    linarith
  · intro h ω hω φ hφ
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b hb =>
      mul_le_mul_of_nonneg_left (hφ.1 (h s b hb)) (hω s b).le

theorem robustSuperior_of_paretoBetter {P : Set (C.State → W.Being → ℝ)} (hP : ∀ ω ∈ P, ∀ s b, 0 < ω s b)
    {ω₀ : C.State → W.Being → ℝ} (hω₀ : ω₀ ∈ P) {l l' : C.Law} (h : C.ParetoBetter l l') :
    RobustSuperior C P l l' := by
  refine ⟨Filter.Eventually.of_forall fun T ω hω φ hφ =>
    (all_weights_iff_pareto T l l').2 (fun s b _ => h.1 s b) ω (hP ω hω) φ hφ, ω₀, hω₀, id, chooser_id, ?_⟩
  obtain ⟨s, b, hb⟩ := h.2
  refine Filter.eventually_atTop.2 ⟨W.gen b, fun T hT => ?_⟩
  refine Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (h.1 s' c) (hP ω₀ hω₀ s' c).le) ⟨s, C.mem_states s, ?_⟩
  refine Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (h.1 s c) (hP ω₀ hω₀ s c).le) ?_
  exact ⟨b, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hb (hP ω₀ hω₀ s b)⟩

theorem valueW_chance_eq (c : W.Being → ℝ) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    valueW C (chanceW C c) T φ l = ∑ b ∈ W.upto T, c b * C.expect φ l b := by
  unfold valueW chanceW Contract.expect
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem all_chances_iff_own (T : ℕ) (l l' : C.Law) :
    (∀ c : W.Being → ℝ, (∀ b, 0 < c b) → ∀ φ, Chooser φ →
        valueW C (chanceW C c) T φ l' ≤ valueW C (chanceW C c) T φ l) ↔
      ∀ φ, Chooser φ → ∀ b ∈ W.upto T, C.expect φ l' b ≤ C.expect φ l b := by
  constructor
  · intro h φ hφ
    by_contra hne
    simp only [not_forall, not_le, exists_prop] at hne
    obtain ⟨b₀, hb₀, hlt⟩ := hne
    obtain ⟨c, hc, hpos⟩ := exists_pos_weights (W.upto T) (fun b => C.expect φ l' b - C.expect φ l b) hb₀
      (show 0 < C.expect φ l' b₀ - C.expect φ l b₀ by linarith)
    have hle := h c hc φ hφ
    rw [valueW_chance_eq, valueW_chance_eq] at hle
    simp only [mul_sub, Finset.sum_sub_distrib] at hpos
    linarith
  · intro h c hc φ hφ
    rw [valueW_chance_eq, valueW_chance_eq]
    exact Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (h φ hφ b hb) (hc b).le

theorem superiorW_of_expect {l l' : C.Law} (h : ∀ φ, Chooser φ → ∀ b, C.expect φ l' b ≤ C.expect φ l b)
    (hs : ∃ b, C.expect id l' b < C.expect id l b) (c : W.Being → ℝ) (hc : ∀ b, 0 < c b) :
    SuperiorW C (chanceW C c) l l' := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => (all_chances_iff_own T l l').2
    (fun φ hφ b _ => h φ hφ b) c hc φ hφ, id, chooser_id, ?_⟩
  obtain ⟨b₀, hb₀⟩ := hs
  refine (Filter.eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
  rw [valueW_chance_eq, valueW_chance_eq]
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (h id chooser_id b) (hc b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hb₀ (hc b₀)⟩

theorem zero_slack_chance (T : ℕ) {l l' : C.Law} (c₀ : W.Being → ℝ) (hc₀ : ∀ b, 0 < c₀ b)
    (htie : valueW C (chanceW C c₀) T id l' = valueW C (chanceW C c₀) T id l)
    {b₀ : W.Being} (hb₀ : b₀ ∈ W.upto T) (hne : C.expect id l' b₀ ≠ C.expect id l b₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : W.Being → ℝ, (∀ b, 0 < c b) ∧ (∀ b, |c b - c₀ b| ≤ ε) ∧
      valueW C (chanceW C c) T id l < valueW C (chanceW C c) T id l' := by
  rw [valueW_chance_eq, valueW_chance_eq] at htie
  have htie' : ∑ b ∈ W.upto T, c₀ b * (C.expect id l' b - C.expect id l b) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]; linarith
  obtain ⟨c, hc, hcl, hpos⟩ := tie_perturb (W.upto T) (fun b => C.expect id l' b - C.expect id l b) c₀ hc₀ htie' hb₀
    (sub_ne_zero.2 hne) hε
  refine ⟨c, hc, hcl, ?_⟩
  rw [valueW_chance_eq, valueW_chance_eq]
  simp only [mul_sub, Finset.sum_sub_distrib] at hpos
  linarith

theorem concave_slope {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    (φ z - φ y) / (z - y) ≤ (φ y - φ x) / (y - x) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  exact Chooser.secant_le_of_concave hφ hxy hyz hxy.le hyz.le

theorem pd_band_iff {c₁ c₂ h l d g : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd : 0 < d) (hg : 0 < g)
    (hord : l + g ≤ h - d) :
    (∀ φ, Chooser φ → c₁ * φ h + c₂ * φ l ≤ c₁ * φ (h - d) + c₂ * φ (l + g)) ↔ c₁ * d ≤ c₂ * g := by
  constructor
  · intro H
    have := H id chooser_id
    simp only [id] at this
    nlinarith
  · intro hband φ hφ
    set σ₁ := (φ (l + g) - φ l) / g with hσ₁
    set σ₃ := (φ h - φ (h - d)) / d with hσ₃
    have e1 : l + g - l = g := by ring
    have e3 : h - (h - d) = d := by ring
    have hσ₁nn : 0 ≤ σ₁ := div_nonneg (sub_nonneg.2 (hφ.1 (by linarith))) hg.le
    have h31 : σ₃ ≤ σ₁ := by
      rcases lt_or_eq_of_le hord with hlt | heq
      · have a := concave_slope hφ.2 (show l < l + g by linarith) hlt
        have b := concave_slope hφ.2 hlt (show h - d < h by linarith)
        rw [e1] at a; rw [e3] at b
        exact b.trans a
      · have a := concave_slope hφ.2 (show l < l + g by linarith) (show l + g < h by linarith)
        rw [e1] at a
        have hs3 : σ₃ = (φ h - φ (l + g)) / (h - (l + g)) := by rw [hσ₃, ← heq, heq, e3]
        rw [hs3]; exact a
    have k1 : φ (l + g) - φ l = σ₁ * g := by rw [hσ₁]; field_simp
    have k3 : φ h - φ (h - d) = σ₃ * d := by rw [hσ₃]; field_simp
    have : c₁ * (σ₃ * d) ≤ c₂ * (σ₁ * g) := by
      have s1 : c₁ * (σ₃ * d) ≤ c₁ * (σ₁ * d) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h31 hd.le) hc₁.le
      have s2 : c₁ * (σ₁ * d) ≤ c₂ * (σ₁ * g) := by nlinarith
      exact s1.trans s2
    nlinarith

theorem pd_pure_band_iff {c₁ c₂ h l d : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd : 0 < d) (hord : l + d ≤ h - d) :
    (∀ φ, Chooser φ → c₁ * φ h + c₂ * φ l ≤ c₁ * φ (h - d) + c₂ * φ (l + d)) ↔ c₁ ≤ c₂ := by
  rw [pd_band_iff hc₁ hc₂ hd hd hord]
  exact ⟨fun H => le_of_mul_le_mul_right H hd, fun H => mul_le_mul_of_nonneg_right H hd.le⟩

variable (C)

noncomputable def valueA (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) : ℝ :=
  ∑ b ∈ W.upto T, C.chance b * φ (∑ s ∈ C.states, C.prob s * w s b)

def PrefersA (w w' : C.State → W.Being → ℝ) : Prop :=
  ∀ᶠ T in atTop, ∀ φ, Chooser φ → valueA C T φ w' ≤ valueA C T φ w

def SuperiorA (w w' : C.State → W.Being → ℝ) : Prop :=
  PrefersA C w w' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, valueA C T φ w' < valueA C T φ w

noncomputable def stateValue (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) (s : C.State) : ℝ :=
  ∑ b ∈ W.upto T, C.chance b * φ (w s b)

variable {C}

theorem valueP_eq_beings (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) :
    Contract.valueP C T φ w = ∑ b ∈ W.upto T, C.chance b * ∑ s ∈ C.states, C.prob s * φ (w s b) := by
  unfold Contract.valueP
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem valueP_eq_states (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) :
    Contract.valueP C T φ w = ∑ s ∈ C.states, C.prob s * stateValue C T φ w s := by
  unfold Contract.valueP stateValue
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem valueA_id (T : ℕ) (w : C.State → W.Being → ℝ) : valueA C T id w = Contract.valueP C T id w := by
  rw [valueP_eq_beings]
  rfl

theorem valueA_sure (hP : ∑ s ∈ C.states, C.prob s = 1) {w : C.State → W.Being → ℝ} {v : W.Being → ℝ}
    (hw : ∀ s b, w s b = v b) (T : ℕ) (φ : ℝ → ℝ) : valueA C T φ w = Contract.valueP C T φ w := by
  rw [valueP_eq_beings]
  unfold valueA
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [hw]
  rw [← Finset.sum_mul, ← Finset.sum_mul, hP, one_mul, one_mul]

theorem post_le_ante (hP : ∑ s ∈ C.states, C.prob s = 1) {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ)
    (w : C.State → W.Being → ℝ) : Contract.valueP C T φ w ≤ valueA C T φ w := by
  rw [valueP_eq_beings]
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
  have := hφ.2.le_map_sum (t := C.states) (w := C.prob) (p := fun s => w s b) (fun s _ => (C.prob_pos s).le) hP
    (fun _ _ => Set.mem_univ _)
  simpa [smul_eq_mul] using this

theorem superiorA_of_pareto {w w' : C.State → W.Being → ℝ} (h1 : ∀ s b, w' s b ≤ w s b)
    (h2 : ∃ s b, w' s b < w s b) : SuperiorA C w w' := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hφ.1 (Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (h1 s b) (C.prob_pos s).le)) (C.chance_pos b).le
  · obtain ⟨s₀, b₀, hlt⟩ := h2
    refine (Filter.eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
    refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (h1 s b) (C.prob_pos s).le) (C.chance_pos b).le) ⟨b₀, W.mem_upto.2 hT, ?_⟩
    refine mul_lt_mul_of_pos_left ?_ (C.chance_pos b₀)
    exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (h1 s b₀) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left hlt (C.prob_pos s₀)⟩

theorem superiorA_of_expect {l l' : C.Law} (h : ∀ φ, Chooser φ → ∀ b, C.expect φ l' b ≤ C.expect φ l b)
    (hs : ∃ b, C.expect id l' b < C.expect id l b) : SuperiorA C (C.welfare l) (C.welfare l') := by
  have hm : ∀ b, (∑ s ∈ C.states, C.prob s * C.welfare l' s b) ≤ ∑ s ∈ C.states, C.prob s * C.welfare l s b :=
    fun b => h id chooser_id b
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hφ.1 (hm b)) (C.chance_pos b).le, id, chooser_id, ?_⟩
  obtain ⟨b₀, hb₀⟩ := hs
  refine (Filter.eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hm b) (C.chance_pos b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hb₀ (C.chance_pos b₀)⟩

theorem superiorA_of_means {w w' : C.State → W.Being → ℝ}
    (h : ∀ b, ∑ s ∈ C.states, C.prob s * w' s b ≤ ∑ s ∈ C.states, C.prob s * w s b)
    (hs : ∃ b, ∑ s ∈ C.states, C.prob s * w' s b < ∑ s ∈ C.states, C.prob s * w s b) : SuperiorA C w w' := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hφ.1 (h b)) (C.chance_pos b).le, id, chooser_id, ?_⟩
  obtain ⟨b₀, hb₀⟩ := hs
  refine (Filter.eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (h b) (C.chance_pos b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hb₀ (C.chance_pos b₀)⟩

theorem superiorA_of_superiorP_sure (hP : ∑ s ∈ C.states, C.prob s = 1) {w w' : C.State → W.Being → ℝ}
    {v' : W.Being → ℝ} (hw' : ∀ s b, w' s b = v' b) (h : Contract.SuperiorP C w w') : SuperiorA C w w' := by
  obtain ⟨h1, φ₀, hφ₀, h2⟩ := h
  refine ⟨h1.mono fun T hT φ hφ => ?_, φ₀, hφ₀, h2.mono fun T hT => ?_⟩
  · rw [valueA_sure hP hw']; exact (hT φ hφ).trans (post_le_ante hP hφ T w)
  · rw [valueA_sure hP hw']; exact lt_of_lt_of_le hT (post_le_ante hP hφ₀ T w)

theorem superiorP_of_superiorA_sure (hP : ∑ s ∈ C.states, C.prob s = 1) {w w' : C.State → W.Being → ℝ}
    {v : W.Being → ℝ} (hw : ∀ s b, w s b = v b) (h : SuperiorA C w w') : Contract.SuperiorP C w w' := by
  obtain ⟨h1, φ₀, hφ₀, h2⟩ := h
  refine ⟨h1.mono fun T hT φ hφ => ?_, φ₀, hφ₀, h2.mono fun T hT => ?_⟩
  · rw [← valueA_sure hP hw]; exact (post_le_ante hP hφ T w').trans (hT φ hφ)
  · rw [← valueA_sure hP hw]; exact lt_of_le_of_lt (post_le_ante hP hφ₀ T w') hT

theorem superiorA_iff_sure (hP : ∑ s ∈ C.states, C.prob s = 1) {w w' : C.State → W.Being → ℝ} {v v' : W.Being → ℝ}
    (hw : ∀ s b, w s b = v b) (hw' : ∀ s b, w' s b = v' b) : SuperiorA C w w' ↔ Contract.SuperiorP C w w' :=
  ⟨superiorP_of_superiorA_sure hP hw, superiorA_of_superiorP_sure hP hw'⟩

theorem not_superiorA_of_same_mean {w w' : C.State → W.Being → ℝ}
    (h : ∀ b, ∑ s ∈ C.states, C.prob s * w' s b = ∑ s ∈ C.states, C.prob s * w s b) : ¬ SuperiorA C w w' := by
  rintro ⟨_, φ, _, h2⟩
  obtain ⟨T, hT⟩ := h2.exists
  have : valueA C T φ w' = valueA C T φ w := by unfold valueA; simp only [h]
  exact (lt_irrefl _) (this ▸ hT)

theorem superiorA_iff_symmetric (b₀ : W.Being) {w w' : C.State → W.Being → ℝ} {e e' : ℝ}
    (he : ∀ b, ∑ s ∈ C.states, C.prob s * w s b = e) (he' : ∀ b, ∑ s ∈ C.states, C.prob s * w' s b = e') :
    SuperiorA C w w' ↔ e' < e := by
  have hv : ∀ T φ, valueA C T φ w = (∑ b ∈ W.upto T, C.chance b) * φ e := fun T φ => by
    unfold valueA; simp only [he, Finset.sum_mul]
  have hv' : ∀ T φ, valueA C T φ w' = (∑ b ∈ W.upto T, C.chance b) * φ e' := fun T φ => by
    unfold valueA; simp only [he', Finset.sum_mul]
  have hM : ∀ T, W.gen b₀ ≤ T → 0 < ∑ b ∈ W.upto T, C.chance b := fun T hT =>
    Finset.sum_pos' (fun b _ => (C.chance_pos b).le) ⟨b₀, W.mem_upto.2 hT, C.chance_pos b₀⟩
  have hM0 : ∀ T, 0 ≤ ∑ b ∈ W.upto T, C.chance b := fun T => Finset.sum_nonneg fun b _ => (C.chance_pos b).le
  constructor
  · rintro ⟨_, φ, hφ, h2⟩
    obtain ⟨T, hT, hge⟩ := (h2.and (Filter.eventually_ge_atTop (W.gen b₀))).exists
    rw [hv, hv'] at hT
    by_contra hle
    have := mul_le_mul_of_nonneg_left (hφ.1 (not_lt.1 hle)) (hM0 T)
    linarith
  · intro hlt
    refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
    · rw [hv, hv']; exact mul_le_mul_of_nonneg_left (hφ.1 hlt.le) (hM0 T)
    · refine (Filter.eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
      rw [hv, hv']; exact mul_lt_mul_of_pos_left hlt (hM T hT)

theorem prefersP_of_statewise {w w' : C.State → W.Being → ℝ}
    (h : ∀ᶠ T in atTop, ∀ φ, Chooser φ → ∀ s, stateValue C T φ w' s ≤ stateValue C T φ w s) :
    Contract.PrefersP C w w' :=
  h.mono fun T hT φ hφ => by
    rw [valueP_eq_states, valueP_eq_states]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hT φ hφ s) (C.prob_pos s).le

noncomputable def postF (φ : ℝ → ℝ) (w : Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ s, ∑ b, (1 / 2 : ℝ) * (1 / 2) * φ (w s b)

noncomputable def anteF (φ : ℝ → ℝ) (w : Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ b, (1 / 2 : ℝ) * φ (∑ s, (1 / 2 : ℝ) * w s b)

noncomputable def stateF (φ : ℝ → ℝ) (w : Fin 2 → Fin 2 → ℝ) (s : Fin 2) : ℝ :=
  ∑ b, (1 / 2 : ℝ) * φ (w s b)

theorem ante_breaks_statewise (φ : ℝ → ℝ) (x y : ℝ) (hφ : (φ x + φ y) / 2 < φ ((x + y) / 2)) :
    let w₁ : Fin 2 → Fin 2 → ℝ := fun _ b => if b = 0 then y else x
    let w₂ : Fin 2 → Fin 2 → ℝ := fun s b => if s = b then y else x
    (∀ ψ : ℝ → ℝ, ∀ s, stateF ψ w₁ s = stateF ψ w₂ s) ∧ (∀ ψ : ℝ → ℝ, postF ψ w₁ = postF ψ w₂) ∧
      anteF φ w₁ < anteF φ w₂ := by
  intro w₁ w₂
  refine ⟨fun ψ s => ?_, fun ψ => ?_, ?_⟩
  · fin_cases s <;> simp [stateF, w₁, w₂, Fin.sum_univ_two]
    ring
  · simp [postF, w₁, w₂, Fin.sum_univ_two]; ring
  · have k1 : anteF φ w₁ = 1 / 2 * φ y + 1 / 2 * φ x := by
      simp [anteF, w₁, Fin.sum_univ_two]
    have k2 : anteF φ w₂ = φ ((x + y) / 2) := by
      simp [anteF, w₂, Fin.sum_univ_two]; ring_nf
    rw [k1, k2]; linarith

theorem text_example :
    let A : Fin 2 → Fin 2 → ℝ := fun _ b => if b = 0 then 10.01 else 0
    let B : Fin 2 → Fin 2 → ℝ := fun s b => if s = b then 10 else 0
    (∀ φ, Chooser φ → ∀ s, stateF φ B s ≤ stateF φ A s) ∧ (∀ φ, Chooser φ → postF φ B ≤ postF φ A) ∧
      postF id B < postF id A ∧ anteF (fun x => min x 5) A < anteF (fun x => min x 5) B := by
  intro A B
  have hs : ∀ φ, Chooser φ → ∀ s, stateF φ B s ≤ stateF φ A s := by
    intro φ hφ s
    have h1 : φ 10 ≤ φ 10.01 := hφ.1 (by norm_num)
    fin_cases s <;> simp [stateF, A, B, Fin.sum_univ_two] <;> linarith
  refine ⟨hs, fun φ hφ => ?_, ?_, ?_⟩
  · have h0 := hs φ hφ 0
    have h1 := hs φ hφ 1
    have e : ∀ w, postF φ w = (1 / 2) * stateF φ w 0 + (1 / 2) * stateF φ w 1 := fun w => by
      simp only [postF, stateF, Fin.sum_univ_two]; ring
    rw [e, e]; linarith
  · simp [postF, A, B]; norm_num
  · simp [anteF, A, B, Fin.sum_univ_two]; norm_num

theorem post_breaks_exante_pareto (φ : ℝ → ℝ) (x y : ℝ) (hφ : (φ x + φ y) / 2 < φ ((x + y) / 2)) :
    (1 / 2 : ℝ) * x + 1 / 2 * y = 1 / 2 * ((x + y) / 2) + 1 / 2 * ((x + y) / 2) ∧
      (1 / 2 : ℝ) * φ x + 1 / 2 * φ y < 1 / 2 * φ ((x + y) / 2) + 1 / 2 * φ ((x + y) / 2) :=
  ⟨by ring, by linarith⟩

theorem valueA_affine (hP : ∑ s ∈ C.states, C.prob s = 1) (a k : ℝ) (T : ℕ) (w : C.State → W.Being → ℝ) :
    valueA C T (fun x => a * x + k) w = Contract.valueP C T (fun x => a * x + k) w := by
  rw [valueP_eq_beings]
  unfold valueA
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  show a * (∑ s ∈ C.states, C.prob s * w s b) + k = ∑ s ∈ C.states, C.prob s * (a * w s b + k)
  have : ∑ s ∈ C.states, C.prob s * (a * w s b + k) =
      a * ∑ s ∈ C.states, C.prob s * w s b + k * ∑ s ∈ C.states, C.prob s := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [this, hP]
  ring

end VeilRobust
end Lex
