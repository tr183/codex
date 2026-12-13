/-
Lex.ModelPriors: which priors the test across admitted models of the world speaks for, and rejection whatever the
prior (Constitution Article 140(2), (3), (5); an outside review of 13 December 2026).

`Lex.ModelCertify` pools the choosers: a chooser is a pair (valuation, prior), and one law is certified over another
when every pair weakly prefers it and some pair strictly. Here each probability is taken by itself.

1. **Every admitted model has some weight** (`certified_iff_fullSupport`). A law is certified over another exactly when
   it is superior to it (every chooser weakly, some chooser strictly: Article 1(2)) under every prior that gives each
   admitted model a positive weight. So the pooled test is Article 1(2) itself, applied at each such prior, and it
   never conflicts with the test under an agreed prior of that kind. It holds for any positive weights, normalised or
   not (`certified_superior_pos`): weighting a model by its probability times the beings in it changes nothing.
2. **The limits of that premise.** With priors that give a model no weight, superiority under every prior is the
   model-by-model rule, strict in every model (`superior_allPriors_iff_modelwise`). Over a continuum of models, a
   strict preference in one model of probability zero is worth nothing (`null_model_tie`). A chooser who judges a law
   by its worst model never objects to a certified law (`worst_weak`) but may be indifferent, all such choosers at once
   (`worst_tie`): that a chooser weighs the models by a probability is a premise.
3. **Rejection whatever the prior** (`RejectedEvery`). A law can be beaten at every prior by a law that varies with the
   prior, while no single law is certified over it (`review_rejectedEvery`, `review_not_certified`). A certified
   improvement rejects at every prior (`certified_rejectedEvery`), and on a finite nonempty menu some law is always
   left (`exists_not_rejectedEvery`).
-/
import Lex.ModelCertify
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.WellFoundedSet

open Finset

namespace ModelPriors

open Lex ModelCertify

variable {n : ℕ}

/-- Article 1(2) at the weights `w` over the models: every chooser weakly prefers `a`, some chooser strictly. -/
def SuperiorAt (w : Fin n → ℝ) (a b : Fin n → (ℝ → ℝ) → ℝ) : Prop :=
  (∀ φ, Chooser φ → priorValue w b φ ≤ priorValue w a φ) ∧
    ∃ φ, Chooser φ ∧ priorValue w b φ < priorValue w a φ

/-! ## 1. Every admitted model has some weight -/

/-- **A certified law is superior at any positive weights**, normalised or not. -/
theorem certified_superior_pos {a b : Fin n → (ℝ → ℝ) → ℝ} (h : Certified a b) {w : Fin n → ℝ}
    (hw : ∀ m, 0 < w m) : SuperiorAt w a b := by
  obtain ⟨hweak, m, φ, hφ, hlt⟩ := (certified_iff a b).1 h
  refine ⟨fun ψ hψ => sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hweak k ψ hψ) (hw k).le, φ, hφ, ?_⟩
  exact sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hweak k φ hφ) (hw k).le)
    ⟨m, mem_univ m, mul_lt_mul_of_pos_left hlt (hw m)⟩

/-- The point prior on `m` mixed with the uniform prior, the latter with weight `e`. -/
noncomputable def mix (e : ℝ) (m : Fin n) : Fin n → ℝ := fun k => (1 - e) * point m k + e * (1 / n)

theorem mix_isPrior (hn : 0 < n) {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) (m : Fin n) : IsPrior (mix e m) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨fun k => add_nonneg (mul_nonneg (by linarith) ((point_isPrior m).1 k)) (by positivity), ?_⟩
  simp only [mix, sum_add_distrib, ← mul_sum, (point_isPrior m).2]
  simp [hn']

theorem mix_pos (hn : 0 < n) {e : ℝ} (h0 : 0 < e) (h1 : e ≤ 1) (m k : Fin n) : 0 < mix e m k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ((point_isPrior m).1 k)) (by positivity)

theorem priorValue_mix (e : ℝ) (m : Fin n) (v : Fin n → (ℝ → ℝ) → ℝ) (φ : ℝ → ℝ) :
    priorValue (mix e m) v φ = (1 - e) * v m φ + e * (1 / n * ∑ k, v k φ) := by
  simp only [priorValue, mix, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, sum_point]

/-- **Certified exactly when superior at every prior that gives each admitted model a positive weight.** -/
theorem certified_iff_fullSupport (hn : 0 < n) (a b : Fin n → (ℝ → ℝ) → ℝ) :
    Certified a b ↔ ∀ π, IsPrior π → (∀ m, 0 < π m) → SuperiorAt π a b := by
  refine ⟨fun h π _ hpos => certified_superior_pos h hpos, fun h => ?_⟩
  have hweak : WeakEvery a b := by
    intro m φ hφ
    by_contra hlt
    push Not at hlt
    set d := b m φ - a m φ with hd
    have hdpos : 0 < d := by rw [hd]; linarith
    set s := 1 / (n : ℝ) * ∑ k, a k φ - 1 / (n : ℝ) * ∑ k, b k φ with hs
    have hden : 0 < 2 * (|s| + d) := by positivity
    set e := d / (2 * (|s| + d)) with he
    have he0 : 0 < e := div_pos hdpos hden
    have he1 : e ≤ 1 := by
      rw [he, div_le_one hden]
      linarith [abs_nonneg s]
    have hkey : e * (|s| + d) = d / 2 := by
      rw [he]; field_simp
    have := (h (mix e m) (mix_isPrior hn he0.le he1 m) (mix_pos hn he0 he1 m)).1 φ hφ
    rw [priorValue_mix, priorValue_mix] at this
    have hes : e * s ≤ e * |s| := mul_le_mul_of_nonneg_left (le_abs_self s) he0.le
    have h1 : 0 ≤ (1 - e) * (a m φ - b m φ) + e * s := by rw [hs]; linarith
    have h2 : (1 - e) * (a m φ - b m φ) = -d + e * d := by rw [hd]; ring
    have h3 : e * (|s| + d) = e * |s| + e * d := by ring
    linarith
  obtain ⟨φ, hφ, hlt⟩ := (h (mix 1 ⟨0, hn⟩) (mix_isPrior hn zero_le_one le_rfl _)
    (mix_pos hn one_pos le_rfl _)).2
  rw [Certified, allPriors_weak_iff]
  exact ⟨hweak, _, mix_isPrior hn zero_le_one le_rfl _, φ, hφ, hlt⟩

/-! ## 2. The limits of the premise -/

/-- **With priors that may give a model no weight**, superiority at every prior is the model-by-model rule. -/
theorem superior_allPriors_iff_modelwise (a b : Fin n → (ℝ → ℝ) → ℝ) :
    (∀ π, IsPrior π → SuperiorAt π a b) ↔ Modelwise a b := by
  constructor
  · intro h m
    simpa [SuperiorAt, priorValue, sum_point] using h (point m) (point_isPrior m)
  · intro h π hπ
    refine ⟨fun φ hφ => sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ((h m).1 φ hφ) (hπ.1 m), ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, 0 < π m := by
      by_contra hne
      push Not at hne
      have : ∑ m, π m ≤ 0 := sum_nonpos fun m _ => hne m
      linarith [hπ.2]
    obtain ⟨φ, hφ, hlt⟩ := (h m).2
    exact ⟨φ, hφ, sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left ((h k).1 φ hφ) (hπ.1 k))
      ⟨m, mem_univ m, mul_lt_mul_of_pos_left hlt hm⟩⟩

/-- **A model of probability zero**: over the models `[0, 1]`, uniformly weighted, a law that gives 10 at the model 0
and 5 elsewhere is worth to every valuation what the law that gives 5 everywhere is. -/
theorem null_model_tie (φ : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, φ (if t = 0 then 10 else 5) = ∫ _t in (0 : ℝ)..1, φ 5 := by
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
  rw [Set.uIoc_of_le zero_le_one] at ht
  simp [ht.1.ne']

/-- **A chooser who judges a law by its worst model never objects to a certified law.** -/
theorem worst_weak {a b : Fin n → (ℝ → ℝ) → ℝ} (h : Certified a b) (hne : (univ : Finset (Fin n)).Nonempty)
    {φ : ℝ → ℝ} (hφ : Chooser φ) :
    univ.inf' hne (fun m => b m φ) ≤ univ.inf' hne (fun m => a m φ) :=
  (le_inf'_iff hne _).2 fun m hm => (inf'_le _ hm).trans (((certified_iff a b).1 h).1 m φ hφ)

/-- **But may be indifferent, every such chooser at once**: 10 against 5 in the first model, 1 in the second under
both laws. The first law is certified, and worth `φ 1` in its worst model, like the second, to every chooser. -/
theorem worst_tie :
    Certified (single ![10, 1]) (single ![5, 1]) ∧
      ∀ φ, Chooser φ → min (single ![10, 1] 0 φ) (single ![10, 1] 1 φ)
        = min (single ![5, 1] 0 φ) (single ![5, 1] 1 φ) := by
  refine ⟨(certified_iff _ _).2 ⟨fun m φ hφ => ?_, 0, id, chooser_id, by simp [single]; norm_num⟩, fun φ hφ => ?_⟩
  · fin_cases m
    · exact hφ.1 (by norm_num : (5 : ℝ) ≤ 10)
    · simp [single]
  · have h1 : φ 1 ≤ φ 10 := hφ.1 (by norm_num)
    have h2 : φ 1 ≤ φ 5 := hφ.1 (by norm_num)
    simp [single, h1, h2]

/-! ## 3. Rejection whatever the prior -/

variable {L : Type*}

/-- Rejected at the weights `w`: some law of the menu is superior to `l` there. -/
def RejectedAt (w : Fin n → ℝ) (E : Set L) (v : L → Fin n → (ℝ → ℝ) → ℝ) (l : L) : Prop :=
  ∃ l' ∈ E, SuperiorAt w (v l') (v l)

/-- Rejected whatever the prior, each admitted model having some weight. The law that beats `l` may vary with it. -/
def RejectedEvery (E : Set L) (v : L → Fin n → (ℝ → ℝ) → ℝ) (l : L) : Prop :=
  ∀ π, IsPrior π → (∀ m, 0 < π m) → RejectedAt π E v l

/-- A certified improvement on the menu rejects at every prior. -/
theorem certified_rejectedEvery {E : Set L} {v : L → Fin n → (ℝ → ℝ) → ℝ} {l l' : L} (hl' : l' ∈ E)
    (h : Certified (v l') (v l)) : RejectedEvery E v l :=
  fun _ _ hpos => ⟨l', hl', certified_superior_pos h hpos⟩

theorem superiorAt_irrefl (w : Fin n → ℝ) (a : Fin n → (ℝ → ℝ) → ℝ) : ¬ SuperiorAt w a a :=
  fun h => by obtain ⟨φ, -, hlt⟩ := h.2; exact lt_irrefl _ hlt

theorem superiorAt_trans {w : Fin n → ℝ} {a b c : Fin n → (ℝ → ℝ) → ℝ} (h1 : SuperiorAt w a b)
    (h2 : SuperiorAt w b c) : SuperiorAt w a c := by
  refine ⟨fun φ hφ => (h2.1 φ hφ).trans (h1.1 φ hφ), ?_⟩
  obtain ⟨φ, hφ, hlt⟩ := h1.2
  exact ⟨φ, hφ, (h2.1 φ hφ).trans_lt hlt⟩

/-- At any weights, a finite nonempty menu has a law not rejected there. -/
theorem exists_not_rejectedAt (w : Fin n → ℝ) {E : Set L} (hfin : E.Finite) (hne : E.Nonempty)
    (v : L → Fin n → (ℝ → ℝ) → ℝ) : ∃ l ∈ E, ¬ RejectedAt w E v l := by
  let r : L → L → Prop := fun x y => SuperiorAt w (v x) (v y)
  have : IsStrictOrder L r :=
    { irrefl := fun x => superiorAt_irrefl w (v x), trans := fun _ _ _ h1 h2 => superiorAt_trans h1 h2 }
  have hwf : E.WellFoundedOn r := hfin.wellFoundedOn
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨⟨x, hx⟩, -, hmin⟩ := WellFounded.has_min hwf Set.univ ⟨⟨x0, hx0⟩, trivial⟩
  exact ⟨x, hx, fun ⟨y, hy, hsup⟩ => hmin ⟨y, hy⟩ trivial hsup⟩

/-- **Some law is always left**: on a finite nonempty menu, a law not rejected at one prior that gives each model some
weight is not rejected whatever the prior. -/
theorem exists_not_rejectedEvery (hn : 0 < n) {E : Set L} (hfin : E.Finite) (hne : E.Nonempty)
    (v : L → Fin n → (ℝ → ℝ) → ℝ) : ∃ l ∈ E, ¬ RejectedEvery E v l := by
  obtain ⟨l, hl, h⟩ := exists_not_rejectedAt (mix 1 ⟨0, hn⟩) hfin hne v
  exact ⟨l, hl, fun hr => h (hr _ (mix_isPrior hn zero_le_one le_rfl _) (mix_pos hn one_pos le_rfl _))⟩

/-- Two equal-chance positions, at welfare `x m` and `y m` in model `m`. -/
noncomputable def pair (x y : Fin 2 → ℝ) : Fin 2 → (ℝ → ℝ) → ℝ := fun m φ => (φ (x m) + φ (y m)) / 2

/-- The review's menu: `(0, 10)` in both models; `(6, 6)` then `(1, 8)`; `(1, 8)` then `(6, 6)`. -/
noncomputable def review : Fin 3 → Fin 2 → (ℝ → ℝ) → ℝ :=
  ![pair ![0, 0] ![10, 10], pair ![6, 1] ![6, 8], pair ![1, 6] ![8, 6]]

theorem chooser_bounds {φ : ℝ → ℝ} (hφ : Chooser φ) :
    φ 0 ≤ φ 10 ∧ 2 / 5 * φ 0 + 3 / 5 * φ 10 ≤ φ 6 ∧ 9 / 10 * φ 0 + 1 / 10 * φ 10 ≤ φ 1 ∧
      1 / 5 * φ 0 + 4 / 5 * φ 10 ≤ φ 8 := by
  have key := fun (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s + t = 1) =>
    hφ.2.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (10 : ℝ)) hs ht h
  refine ⟨hφ.1 (by norm_num), ?_, ?_, ?_⟩
  · have := key (2 / 5) (3 / 5) (by norm_num) (by norm_num) (by norm_num)
    norm_num [smul_eq_mul] at this; linarith
  · have := key (9 / 10) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    norm_num [smul_eq_mul] at this; linarith
  · have := key (1 / 5) (4 / 5) (by norm_num) (by norm_num) (by norm_num)
    norm_num [smul_eq_mul] at this; linarith

/-- **The first law is rejected at every prior**, the point priors included: by the second law where the first model
has at least an even chance, by the third otherwise. -/
theorem review_rejectedAt (π : Fin 2 → ℝ) (hπ : IsPrior π) : RejectedAt π Set.univ review 0 := by
  have hsum : π 0 + π 1 = 1 := by simpa [Fin.sum_univ_two] using hπ.2
  have h0 := hπ.1 0
  have h1 := hπ.1 1
  rcases le_total (1 / 2) (π 0) with hp | hp
  · refine ⟨1, trivial, fun φ hφ => ?_, id, chooser_id, ?_⟩
    · obtain ⟨b0, b6, b1, b8⟩ := chooser_bounds hφ
      have e : π 1 = 1 - π 0 := by linarith
      simp [priorValue, review, pair, Fin.sum_univ_two, e]
      rw [e] at h1
      nlinarith [mul_nonneg h0 (sub_nonneg.2 b6), mul_nonneg h1 (sub_nonneg.2 b1),
        mul_nonneg h1 (sub_nonneg.2 b8), mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 b0)]
    · simp [priorValue, review, pair, Fin.sum_univ_two]
      linarith
  · refine ⟨2, trivial, fun φ hφ => ?_, id, chooser_id, ?_⟩
    · obtain ⟨b0, b6, b1, b8⟩ := chooser_bounds hφ
      have e : π 1 = 1 - π 0 := by linarith
      simp [priorValue, review, pair, Fin.sum_univ_two, e]
      rw [e] at h1
      nlinarith [mul_nonneg h1 (sub_nonneg.2 b6), mul_nonneg h0 (sub_nonneg.2 b1),
        mul_nonneg h0 (sub_nonneg.2 b8), mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 b0)]
    · simp [priorValue, review, pair, Fin.sum_univ_two]
      linarith

theorem review_rejectedEvery : RejectedEvery Set.univ review 0 := fun π hπ _ => review_rejectedAt π hπ

/-- **Yet no law of the menu is certified over it**: each other law has a lower average in one of the models. -/
theorem review_not_certified (l : Fin 3) : ¬ Certified (review l) (review 0) := by
  rw [certified_iff]
  rintro ⟨hw, m, φ, -, hlt⟩
  fin_cases l
  · exact lt_irrefl _ hlt
  · have := hw 1 id chooser_id
    simp [review, pair] at this
    norm_num at this
  · have := hw 0 id chooser_id
    simp [review, pair] at this
    norm_num at this

end ModelPriors
