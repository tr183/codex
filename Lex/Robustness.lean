/-
Lex.Robustness: how much error a comparison behind the veil withstands.

1. **A sure baseline** (`sure_baseline`, `prefers_sure_iff`). Every chooser weakly prefers a lottery to a sure outcome `b`
   exactly when the lottery never falls below `b`. For laws: against a law that gives everyone `b`, a law is preferred by
   every chooser exactly when no being in any state falls below `b`. A risky law with a higher average is not rejected;
   the choosers are split.
2. **Clean records do not certify** (`no_certificate`). A test of `n` trials that certifies "never falls below" with a
   chance of at most `α` whenever a fall is possible, however unlikely, certifies it with a chance of at most `α` when
   no fall is possible. A finite clean record alone therefore cannot establish the premise.
3. **The largest objection** (`objection_iff`). Among choosers whose valuation rises by at most one unit per unit of
   welfare, none loses more than `δ` by a change exactly when the expected shortfall rises by at most `δ` at each level
   that occurs under the old distribution. With `δ = 0` this is the veil's weak test.
4. **Error** (`objection_transport`). If the welfare figures are wrong by `ρ` and `ρ'` on average, the largest objection is
   wrong by at most `ρ + ρ'`.
5. **The scale of welfare** (`scale_necessary`, `scale_sufficient`). The comparisons survive a change of the common scale of
   welfare exactly when the change is a shift and a positive rescaling.
6. **Weights** (`every_weight_iff`, `robust_weights`, `weight_region`). Required to hold under every positive weighting of
   the positions, the test collapses into "nobody is worse off". Over the weightings spanned by finitely many, it holds
   if it holds at each of these.

A small objection is not thereby a permitted one: the contract rejects nothing by size.
-/
import Lex.VeilCheck
import Lex.ContinuumExistence

open Finset Filter Topology

namespace Lex.Robustness

open Application VeilCheck

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ## 1. A sure baseline -/

/-- **Against a sure outcome, every chooser agrees only if nothing falls below it.** -/
theorem sure_baseline {p x : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (b : ℝ) :
    (∀ φ, Chooser φ → EV φ p (fun _ => b) ≤ EV φ p x) ↔ ∀ i, 0 < p i → b ≤ x i := by
  constructor
  · intro h i hi
    by_contra hlt
    push Not at hlt
    refine absurd (h _ (chooser_min b)) (not_le.2 ?_)
    unfold EV
    refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (hp j)) ⟨i, mem_univ i, ?_⟩
    · simp
    · refine mul_lt_mul_of_pos_left ?_ hi
      simpa using hlt
  · intro h φ hφ
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (hp i).eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (hφ.1 (h i h0)) h0.le

/-- **For laws.** Against a law that gives every being `b` in every state, every chooser weakly prefers `l` exactly when no
being falls below `b` under `l` in any state. -/
theorem prefers_sure_iff {W : World} {C : Contract W} {l l' : C.Law} {b : ℝ} (hs : ∀ s a, C.welfare l' s a = b) :
    C.Prefers l l' ↔ ∀ s a, b ≤ C.welfare l s a := by
  constructor
  · intro h s a
    by_contra hlt
    push Not at hlt
    obtain ⟨T, hT, ha⟩ := (h.and (eventually_ge_atTop (W.gen a))).exists
    refine absurd (hT _ (chooser_min b)) (not_le.2 ?_)
    have hw : ∀ s a, 0 < C.prob s * C.chance a := fun s a => mul_pos (C.prob_pos s) (C.chance_pos a)
    unfold Contract.value
    simp only [hs]
    refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hw s a).le)
      ⟨s, C.mem_states s, Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left ?_ (hw s a).le)
        ⟨a, W.mem_upto.2 ha, mul_lt_mul_of_pos_left ?_ (hw s a)⟩⟩
    · simp
    · simp
    · simpa using hlt
  · intro h
    refine Contract.Prefers.of_forall fun T φ hφ => ?_
    unfold Contract.value
    simp only [hs]
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (h s a)) (mul_pos (C.prob_pos s) (C.chance_pos a)).le

/-! ## 2. Clean records do not certify -/

/-- The chance that a test certifies: in each of `n` independent trials the fall occurs with chance `ε` (the outcome
`false`), and on the record `ω` the test certifies with chance `t ω`. -/
def certifies {n : ℕ} (t : (Fin n → Bool) → ℝ) (ε : ℝ) : ℝ :=
  ∑ ω : Fin n → Bool, (∏ i, if ω i then 1 - ε else ε) * t ω

/-- Where no fall is possible the chance is that of certifying on the clean record. -/
theorem certifies_zero {n : ℕ} (t : (Fin n → Bool) → ℝ) : certifies t 0 = t fun _ => true := by
  unfold certifies
  rw [Finset.sum_eq_single fun _ => true]
  · simp
  · intro ω _ hω
    obtain ⟨i, hi⟩ : ∃ i, ω i = false := by
      by_contra h
      push Not at h
      exact hω (funext fun i => by simpa using h i)
    rw [Finset.prod_eq_zero (mem_univ i) (by simp [hi]), zero_mul]
  · simp

/-- **A finite clean record cannot certify that a fall is impossible.** A test that errs with a chance of at most `α`
whenever a fall is possible certifies with a chance of at most `α` when it is not. -/
theorem no_certificate {n : ℕ} (t : (Fin n → Bool) → ℝ) {α : ℝ}
    (h : ∀ ε, 0 < ε → ε < 1 → certifies t ε ≤ α) : certifies t 0 ≤ α := by
  have hc : Continuous (certifies t) := by
    unfold certifies
    refine continuous_finsetSum _ fun ω _ => Continuous.mul (f := fun ε : ℝ => ∏ i, if ω i then 1 - ε else ε)
      (continuous_finsetProd _ fun i _ => ?_) continuous_const
    split_ifs
    · fun_prop
    · fun_prop
  have ht : Tendsto (certifies t) (𝓝[>] 0) (𝓝 (certifies t 0)) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε using h ε hε.1 hε.2

/-- Any chance of a fall, however small, splits the choosers against a sure baseline. -/
theorem rare_fall {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ¬ ∀ φ, Chooser φ → EV φ ![1 - ε, ε] (fun _ => 0) ≤ EV φ ![1 - ε, ε] ![1, -1] := by
  rw [sure_baseline (fun i => by fin_cases i <;> simp <;> linarith)]
  intro h
  have := h 1 (by simpa using h0)
  norm_num at this

/-! ## 3. The largest objection -/

/-- A chooser measured in units of welfare: its valuation rises by at most one for each unit. -/
def UnitChooser (φ : ℝ → ℝ) : Prop := Chooser φ ∧ ∀ x y, x ≤ y → φ y - φ x ≤ y - x

theorem unitChooser_min (t : ℝ) : UnitChooser fun x => min x t := by
  refine ⟨chooser_min t, fun x y h => ?_⟩
  show min y t - min x t ≤ y - x
  rcases le_total x t with h1 | h1
  · rw [min_eq_left h1]; linarith [min_le_left y t]
  · rw [min_eq_right h1, min_eq_right (h1.trans h)]; linarith

/-- If the expected shortfall rises by at most `δ` at every level of the old distribution, it does so everywhere. -/
theorem shortfall_le_add {pa a : ι → ℝ} {pb b : κ → ℝ} (hpa : ∀ i, 0 ≤ pa i) (hpb : ∀ j, 0 ≤ pb j)
    (hW : ∑ i, pa i = ∑ j, pb j) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ j, shortfall (b j) pa a ≤ shortfall (b j) pb b + δ)
    (t : ℝ) : shortfall t pa a ≤ shortfall t pb b + δ := by
  classical
  rcases isEmpty_or_nonempty κ with he | hne
  · have h0 : ∑ i, pa i = 0 := by rw [hW]; simp
    have hz : ∀ i, pa i = 0 := fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hpa i).1 h0 i (mem_univ i)
    refine le_of_eq_of_le ?_ (add_nonneg (shortfall_nonneg hpb t b) hδ)
    exact Finset.sum_eq_zero fun i _ => by rw [hz i, zero_mul]
  by_cases hlo : ∃ j, b j ≤ t
  · obtain ⟨jl, hjl, hmax⟩ := (univ.filter fun j => b j ≤ t).exists_max_image b (by
      obtain ⟨j, hj⟩ := hlo; exact ⟨j, by simp [hj]⟩)
    replace hjl : b jl ≤ t := (Finset.mem_filter.1 hjl).2
    by_cases hhi : ∃ j, t < b j
    · obtain ⟨jh, hjh, hmin⟩ := (univ.filter fun j => t < b j).exists_min_image b (by
        obtain ⟨j, hj⟩ := hhi; exact ⟨j, by simp [hj]⟩)
      replace hjh : t < b jh := (Finset.mem_filter.1 hjh).2
      have hpos : 0 < b jh - b jl := by linarith
      have hgap : ∀ j, b j ≤ b jl ∨ b jh ≤ b j := fun j => by
        rcases le_or_gt (b j) t with hj | hj
        · exact Or.inl (hmax j (by simp [hj]))
        · exact Or.inr (hmin j (by simp [hj]))
      have hc : 0 ≤ (b jh - t) / (b jh - b jl) := div_nonneg (by linarith) hpos.le
      have hd : 0 ≤ (t - b jl) / (b jh - b jl) := div_nonneg (by linarith) hpos.le
      have h1 : (b jh - t) / (b jh - b jl) + (t - b jl) / (b jh - b jl) = 1 := by field_simp; ring
      have ht : t = (b jh - t) / (b jh - b jl) * b jl + (t - b jl) / (b jh - b jl) * b jh := by field_simp; ring
      rw [ht, shortfall_linear pb b hc hd h1 (by linarith) hgap]
      refine (shortfall_convex hpa a hc hd h1).trans ((add_le_add (mul_le_mul_of_nonneg_left (h jl) hc)
        (mul_le_mul_of_nonneg_left (h jh) hd)).trans (le_of_eq ?_))
      linear_combination δ * h1
    · have hall : ∀ j, b j ≤ b jl := fun j => hmax j (by simpa using not_lt.1 fun hj => hhi ⟨j, hj⟩)
      rw [shortfall_top pb b hjl hall, ← hW]
      linarith [shortfall_add_le hpa a hjl, h jl]
  · obtain ⟨j0, -, hmin⟩ := (univ : Finset κ).exists_min_image b univ_nonempty
    have h0 : t ≤ b j0 := le_of_lt (not_le.1 fun hj => hlo ⟨j0, hj⟩)
    have hz : shortfall (b j0) pb b = 0 := Finset.sum_eq_zero fun j _ => by
      rw [max_eq_right (by linarith [hmin j (mem_univ j)]), mul_zero]
    linarith [shortfall_mono hpa a h0, h j0, shortfall_nonneg hpb t b]

theorem ev_min (t : ℝ) (p x : ι → ℝ) : EV (fun y => min y t) p x = t * ∑ i, p i - shortfall t p x := by
  unfold EV shortfall
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [min_eq_sub_max]; ring

/-- A valuation written in thresholds, averaged over a distribution: its value in expected shortfalls. -/
theorem ev_rep {φ : ℝ → ℝ} {s E : Finset ℝ} {c : ℝ} {d : ℝ → ℝ} (hrep : ∀ v ∈ s, φ v = c + ∑ z ∈ E, d z * min v z)
    {p x : ι → ℝ} (hx : ∀ i, x i ∈ s) :
    EV φ p x = c * ∑ i, p i + ∑ z ∈ E, d z * (z * ∑ i, p i - shortfall z p x) := by
  simp only [← ev_min]
  unfold EV
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hrep _ (hx i), mul_add, Finset.mul_sum, mul_comm (p i) c]
  congr 1
  exact Finset.sum_congr rfl fun z _ => by ring

/-- A bound on the rise of the shortfall bounds every unit chooser's loss. -/
theorem loss_le {pa a : ι → ℝ} {pb b : κ → ℝ} (hW : ∑ i, pa i = ∑ j, pb j) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ t, shortfall t pa a ≤ shortfall t pb b + δ) {φ : ℝ → ℝ} (hφ : UnitChooser φ) :
    EV φ pb b ≤ EV φ pa a + δ := by
  classical
  set s : Finset ℝ := univ.image a ∪ univ.image b with hs
  have ha : ∀ i, a i ∈ s := fun i => mem_union_left _ (mem_image_of_mem a (mem_univ i))
  have hb : ∀ j, b j ∈ s := fun j => mem_union_right _ (mem_image_of_mem b (mem_univ j))
  rcases s.eq_empty_or_nonempty with he | hne
  · have h1 : IsEmpty ι := ⟨fun i => by simpa [he] using ha i⟩
    have h2 : IsEmpty κ := ⟨fun j => by simpa [he] using hb j⟩
    simp [EV, hδ]
  obtain ⟨c, d, hd, -, hrep⟩ := ContinuumExistence.chooser_rep hφ.1 s hne
  set E := s.erase (s.min' hne) with hE
  -- the weights add up to at most one
  have hsum : ∑ z ∈ E, d z ≤ 1 := by
    rcases E.eq_empty_or_nonempty with he | hEne
    · simp [he]
    · have hm : s.min' hne ∈ s := s.min'_mem hne
      have hm2 : E.min' hEne ∈ E := E.min'_mem hEne
      have hlt : s.min' hne < E.min' hEne :=
        lt_of_le_of_ne (s.min'_le _ (mem_of_mem_erase hm2)) (ne_of_mem_erase hm2).symm
      have h1 := hφ.2 _ _ hlt.le
      have e1 : ∑ z ∈ E, d z * min (E.min' hEne) z = (∑ z ∈ E, d z) * E.min' hEne := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun z hz => by rw [min_eq_left (E.min'_le z hz)]
      have e2 : ∑ z ∈ E, d z * min (s.min' hne) z = (∑ z ∈ E, d z) * s.min' hne := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun z hz => by rw [min_eq_left (s.min'_le z (mem_of_mem_erase hz))]
      rw [hrep _ (mem_of_mem_erase hm2), hrep _ hm, e1, e2] at h1
      have h2 : 0 < E.min' hEne - s.min' hne := by linarith
      by_contra hgt
      push Not at hgt
      nlinarith [mul_lt_mul_of_pos_right hgt h2]
  rw [ev_rep hrep ha, ev_rep hrep hb, hW]
  have h1 : ∑ z ∈ E, d z * (z * ∑ j, pb j - shortfall z pb b) ≤
      ∑ z ∈ E, (d z * (z * ∑ j, pb j - shortfall z pa a) + d z * δ) :=
    Finset.sum_le_sum fun z _ => by nlinarith [mul_le_mul_of_nonneg_left (h z) (hd z)]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
  nlinarith [mul_le_mul_of_nonneg_right hsum hδ]

/-- **The largest objection is a finite maximum.** No unit chooser loses more than `δ` by the change from `b` to `a` exactly
when `a`'s expected shortfall exceeds `b`'s by at most `δ` at each level that occurs under `b`. -/
theorem objection_iff {pa a : ι → ℝ} {pb b : κ → ℝ} (hpa : ∀ i, 0 ≤ pa i) (hpb : ∀ j, 0 ≤ pb j)
    (hW : ∑ i, pa i = ∑ j, pb j) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ φ, UnitChooser φ → EV φ pb b ≤ EV φ pa a + δ) ↔
      ∀ j, shortfall (b j) pa a ≤ shortfall (b j) pb b + δ := by
  constructor
  · intro h j
    have := h _ (unitChooser_min (b j))
    rw [ev_min, ev_min, hW] at this
    linarith
  · exact fun h φ hφ => loss_le hW hδ (shortfall_le_add hpa hpb hW hδ h) hφ

/-! ## 4. Error -/

/-- Welfare figures wrong by `ρ` on average move an expected shortfall by at most `ρ`. The positions pair the true
figures `x` with the estimates `y`, so any coupling of the two distributions may be used. -/
theorem shortfall_error {p x y : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {ρ : ℝ} (h : ∑ i, p i * |x i - y i| ≤ ρ) (t : ℝ) :
    shortfall t p x ≤ shortfall t p y + ρ := by
  refine le_trans ?_ (add_le_add_right h _)
  unfold shortfall
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (max_le ?_ (by positivity)) (hp i)
  linarith [le_max_left (t - y i) 0, neg_abs_le (x i - y i)]

/-- **Error carries over one for one.** If no unit chooser would lose more than `δ` on the estimated figures, none loses
more than `δ + ρ + ρ'` on the true ones. -/
theorem objection_transport {pa a a' : ι → ℝ} {pb b b' : κ → ℝ} (hpa : ∀ i, 0 ≤ pa i) (hpb : ∀ j, 0 ≤ pb j)
    (hW : ∑ i, pa i = ∑ j, pb j) {δ ρ ρ' : ℝ} (hδ : 0 ≤ δ) (hρ : ∑ i, pa i * |a i - a' i| ≤ ρ)
    (hρ' : ∑ j, pb j * |b j - b' j| ≤ ρ') (h : ∀ φ, UnitChooser φ → EV φ pb b' ≤ EV φ pa a' + δ) :
    ∀ φ, UnitChooser φ → EV φ pb b ≤ EV φ pa a + (δ + ρ + ρ') := by
  have h0 : 0 ≤ ρ := le_trans (Finset.sum_nonneg fun i _ => mul_nonneg (hpa i) (abs_nonneg _)) hρ
  have h0' : 0 ≤ ρ' := le_trans (Finset.sum_nonneg fun i _ => mul_nonneg (hpb i) (abs_nonneg _)) hρ'
  have h1 := shortfall_le_add hpa hpb hW hδ ((objection_iff hpa hpb hW hδ).1 h)
  intro φ hφ
  refine loss_le hW (by positivity) (fun t => ?_) hφ
  have h2 := shortfall_error hpa hρ t
  have h3 := shortfall_error (x := b') (y := b) hpb (by simpa only [abs_sub_comm] using hρ') t
  linarith [h1 t]

/-! ## 5. The scale of welfare -/

/-- **Only a shift and a positive rescaling leave the comparisons alone.** If a strictly increasing change of scale that
reaches every level keeps, in both directions, every comparison of a sure outcome with a lottery of two outcomes, it has
the form `w ↦ a w + b` with `a > 0`. -/
theorem scale_necessary {h : ℝ → ℝ} (hm : StrictMono h) (hs : Function.Surjective h)
    (hk : ∀ x y z c : ℝ, 0 ≤ c → c ≤ 1 →
      ((∀ φ, Chooser φ → c * φ x + (1 - c) * φ y ≤ φ z) ↔
        ∀ φ, Chooser φ → c * φ (h x) + (1 - c) * φ (h y) ≤ φ (h z))) :
    ∃ a b, 0 < a ∧ ∀ w, h w = a * w + b := by
  have mean : ∀ x y c : ℝ, 0 ≤ c → c ≤ 1 → ∀ φ, Chooser φ → c * φ x + (1 - c) * φ y ≤ φ (c * x + (1 - c) * y) :=
    fun x y c h0 h1 φ hφ => by
      simpa using hφ.2.2 (Set.mem_univ x) (Set.mem_univ y) h0 (sub_nonneg.2 h1) (by ring)
  have lin : ∀ x y c : ℝ, 0 ≤ c → c ≤ 1 → h (c * x + (1 - c) * y) = c * h x + (1 - c) * h y := by
    intro x y c h0 h1
    refine le_antisymm ?_ ?_
    · obtain ⟨z, hz⟩ := hs (c * h x + (1 - c) * h y)
      have := (hk x y z c h0 h1).2 (by rw [hz]; exact mean _ _ c h0 h1) id chooser_id
      rw [← hz]
      exact hm.monotone this
    · exact (hk x y _ c h0 h1).1 (mean x y c h0 h1) id chooser_id
  refine ⟨h 1 - h 0, h 0, sub_pos.2 (hm zero_lt_one), fun w => ?_⟩
  rcases le_or_gt w 0 with hw | hw
  · have hpos : 0 < 1 - w := by linarith
    have := lin w 1 (1 / (1 - w)) (by positivity) (by rw [div_le_one hpos]; linarith)
    rw [show 1 / (1 - w) * w + (1 - 1 / (1 - w)) * 1 = 0 by field_simp; ring] at this
    field_simp at this
    linarith
  · rcases le_or_gt w 1 with hw1 | hw1
    · have := lin 1 0 w hw.le hw1
      rw [show w * 1 + (1 - w) * 0 = w by ring] at this
      linarith
    · have := lin w 0 (1 / w) (by positivity) (by rw [div_le_one hw]; exact hw1.le)
      rw [show 1 / w * w + (1 - 1 / w) * 0 = 1 by field_simp; ring] at this
      field_simp at this
      linarith

theorem chooser_affine {φ : ℝ → ℝ} (hφ : Chooser φ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : Chooser fun w => φ (a * w + b) := by
  refine ⟨fun x y h => hφ.1 (by nlinarith), convex_univ, fun x _ y _ c d hc hd hcd => ?_⟩
  have := hφ.2.2 (Set.mem_univ (a * x + b)) (Set.mem_univ (a * y + b)) hc hd hcd
  simp only [smul_eq_mul] at this ⊢
  refine this.trans (le_of_eq (congrArg φ ?_))
  linear_combination b * hcd

/-- **A shift and a positive rescaling do leave them alone**, for all finite distributions. -/
theorem scale_sufficient {pa a : ι → ℝ} {pb b : κ → ℝ} {r : ℝ} (hr : 0 < r) (c : ℝ) :
    (∀ φ, Chooser φ → EV φ pb (fun j => r * b j + c) ≤ EV φ pa fun i => r * a i + c) ↔
      ∀ φ, Chooser φ → EV φ pb b ≤ EV φ pa a := by
  constructor
  · intro h φ hφ
    have := h _ (chooser_affine hφ (inv_nonneg.2 hr.le) (-(r⁻¹ * c)))
    unfold EV at this ⊢
    have e : ∀ w, r⁻¹ * (r * w + c) + -(r⁻¹ * c) = w := fun w => by field_simp; ring
    simpa only [e] using this
  · exact fun h φ hφ => h _ (chooser_affine hφ hr.le c)

/-! ## 6. Weights -/

/-- **Under every positive weighting, only "nobody is worse off" passes.** -/
theorem every_weight_iff (x y : ι → ℝ) :
    (∀ p : ι → ℝ, (∀ i, 0 < p i) → ∀ φ, Chooser φ → EV φ p x ≤ EV φ p y) ↔ ∀ i, x i ≤ y i := by
  classical
  constructor
  · intro h i
    by_contra hlt
    push Not at hlt
    set R := ∑ j ∈ univ.erase i, (x j - y j) with hR
    have hg : 0 < x i - y i := by linarith
    have := h (fun j => if j = i then |R| / (x i - y i) + 1 else 1)
      (fun j => by split_ifs <;> positivity) id chooser_id
    have h2 : 0 ≤ ∑ j, (if j = i then |R| / (x i - y i) + 1 else 1) * (y j - x j) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact sub_nonneg.2 this
    rw [← Finset.add_sum_erase _ _ (mem_univ i), ite_eq_left rfl] at h2
    have h3 : ∑ j ∈ univ.erase i, (if j = i then |R| / (x i - y i) + 1 else 1) * (y j - x j) = -R := by
      rw [hR, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj)]; ring
    have h4 : (|R| / (x i - y i) + 1) * (y i - x i) = -|R| - (x i - y i) := by field_simp; ring
    rw [h3, h4] at h2
    linarith [neg_abs_le R]
  · exact fun h p hp φ hφ => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hφ.1 (h i)) (hp i).le

/-- The weightings under which every chooser weakly prefers `y` to `x`. -/
def supports (x y : ι → ℝ) : Set (ι → ℝ) := {p | ∀ φ, Chooser φ → EV φ p x ≤ EV φ p y}

/-- **Checking finitely many weightings covers all those they span.** -/
theorem robust_weights {x y : ι → ℝ} {V : Set (ι → ℝ)} (h : V ⊆ supports x y) :
    convexHull ℝ V ⊆ supports x y := by
  refine convexHull_min h fun p hp q hq c d hc hd _ φ hφ => ?_
  have e : ∀ z : ι → ℝ, EV φ (c • p + d • q) z = c * EV φ p z + d * EV φ q z := fun z => by
    unfold EV
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, e]
  exact add_le_add (mul_le_mul_of_nonneg_left (hp φ hφ) hc) (mul_le_mul_of_nonneg_left (hq φ hφ) hd)

/-- **An example.** The change from `(0, 4)` to `(2, 2)` passes exactly when the first position, the poorer, has at least
half the weight. -/
theorem weight_region {α : ℝ} (_h1 : α ≤ 1) : ![α, 1 - α] ∈ supports ![0, 4] ![2, 2] ↔ 1 / 2 ≤ α := by
  unfold supports EV
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h
    have := h id chooser_id
    simp only [id] at this
    linarith
  · intro h φ hφ
    have h2 := hφ.2.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (4 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at h2
    have h3 : φ 0 ≤ φ 4 := hφ.1 (by norm_num)
    nlinarith

end Lex.Robustness
