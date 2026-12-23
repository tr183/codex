import Lex.LevelRange

namespace Lex.MovePair

open Finset Contract FiniteLots

section Rule

variable {P Q z h y k : ℝ}

theorem move_weak_iff (hP : 0 < P) (hQ : 0 < Q) (hh : 0 < h) (hk : 0 < k) :
    Weak univ ![P, Q] ![z + h, y - k] ![z, y] ↔ Q * k ≤ P * h ∧ Q * k ≤ P * (y - z) ∧ k ≤ y - z := by
  rw [weak_iff_caps]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro H
    have h1 : Q * k ≤ P * h := by
      have := H (max (z + h) y)
      rw [min_eq_left (le_trans (by linarith) (le_max_left _ _)), min_eq_left (le_max_right _ _),
        min_eq_left (le_max_left _ _), min_eq_left (le_trans (by linarith) (le_max_right _ _))] at this
      linarith
    have hzy : z < y := by
      by_contra hc; push Not at hc
      have := H y
      rw [min_eq_right hc, min_self, min_eq_right (by linarith), min_eq_left (by linarith)] at this
      nlinarith [mul_pos hQ hk]
    refine ⟨h1, ?_, ?_⟩
    · have := H y
      rw [min_eq_left hzy.le, min_self, min_eq_left (by linarith : y - k ≤ y)] at this
      nlinarith [mul_le_mul_of_nonneg_left (min_le_right (z + h) y) hP.le]
    · by_contra hc; push Not at hc
      have := H z
      rw [min_self, min_eq_right hzy.le, min_eq_right (by linarith), min_eq_left (by linarith)] at this
      nlinarith [mul_pos hQ (by linarith : 0 < z - (y - k))]
  · rintro ⟨h1, h2, h3⟩ c
    rcases le_total c (y - k) with hc | hc
    · rw [min_eq_right (by linarith : c ≤ y), min_eq_right hc]
      nlinarith [mul_le_mul_of_nonneg_left (min_le_min_right c (by linarith : z ≤ z + h)) hP.le]
    · rw [min_eq_left hc, min_eq_left (by linarith : z ≤ c)]
      rcases le_total y c with hy | hy
      · rw [min_eq_left hy]
        rcases min_cases (z + h) c with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> nlinarith
      · rw [min_eq_right hy]
        rcases min_cases (z + h) c with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
        · nlinarith
        · rcases le_total Q P with hle | hle
          · nlinarith [mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 hc), mul_nonneg hP.le (by linarith : 0 ≤ y - k - z)]
          · nlinarith [mul_nonneg (sub_nonneg.2 hle) (by linarith : 0 ≤ y - c)]

theorem move_sup_iff (hP : 0 < P) (hQ : 0 < Q) (hh : 0 < h) (hk : 0 < k) :
    Sup univ ![P, Q] ![z + h, y - k] ![z, y] ↔
      (Q * k ≤ P * h ∧ Q * k ≤ P * (y - z) ∧ k ≤ y - z) ∧ ¬ (P = Q ∧ h = k ∧ y - z = k) := by
  have hw := move_weak_iff (z := z) (y := y) hP hQ hh hk
  constructor
  · intro H
    refine ⟨hw.1 H.1, ?_⟩
    rintro ⟨rfl, rfl, h3⟩
    obtain ⟨φ, -, hlt⟩ := H.2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hlt
    rw [show z + h = y by linarith, show y - h = z by linarith] at hlt
    linarith
  · rintro ⟨H, hne⟩
    refine sup_iff_caps.2 ⟨weak_iff_caps.1 (hw.2 H), ?_⟩
    obtain ⟨h1, h2, h3⟩ := H
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases lt_or_eq_of_le h3 with h3 | h3
    · refine ⟨min (z + h) (y - k), ?_⟩
      have hc : z < min (z + h) (y - k) := lt_min (by linarith) (by linarith)
      rw [min_eq_left hc.le, min_eq_right ((min_le_right _ _).trans (by linarith : y - k ≤ y)),
        min_eq_right (min_le_left _ _), min_eq_right (min_le_right _ _)]
      nlinarith
    · have hQP : Q ≤ P := by
        rw [← h3] at h2; exact le_of_mul_le_mul_right h2 hk
      rcases lt_or_eq_of_le h1 with h1 | h1
      · refine ⟨max (z + h) y, ?_⟩
        rw [min_eq_left (le_trans (by linarith) (le_max_left _ _)), min_eq_left (le_max_right _ _),
          min_eq_left (le_max_left _ _), min_eq_left (le_trans (by linarith) (le_max_right _ _))]
        linarith
      · have hlt : Q < P := lt_of_le_of_ne hQP fun e => hne ⟨e.symm, by
          rw [e] at h1; exact (mul_left_cancel₀ hP.ne' h1).symm, h3.symm⟩
        have hhk : h < k := by
          by_contra hc; push Not at hc
          nlinarith [mul_le_mul_of_nonneg_left hc hP.le]
        refine ⟨z + h, ?_⟩
        rw [min_eq_left (by linarith), min_eq_right (by linarith), min_self, min_eq_left (by linarith)]
        nlinarith

theorem equal_weak_iff (hP : 0 < P) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    Weak univ ![P, P] ![z + h, y - k] ![z, y] ↔ k ≤ h ∧ min z y ≤ min (z + h) (y - k) := by
  constructor
  · intro H
    constructor
    · have := H.mean
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      exact le_of_mul_le_mul_left (by linarith : P * k ≤ P * h) hP
    · have := weak_iff_caps.1 H (min z y)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      rw [min_eq_right (min_le_left z y), min_eq_right (min_le_right z y)] at this
      have a := min_le_right (z + h) (min z y); have a' := min_le_right (y - k) (min z y)
      have b := min_le_left (z + h) (min z y); have b' := min_le_left (y - k) (min z y)
      refine le_min ?_ ?_ <;> by_contra hc <;> push Not at hc
      · nlinarith [mul_pos hP (sub_pos.2 hc), mul_le_mul_of_nonneg_left b hP.le, mul_le_mul_of_nonneg_left a' hP.le]
      · nlinarith [mul_pos hP (sub_pos.2 hc), mul_le_mul_of_nonneg_left b' hP.le, mul_le_mul_of_nonneg_left a hP.le]
  · rintro ⟨h1, h2⟩
    rcases hk.eq_or_lt with rfl | hk
    · refine fun φ hφ => Finset.sum_le_sum fun i _ => ?_
      fin_cases i
      · exact mul_le_mul_of_nonneg_left (hφ.1 (by show z ≤ z + h; linarith)) hP.le
      · exact mul_le_mul_of_nonneg_left (hφ.1 (by show y ≤ y - 0; linarith)) hP.le
    · obtain ⟨-, h3⟩ := le_min_iff.1 h2
      have h4 : k ≤ y - z := by
        rcases min_cases z y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h3 <;> linarith
      exact (move_weak_iff hP hP (hk.trans_le h1) hk).2 ⟨mul_le_mul_of_nonneg_left h1 hP.le,
        mul_le_mul_of_nonneg_left h4 hP.le, h4⟩

theorem unequal_fails : ¬ Weak univ ![(1 : ℝ), 3] ![0 + 2, 3 - 1] ![0, 3] := by
  intro h; have := h.mean; norm_num at this

end Rule

section InContract

variable {W : World} {C : Contract W} {p q a b g l h k x y : ℝ} {m n : C.Law}

theorem gift_iff (hp : 0 < p) (hl : 0 ≤ l) (hg : 0 ≤ g)
    (H : OnLots C (C.welfare m) (C.welfare n) univ ![p, p] ![b + g, a - l] ![b, a]) :
    C.Prefers m n ↔ l ≤ g ∧ min b a ≤ min (b + g) (a - l) :=
  (prefersP_iff H).trans (equal_weak_iff hp hg hl)

theorem cap_superior_iff (hp : 0 < p) (hg : 0 < g) (hh : 0 < h)
    (H : OnLots C (C.welfare m) (C.welfare n) univ ![p, p] ![b - h + h, a + g - g] ![b - h, a + g]) :
    C.Superior m n ↔ (g ≤ h ∧ b - h ≤ a) ∧ ¬ (h = g ∧ a = b - h) := by
  rw [superior_iff H, move_sup_iff hp hp hh hg]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨le_of_mul_le_mul_left h1 hp, by linarith⟩, fun h5 => h4 ⟨rfl, h5.1, by linarith [h5.2]⟩⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨mul_le_mul_of_nonneg_left h1 hp.le, mul_le_mul_of_nonneg_left (by linarith) hp.le, by linarith⟩,
      fun h4 => h3 ⟨h4.2.1, by linarith [h4.2.2]⟩⟩

theorem avoidance_weak (hq : 0 < q) (hqp : q ≤ p) (hg : 0 < g) (hgl : g ≤ l) (hxy : x ≤ y)
    (H : OnLots C (C.welfare m) (C.welfare n) univ ![p, q] ![x + l, y + g - g] ![x, y + g]) : C.Prefers m n := by
  have hp := hq.trans_le hqp
  refine (prefersP_iff H).2 ((move_weak_iff hp hq (hg.trans_le hgl) hg).2 ⟨?_, ?_, by linarith⟩)
  · exact mul_le_mul hqp hgl hg.le hp.le
  · exact mul_le_mul hqp (by linarith) hg.le hp.le

theorem avoidance_iff (hp : 0 < p) (hg : 0 < g) (hl : 0 < l)
    (H : OnLots C (C.welfare m) (C.welfare n) univ ![p, p] ![x + l, y + g - g] ![x, y + g]) :
    C.Prefers m n ↔ g ≤ l ∧ x ≤ y := by
  refine (prefersP_iff H).trans ((move_weak_iff hp hp hl hg).trans ⟨fun h => ⟨le_of_mul_le_mul_left h.1 hp, by
    linarith [h.2.2]⟩, fun h => ⟨mul_le_mul_of_nonneg_left h.1 hp.le, mul_le_mul_of_nonneg_left (by linarith [h.2]) hp.le,
      by linarith [h.2]⟩⟩)

theorem enforcement_superior (hp : 0 < p) (hg : 0 < g) (hl : 0 < l)
    (H : OnLots C (C.welfare n) (C.welfare m) univ ![p, p] ![y + g, x + l - l] ![y, x + l]) :
    C.Superior n m ↔ (l ≤ g ∧ y ≤ x) ∧ ¬ (g = l ∧ x = y) := by
  rw [superior_iff H, move_sup_iff hp hp hg hl]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨le_of_mul_le_mul_left h1 hp, by linarith⟩, fun h5 => h4 ⟨rfl, h5.1, by linarith [h5.2]⟩⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨mul_le_mul_of_nonneg_left h1 hp.le, mul_le_mul_of_nonneg_left (by linarith) hp.le, by linarith⟩,
      fun h4 => h3 ⟨h4.2.1, by linarith [h4.2.2]⟩⟩

theorem margin_iff {c z : ℝ} (hc : 0 < c) : k ≤ c * (y - z) ↔ (1 - c) * k / c ≤ y - k - z := by
  rw [div_le_iff₀ hc]; constructor <;> intro h <;> nlinarith

theorem liability_iff {c z : ℝ} (hp : 0 < p) (hc : 0 < c) (hc1 : c ≤ 1) (hh : 0 < h) (hk : 0 < k)
    (H : OnLots C (C.welfare m) (C.welfare n) univ ![c * p, p] ![z + h, y - k] ![z, y]) :
    C.Superior m n ↔ (k ≤ c * h ∧ (1 - c) * k / c ≤ y - k - z) ∧ ¬ (c = 1 ∧ h = k ∧ y - z = k) := by
  rw [superior_iff H, move_sup_iff (by positivity) hp hh hk, ← margin_iff hc]
  have e1 : p * k ≤ c * p * h ↔ k ≤ c * h := by
    rw [show c * p * h = p * (c * h) by ring]; exact mul_le_mul_iff_right₀ hp
  have e2 : p * k ≤ c * p * (y - z) ↔ k ≤ c * (y - z) := by
    rw [show c * p * (y - z) = p * (c * (y - z)) by ring]; exact mul_le_mul_iff_right₀ hp
  have e3 : c * p = p ↔ c = 1 := by
    constructor
    · intro h; exact mul_right_cancel₀ hp.ne' (by linarith)
    · rintro rfl; ring
  rw [e1, e2, e3]
  refine and_congr_left fun _ => ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  have h2 := h.2
  have : 0 < y - z := by
    by_contra hc'; push Not at hc'; nlinarith
  nlinarith

theorem no_reimbursement_iff (hp : 0 < p) (hk : 0 < k)
    (H : OnLots C (C.welfare m) (C.welfare n) univ ![p, p] ![b - k + k, a - k] ![b - k, a]) :
    C.Superior m n ↔ b < a := by
  rw [superior_iff H, move_sup_iff hp hp hk hk]
  constructor
  · rintro ⟨⟨-, -, h3⟩, h4⟩
    exact lt_of_le_of_ne (by linarith) fun e => h4 ⟨rfl, rfl, by linarith⟩
  · intro h
    exact ⟨⟨le_rfl, mul_le_mul_of_nonneg_left (by linarith) hp.le, by linarith⟩, fun h4 => by linarith [h4.2.2]⟩

theorem share_iff {law : ℝ → C.Law} {r d T : ℝ} (hp : 0 < p) (hr : 0 < r) (hd : 0 < d)
    (hf : ∀ T ∈ Set.Icc 0 d, law T ∈ C.feasible)
    (H : ∀ T ∈ Set.Icc 0 d, ∀ T' ∈ Set.Icc 0 d, OnLots C (C.welfare (law T)) (C.welfare (law T')) univ ![p, p * r]
      ![a - r * T, b - d + T] ![a - r * T', b - d + T']) (hT : T ∈ Set.Icc 0 d) :
    C.JustifiedWithin (law '' Set.Icc 0 d) (law T) ↔ T = max 0 (min d ((a - (b - d)) / (1 + r))) :=
  LeakyTransfer.justified_iff_of_no_loss (S := Set.Icc 0 d) (p := p) (q := p * r) (A := a) (B := b - d) (k := r) (M := d)
    ⟨hp, by positivity, hr, fun _ h => h, ⟨LeakyTransfer.star_nonneg, LeakyTransfer.star_le hd.le⟩, hf, H⟩ rfl hT

theorem share_level {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    max 0 (min d ((a - (a - d)) / (1 + r))) = 1 / (r + 1) * d := by
  have h : d / (1 + r) ≤ d := div_le_self hd.le (by linarith)
  rw [show a - (a - d) = d by ring, min_eq_right h, max_eq_right (by positivity)]
  field_simp; ring

theorem event_sums_superior {ι : Type*} [Fintype ι] [DecidableEq ι] {c e : ι → ℝ} (hc : ∀ s, 0 < c s)
    (hne : ∃ s, x ≠ e s)
    (H : OnLots C (C.welfare m) (C.welfare n) (univ : Finset (ι × Bool)) (fun i => c i.1) (fun i => e i.1)
      (fun i => if i.2 then 2 * e i.1 - x else x)) : C.Superior m n := by
  have key : ∀ (φ : ℝ → ℝ), Chooser φ → ∀ s, φ (2 * e s - x) + φ x ≤ φ (e s) + φ (e s) := by
    intro φ hφ s
    have := Chooser.jensen2 hφ (p := 1 / 2) (a := 2 * e s - x) (b := x) (by norm_num) (by norm_num)
    rw [show 1 / 2 * (2 * e s - x) + (1 - 1 / 2) * x = e s by ring] at this
    linarith
  have es : ∀ (φ : ℝ → ℝ), ∑ i : ι × Bool, c i.1 * φ (e i.1) = ∑ s, c s * (φ (e s) + φ (e s)) := by
    intro φ; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun s _ => by rw [Fintype.sum_bool]; ring
  have xs : ∀ (φ : ℝ → ℝ), ∑ i : ι × Bool, c i.1 * φ (if i.2 then 2 * e i.1 - x else x) =
      ∑ s, c s * (φ (2 * e s - x) + φ x) := by
    intro φ; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun s _ => by rw [Fintype.sum_bool]; simp; ring
  obtain ⟨s₀, hs₀⟩ := hne
  refine (superior_iff H).2 ⟨fun φ hφ => ?_, fun z => min z (e s₀), chooser_min _, ?_⟩
  · rw [es, xs]; exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (key φ hφ s) (hc s).le
  · rw [es (fun z => min z (e s₀)), xs (fun z => min z (e s₀))]
    refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (key _ (chooser_min _) s) (hc s).le)
      ⟨s₀, mem_univ _, mul_lt_mul_of_pos_left ?_ (hc s₀)⟩
    rw [min_self]
    rcases lt_or_gt_of_ne hs₀ with h | h
    · linarith [min_le_right (2 * e s₀ - x) (e s₀), min_le_left x (e s₀)]
    · linarith [min_le_left (2 * e s₀ - x) (e s₀), min_le_right x (e s₀)]

end InContract

namespace Example

open Checks.TwoOffices (world)

noncomputable def own (w τ x n : ℝ) : ℝ := (1 - τ) * (w * n) - n ^ 2 / 2 - x

theorem works (w τ x : ℝ) : IsMaxOn (own w τ x) Set.univ ((1 - τ) * w) ∧
    own w τ x ((1 - τ) * w) = (1 - τ) ^ 2 * w ^ 2 / 2 - x := by
  refine ⟨fun n _ => ?_, by unfold own; ring⟩
  show own w τ x n ≤ own w τ x ((1 - τ) * w)
  unfold own; nlinarith [sq_nonneg (n - (1 - τ) * w)]

inductive Rule | share | one | event
  deriving DecidableEq

noncomputable def wage (s : Fin 3) : ℝ := if s = 0 then 1 else 3

noncomputable def wV (r : Rule) (s : Fin 3) (b : Fin 5) : ℝ :=
  if s = 2 then 1 else if b = 0 then
    match r with
    | .share => own (wage s) (1 / 2) 0 ((1 - 1 / 2) * wage s)
    | .one => own (wage s) 0 (5 / 4) ((1 - 0) * wage s)
    | .event => own (wage s) 0 (1 / 2 * (1 - 1 / 2) * wage s ^ 2) ((1 - 0) * wage s)
  else if b = 1 then
    match r with
    | .share => 1 / 2 * (1 - 1 / 2) * wage s ^ 2
    | .one => 5 / 4
    | .event => 1 / 2 * (1 - 1 / 2) * wage s ^ 2
  else 1

noncomputable abbrev cV : Contract world := SmallTable.mk wV

noncomputable def pos : Rule → Fin 4 → ℝ
  | .share => ![1 / 8, 1 / 4, 9 / 8, 9 / 4]
  | .one => ![-(3 / 4), 5 / 4, 13 / 4, 5 / 4]
  | .event => ![1 / 4, 1 / 4, 9 / 4, 9 / 4]

theorem lots (r r' : Rule) : OnLots cV (cV.welfare r) (cV.welfare r') univ (fun _ => 1) (pos r) (pos r') := by
  have key : ∀ r, ∀ T φ, valueP cV T φ (cV.welfare r) = 1 * ∑ i, 1 * φ (pos r i) + 11 * φ 1 := by
    intro r T φ
    have h : valueP cV T φ (wV r) = _ := SmallTable.valueP_eq T φ (wV r)
    refine h.trans ?_
    simp only [Fin.sum_univ_three, Fin.sum_univ_five, Fin.sum_univ_four]
    have w0 : wage 0 = 1 := by simp [wage]
    have w1 : wage 1 = 3 := by simp [wage]
    cases r <;> simp [wV, pos, w0, w1, own] <;> norm_num <;> ring
  exact ⟨fun _ => 1, fun _ φ => 11 * φ 1, Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ => ⟨key r T φ, key r' T φ⟩⟩⟩

theorem support : cV.JustifiedWithin {Rule.share, Rule.one} Rule.share ∧ cV.JustifiedWithin {Rule.share, Rule.one} Rule.one ∧
    cV.Superior Rule.event Rule.share ∧ cV.Superior Rule.event Rule.one ∧ ∀ r, cV.Justified r ↔ r = Rule.event := by
  have a1 : ¬ cV.Superior Rule.share Rule.one := fun h => by
    have := ((superior_iff (lots _ _)).1 h).1.mean
    norm_num [pos, Fin.sum_univ_four] at this
  have a2 : ¬ cV.Superior Rule.one Rule.share := fun h => by
    have := weak_iff_caps.1 ((superior_iff (lots _ _)).1 h).1 (1 / 8)
    norm_num [pos, Fin.sum_univ_four, min_def] at this
  have a3 : cV.Superior Rule.event Rule.share := by
    refine (superior_iff (lots _ _)).2 (sup_of_le (fun _ _ => by norm_num) (fun i _ => ?_) (mem_univ 0) (by norm_num) ?_)
    · fin_cases i <;> norm_num [pos]
    · norm_num [pos]
  have a4 : cV.Superior Rule.event Rule.one := by
    refine (superior_iff (lots _ _)).2 (sup_iff_caps.2 ⟨fun k => ?_, 1 / 4, ?_⟩)
    · simp only [pos, Fin.sum_univ_four, one_mul]
      norm_num only [min_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val, Matrix.tail_cons, Matrix.head_cons]
      split_ifs <;> linarith
    · norm_num [pos, Fin.sum_univ_four, min_def]
  refine ⟨(within_pair (Set.mem_univ _) (Set.mem_univ _)).2 a2, ?_, a3, a4, fun r => ⟨fun h => ?_, ?_⟩⟩
  · rw [Set.pair_comm]; exact (within_pair (Set.mem_univ _) (Set.mem_univ _)).2 a1
  · rcases r with _ | _ | _
    · exact absurd a3 (h.2 _ (Set.mem_univ _))
    · exact absurd a4 (h.2 _ (Set.mem_univ _))
    · rfl
  · rintro rfl
    refine ⟨Set.mem_univ _, fun r _ h => ?_⟩
    rcases r with _ | _ | _
    · exact ((superior_iff (lots _ _)).1 h).not_symm ((superior_iff (lots _ _)).1 a3)
    · exact ((superior_iff (lots _ _)).1 h).not_symm ((superior_iff (lots _ _)).1 a4)
    · exact superior_irrefl _ h

end Example

end Lex.MovePair
