import Mathlib

namespace Lex.Incentive

structure Rule where

  audit : ℚ

  pass : ℚ

  fail : ℚ

  unchecked : ℚ

def Rule.Within (c : Rule) (M q : ℚ) : Prop :=
  0 ≤ c.audit ∧ c.audit ≤ 1 ∧ c.audit ≤ q ∧ 0 ≤ c.pass ∧ c.pass ≤ M ∧ 0 ≤ c.fail ∧ c.fail ≤ M ∧
    0 ≤ c.unchecked ∧ c.unchecked ≤ M

def Rule.truth (c : Rule) : ℚ := c.audit * c.pass + (1 - c.audit) * c.unchecked

def Rule.lie (c : Rule) : ℚ := c.audit * c.fail + (1 - c.audit) * c.unchecked

lemma Rule.truth_le {c : Rule} {M q : ℚ} (h : c.Within M q) : c.truth ≤ M := by
  obtain ⟨h1, h2, -, -, h5, -, -, -, h9⟩ := h
  unfold Rule.truth; nlinarith

lemma Rule.lie_nonneg {c : Rule} {M q : ℚ} (h : c.Within M q) : 0 ≤ c.lie := by
  obtain ⟨h1, h2, -, -, -, h6, -, h8, -⟩ := h
  unfold Rule.lie; nlinarith

lemma Rule.truth_sub_lie_le {c : Rule} {M q : ℚ} (h : c.Within M q) : c.truth - c.lie ≤ M * c.audit := by
  obtain ⟨h1, -, -, h4, h5, h6, -, -, -⟩ := h
  unfold Rule.truth Rule.lie; nlinarith

abbrev Contract := Bool → Rule

def adv (c : Contract) (t : Bool) : ℚ := (c t).truth - (c (!t)).lie

def payoff (c : Contract) (b : Bool → ℚ) (s r : Bool) : ℚ :=
  if r = s then (c r).truth else (c r).lie + b s

def honest (c : Contract) (k p : ℚ) : ℚ := (1 - p) * (c false).truth + p * (c true).truth - k

def blind (c : Contract) (b : Bool → ℚ) (p : ℚ) (r : Bool) : ℚ :=
  (1 - p) * payoff c b false r + p * payoff c b true r

lemma honest_sub_quiet (c : Contract) (b : Bool → ℚ) (k p : ℚ) :
    honest c k p - blind c b p false = p * (adv c true - b true) - k := by
  simp [honest, blind, payoff, adv]; ring

lemma honest_sub_alert (c : Contract) (b : Bool → ℚ) (k p : ℚ) :
    honest c k p - blind c b p true = (1 - p) * (adv c false - b false) - k := by
  simp [honest, blind, payoff, adv]; ring

def lam (b : Bool → ℚ) (k δ l u : ℚ) : Bool → ℚ
  | true => b true + (k + δ) / l
  | false => b false + (k + δ) / (1 - u)

theorem blind_iff (c : Contract) (b : Bool → ℚ) {k δ l u : ℚ} (hl : 0 < l) (hlu : l ≤ u) (hu : u < 1)
    (hkd : 0 ≤ k + δ) :
    (∀ p, l ≤ p → p ≤ u → δ ≤ honest c k p - blind c b p false ∧ δ ≤ honest c k p - blind c b p true) ↔
      lam b k δ l u true ≤ adv c true ∧ lam b k δ l u false ≤ adv c false := by
  have hu' : 0 < 1 - u := by linarith
  constructor
  · intro h
    have h1 := (h l le_rfl hlu).1
    have h0 := (h u hlu le_rfl).2
    rw [honest_sub_quiet] at h1; rw [honest_sub_alert] at h0
    refine ⟨?_, ?_⟩
    · simp only [lam]
      have : (k + δ) / l ≤ adv c true - b true := by rw [div_le_iff₀ hl]; linarith
      linarith
    · simp only [lam]
      have : (k + δ) / (1 - u) ≤ adv c false - b false := by rw [div_le_iff₀ hu']; linarith
      linarith
  · rintro ⟨h1, h0⟩ p hlp hpu
    simp only [lam] at h1 h0
    have e1 : k + δ ≤ l * (adv c true - b true) := by
      have : (k + δ) / l ≤ adv c true - b true := by linarith
      rw [div_le_iff₀ hl] at this; linarith
    have e0 : k + δ ≤ (1 - u) * (adv c false - b false) := by
      have : (k + δ) / (1 - u) ≤ adv c false - b false := by linarith
      rw [div_le_iff₀ hu'] at this; linarith
    have n1 : 0 ≤ adv c true - b true := by nlinarith
    have n0 : 0 ≤ adv c false - b false := by nlinarith
    rw [honest_sub_quiet, honest_sub_alert]
    constructor <;> nlinarith

theorem informed_of_blind (c : Contract) (b : Bool → ℚ) {k δ l u : ℚ} (hk : 0 ≤ k) (hd : 0 ≤ δ) (hl : 0 < l)
    (hl1 : l ≤ 1) (hu0 : 0 ≤ u) (hu : u < 1) (h : lam b k δ l u true ≤ adv c true ∧ lam b k δ l u false ≤ adv c false)
    (t : Bool) : δ ≤ adv c t - b t := by
  obtain ⟨h1, h0⟩ := h
  simp only [lam] at h1 h0
  have a1 : k + δ ≤ (k + δ) / l := by rw [le_div_iff₀ hl]; nlinarith
  have a0 : k + δ ≤ (k + δ) / (1 - u) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  cases t <;> simp <;> linarith

theorem realize {M q h V : ℚ} (hM : 0 < M) (h0 : 0 ≤ h) (hhV : h ≤ V) (hV : V ≤ M)
    (hhq : h ≤ M * q) : ∃ c : Rule, c.Within M q ∧ c.truth = V ∧ c.lie = V - h := by
  rcases eq_or_lt_of_le (le_trans hhV hV) with hh | hh
  · refine ⟨⟨1, M, 0, 0⟩, ?_, ?_, ?_⟩
    · refine ⟨by norm_num, le_rfl, ?_, hM.le, le_rfl, le_rfl, hM.le, le_rfl, hM.le⟩
      by_contra hc; push Not at hc; nlinarith
    · simp [Rule.truth]; linarith
    · simp [Rule.lie]; linarith
  · have hpos : 0 < 1 - h / M := by rw [sub_pos, div_lt_one hM]; exact hh
    refine ⟨⟨h / M, M, 0, (V - h) / (1 - h / M)⟩, ?_, ?_, ?_⟩
    · refine ⟨div_nonneg h0 hM.le, ?_, ?_, hM.le, le_rfl, le_rfl, hM.le, ?_, ?_⟩
      · rw [div_le_one hM]; exact hh.le
      · rw [div_le_iff₀ hM]; linarith
      · exact div_nonneg (by linarith) hpos.le
      · rw [div_le_iff₀ hpos]; field_simp; nlinarith
    · simp only [Rule.truth]; field_simp; ring
    · simp only [Rule.lie]; field_simp; ring

theorem feasible_iff {M : ℚ} (q L : Bool → ℚ) (hq0 : ∀ r, 0 ≤ q r) (hq1 : ∀ r, q r ≤ 1) (hL : ∀ t, 0 < L t) :
    (∃ c : Contract, (∀ r, (c r).Within M (q r)) ∧ ∀ t, L t ≤ adv c t) ↔
      (∀ t, L t ≤ M) ∧ L false + L true ≤ M * (q false + q true) := by
  constructor
  · rintro ⟨c, hc, ht⟩
    have hM : 0 ≤ M := le_trans (hc true).2.2.2.1 (hc true).2.2.2.2.1
    refine ⟨fun t => le_trans (ht t) ?_, ?_⟩
    · have := (c t).truth_le (hc t); have := (c (!t)).lie_nonneg (hc (!t)); unfold adv; linarith
    · have e0 := (c false).truth_sub_lie_le (hc false)
      have e1 := (c true).truth_sub_lie_le (hc true)
      have q0 := (hc false).2.2.1; have q1 := (hc true).2.2.1
      have := ht false; have := ht true
      simp only [adv, Bool.not_false, Bool.not_true] at *
      nlinarith
  · rintro ⟨hLM, hS⟩
    have hM : 0 < M := lt_of_lt_of_le (hL true) (hLM true)
    set S := L false + L true
    set x0 := min S (M * q false)
    set x1 := S - x0
    have hq0' : 0 ≤ q false := hq0 false
    have hq1' : 0 ≤ q true := hq0 true
    have hx0 : 0 ≤ x0 := le_min (by linarith [hL false, hL true]) (mul_nonneg hM.le hq0')
    have hx0q : x0 ≤ M * q false := min_le_right _ _
    have hx1 : 0 ≤ x1 := by simp only [x1]; linarith [min_le_left S (M * q false)]
    have hx1q : x1 ≤ M * q true := by
      simp only [x1, x0]
      rcases min_choice S (M * q false) with h | h <;> rw [h] <;> nlinarith [mul_nonneg hM.le hq1']
    have hMq0 : M * q false ≤ M := by nlinarith [hq1 false]
    have hMq1 : M * q true ≤ M := by nlinarith [hq1 true]
    obtain ⟨c0, hc0, t0, l0⟩ := realize (V := max x0 (L false)) hM hx0 (le_max_left _ _)
      (max_le (by linarith) (hLM false)) hx0q
    obtain ⟨c1, hc1, t1, l1⟩ := realize (V := max x1 (L true)) hM hx1 (le_max_left _ _)
      (max_le (by linarith) (hLM true)) hx1q
    refine ⟨fun r => if r then c1 else c0, ?_, ?_⟩
    · intro r; cases r <;> simpa
    · have a1 := le_max_left x1 (L true); have a2 := le_max_right x1 (L true)
      have a3 := le_max_left x0 (L false); have a4 := le_max_right x0 (L false)
      intro t; cases t
      · simp only [adv, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, t0, l1]
        rcases max_choice x1 (L true) with h | h <;> rw [h] at a1 a2 ⊢ <;> simp only [x1] at * <;> linarith
      · simp only [adv, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, t1, l0]
        rcases max_choice x0 (L false) with h | h <;> rw [h] at a3 a4 ⊢ <;> simp only [x1] at * <;> linarith

def gain : Bool → ℚ
  | true => 1
  | false => 0

def c8 : Contract
  | true => ⟨1, 6, 0, 0⟩
  | false => ⟨5 / 24, 6, 0, 0⟩

def honestPay (c : Contract) (p : ℚ) : ℚ := (1 - p) * (c false).truth + p * (c true).truth

def auditRate (c : Contract) (p : ℚ) : ℚ := (1 - p) * (c false).audit + p * (c true).audit

theorem c8_numbers :
    honestPay c8 (1 / 5) = 11 / 5 ∧ honest c8 (3 / 4) (1 / 5) = 29 / 20 ∧ blind c8 gain (1 / 5) false = 6 / 5 ∧
      blind c8 gain (1 / 5) true = 6 / 5 ∧ auditRate c8 (1 / 5) = 11 / 30 := by
  simp [honestPay, honest, blind, payoff, auditRate, c8, Rule.truth, Rule.lie, gain]; norm_num

theorem lam_worked : lam gain (3 / 4) (1 / 4) (1 / 5) (1 / 5) true = 6 ∧
    lam gain (3 / 4) (1 / 4) (1 / 5) (1 / 5) false = 5 / 4 := by
  simp [lam, gain]; norm_num

theorem least_cap_blind :
    (∀ (M : ℚ) (c : Contract), (∀ r, (c r).Within M 1) →
        1 / 4 ≤ honest c (3 / 4) (1 / 5) - blind c gain (1 / 5) false → 6 ≤ M) ∧
      (∀ r, (c8 r).Within 6 1) ∧ (∀ r, 1 / 4 ≤ honest c8 (3 / 4) (1 / 5) - blind c8 gain (1 / 5) r) ∧
      ∀ t, 1 / 4 ≤ adv c8 t - gain t := by
  refine ⟨fun M c hc h => ?_, ?_, ?_, ?_⟩
  · rw [honest_sub_quiet] at h
    have := (c true).truth_le (hc true); have := (c false).lie_nonneg (hc false)
    simp only [adv, Bool.not_true, gain] at h; linarith
  · intro r; cases r <;> simp [c8, Rule.Within]; norm_num
  · intro r; cases r <;> simp [honest, blind, payoff, c8, Rule.truth, Rule.lie, gain] <;> norm_num
  · intro t; cases t <;> simp [adv, c8, Rule.truth, Rule.lie, gain] <;> norm_num

def tipUtil (c : Contract) (b : Bool → ℚ) (p a : ℚ) (f : Bool → Bool) : ℚ :=
  (1 - p) * (a * payoff c b false (f false) + (1 - a) * payoff c b false (f true)) +
    p * (a * payoff c b true (f true) + (1 - a) * payoff c b true (f false))

theorem c8_tip : tipUtil c8 gain (1 / 5) (9 / 10) id = 2 := by
  simp [tipUtil, payoff, c8, Rule.truth, Rule.lie, gain]; norm_num

theorem tip_lower (M : ℚ) (c : Contract) (hc : ∀ r, (c r).Within M 1)
    (h : 1 / 4 ≤ honest c (3 / 4) (1 / 5) - tipUtil c gain (1 / 5) (9 / 10) id) : 51 / 5 ≤ M := by
  have := (c true).truth_le (hc true); have := (c false).truth_le (hc false)
  have := (c false).lie_nonneg (hc false); have := (c true).lie_nonneg (hc true)
  simp [honest, tipUtil, payoff, gain] at h; linarith

def cTip : Contract := fun _ => ⟨1, 51 / 5, 0, 0⟩

theorem tip_attained :
    (∀ r, (cTip r).Within (51 / 5) 1) ∧
      (∀ f : Bool → Bool, 1 / 4 ≤ honest cTip (3 / 4) (1 / 5) - tipUtil cTip gain (1 / 5) (9 / 10) f) ∧
      (∀ t, 1 / 4 ≤ adv cTip t - gain t) ∧ 0 ≤ honest cTip (3 / 4) (1 / 5) := by
  refine ⟨fun r => ?_, fun f => ?_, fun t => ?_, ?_⟩
  · simp [cTip, Rule.Within]; norm_num
  · cases h0 : f false <;> cases h1 : f true <;>
      simp [honest, tipUtil, payoff, cTip, Rule.truth, Rule.lie, gain, h0, h1] <;> norm_num
  · cases t <;> simp [adv, cTip, Rule.truth, Rule.lie, gain] <;> norm_num
  · simp [honest, cTip, Rule.truth]; norm_num

theorem posteriors :
    (1 / 5 : ℚ) * (1 / 10) / ((1 / 5) * (1 / 10) + (4 / 5) * (9 / 10)) = 1 / 37 ∧
      (1 / 5 : ℚ) * (9 / 10) / ((1 / 5) * (9 / 10) + (4 / 5) * (1 / 10)) = 9 / 13 ∧
      (1 / 5 : ℚ) * (1 / 10) + (4 / 5) * (9 / 10) = 37 / 50 := by norm_num

theorem seq_breaks_tip_contract : honest cTip (3 / 4) (1 / 37) - blind cTip gain (1 / 37) false = -371 / 740 := by
  simp [honest, blind, payoff, cTip, Rule.truth, Rule.lie, gain]; norm_num

theorem seq_lower (M : ℚ) (c : Contract) (hc : ∀ r, (c r).Within M 1)
    (h : 1 / 4 ≤ honest c (3 / 4) (1 / 37) - blind c gain (1 / 37) false) : 38 ≤ M := by
  rw [honest_sub_quiet] at h
  have := (c true).truth_le (hc true); have := (c false).lie_nonneg (hc false)
  simp only [adv, Bool.not_true, gain] at h; linarith

theorem lam_seq : lam gain (3 / 4) (1 / 4) (1 / 37) (9 / 13) true = 38 ∧
    lam gain (3 / 4) (1 / 4) (1 / 37) (9 / 13) false = 13 / 4 := by
  simp [lam, gain]; norm_num

def cSeq : Contract
  | true => ⟨1, 38, 0, 0⟩
  | false => ⟨13 / 152, 38, 0, 0⟩

theorem seq_attained :
    (∀ r, (cSeq r).Within 38 1) ∧
      (∀ p, 1 / 37 ≤ p → p ≤ 9 / 13 → 1 / 4 ≤ honest cSeq (3 / 4) p - blind cSeq gain p false ∧
        1 / 4 ≤ honest cSeq (3 / 4) p - blind cSeq gain p true) ∧
      ∀ t, 1 / 4 ≤ adv cSeq t - gain t := by
  have hl : lam gain (3 / 4) (1 / 4) (1 / 37) (9 / 13) true ≤ adv cSeq true ∧
      lam gain (3 / 4) (1 / 4) (1 / 37) (9 / 13) false ≤ adv cSeq false := by
    rw [lam_seq.1, lam_seq.2]; simp [adv, cSeq, Rule.truth, Rule.lie]; norm_num
  refine ⟨fun r => ?_, ?_, ?_⟩
  · cases r <;> simp [cSeq, Rule.Within]; norm_num
  · exact (blind_iff cSeq gain (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 hl
  · exact informed_of_blind cSeq gain (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hl

theorem copy_defeats (c : Contract) (b : Bool → ℚ) (k p : ℚ) :
    honest c k p - tipUtil c b p 1 id = -k := by
  simp [honest, tipUtil, payoff]

def Rule.copy (c : Rule) (β : ℚ) : ℚ := c.audit * ((1 - β) * c.pass + β * c.fail) + (1 - c.audit) * c.unchecked

theorem process_needs {c : Rule} {M q β k δ : ℚ} (hc : c.Within M q) (hβ : 0 ≤ β)
    (h : δ ≤ c.truth - k - c.copy β) : k + δ ≤ β * M := by
  obtain ⟨h1, h2, -, h4, h5, h6, -, -, -⟩ := hc
  unfold Rule.truth Rule.copy at h
  have : c.audit * β * (c.pass - c.fail) ≤ β * M := by
    have : c.pass - c.fail ≤ M := by linarith
    have : c.audit * (c.pass - c.fail) ≤ M := by nlinarith
    nlinarith
  nlinarith

def c9 : Rule := ⟨2 / 3, 6, 0, 0⟩

theorem c9_numbers :
    c9.truth = 4 ∧ c9.truth - 3 / 4 = 13 / 4 ∧ c9.copy (1 / 4) = 3 ∧ c9.truth - 3 / 4 - c9.copy (1 / 4) = 1 / 4 ∧
      c9.copy (1 / 8) = 7 / 2 ∧ c9.copy (1 / 8) > c9.truth - 3 / 4 ∧ c9.lie = 0 := by
  simp [Rule.truth, Rule.copy, Rule.lie, c9]; norm_num

theorem beta_eighth_fails {c : Rule} {q : ℚ} (hc : c.Within 6 q) :
    ¬ (1 / 4 ≤ c.truth - 3 / 4 - c.copy (1 / 8)) := by
  intro h; have := process_needs hc (by norm_num) h; norm_num at this

def cost : Fin 4 → ℚ := ![9 / 16, 1 / 16, 1 / 16, 1 / 16]

def wt : Fin 4 → ℚ := ![13 / 28, 5 / 28, 5 / 28, 5 / 28]

lemma cost_nonneg (j : Fin 4) : 0 ≤ cost j := by fin_cases j <;> simp [cost]; norm_num

lemma cost_sum : ∑ j, cost j = 3 / 4 := by simp [Fin.sum_univ_four, cost]; norm_num

lemma wt_sum : ∑ j, wt j = 1 := by simp [Fin.sum_univ_four, wt]; norm_num

lemma wt_exact (j : Fin 4) : 7 / 4 * wt j = cost j + 1 / 4 := by
  fin_cases j <;> simp [wt, cost] <;> norm_num

theorem seven_quarters (d : Fin 4 → ℚ) (hd : ∀ j, 0 ≤ d j) (hs : ∑ j, d j ≤ 1) (h : ℚ)
    (hh : ∀ j, cost j + 1 / 4 ≤ h * d j) : 7 / 4 ≤ h := by
  have hpos : 0 ≤ h := by
    by_contra hc; push Not at hc
    have := hh 0; have := hd 0; have := cost_nonneg 0; nlinarith
  have hsum : ∑ j, (cost j + 1 / 4) ≤ ∑ j, h * d j := Finset.sum_le_sum fun j _ => hh j
  rw [← Finset.mul_sum] at hsum
  have : ∑ j, (cost j + 1 / 4) = 7 / 4 := by simp [Fin.sum_univ_four, cost]; norm_num
  nlinarith

def design : Contract
  | false => ⟨1 / 3, 6, 0, 3⟩
  | true => ⟨7 / 24, 6, 0, 54 / 17⟩

theorem design_numbers :
    (design false).truth = 4 ∧ (design true).truth = 4 ∧ (∀ r, (design r).Within 6 1) ∧
      auditRate design (1 / 5) = 13 / 40 ∧ (design false).audit * 6 = 2 ∧ (design true).audit * 6 = 7 / 4 := by
  refine ⟨?_, ?_, fun r => ?_, ?_, ?_, ?_⟩
  · simp [design, Rule.truth]; norm_num
  · simp [design, Rule.truth]; norm_num
  · cases r <;> simp [design, Rule.Within] <;> norm_num
  · simp [auditRate, design]; norm_num
  · simp [design]; norm_num
  · simp [design]; norm_num

def loss (s : Bool) (A : Finset (Fin 4)) (r : Bool) : ℚ :=
  let c := design r
  ((design s).truth - 3 / 4) -
    ((if r = s then c.audit * (c.pass * (1 - ∑ j ∈ A, wt j) + c.fail * ∑ j ∈ A, wt j)
        else c.audit * c.fail + gain s) + (1 - c.audit) * c.unchecked - ∑ j ∈ Aᶜ, cost j)

def deviations : Finset (Bool × Finset (Fin 4) × Bool) :=
  Finset.univ.filter fun x => ¬ (x.2.2 = x.1 ∧ x.2.1 = ∅)

theorem deviations_card : deviations.card = 62 := by decide

theorem design_beats : ∀ x ∈ deviations, 1 / 4 ≤ loss x.1 x.2.1 x.2.2 := by
  rintro ⟨s, A, r⟩ hx
  simp only [deviations, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hsplit := Finset.sum_add_sum_compl A cost
  rw [cost_sum] at hsplit
  have hcomp : 0 ≤ ∑ j ∈ Aᶜ, cost j := Finset.sum_nonneg fun j _ => cost_nonneg j
  by_cases hrs : r = s
  · subst hrs
    have hA : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hx ⟨rfl, h⟩)

    have hterm : ∀ j ∈ A, cost j + 1 / 4 ≤ (design r).audit * 6 * wt j := by
      intro j _
      have hw : 0 ≤ wt j := by fin_cases j <;> simp [wt] <;> norm_num
      have h74 : 7 / 4 ≤ (design r).audit * 6 := by cases r <;> simp [design] <;> norm_num
      have := wt_exact j; nlinarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hcard : (1 / 4 : ℚ) ≤ ∑ j ∈ A, (1 / 4 : ℚ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have : (1 : ℚ) ≤ A.card := by exact_mod_cast hA.card_pos
      linarith
    have hp : (design r).pass = 6 := by cases r <;> rfl
    have hf : (design r).fail = 0 := by cases r <;> rfl
    simp only [loss, ite_true, Rule.truth, hp, hf]
    nlinarith
  · simp only [loss, hrs, ite_false, Rule.truth]
    cases s <;> cases r <;> simp_all [design, gain] <;> nlinarith

theorem equal_draw_fails : (2 : ℚ) * (1 / 4) - 9 / 16 < 1 / 4 := by norm_num

theorem audit_floor (c : Contract) (hc : ∀ r, (c r).Within 6 1) (hV : ∀ r, (c r).truth = 4)
    (d : Fin 4 → ℚ) (hd : ∀ j, 0 ≤ d j) (hs : ∑ j, d j ≤ 1) (b : Bool → ℚ)
    (hom : ∀ r j, cost j + 1 / 4 ≤ (c r).audit * ((c r).pass - (c r).fail) * d j)
    (hlie : ∀ s, 1 / 4 ≤ (c s).truth - 3 / 4 - ((c (!s)).lie + b s)) (r : Bool) :
    7 / 4 ≤ 6 * (c r).audit ∧ b (!r) + 1 ≤ 6 * (c r).audit := by
  have hw := (c r).truth_sub_lie_le (hc r)
  have hh : 7 / 4 ≤ (c r).audit * ((c r).pass - (c r).fail) :=
    seven_quarters d hd hs _ (hom r)
  have hr : (c r).audit * ((c r).pass - (c r).fail) = (c r).truth - (c r).lie := by
    simp [Rule.truth, Rule.lie]; ring
  refine ⟨by linarith, ?_⟩
  have := hlie (!r); simp only [Bool.not_not] at this
  rw [hV] at this hw; linarith

theorem rate_floor (c : Contract) (hc : ∀ r, (c r).Within 6 1) (hV : ∀ r, (c r).truth = 4)
    (d : Fin 4 → ℚ) (hd : ∀ j, 0 ≤ d j) (hs : ∑ j, d j ≤ 1) (b : Bool → ℚ)
    (hom : ∀ r j, cost j + 1 / 4 ≤ (c r).audit * ((c r).pass - (c r).fail) * d j)
    (hlie : ∀ s, 1 / 4 ≤ (c s).truth - 3 / 4 - ((c (!s)).lie + b s)) :
    (b = gain → 13 / 40 ≤ auditRate c (1 / 5)) ∧ (b true = 1 → b false = 1 → ∀ r, 1 / 3 ≤ (c r).audit) := by
  have f := audit_floor c hc hV d hd hs b hom hlie
  refine ⟨fun hb => ?_, fun h1 h0 r => ?_⟩
  · subst hb
    have a0 := (f false).2; have a1 := (f true).1
    simp only [Bool.not_false, gain] at a0
    simp only [auditRate]; linarith
  · have := (f r).2; cases r <;> simp_all <;> linarith

end Lex.Incentive
