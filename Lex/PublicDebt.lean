import Lex.CostBenefit
import Lex.Insolvency
import Lex.Elections
import Lex.WeightedSupermajority
import Lex.GeneralTheorems

open Finset Filter

namespace Lex.PublicDebt

open Contract

section Burden

def cNow (y0 D b : ℝ) : ℝ := y0 + D - b

def cNext (y1 R D b : ℝ) : ℝ := y1 + R * b - R * D

theorem burden_shift (y0 y1 R D : ℝ) : cNow y0 D 0 = y0 + D ∧ cNext y1 R D 0 = y1 - R * D := by
  unfold cNow cNext
  constructor <;> ring

theorem burden_on_later {y0 y1 R D : ℝ} (hR : 0 < R) (hD : 0 < D) :
    cNow y0 0 0 < cNow y0 D 0 ∧ cNext y1 R D 0 < cNext y1 R 0 0 := by
  unfold cNow cNext
  constructor <;> nlinarith

theorem debt_pv_zero {R : ℝ} (hR : R ≠ 0) (y0 y1 D b : ℝ) :
    (cNow y0 D b - cNow y0 0 b) + (cNext y1 R D b - cNext y1 R 0 b) / R = 0 := by
  unfold cNow cNext
  field_simp
  ring

def reach (y0 y1 R D : ℝ) : Set (ℝ × ℝ) := {p | ∃ b, p = (cNow y0 D b, cNext y1 R D b)}

def line (y0 y1 R : ℝ) : Set (ℝ × ℝ) := {p | R * p.1 + p.2 = R * y0 + y1}

theorem reach_eq_line (y0 y1 R D : ℝ) : reach y0 y1 R D = line y0 y1 R := by
  ext ⟨x, z⟩
  simp only [reach, line, Set.mem_ofPred_eq, Prod.mk.injEq, cNow, cNext]
  constructor
  · rintro ⟨b, rfl, rfl⟩
    ring
  · intro h
    exact ⟨y0 + D - x, by ring, by linear_combination h⟩

theorem ricardian (y0 y1 R D D' : ℝ) : reach y0 y1 R D = reach y0 y1 R D' := by
  rw [reach_eq_line, reach_eq_line]

def IsBest (U : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop := p ∈ S ∧ ∀ q ∈ S, U q ≤ U p

theorem ricardian_equivalence (U : ℝ × ℝ → ℝ) (y0 y1 R D D' : ℝ) (p : ℝ × ℝ) :
    IsBest U (reach y0 y1 R D) p ↔ IsBest U (reach y0 y1 R D') p := by
  rw [ricardian y0 y1 R D D']

def reachNN (y0 y1 R D : ℝ) : Set (ℝ × ℝ) := {p | ∃ b, 0 ≤ b ∧ p = (cNow y0 D b, cNext y1 R D b)}

theorem reachNN_eq {y0 y1 R : ℝ} (hR : 0 < R) (D : ℝ) :
    reachNN y0 y1 R D = {p | p ∈ line y0 y1 R ∧ y1 - R * D ≤ p.2} := by
  ext ⟨x, z⟩
  simp only [reachNN, line, Set.mem_ofPred_eq, Prod.mk.injEq, cNow, cNext]
  constructor
  · rintro ⟨b, hb, rfl, rfl⟩
    exact ⟨by ring, by nlinarith [mul_nonneg hR.le hb]⟩
  · rintro ⟨h, hz⟩
    refine ⟨y0 + D - x, ?_, by ring, by linear_combination h⟩
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_pos_of_neg hR hneg]

theorem reachNN_mono {y0 y1 R D D' : ℝ} (hR : 0 < R) (h : D ≤ D') : reachNN y0 y1 R D ⊆ reachNN y0 y1 R D' := by
  rw [reachNN_eq hR, reachNN_eq hR]
  rintro p ⟨hp, hz⟩
  exact ⟨hp, by nlinarith⟩

theorem ricardian_of_operative {U : ℝ × ℝ → ℝ} {y0 y1 R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D) {p : ℝ × ℝ}
    (hbest : IsBest U (line y0 y1 R) p) (hop : y1 ≤ p.2) : IsBest U (reachNN y0 y1 R D) p := by
  rw [reachNN_eq hR]
  exact ⟨⟨hbest.1, by nlinarith [mul_nonneg hR.le hD]⟩, fun q hq => hbest.2 q hq.1⟩

theorem ricardian_fails {y0 y1 R D : ℝ} (hR : 0 < R) (hD : 0 < D) :
    (y0 + D, y1 - R * D) ∈ reachNN y0 y1 R D ∧ (y0 + D, y1 - R * D) ∉ reachNN y0 y1 R 0 := by
  rw [reachNN_eq hR, reachNN_eq hR]
  refine ⟨⟨show R * (y0 + D) + (y1 - R * D) = R * y0 + y1 by ring, le_rfl⟩, fun h => ?_⟩
  have h2 : y1 - R * 0 ≤ y1 - R * D := h.2
  nlinarith [mul_pos hR hD]

theorem selfish_parent {y0 y1 R D : ℝ} (hR : 0 < R) :
    IsBest Prod.fst (reachNN y0 y1 R D) (y0 + D, y1 - R * D) := by
  refine ⟨?_, fun q hq => ?_⟩
  · rw [reachNN_eq hR]
    exact ⟨show R * (y0 + D) + (y1 - R * D) = R * y0 + y1 by ring, le_rfl⟩
  · obtain ⟨b, hb, rfl⟩ := hq
    show cNow y0 D b ≤ y0 + D
    unfold cNow
    linarith

end Burden

section ConsumptionDebt

open Classical

variable {W : World} {C : Contract W}

def Repays (C : Contract W) (P F : Finset W.Being) (g c : ℝ) : Prop :=
  (∑ b ∈ P, C.chance b) * g ≤ (∑ b ∈ F, C.chance b) * c

variable {P F : Finset W.Being} {l0 lD : C.Law} {g c : ℝ}

theorem consumption_debt_superior [Nonempty C.State] (h : Shift C P F l0 lD g c) {m : ℝ}
    (hP : ∀ s, ∀ b ∈ P, m ≤ C.welfare l0 s b) (hF : ∀ s, ∀ b ∈ F, C.welfare l0 s b ≤ m)
    (hrep : Repays C P F g c) (hc : 0 < c) (hFne : F.Nonempty) : C.Superior l0 lD := by
  refine (superior_iff_of_regressive (h.regressive hP hF) ?_).2 ?_
  · obtain ⟨b, hb⟩ := hFne
    obtain ⟨s⟩ := ‹Nonempty C.State›
    exact ⟨s, b, by rw [h.later s b hb]; linarith⟩
  · filter_upwards [h.netGain_eq] with T hT
    rw [hT]
    exact mul_nonpos_of_nonneg_of_nonpos mass_pos.le (by unfold Repays at hrep; linarith)

theorem consumption_debt_not_justified [Nonempty C.State] (h : Shift C P F l0 lD g c) (hl0 : l0 ∈ C.feasible)
    {m : ℝ} (hP : ∀ s, ∀ b ∈ P, m ≤ C.welfare l0 s b) (hF : ∀ s, ∀ b ∈ F, C.welfare l0 s b ≤ m)
    (hrep : Repays C P F g c) (hc : 0 < c) (hFne : F.Nonempty) : ¬ C.Justified lD :=
  not_justified_of_superior hl0 (consumption_debt_superior h hP hF hrep hc hFne)

theorem overshoot_not_justified [Nonempty C.State] {lE lX : C.Law} (h : Shift C P F lE lX g c)
    (hlE : lE ∈ C.feasible) {m : ℝ} (hP : ∀ s, ∀ b ∈ P, m ≤ C.welfare lE s b)
    (hF : ∀ s, ∀ b ∈ F, C.welfare lE s b ≤ m) (hrep : Repays C P F g c) (hc : 0 < c) (hFne : F.Nonempty) :
    C.Superior lE lX ∧ ¬ C.Justified lX :=
  ⟨consumption_debt_superior h hP hF hrep hc hFne, consumption_debt_not_justified h hlE hP hF hrep hc hFne⟩

theorem debt_not_rejected_of_growth [Nonempty C.State] (h : Shift C P F l0 lD g c) {m : ℝ}
    (hP : ∀ s, ∀ b ∈ P, C.welfare lD s b ≤ m) (hF : ∀ s, ∀ b ∈ F, m ≤ C.welfare lD s b) (hg : 0 < g)
    (hPne : P.Nonempty) : ¬ C.Superior l0 lD := by
  refine (CostBenefit.richer_future (h.regressive_back hP hF)).2 ?_
  obtain ⟨b, hb⟩ := hPne
  obtain ⟨s⟩ := ‹Nonempty C.State›
  exact ⟨s, b, by rw [h.present s b hb]; linarith⟩

theorem util_rejects_debt [Nonempty C.State] (h : Shift C P F l0 lD g c)
    (hrep : (∑ b ∈ P, C.chance b) * g < (∑ b ∈ F, C.chance b) * c) : ¬ C.Superior lD l0 := by
  refine not_superior_of_lt chooser_id ?_
  filter_upwards [h.netGain_eq] with T hT
  have e := value_id_sub (C := C) lD l0 T
  rw [hT] at e
  have : mass C * ((∑ b ∈ P, C.chance b) * g - (∑ b ∈ F, C.chance b) * c) < 0 :=
    mul_neg_of_pos_of_neg mass_pos (by linarith)
  linarith

theorem growth_band [Nonempty C.State] (h : Shift C P F l0 lD g c) {m : ℝ}
    (hP : ∀ s, ∀ b ∈ P, C.welfare lD s b ≤ m) (hF : ∀ s, ∀ b ∈ F, m ≤ C.welfare lD s b) (hg : 0 < g)
    (hPne : P.Nonempty) (hrep : (∑ b ∈ P, C.chance b) * g < (∑ b ∈ F, C.chance b) * c) :
    ¬ C.Superior l0 lD ∧ ¬ C.Superior lD l0 :=
  ⟨debt_not_rejected_of_growth h hP hF hg hPne, util_rejects_debt h hrep⟩

theorem util_keeps_debt [Nonempty C.State] (h : Shift C P F l0 lD g c)
    (hgain : (∑ b ∈ F, C.chance b) * c < (∑ b ∈ P, C.chance b) * g) : ¬ C.Superior l0 lD := by
  refine not_superior_of_lt chooser_id ?_
  filter_upwards [h.netGain_eq] with T hT
  have e := value_id_sub (C := C) lD l0 T
  rw [hT] at e
  have : 0 < mass C * ((∑ b ∈ P, C.chance b) * g - (∑ b ∈ F, C.chance b) * c) :=
    mul_pos mass_pos (by linarith)
  linarith

theorem consumption_debt_not_superior [Nonempty C.State] (h : Shift C P F l0 lD g c) {m : ℝ}
    (hP : ∀ s, ∀ b ∈ P, m ≤ C.welfare l0 s b) (hF : ∀ s, ∀ b ∈ F, C.welfare l0 s b ≤ m) (hc : 0 < c)
    (hFne : F.Nonempty) : ¬ C.Superior lD l0 := by
  obtain ⟨b, hb⟩ := hFne
  obtain ⟨s⟩ := ‹Nonempty C.State›
  exact Contract.not_superior_of_regressive (h.regressive hP hF) ⟨s, b, by rw [h.later s b hb]; linarith⟩

end ConsumptionDebt

section GoldenRule

variable {W : World} {C : Contract W}

structure Invest (C : Contract W) (F : Finset W.Being) (l0 lI : C.Law) (ρ c : ℝ) : Prop where
  later : ∀ s, ∀ b ∈ F, C.welfare lI s b = C.welfare l0 s b + (ρ - c)
  rest : ∀ s b, b ∉ F → C.welfare lI s b = C.welfare l0 s b

variable {F : Finset W.Being} {l0 lI : C.Law} {ρ c : ℝ}

theorem golden_rule (h : Invest C F l0 lI ρ c) (hρ : c ≤ ρ) : C.Prefers lI l0 ∧ ¬ C.Superior l0 lI := by
  have hle : ∀ s b, C.welfare l0 s b ≤ C.welfare lI s b := fun s b => by
    by_cases hb : b ∈ F
    · rw [h.later s b hb]; linarith
    · rw [h.rest s b hb]
  exact ⟨prefers_of_le hle, not_superior_of_le hle⟩

theorem golden_rule_superior [Nonempty C.State] (h : Invest C F l0 lI ρ c) (hρ : c < ρ) (hF : F.Nonempty)
    (hlI : lI ∈ C.feasible) : C.Superior lI l0 ∧ ¬ C.Justified l0 := by
  obtain ⟨b₀, hb₀⟩ := hF
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  have hpb : C.ParetoBetter lI l0 := General.paretoBetter_of_group
    (fun s b hb => by rw [h.later s b hb]; linarith) (fun s b hb => by rw [h.rest s b hb])
    ⟨s₀, b₀, hb₀, by rw [h.later s₀ b₀ hb₀]; linarith⟩
  exact ⟨superior_of_paretoBetter hpb, not_justified_of_superior hlI (superior_of_paretoBetter hpb)⟩

end GoldenRule

section Smoothing

theorem smoothing_le {ι : Type*} {Y : Finset ι} {w g : ι → ℝ} {h : ℝ → ℝ} {m : ℝ} (hh : ConvexOn ℝ Set.univ h)
    (hw : ∀ t ∈ Y, 0 ≤ w t) (h1 : ∑ t ∈ Y, w t = 1) (hm : ∑ t ∈ Y, w t * g t = m) :
    h m ≤ ∑ t ∈ Y, w t * h (g t) := by
  have := hh.map_sum_le hw h1 (fun t _ => Set.mem_univ (g t))
  simp only [smul_eq_mul, hm] at this
  exact this

theorem cycle_balances {ι : Type*} {Y : Finset ι} {w g : ι → ℝ} {m : ℝ} (h1 : ∑ t ∈ Y, w t = 1)
    (hm : ∑ t ∈ Y, w t * g t = m) : ∑ t ∈ Y, w t * (g t - m) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul, hm, sub_self]

theorem smoothing_gain_quadratic {ι : Type*} {Y : Finset ι} {w g : ι → ℝ} {m : ℝ} (a : ℝ)
    (h1 : ∑ t ∈ Y, w t = 1) (hm : ∑ t ∈ Y, w t * g t = m) :
    ∑ t ∈ Y, w t * (a * g t ^ 2 / 2) - a * m ^ 2 / 2 = a / 2 * ∑ t ∈ Y, w t * (g t - m) ^ 2 := by
  have e : ∑ t ∈ Y, w t * (g t - m) ^ 2 =
      ∑ t ∈ Y, w t * g t ^ 2 - 2 * m * ∑ t ∈ Y, w t * g t + m ^ 2 * ∑ t ∈ Y, w t := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have e2 : ∑ t ∈ Y, w t * (a * g t ^ 2 / 2) = a / 2 * ∑ t ∈ Y, w t * g t ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [e, e2, hm, h1]
  ring

theorem smoothing_gain_pos {ι : Type*} {Y : Finset ι} {w g : ι → ℝ} {m a : ℝ} (ha : 0 < a)
    (hw : ∀ t ∈ Y, 0 ≤ w t) (h1 : ∑ t ∈ Y, w t = 1) (hm : ∑ t ∈ Y, w t * g t = m)
    (hvar : ∃ t ∈ Y, 0 < w t ∧ g t ≠ m) :
    a * m ^ 2 / 2 < ∑ t ∈ Y, w t * (a * g t ^ 2 / 2) := by
  have e := smoothing_gain_quadratic a h1 hm
  have hpos : 0 < ∑ t ∈ Y, w t * (g t - m) ^ 2 := by
    obtain ⟨t, ht, hwt, hgt⟩ := hvar
    exact Finset.sum_pos' (fun u hu => mul_nonneg (hw u hu) (sq_nonneg _))
      ⟨t, ht, mul_pos hwt (by positivity)⟩
  nlinarith

theorem linear_cost_no_gain {ι : Type*} {Y : Finset ι} {w g : ι → ℝ} {m : ℝ} (a b0 : ℝ)
    (h1 : ∑ t ∈ Y, w t = 1) (hm : ∑ t ∈ Y, w t * g t = m) :
    ∑ t ∈ Y, w t * (a * g t + b0) = a * m + b0 := by
  have : ∑ t ∈ Y, w t * (a * g t + b0) = a * ∑ t ∈ Y, w t * g t + b0 * ∑ t ∈ Y, w t := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [this, hm, h1, mul_one]

variable {W : World} {C : Contract W}

structure Smoothing (C : Contract W) (G : Finset W.Being) (lB lS : C.Law) {ι : Type} (Y : Finset ι) (w g : ι → ℝ)
    (m : ℝ) (h : ℝ → ℝ) (κ base : W.Being → ℝ) : Prop where
  κ_nonneg : ∀ b ∈ G, 0 ≤ κ b
  balanced : ∀ s, ∀ b ∈ G, C.welfare lB s b = base b - κ b * ∑ t ∈ Y, w t * h (g t)
  smooth : ∀ s, ∀ b ∈ G, C.welfare lS s b = base b - κ b * h m
  outside : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lB s b

namespace Smoothing

variable {G : Finset W.Being} {lB lS : C.Law} {ι : Type} {Y : Finset ι} {w g : ι → ℝ} {m : ℝ} {h : ℝ → ℝ}
  {κ base : W.Being → ℝ}

theorem le (hS : Smoothing C G lB lS Y w g m h κ base) (hh : ConvexOn ℝ Set.univ h) (hw : ∀ t ∈ Y, 0 ≤ w t)
    (h1 : ∑ t ∈ Y, w t = 1) (hm : ∑ t ∈ Y, w t * g t = m) : ∀ s b, C.welfare lB s b ≤ C.welfare lS s b := by
  intro s b
  by_cases hb : b ∈ G
  · rw [hS.balanced s b hb, hS.smooth s b hb]
    have := mul_le_mul_of_nonneg_left (smoothing_le hh hw h1 hm) (hS.κ_nonneg b hb)
    linarith
  · rw [hS.outside s b hb]

theorem prefers (hS : Smoothing C G lB lS Y w g m h κ base) (hh : ConvexOn ℝ Set.univ h)
    (hw : ∀ t ∈ Y, 0 ≤ w t) (h1 : ∑ t ∈ Y, w t = 1) (hm : ∑ t ∈ Y, w t * g t = m) : C.Prefers lS lB :=
  prefers_of_le (hS.le hh hw h1 hm)

theorem superior [Nonempty C.State] (hS : Smoothing C G lB lS Y w g m h κ base) (hh : ConvexOn ℝ Set.univ h)
    (hw : ∀ t ∈ Y, 0 ≤ w t) (h1 : ∑ t ∈ Y, w t = 1) (hm : ∑ t ∈ Y, w t * g t = m)
    (hgap : h m < ∑ t ∈ Y, w t * h (g t)) (hκ : ∃ b ∈ G, 0 < κ b) (hlS : lS ∈ C.feasible) :
    C.Superior lS lB ∧ ¬ C.Justified lB := by
  obtain ⟨b, hb, hκb⟩ := hκ
  obtain ⟨s⟩ := ‹Nonempty C.State›
  have hlt : C.welfare lB s b < C.welfare lS s b := by
    rw [hS.balanced s b hb, hS.smooth s b hb]
    nlinarith [mul_lt_mul_of_pos_left hgap hκb]
  have hpb : C.ParetoBetter lS lB := ⟨hS.le hh hw h1 hm, s, b, hlt⟩
  exact ⟨superior_of_paretoBetter hpb, not_justified_of_superior hlS (superior_of_paretoBetter hpb)⟩

end Smoothing

end Smoothing

section Bias

theorem all_for_passes {ι : Type*} (V : Finset ι) (vote : ι → Prop) [DecidablePred vote]
    (hall : ∀ v ∈ V, vote v) (q : ℕ) : q ≤ (V.filter vote).card ↔ q ≤ V.card := by
  rw [Finset.filter_true_of_mem hall]

variable {W : World} {C : Contract W}

theorem selfish_votes_for_debt {l : C.Law} {s : C.State} {v : W.Being} {yes no : C.Action} {g : ℝ}
    (hv : W.actor v) (hs : C.selfish s v) (hpay : C.payoffIf l s v yes = C.payoffIf l s v no + g) (hg : 0 < g) :
    C.act l s v ≠ no :=
  act_ne_of_lt hv hs (a' := yes) (by rw [hpay]; linarith)

theorem brake_unamendable (Q : WeightedSupermajority.WVote C) (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 < Q.b)
    (hbF : Q.b ≤ Q.F₁) (hharm : Q.b * Q.tot < Q.m * Q.F₁) {θ₀ : ℝ} (hnever : ∀ s, ¬ Q.pass θ₀ s)
    (hfeas : Q.law θ₀ ∈ C.feasible) {θ : ℝ} (hJ : C.Justified (Q.law θ)) (s : C.State) : ¬ Q.pass θ s :=
  Q.unamendable hF₂ ha hb hbF hharm hnever hfeas hJ s

theorem floor_breach_not_in_cascade {I : Institutions C} {t : ℝ} (h : ∃ l ∈ cascadeRights C I, Floor C t l)
    {l : C.Law} (hbreach : ∃ s b, C.welfare l s b < t) : l ∉ Cascade C I t := fun hl => by
  obtain ⟨s, b, hb⟩ := hbreach
  exact absurd (cascade_floor h hl s b) (not_le.2 hb)

end Bias

section Audit

open Classical

variable {W : World} {C : Contract W}

structure Audit (C : Contract W) (G : Finset W.Being) (lN lA : C.Law) (w0 m κ : ℝ) (mis : C.State → Prop) :
    Prop where
  none : ∀ s, ∀ b ∈ G, C.welfare lN s b = if mis s then w0 - m else w0
  audited : ∀ s, ∀ b ∈ G, C.welfare lA s b = w0 - κ
  outside : ∀ s b, b ∉ G → C.welfare lA s b = C.welfare lN s b

namespace Audit

variable {G : Finset W.Being} {lN lA : C.Law} {w0 m κ : ℝ} {mis : C.State → Prop}

theorem mean (h : Audit C G lN lA w0 m κ mis) {b : W.Being} (hb : b ∈ G) :
    ∑ s ∈ C.states, C.prob s * C.welfare lN s b = mass C * w0 - m * Contract.chanceOf C mis := by
  have e : ∀ s ∈ C.states, C.prob s * C.welfare lN s b = C.prob s * w0 - m * (if mis s then C.prob s else 0) :=
    fun s _ => by rw [h.none s b hb]; split_ifs <;> ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_filter]
  rfl

theorem mean_audited (h : Audit C G lN lA w0 m κ mis) {b : W.Being} (hb : b ∈ G) :
    ∑ s ∈ C.states, C.prob s * C.welfare lA s b = mass C * (w0 - κ) := by
  rw [Finset.sum_congr rfl fun s _ => by rw [h.audited s b hb], ← Finset.sum_mul]
  rfl

theorem prefers (h : Audit C G lN lA w0 m κ mis) (hκ : mass C * κ ≤ m * Contract.chanceOf C mis) :
    C.Prefers lA lN :=
  prefers_of_group (G := G) h.outside fun φ hφ b hb =>
    expect_le_of_floor (fun s => (h.audited s b hb).ge) (by rw [h.mean hb]; nlinarith) hφ

theorem superior (h : Audit C G lN lA w0 m κ mis) (hκ : mass C * κ < m * Contract.chanceOf C mis)
    (hG : G.Nonempty) (hlA : lA ∈ C.feasible) : C.Superior lA lN ∧ ¬ C.Justified lN := by
  have hsup : C.Superior lA lN := by
    refine superior_of_group (G := G) h.outside (fun φ hφ b hb =>
      expect_le_of_floor (fun s => (h.audited s b hb).ge) (by rw [h.mean hb]; nlinarith) hφ) ?_
    obtain ⟨b, hb⟩ := hG
    refine ⟨b, hb, ?_⟩
    have e1 : C.expect id lN b = mass C * w0 - m * Contract.chanceOf C mis := h.mean hb
    have e2 : C.expect id lA b = mass C * (w0 - κ) := h.mean_audited hb
    rw [e1, e2]
    linarith
  exact ⟨hsup, not_justified_of_superior hlA hsup⟩

theorem not_superior_of_costly [Nonempty C.State] (h : Audit C G lN lA w0 m κ mis)
    (hκ : m * Contract.chanceOf C mis < mass C * κ) (hG : G.Nonempty) : ¬ C.Superior lA lN := by
  refine not_superior_of_lt chooser_id ?_
  filter_upwards [eventually_value_sub G (fun s b hb => h.outside s b hb) id] with T hT
  have hd : delta C G id lA lN < 0 := by
    unfold delta
    rw [Finset.sum_comm]
    have hterm : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.chance b * (id (C.welfare lA s b) - id (C.welfare lN s b))
        = C.chance b * (m * Contract.chanceOf C mis - mass C * κ) := by
      intro b hb
      have e : ∑ s ∈ C.states, C.prob s * C.chance b * (id (C.welfare lA s b) - id (C.welfare lN s b)) =
          C.chance b * (∑ s ∈ C.states, C.prob s * C.welfare lA s b -
            ∑ s ∈ C.states, C.prob s * C.welfare lN s b) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by simp only [id]; ring
      rw [e, h.mean_audited hb, h.mean hb]
      ring
    rw [Finset.sum_congr rfl hterm]
    obtain ⟨b0, hb0⟩ := hG
    exact Finset.sum_neg (fun b _ => mul_neg_of_pos_of_neg (C.chance_pos b) (by linarith)) ⟨b0, hb0⟩
  linarith

end Audit

theorem chanceOf_mis_ge_pBad {mis : C.State → Prop} {o : W.Being} (hmis : ∀ s, C.bad s o → mis s) :
    pBad C o ≤ Contract.chanceOf C mis := by
  unfold pBad Contract.chanceOf
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) (fun s _ _ => (C.prob_pos s).le)
  rw [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, hmis s hs.2⟩

theorem dependent_audit_not_justified [Nonempty C.State] {G : Finset W.Being} {lN lD : C.Law} {κ : ℝ}
    (hD : ∀ s, ∀ b ∈ G, C.welfare lD s b = C.welfare lN s b - κ)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b = C.welfare lN s b) (hκ : 0 < κ) (hG : G.Nonempty)
    (hlN : lN ∈ C.feasible) : ¬ C.Justified lD := by
  obtain ⟨b₀, hb₀⟩ := hG
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact General.not_justified_of_group hlN (fun s b hb => by rw [hD s b hb]; linarith)
    (fun s b hb => (hout s b hb).le) ⟨s₀, b₀, hb₀, by rw [hD s₀ b₀ hb₀]; linarith⟩

theorem selfish_removes {l : C.Law} {s : C.State} {o : W.Being} {keep remove : C.Action}
    (ho : W.actor o) (hs : C.selfish s o) (hlt : C.payoffIf l s o keep < C.payoffIf l s o remove) :
    C.act l s o ≠ keep :=
  act_ne_of_lt ho hs hlt

end Audit

section Seigniorage

theorem inflation_tax {M P π : ℝ} (hP : 0 < P) (hπ : 0 < 1 + π) :
    M / P - M / ((1 + π) * P) = M / P * (π / (1 + π)) := by
  field_simp
  ring

theorem ramsey_split {a c M Y G π τ : ℝ} (ha : 0 < a) (hc : 0 < c) (hD : 0 < M ^ 2 * c + Y ^ 2 * a)
    (hrev : π * M + τ * Y = G) :
    a * (G * M * c / (M ^ 2 * c + Y ^ 2 * a)) ^ 2 / 2 + c * (G * Y * a / (M ^ 2 * c + Y ^ 2 * a)) ^ 2 / 2 ≤
      a * π ^ 2 / 2 + c * τ ^ 2 / 2 := by
  have key : a * c * G ^ 2 ≤ (a * π ^ 2 + c * τ ^ 2) * (M ^ 2 * c + Y ^ 2 * a) := by
    rw [← hrev]
    nlinarith [sq_nonneg (a * π * Y - c * τ * M)]
  have hD0 : M ^ 2 * c + Y ^ 2 * a ≠ 0 := hD.ne'
  have lhs : a * (G * M * c / (M ^ 2 * c + Y ^ 2 * a)) ^ 2 / 2 + c * (G * Y * a / (M ^ 2 * c + Y ^ 2 * a)) ^ 2 / 2
      = a * c * G ^ 2 / (2 * (M ^ 2 * c + Y ^ 2 * a)) := by
    field_simp
  rw [lhs, div_le_iff₀ (by positivity)]
  nlinarith

theorem ramsey_raises {c M Y G a : ℝ} (hD : 0 < M ^ 2 * c + Y ^ 2 * a) :
    G * M * c / (M ^ 2 * c + Y ^ 2 * a) * M + G * Y * a / (M ^ 2 * c + Y ^ 2 * a) * Y = G := by
  field_simp

theorem inflation_below_other {a c M Y G : ℝ} (hG : 0 < G) (hD : 0 < M ^ 2 * c + Y ^ 2 * a) :
    (G * M * c / (M ^ 2 * c + Y ^ 2 * a) < G * Y * a / (M ^ 2 * c + Y ^ 2 * a) ↔ M * c < Y * a) ∧
      (c = 0 → G * M * c / (M ^ 2 * c + Y ^ 2 * a) = 0) := by
  refine ⟨?_, fun h0 => by rw [h0]; simp⟩
  rw [div_lt_div_iff_of_pos_right hD]
  constructor <;> intro h <;> nlinarith

noncomputable def inflRev (M k π : ℝ) : ℝ := π * (M * (1 - π / k))

theorem inflation_laffer {M k π : ℝ} (hM : 0 < M) (hk : 0 < k) (hπ : k / 2 < π) :
    inflRev M k (k - π) = inflRev M k π ∧ k - π < π ∧ M * (1 - π / k) < M * (1 - (k - π) / k) := by
  refine ⟨?_, by linarith, ?_⟩
  · unfold inflRev
    field_simp
    ring
  · have : (k - π) / k < π / k := (div_lt_div_iff_of_pos_right hk).2 (by linarith)
    nlinarith

theorem seigniorage_bias (s πe : ℝ) :
    (∀ π, Finance.bgLoss s s πe ≤ Finance.bgLoss s π πe) ∧ (s ≠ 0 → Finance.bgLoss s 0 0 < Finance.bgLoss s s s) :=
  ⟨fun π => Finance.discretion_best s π πe, Finance.commitment_better⟩

end Seigniorage

section Charges

open Classical in

noncomputable def useSurplus {ι : Type*} (U : Finset ι) (v : ι → ℝ) (mc p : ℝ) : ℝ :=
  ∑ i ∈ U, if p ≤ v i then v i - mc else 0

theorem charge_at_cost_best {ι : Type*} (U : Finset ι) (v : ι → ℝ) (mc p : ℝ) :
    useSurplus U v mc p ≤ useSurplus U v mc mc := by
  unfold useSurplus
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h1 h2 h2 <;> linarith

theorem free_wastes {ι : Type*} (U : Finset ι) (v : ι → ℝ) (mc : ℝ) (hw : ∃ i ∈ U, 0 ≤ v i ∧ v i < mc) :
    useSurplus U v mc 0 < useSurplus U v mc mc := by
  unfold useSurplus
  obtain ⟨i, hi, h0, hlt⟩ := hw
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, hi, ?_⟩
  · split_ifs with h1 h2 h2 <;> linarith
  · rw [ite_eq_left h0, ite_eq_right (not_le.2 hlt)]
    linarith

noncomputable def lindahlPay (θ r R : ℝ) : ℝ := θ * (r + R) - r * (r + R) / 2

theorem lindahl_budget {ι : Type*} (U : Finset ι) (r : ι → ℝ) :
    ∑ i ∈ U, r i * (∑ j ∈ U, r j) / 2 = (∑ j ∈ U, r j) ^ 2 / 2 := by
  rw [← Finset.sum_div, ← Finset.sum_mul]
  ring

theorem lindahl_efficient (Θ q : ℝ) : Θ * q - q ^ 2 / 2 ≤ Θ * Θ - Θ ^ 2 / 2 := by
  nlinarith [sq_nonneg (q - Θ)]

theorem lindahl_understate (θ R : ℝ) : lindahlPay θ (θ - R / 2) R - lindahlPay θ θ R = R ^ 2 / 8 := by
  unfold lindahlPay
  ring

theorem lindahl_not_ic {θ R : ℝ} (hR : R ≠ 0) : lindahlPay θ θ R < lindahlPay θ (θ - R / 2) R := by
  have := lindahl_understate θ R
  have : 0 < R ^ 2 / 8 := by positivity
  linarith

noncomputable def twoUses (β₁ β₂ G y : ℝ) : ℝ := (β₁ * y - y ^ 2 / 2) + (β₂ * (G - y) - (G - y) ^ 2 / 2)

theorem earmark_loss (β₁ β₂ G e : ℝ) :
    twoUses β₁ β₂ G ((β₁ - β₂ + G) / 2) - twoUses β₁ β₂ G e = (e - (β₁ - β₂ + G) / 2) ^ 2 := by
  unfold twoUses
  ring

theorem buchanan_iff {β V Ve : ℝ} : (1 - β) * V < Ve ↔ V - Ve < β * V := by
  constructor <;> intro h <;> linarith

end Charges

section Sovereign

noncomputable def holdPay (q k : ℕ) (accepts : Bool) (α d : ℝ) : ℝ :=
  if accepts then (if q ≤ k + 1 then α else d) else (if q ≤ k then 1 else d)

theorem holdout_gain {q k : ℕ} {α d : ℝ} (hk : q ≤ k) (hα : α < 1) : holdPay q k true α d < holdPay q k false α d := by
  simp only [holdPay, ite_true, Bool.false_eq_true, ite_false, ite_eq_left hk, ite_eq_left (Nat.le_succ_of_le hk)]
  exact hα

theorem holdouts_cost_more {n k : ℕ} {α : ℝ} (hk : k < n) (hα : α < 1) : (n : ℝ) * α < k * α + (n - k) * 1 := by
  have h : (k : ℝ) < n := by exact_mod_cast hk
  nlinarith

noncomputable def cacPay (q k : ℕ) (accepts : Bool) (α d : ℝ) : ℝ :=
  if (if accepts then q ≤ k + 1 else q ≤ k) then α else d

theorem cac_accept_dominant {q k : ℕ} {α d : ℝ} (hαd : d ≤ α) (accepts : Bool) :
    cacPay q k accepts α d ≤ cacPay q k true α d := by
  cases accepts
  · simp only [cacPay, Bool.false_eq_true, ite_false, ite_true]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact hαd | omega
  · exact le_rfl

theorem cac_all_accept {n q : ℕ} {α d : ℝ} (hn : 1 ≤ n) (hq : q ≤ n) : cacPay q (n - 1) true α d = α := by
  simp only [cacPay, ite_true]
  rw [ite_eq_left (by omega)]

variable {W : World} {C : Contract W}

open Classical in

structure Restructure (C : Contract W) (Cr H : Finset W.Being) (lN lC : C.Law) (d α x : ℝ)
    (distress : C.State → Prop) : Prop where
  disjoint : Disjoint Cr H
  d_le : d ≤ α
  x_nonneg : 0 ≤ x
  creditors : ∀ s, ∀ b ∈ Cr, C.welfare lN s b = C.welfare lC s b - (if distress s then α - d else 0)
  polity : ∀ s, ∀ b ∈ H, C.welfare lN s b = C.welfare lC s b - (if distress s then x else 0)
  rest : ∀ s b, b ∉ Cr → b ∉ H → C.welfare lN s b = C.welfare lC s b

theorem cac_superior {Cr H : Finset W.Being} {lN lC : C.Law} {d α x : ℝ} {distress : C.State → Prop}
    (h : Restructure C Cr H lN lC d α x distress) (s₀ : C.State) (hs₀ : distress s₀)
    (hloss : (d < α ∧ Cr.Nonempty) ∨ (0 < x ∧ H.Nonempty)) (hlC : lC ∈ C.feasible) :
    C.Superior lC lN ∧ ¬ C.Justified lN := by
  classical
  have hgain : ∃ s, ∃ b ∈ Cr ∪ H, C.welfare lN s b < C.welfare lC s b := by
    rcases hloss with ⟨hd, b, hb⟩ | ⟨hx, b, hb⟩
    · exact ⟨s₀, b, Finset.mem_union_left _ hb, by rw [h.creditors s₀ b hb, ite_eq_left hs₀]; linarith⟩
    · exact ⟨s₀, b, Finset.mem_union_right _ hb, by rw [h.polity s₀ b hb, ite_eq_left hs₀]; linarith⟩
  have hsup : C.Superior lC lN := superior_of_paretoBetter (General.paretoBetter_of_group (fun s b hb => by
    rcases Finset.mem_union.1 hb with hb | hb
    · rw [h.creditors s b hb]
      split_ifs <;> linarith [h.d_le]
    · rw [h.polity s b hb]
      split_ifs <;> linarith [h.x_nonneg])
    (fun s b hb => by rw [Finset.mem_union, not_or] at hb; rw [h.rest s b hb.1 hb.2]) hgain)
  exact ⟨hsup, not_justified_of_superior hlC hsup⟩

theorem sovereign_stay {G : Finset W.Being} {lR lS : C.Law} {m : C.State → ℝ} {w0 : ℝ}
    (h : Insolvency.Race C G lR lS m w0) (hrace : ∃ s, ∃ b ∈ G, C.welfare lR s b < m s)
    (hf : lS ∈ C.feasible) : ¬ C.Justified lR :=
  h.not_justified hrace hf

theorem no_lending_finite {T : ℕ} {P A : ℝ} (hP : 0 < P) {lend repay : ℕ → Bool}
    (hlend : ∀ t, lend t = true → repay t = true)
    (hrepay : ∀ t, repay t = true → P ≤ if lend (t + 1) = true then A else 0)
    (hend : ∀ t, T < t → lend t = false) : ∀ t, lend t = false := by
  have key : ∀ n t, T < t + n → lend t = false := by
    intro n
    induction n with
    | zero => exact fun t ht => hend t (by simpa using ht)
    | succ n ih =>
      intro t ht
      have hnext : lend (t + 1) = false := ih (t + 1) (by omega)
      by_contra hl
      have hl' : lend t = true := by simpa using hl
      have := hrepay t (hlend t hl')
      rw [hnext] at this
      simp at this
      linarith
  exact fun t => key (T + 1) t (by omega)

theorem targeted_sanction_superior [Nonempty C.State] {H R : Finset W.Being} {lP lT : C.Law} {σ : ℝ}
    (hP : ∀ s, ∀ b ∈ H, b ∉ R → C.welfare lP s b = C.welfare lT s b - σ)
    (hsame : ∀ s b, (b ∉ H ∨ b ∈ R) → C.welfare lP s b = C.welfare lT s b) (hσ : 0 < σ)
    (hne : ∃ b ∈ H, b ∉ R) (hlT : lT ∈ C.feasible) : C.Superior lT lP ∧ ¬ C.Justified lP := by
  classical
  obtain ⟨b₀, hbH, hbR⟩ := hne
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  have hsup : C.Superior lT lP := superior_of_paretoBetter (General.paretoBetter_of_group (G := H \ R)
    (fun s b hb => by rw [Finset.mem_sdiff] at hb; rw [hP s b hb.1 hb.2]; linarith)
    (fun s b hb => by rw [Finset.mem_sdiff] at hb; rw [hsame s b (by tauto)])
    ⟨s₀, b₀, Finset.mem_sdiff.2 ⟨hbH, hbR⟩, by rw [hP s₀ b₀ hbH hbR]; linarith⟩)

  exact ⟨hsup, not_justified_of_superior hlT hsup⟩

theorem odious_debt_not_enforced [Nonempty C.State] {L F : Finset W.Being} {lR lE : C.Law} {μ h : ℝ}
    (hS : Shift C L F lR lE μ h) (hlR : lR ∈ C.feasible) {m : ℝ} (hL : ∀ s, ∀ b ∈ L, m ≤ C.welfare lR s b)
    (hF : ∀ s, ∀ b ∈ F, C.welfare lR s b ≤ m) (hcost : Repays C L F μ h) (hh : 0 < h) (hFne : F.Nonempty) :
    C.Superior lR lE ∧ ¬ C.Justified lE :=
  ⟨consumption_debt_superior hS hL hF hcost hh hFne, consumption_debt_not_justified hS hlR hL hF hcost hh hFne⟩

theorem selfish_lender_refuses {l : C.Law} {s : C.State} {k : W.Being} {lendA refuse : C.Action}
    (hk : W.actor k) (hs : C.selfish s k) (hlt : C.payoffIf l s k lendA < C.payoffIf l s k refuse) :
    C.act l s k ≠ lendA :=
  act_ne_of_lt hk hs hlt

end Sovereign

namespace Models

open Worlds.Gen3 (world B3 upto_univ genM econS econS_value econS_badMinority allocC allocC_transfers)

instance econS_nonempty (L : Type) (F : Set L) (w : L → Fin 3 → B3 → ℝ) : Nonempty (econS L F w).State :=
  ⟨(0 : Fin 3)⟩

def Pres : Finset B3 := {0, 2}

def Next : Finset B3 := {1}

theorem gens : (∀ b ∈ Pres, world.gen b = 0) ∧ ∀ b ∈ Next, world.gen b = 1 := by
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩ <;> fin_cases b <;> simp_all [Pres, Next, genM]

theorem sums {L : Type} {F : Set L} {w : L → Fin 3 → B3 → ℝ} :
    ∑ b ∈ Pres, (econS L F w).chance b = 2 ∧ ∑ b ∈ Next, (econS L F w).chance b = 1 := by
  refine ⟨?_, ?_⟩
  · show ∑ b ∈ Pres, (1 : ℝ) = 2
    simp [Pres]
  · show ∑ b ∈ Next, (1 : ℝ) = 1
    simp [Next]

theorem two_of {b : B3} (h0 : b ≠ 0) (h1 : b ≠ 1) : b = 2 := by
  fin_cases b <;> simp_all

noncomputable def wCD (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then (if b = 1 then -1 else 3) else 2

noncomputable abbrev cCD : Contract world := econS Bool Set.univ wCD

theorem cd_model : Shift cCD Pres Next false true 1 3 ∧ Repays cCD Pres Next 1 3 ∧ cCD.Superior false true ∧
    ¬ cCD.Justified true ∧ BadMinority cCD := by
  have hS : Shift cCD Pres Next false true 1 3 := by
    refine ⟨by decide, by norm_num, by norm_num, fun s b hb => ?_, fun s b hb => ?_, fun s b h1 h2 => ?_⟩
    · fin_cases b <;> simp [Pres] at hb
      all_goals norm_num [wCD]
    · obtain rfl : b = 1 := Finset.mem_singleton.1 hb
      norm_num [wCD]
    · fin_cases b <;> simp [Pres, Next] at h1 h2
  have hR : Repays cCD Pres Next 1 3 := by
    unfold Repays
    rw [sums.1, sums.2]
    norm_num
  have hP : ∀ s, ∀ b ∈ Pres, (2 : ℝ) ≤ cCD.welfare false s b := fun s b _ => by
    show (2 : ℝ) ≤ wCD false s b
    norm_num [wCD]
  have hF : ∀ s, ∀ b ∈ Next, cCD.welfare false s b ≤ 2 := fun s b _ => by
    show wCD false s b ≤ 2
    norm_num [wCD]
  have hne : Next.Nonempty := ⟨1, by simp [Next]⟩
  exact ⟨hS, hR, consumption_debt_superior hS hP hF hR (by norm_num) hne,
    consumption_debt_not_justified hS (Set.mem_univ _) hP hF hR (by norm_num) hne, econS_badMinority⟩

noncomputable def wGB (l : Bool) (_ : Fin 3) (b : B3) : ℝ :=
  if l then (if b = 1 then 3 else 1) else (if b = 1 then 6 else 0)

noncomputable abbrev cGB : Contract world := econS Bool Set.univ wGB

theorem growth_model : Shift cGB Pres Next false true 1 3 ∧ Repays cGB Pres Next 1 3 ∧ cGB.Justified false ∧
    cGB.Justified true ∧ BadMinority cGB := by
  have hS : Shift cGB Pres Next false true 1 3 := by
    refine ⟨by decide, by norm_num, by norm_num, fun s b hb => ?_, fun s b hb => ?_, fun s b h1 h2 => ?_⟩
    · fin_cases b <;> simp [Pres] at hb
      all_goals norm_num [wGB]
    · obtain rfl : b = 1 := Finset.mem_singleton.1 hb
      norm_num [wGB]
    · fin_cases b <;> simp [Pres, Next] at h1 h2
  have hrep : (∑ b ∈ Pres, cGB.chance b) * 1 < (∑ b ∈ Next, cGB.chance b) * 3 := by
    rw [sums.1, sums.2]
    norm_num
  have hP : ∀ s, ∀ b ∈ Pres, cGB.welfare true s b ≤ 2 := fun s b hb => by
    show wGB true s b ≤ 2
    fin_cases b <;> simp [Pres] at hb
    all_goals norm_num [wGB]
  have hF : ∀ s, ∀ b ∈ Next, 2 ≤ cGB.welfare true s b := fun s b hb => by
    show 2 ≤ wGB true s b
    obtain rfl : b = 1 := Finset.mem_singleton.1 hb
    norm_num [wGB]
  have hne : Pres.Nonempty := ⟨0, by simp [Pres]⟩
  have hband := growth_band hS hP hF (by norm_num) hne hrep
  refine ⟨hS, hrep.le, ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩, ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩,
    econS_badMinority⟩
  · cases l'
    · exact superior_irrefl _ hsup
    · exact hband.2 hsup
  · cases l'
    · exact hband.1 hsup
    · exact superior_irrefl _ hsup

noncomputable def wDI (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then (if b = 1 then 1 else 3) else 2

noncomputable abbrev cDI : Contract world := econS Bool Set.univ wDI

theorem inefficient_model : Shift cDI Pres Next false true 1 1 ∧ ¬ Repays cDI Pres Next 1 1 ∧
    cDI.Justified false ∧ cDI.Justified true ∧ BadMinority cDI := by
  have hS : Shift cDI Pres Next false true 1 1 := by
    refine ⟨by decide, by norm_num, by norm_num, fun s b hb => ?_, fun s b hb => ?_, fun s b h1 h2 => ?_⟩
    · fin_cases b <;> simp [Pres] at hb
      all_goals norm_num [wDI]
    · obtain rfl : b = 1 := Finset.mem_singleton.1 hb
      norm_num [wDI]
    · fin_cases b <;> simp [Pres, Next] at h1 h2
  have hP : ∀ s, ∀ b ∈ Pres, (2 : ℝ) ≤ cDI.welfare false s b := fun s b _ => by
    show (2 : ℝ) ≤ wDI false s b
    norm_num [wDI]
  have hF : ∀ s, ∀ b ∈ Next, cDI.welfare false s b ≤ 2 := fun s b _ => by
    show wDI false s b ≤ 2
    norm_num [wDI]
  have hgain : (∑ b ∈ Next, cDI.chance b) * 1 < (∑ b ∈ Pres, cDI.chance b) * 1 := by
    rw [sums.1, sums.2]
    norm_num
  refine ⟨hS, fun h => by unfold Repays at h; rw [sums.1, sums.2] at h; norm_num at h,
    ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩, ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩, econS_badMinority⟩
  · cases l'
    · exact superior_irrefl _ hsup
    · exact consumption_debt_not_superior hS hP hF (by norm_num) ⟨1, by simp [Next]⟩ hsup
  · cases l'
    · exact util_keeps_debt hS hgain hsup
    · exact superior_irrefl _ hsup

noncomputable def wGR (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l ∧ b = 1 then 3 else 2

noncomputable abbrev cGR : Contract world := econS Bool Set.univ wGR

theorem golden_model : Invest cGR Next false true 2 1 ∧ cGR.Superior true false ∧ ¬ cGR.Justified false ∧
    BadMinority cGR := by
  have hI : Invest cGR Next false true 2 1 := by
    refine ⟨fun s b hb => ?_, fun s b hb => ?_⟩
    · obtain rfl : b = 1 := Finset.mem_singleton.1 hb
      norm_num [wGR]
    · fin_cases b <;> simp [Next] at hb <;> norm_num [wGR]
  have h := golden_rule_superior hI (by norm_num) ⟨1, by simp [Next]⟩ (Set.mem_univ _)
  exact ⟨hI, h.1, h.2, econS_badMinority⟩

noncomputable def wTS (l : Bool) (_ : Fin 3) (_ : B3) : ℝ := if l then -2 else -5 / 2

noncomputable abbrev cTS : Contract world := econS Bool Set.univ wTS

theorem smoothing_model :
    Smoothing cTS Finset.univ false true (Finset.univ : Finset (Fin 2)) (fun _ => 1 / 2) ![1, 3] 2
      (fun x => x ^ 2) (fun _ => 1 / 2) (fun _ => 0) ∧ cTS.Superior true false ∧ ¬ cTS.Justified false ∧
      BadMinority cTS := by
  have hS : Smoothing cTS Finset.univ false true (Finset.univ : Finset (Fin 2)) (fun _ => 1 / 2) ![1, 3] 2
      (fun x => x ^ 2) (fun _ => 1 / 2) (fun _ => 0) := by
    refine ⟨fun _ _ => by norm_num, fun s b _ => ?_, fun s b _ => ?_, fun s b hb => absurd (Finset.mem_univ b) hb⟩
    · show wTS false s b = _
      norm_num [wTS, Fin.sum_univ_two]
    · show wTS true s b = _
      norm_num [wTS]
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := Even.convexOn_pow even_two
  have h := hS.superior hconv (fun _ _ => by norm_num) (by norm_num [Fin.sum_univ_two])
    (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two]) ⟨0, Finset.mem_univ _, by norm_num⟩
    (Set.mem_univ _)
  exact ⟨hS, h.1, h.2, econS_badMinority⟩

noncomputable def wAU (l : Fin 3) (s : Fin 3) (b : B3) : ℝ :=
  if b = 2 then 0 else if l = 1 then -1 / 2 else (if s = 2 then -3 else 0) - (if l = 2 then 1 / 2 else 0)

noncomputable abbrev cAU : Contract world := econS (Fin 3) Set.univ wAU

def Pub : Finset B3 := {0, 1}

theorem au_weights : 1 ≤ Contract.chanceOf cAU (fun s => s = 2) ∧ Contract.mass cAU = 3 := by
  constructor
  · unfold Contract.chanceOf
    refine Finset.single_le_sum (f := cAU.prob) (fun s _ => (cAU.prob_pos s).le) (a := (2 : Fin 3)) ?_
    simp
  · simp [Contract.mass]

theorem audit_model : Audit cAU Pub 0 1 0 3 (1 / 2) (fun s => s = 2) ∧ cAU.Superior 1 0 ∧ ¬ cAU.Justified 0 ∧
    ¬ cAU.Justified 2 ∧ BadMinority cAU := by
  have hA : Audit cAU Pub 0 1 0 3 (1 / 2) (fun s => s = 2) := by
    refine ⟨fun s b hb => ?_, fun s b hb => ?_, fun s b hb => ?_⟩
    · show wAU 0 s b = _
      fin_cases b <;> simp [Pub] at hb
      all_goals fin_cases s <;> norm_num [wAU] <;> decide
    · show wAU 1 s b = _
      fin_cases b <;> simp [Pub] at hb
      all_goals norm_num [wAU]
    · show wAU 1 s b = wAU 0 s b
      obtain rfl : b = 2 := two_of (fun h => hb (by simp [Pub, h])) (fun h => hb (by simp [Pub, h]))
      norm_num [wAU]
  have hκ : Contract.mass cAU * (1 / 2) < 3 * Contract.chanceOf cAU (fun s => s = 2) := by
    rw [au_weights.2]
    linarith [au_weights.1]
  have h := hA.superior hκ ⟨0, by simp [Pub]⟩ (Set.mem_univ _)
  have hD : ¬ cAU.Justified 2 := dependent_audit_not_justified (G := Pub) (κ := 1 / 2)
    (fun s b hb => by
      show wAU 2 s b = wAU 0 s b - 1 / 2
      fin_cases b <;> simp [Pub] at hb
      all_goals norm_num [wAU])
    (fun s b hb => by
      show wAU 2 s b = wAU 0 s b
      obtain rfl : b = 2 := two_of (fun h => hb (by simp [Pub, h])) (fun h => hb (by simp [Pub, h]))
      norm_num [wAU])
    (by norm_num) ⟨0, by simp [Pub]⟩ (Set.mem_univ _)
  exact ⟨hA, h.1, h.2, hD, econS_badMinority⟩

noncomputable def wAU2 (l : Bool) (s : Fin 3) (b : B3) : ℝ :=
  if b = 2 then 0 else if l then -4 else (if s = 2 then -3 else 0)

noncomputable abbrev cAU2 : Contract world := econS Bool Set.univ wAU2

theorem audit_cost_needed : Audit cAU2 Pub false true 0 3 4 (fun s => s = 2) ∧ ¬ cAU2.Superior true false ∧
    BadMinority cAU2 := by
  have hA : Audit cAU2 Pub false true 0 3 4 (fun s => s = 2) := by
    refine ⟨fun s b hb => ?_, fun s b hb => ?_, fun s b hb => ?_⟩
    · show wAU2 false s b = _
      fin_cases b <;> simp [Pub] at hb
      all_goals fin_cases s <;> norm_num [wAU2] <;> decide
    · show wAU2 true s b = _
      fin_cases b <;> simp [Pub] at hb
      all_goals norm_num [wAU2]
    · show wAU2 true s b = wAU2 false s b
      obtain rfl : b = 2 := two_of (fun h => hb (by simp [Pub, h])) (fun h => hb (by simp [Pub, h]))
      norm_num [wAU2]
  have hle : Contract.chanceOf cAU2 (fun s => s = 2) ≤ Contract.mass cAU2 := by
    unfold Contract.chanceOf Contract.mass
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun x _ => Finset.mem_univ x) fun s _ _ => (cAU2.prob_pos s).le
  have hm : Contract.mass cAU2 = 3 := by simp [Contract.mass]
  have hκ : 3 * Contract.chanceOf cAU2 (fun s => s = 2) < Contract.mass cAU2 * 4 := by
    rw [hm] at hle ⊢
    linarith
  exact ⟨hA, hA.not_superior_of_costly hκ ⟨0, by simp [Pub]⟩, econS_badMinority⟩

def Lender : Finset B3 := {0}

noncomputable def wOD (l : Bool) (_ : Fin 3) (b : B3) : ℝ :=
  if b = 0 then (if l then 3 else 2) else if b = 1 then (if l then -3 else 0) else 0

noncomputable abbrev cOD : Contract world := econS Bool Set.univ wOD

theorem odious_model : Shift cOD Lender Next false true 1 3 ∧ cOD.Superior false true ∧ ¬ cOD.Justified true ∧
    BadMinority cOD := by
  have hS : Shift cOD Lender Next false true 1 3 := by
    refine ⟨by decide, by norm_num, by norm_num, fun s b hb => ?_, fun s b hb => ?_, fun s b h1 h2 => ?_⟩
    · obtain rfl : b = 0 := Finset.mem_singleton.1 hb
      norm_num [wOD]
    · obtain rfl : b = 1 := Finset.mem_singleton.1 hb
      norm_num [wOD]
    · obtain rfl : b = 2 := two_of (fun h => h1 (by simp [Lender, h])) (fun h => h2 (by simp [Next, h]))
      norm_num [wOD]
  have hrep : Repays cOD Lender Next 1 3 := by
    unfold Repays
    rw [sums.2]
    show (∑ b ∈ Lender, (1 : ℝ)) * 1 ≤ 1 * 3
    simp [Lender]
  have h := odious_debt_not_enforced hS (Set.mem_univ _) (m := 1)
    (fun s b hb => by
      show (1 : ℝ) ≤ wOD false s b
      obtain rfl : b = 0 := Finset.mem_singleton.1 hb
      norm_num [wOD])
    (fun s b hb => by
      show wOD false s b ≤ 1
      obtain rfl : b = 1 := Finset.mem_singleton.1 hb
      norm_num [wOD])
    hrep (by norm_num) ⟨1, by simp [Next]⟩
  exact ⟨hS, h.1, h.2, econS_badMinority⟩

noncomputable def wOD2 (l : Bool) (_ : Fin 3) (b : B3) : ℝ :=
  if b = 0 then (if l then -1 else -2) else if b = 1 then (if l then 2 else 5) else 0

noncomputable abbrev cOD2 : Contract world := econS Bool Set.univ wOD2

theorem odious_separation_needed : Shift cOD2 Lender Next false true 1 3 ∧ cOD2.Justified true ∧
    BadMinority cOD2 := by
  have hS : Shift cOD2 Lender Next false true 1 3 := by
    refine ⟨by decide, by norm_num, by norm_num, fun s b hb => ?_, fun s b hb => ?_, fun s b h1 h2 => ?_⟩
    · obtain rfl : b = 0 := Finset.mem_singleton.1 hb
      norm_num [wOD2]
    · obtain rfl : b = 1 := Finset.mem_singleton.1 hb
      norm_num [wOD2]
    · obtain rfl : b = 2 := two_of (fun h => h1 (by simp [Lender, h])) (fun h => h2 (by simp [Next, h]))
      norm_num [wOD2]
  have hnot := debt_not_rejected_of_growth hS (m := 0)
    (fun s b hb => by
      show wOD2 true s b ≤ 0
      obtain rfl : b = 0 := Finset.mem_singleton.1 hb
      norm_num [wOD2])
    (fun s b hb => by
      show 0 ≤ wOD2 true s b
      obtain rfl : b = 1 := Finset.mem_singleton.1 hb
      norm_num [wOD2])
    (by norm_num) ⟨0, by simp [Lender]⟩
  refine ⟨hS, ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩, econS_badMinority⟩
  cases l'
  · exact hnot hsup
  · exact superior_irrefl _ hsup

noncomputable def wRS (l : Bool) (s : Fin 3) (b : B3) : ℝ :=
  (if b = 1 then 0 else 2) - (if l = false ∧ s = 0 then 1 else 0)

noncomputable abbrev cRS : Contract world := econS Bool Set.univ wRS

theorem cac_model : Restructure cRS Pres Next false true 1 2 1 (fun s => s = 0) ∧ cRS.Superior true false ∧
    ¬ cRS.Justified false ∧ BadMinority cRS := by
  have hR : Restructure cRS Pres Next false true 1 2 1 (fun s => s = 0) := by
    refine ⟨by decide, by norm_num, by norm_num, fun s b hb => ?_, fun s b hb => ?_, fun s b h1 h2 => ?_⟩
    · show wRS false s b = wRS true s b - _
      fin_cases b <;> simp [Pres] at hb
      all_goals by_cases hs : s = 0 <;> norm_num [wRS, hs]
    · show wRS false s b = wRS true s b - _
      obtain rfl : b = 1 := Finset.mem_singleton.1 hb
      by_cases hs : s = 0 <;> norm_num [wRS, hs]
    · fin_cases b <;> simp [Pres, Next] at h1 h2
  have h := cac_superior hR 0 rfl (Or.inl ⟨by norm_num, 0, by simp [Pres]⟩) (Set.mem_univ _)
  exact ⟨hR, h.1, h.2, econS_badMinority⟩

def Pol : Finset B3 := {0, 1}

def Resp : Finset B3 := {0}

noncomputable def wSA (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if b = 0 then -1 else if b = 1 ∧ l = false then -1 else 0

noncomputable abbrev cSA : Contract world := econS Bool Set.univ wSA

theorem sanction_model : cSA.Superior true false ∧ ¬ cSA.Justified false ∧ BadMinority cSA := by
  have h := targeted_sanction_superior (C := cSA) (H := Pol) (R := Resp) (σ := 1)
    (fun s b hb hr => by
      show wSA false s b = wSA true s b - 1
      obtain rfl : b = 1 := by fin_cases b <;> simp_all [Pol, Resp]
      norm_num [wSA])
    (fun s b hb => by
      show wSA false s b = wSA true s b
      fin_cases b <;> simp [Pol, Resp] at hb
      all_goals norm_num [wSA])
    (by norm_num) ⟨1, by simp [Pol], by simp [Resp]⟩ (Set.mem_univ _)
  exact ⟨h.1, h.2, econS_badMinority⟩

noncomputable def baseUC (l : Bool) (_ : Fin 3) (b : Insolvency.Models.B) : ℝ := if l ∧ b = 0 then 1 else 0

theorem charge_model : Transfers (Insolvency.Models.mkT baseUC) Finset.univ ∧
    ¬ (Insolvency.Models.mkT baseUC).Justified (false, 0) ∧ BadMinority (Insolvency.Models.mkT baseUC) := by
  have hT := Insolvency.Models.mkT_transfers baseUC
  refine ⟨hT, ?_, Insolvency.Models.mk3u_badMinority⟩
  refine not_justified_of_redistribution (G := Finset.univ) (l' := (true, 0))
    (hT _ (Insolvency.Models.mkT_zero_feasible baseUC true)) (fun s b hb => absurd (Finset.mem_univ b) hb)
    (fun s => ?_) ⟨0, ?_⟩
  · show ∑ b, (baseUC false s b + (0 : Fin 3 → Insolvency.Models.B → ℝ) s b) ≤
      ∑ b, (baseUC true s b + (0 : Fin 3 → Insolvency.Models.B → ℝ) s b)
    simp [baseUC]
  · show ∑ b, (baseUC false 0 b + (0 : Fin 3 → Insolvency.Models.B → ℝ) 0 b) <
      ∑ b, (baseUC true 0 b + (0 : Fin 3 → Insolvency.Models.B → ℝ) 0 b)
    simp [baseUC]

theorem brake_model :
    (WeightedSupermajority.Models.contract 2 1 3 0).Justified ((WeightedSupermajority.Models.vote 2 1 3 0).law 2) ∧
      ∀ θ, (WeightedSupermajority.Models.contract 2 1 3 0).Justified ((WeightedSupermajority.Models.vote 2 1 3 0).law θ)
        → ∀ s, ¬ (WeightedSupermajority.Models.vote 2 1 3 0).pass θ s :=
  WeightedSupermajority.Models.unamendable_model

end Models

@[deprecated (since := "2026-12-11")] alias Shift := Contract.Shift
@[deprecated (since := "2026-12-11")] alias Shift.out := Contract.Shift.out
@[deprecated (since := "2026-12-11")] alias Shift.netGain_eq := Contract.Shift.netGain_eq
@[deprecated (since := "2026-12-11")] alias Shift.regressive := Contract.Shift.regressive
@[deprecated (since := "2026-12-11")] alias Shift.regressive_back := Contract.Shift.regressive_back
@[deprecated (since := "2026-12-11")] alias mass_pos := Contract.mass_pos

end Lex.PublicDebt
