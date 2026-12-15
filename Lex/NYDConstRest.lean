import Lex.APCommonFactor
import Lex.Transitions
import Lex.WeightedSupermajority

open Finset Filter

namespace Lex.NYDConstRest

open Classical Contract HybridRisk APCommonFactor

variable {W : World} {C : Contract W}

section Relief

variable {K : Type*} {cap : W.Being → Prop} {κ : W.Being → C.State → K}

theorem not_veiledProtectsF_of_relief {lP lO : C.Law} (hP : lP ∈ C.feasible)
    (hle : ∀ s b, C.suffering lP s b ≤ C.suffering lO s b) (hlt : ∃ s b, C.suffering lP s b < C.suffering lO s b)
    (hex : ¬ ExcusedF C cap κ lO lP) : ¬ VeiledProtectsF C cap κ lO := by
  intro h
  obtain ⟨s₀, b₀, h₀⟩ := hlt
  exact hex (h lP hP (superiorF_of_pareto (fun s b => neg_le_neg (hle s b)) ⟨s₀, b₀, neg_lt_neg h₀⟩))

theorem not_veiledProtects_of_relief {lP lO : C.Law} (hP : lP ∈ C.feasible)
    (hle : ∀ s b, C.suffering lP s b ≤ C.suffering lO s b) {s₀ : C.State} {b₀ : W.Being}
    (h₀ : C.suffering lP s₀ b₀ < C.suffering lO s₀ b₀) (hex : ¬ ConsentExcused C lO lP) : ¬ VeiledProtects C lO :=
  fun h => hex (h lP hP (vSuperior_of_lt hle h₀))

theorem valueF_id_single (T : ℕ) (w : C.State → W.Being → ℝ) {b : W.Being} (hb : b ∈ W.upto T) (δ : C.State → ℝ) :
    valueF C cap κ T id (fun s c => if c = b then w s c + δ s else w s c) - valueF C cap κ T id w =
      C.chance b * ∑ s ∈ C.states, C.prob s * δ s := by
  rw [valueF_id, valueF_id]
  unfold Contract.valueP
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single b]
  · simp only [id, if_true]; ring
  · intro c _ hc
    simp only [id, if_neg hc, sub_self]
  · intro hn; exact absurd hb hn

end Relief

section Accruals

open Transitions

theorem fixed_position_neutral {v p L r y : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hL : 0 ≤ L) (hy : y ≤ socX v p L) :
    surplus v p L r y = surplus v p L 0 y ∧ y ≤ privX v p L r := by
  have h1 : y ≤ privX v p L r := by
    rw [privX_eq]; nlinarith [mul_nonneg (mul_nonneg hp hr) hL]
  have h0 : y ≤ privX v p L 0 := by rw [privX_zero]; exact hy
  refine ⟨?_, h1⟩
  unfold surplus
  rw [if_pos h1, if_pos h0]

theorem accrual_fixed_share {v p L r y : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hL : 0 ≤ L) (hy : y ≤ socX v p L)
    {φ : ℝ → ℝ} (hφ : Chooser φ) {n : ℕ} (hn : 0 < n) {wL wG x : ℝ} (hx : 0 ≤ x) (h : wL + x ≤ wG - x / n) :
    surplus v p L r y = surplus v p L 0 y ∧ φ wL + n * φ wG ≤ φ (wL + x) + n * φ (wG - x / n) :=
  ⟨(fixed_position_neutral hp hr hL hy).1, Contract.share_loss hφ hn hx h⟩

theorem accrual_chosen_overinvests {v p L r : ℝ} (hp : 0 < p) (hL : 0 < L) (hr : 0 < r) :
    ∃ y, surplus v p L r y < surplus v p L 0 y := by
  have hb := band_nonempty (v := v) hp hL hr
  refine ⟨(socX v p L + privX v p L r) / 2, relief_overinvests (by linarith) (by linarith)⟩

end Accruals

section Entrench

open WeightedSupermajority

variable (Q : WVote C)

theorem never_justified_of_deep (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 ≤ Q.b) (hbF : Q.b < Q.F₁)
    (hm : 0 < Q.m) (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') {θ₀ : ℝ} (hnever : ∀ s, ¬ Q.pass θ₀ s)
    (hfeas : Q.law θ₀ ∈ C.feasible) : C.Justified (Q.law θ₀) := by
  refine ⟨hfeas, fun l hl hsup => ?_⟩
  obtain ⟨θ', rfl⟩ := honly l hl
  set φ : ℝ → ℝ := fun z => min z (-Q.b) with hφdef
  have hφ : Chooser φ := chooser_min (-Q.b)
  have hfb : felt φ Q.b = 0 := by
    simp only [felt, hφdef, min_self]
    rw [min_eq_right (by linarith : -Q.b ≤ 0)]; ring
  have hfF : felt φ Q.F₁ = Q.F₁ - Q.b := by
    simp only [felt, hφdef]
    rw [min_eq_right (by linarith : -Q.b ≤ 0), min_eq_left (by linarith : -Q.F₁ ≤ -Q.b)]; ring
  have hE : Q.E φ = Q.m * (Q.F₁ - Q.b) := by rw [Q.E_of_F₂ hF₂, hfF]
  have hEpos : 0 < Q.E φ := by rw [hE]; exact mul_pos hm (by linarith)
  have hA := felt_nonneg hφ.1 ha
  have h0 : ∀ s, Q.sc φ θ₀ s = 0 := fun s => by rw [Q.sc_fail (hnever s), hfb, zero_mul]
  have hge : ∀ s, Q.sc φ θ₀ s ≤ Q.sc φ θ' s := fun s => by
    rw [h0 s]
    by_cases hp : Q.pass θ' s
    · rw [Q.sc_pass hp]
      have := mul_nonneg hA (sub_nonneg.2 (Q.fv_le s))
      linarith
    · rw [Q.sc_fail hp, hfb, zero_mul]
  by_cases hd : ∃ s, Q.pass θ' s
  · obtain ⟨s₀, hs₀⟩ := hd
    refine Q.not_superior_of_sc hφ hge (s₀ := s₀) ?_ hsup
    rw [h0 s₀, Q.sc_pass hs₀]
    have := mul_nonneg hA (sub_nonneg.2 (Q.fv_le s₀))
    linarith
  · exact Q.not_superior_of_agree (θ := θ₀) (θ' := θ')
      (fun s => ⟨fun h => absurd h fun h' => hd ⟨s, h'⟩, fun h => absurd h (hnever s)⟩) hsup

theorem unanimity_not_beaten_by_never (hF₂ : Q.F₂ = 0) (hless : Q.m * Q.F₁ < Q.b * Q.tot)
    {s₁ : C.State} (hs₁ : Q.fv s₁ = Q.tot) {θ₀ : ℝ} (hnever : ∀ s, ¬ Q.pass θ₀ s) :
    ¬ C.Superior (Q.law θ₀) (Q.law 1) := by
  have hEid : Q.E id = Q.m * Q.F₁ := by rw [Q.E_of_F₂ hF₂, felt_id]
  refine Q.not_superior_of_sc chooser_id (θ := 1) (θ' := θ₀) (fun s => ?_) (s₀ := s₁) ?_
  · by_cases hp : Q.pass 1 s
    · have hfv := (Q.pass_one_iff s).1 hp
      rw [Q.sc_pass hp, Q.sc_fail (hnever s), hEid, felt_id, felt_id, hfv, sub_self, mul_zero, zero_add]
      exact hless.le
    · rw [Q.sc_fail hp, Q.sc_fail (hnever s)]
  · have hp : Q.pass 1 s₁ := (Q.pass_one_iff s₁).2 hs₁
    rw [Q.sc_pass hp, Q.sc_fail (hnever s₁), hEid, felt_id, felt_id, hs₁, sub_self, mul_zero, zero_add]
    exact hless

theorem never_unanimity_split (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 ≤ Q.b) (hbF : Q.b < Q.F₁)
    (hm : 0 < Q.m) (hless : Q.m * Q.F₁ < Q.b * Q.tot) {s₁ : C.State} (hs₁ : Q.fv s₁ = Q.tot)
    (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') {θ₀ : ℝ} (hnever : ∀ s, ¬ Q.pass θ₀ s)
    (hfeas : Q.law θ₀ ∈ C.feasible) (h1 : Q.law 1 ∈ C.feasible) :
    C.Justified (Q.law θ₀) ∧ ¬ C.Superior (Q.law 1) (Q.law θ₀) ∧ ¬ C.Superior (Q.law θ₀) (Q.law 1) := by
  have hJ := never_justified_of_deep Q hF₂ ha hb hbF hm honly hnever hfeas
  exact ⟨hJ, hJ.2 _ h1, unanimity_not_beaten_by_never Q hF₂ hless hs₁ hnever⟩

end Entrench

end Lex.NYDConstRest
