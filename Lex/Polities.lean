import Lex.International
import Lex.Subsidiarity
import Lex.Elections
import Lex.GeneralTheorems
import Lex.SharesGain

open Finset Filter

namespace Lex.Polities

open Contract

section Tools

variable {W : World} {C : Contract W}

theorem equal_shares_superior {G : Finset W.Being} {w0 : ℝ} (hch : ∀ b ∈ G, C.chance b = w0) {l lE : C.Law}
    {m : C.State → ℝ} (hE : lE ∈ C.feasible) (heq : ∀ s, ∀ b ∈ G, C.welfare lE s b = m s)
    (hmean : ∀ s, ∑ b ∈ G, C.welfare l s b ≤ G.card * m s)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare lE s b)
    (hgap : ∃ s, ∃ b ∈ G, C.welfare l s b < m s) : C.Superior lE l ∧ ¬ C.Justified l := by
  have h := superior_of_equalize hch heq hmean hout hgap
  exact ⟨h, not_justified_of_superior hE h⟩

end Tools

noncomputable def perCap (k g s : ℝ) : ℝ := k / s + g * s / 4

theorem perCap_sub (k g : ℝ) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) :
    perCap k g s₁ - perCap k g s₂ = (s₂ - s₁) * (4 * k - g * s₁ * s₂) / (4 * s₁ * s₂) := by
  unfold perCap
  field_simp
  ring

theorem enlarge_iff {k g s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₁₂ : s₁ < s₂) :
    perCap k g s₂ < perCap k g s₁ ↔ g * s₁ * s₂ < 4 * k := by
  have h₂ : 0 < s₂ := h₁.trans h₁₂
  have hd : 0 < 4 * s₁ * s₂ := by positivity
  have hs : 0 < s₂ - s₁ := sub_pos.2 h₁₂
  rw [← sub_pos, perCap_sub k g h₁ h₂, div_pos_iff_of_pos_right hd, mul_pos_iff_of_pos_left hs, sub_pos]

theorem perCap_ge {k g s : ℝ} (hk : 0 ≤ k) (hg : 0 ≤ g) (hs : 0 < s) : Real.sqrt (k * g) ≤ perCap k g s := by
  have hY : 0 ≤ k + g * s ^ 2 / 4 := by positivity
  have h1 : Real.sqrt (k * g) * s ≤ k + g * s ^ 2 / 4 :=
    calc Real.sqrt (k * g) * s = Real.sqrt (k * g * s ^ 2) := by
          rw [Real.sqrt_mul (mul_nonneg hk hg), Real.sqrt_sq hs.le]
      _ ≤ Real.sqrt ((k + g * s ^ 2 / 4) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (k - g * s ^ 2 / 4)])
      _ = k + g * s ^ 2 / 4 := Real.sqrt_sq hY
  have e : perCap k g s = (k + g * s ^ 2 / 4) / s := by
    unfold perCap
    field_simp
  rw [e, le_div_iff₀ hs]
  exact h1

theorem perCap_opt {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    perCap (a ^ 2) (c ^ 2) (2 * a / c) = Real.sqrt (a ^ 2 * c ^ 2) := by
  rw [← mul_pow, Real.sqrt_sq (by positivity)]
  unfold perCap
  field_simp
  ring

theorem scale_only {k s₁ s₂ : ℝ} (hk : 0 < k) (h₁ : 0 < s₁) (h₁₂ : s₁ < s₂) : perCap k 0 s₂ < perCap k 0 s₁ :=
  (enlarge_iff h₁ h₁₂).2 (by linarith)

theorem het_only {g s₁ s₂ : ℝ} (hg : 0 < g) (h₁₂ : s₁ < s₂) : perCap 0 g s₁ < perCap 0 g s₂ := by
  unfold perCap
  rw [zero_div, zero_div, zero_add, zero_add]
  have := mul_lt_mul_of_pos_left h₁₂ hg
  linarith

theorem merge_iff (k h nB : ℝ) : k + nB * h < 2 * k ↔ nB * h < k := by
  constructor <;> intro h' <;> linarith

section Borders

open Classical

variable {W : World} {C : Contract W}

theorem border_change_rejected_of_sharesGain {G : Finset W.Being} {l l' : C.Law} (hS : Contract.SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hgt : ∃ s, Contract.total C G l s < Contract.total C G l' s) : ¬ C.Justified l :=
  hS.not_justified hout hgt

theorem border_change_rejected {G : Finset W.Being} (hT : Transfers C G) {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) :
    ¬ C.Justified l :=
  border_change_rejected_of_sharesGain (hT.sharesGain hl' hge) hout hgt

theorem secession_by_part_rejected_of_sharesGain [Nonempty C.State] {S R : Finset W.Being} (hS : S.Nonempty)
    {lU lX : C.Law} (hSG : Contract.SharesGain C (S ∪ R) lX lU)
    (hgain : ∀ b ∈ S, C.expWelfare lU b < C.expWelfare lX b)
    (hout : ∀ s b, b ∉ S ∪ R → C.welfare lX s b ≤ C.welfare lU s b)
    (hloss : ∀ s, Contract.total C (S ∪ R) lX s < Contract.total C (S ∪ R) lU s) :
    0 < Contract.margin C S lX lU ∧ ¬ C.Justified lX :=
  ⟨Contract.margin_pos_of_all hS hgain, border_change_rejected_of_sharesGain hSG hout ⟨Classical.arbitrary _, hloss _⟩⟩

theorem secession_by_part_rejected [Nonempty C.State] {S R : Finset W.Being} (hS : S.Nonempty)
    (hT : Transfers C (S ∪ R)) {lU lX : C.Law} (hU : lU ∈ C.feasible)
    (hgain : ∀ b ∈ S, C.expWelfare lU b < C.expWelfare lX b)
    (hout : ∀ s b, b ∉ S ∪ R → C.welfare lX s b ≤ C.welfare lU s b)
    (hloss : ∀ s, total C (S ∪ R) lX s < total C (S ∪ R) lU s) :
    0 < margin C S lX lU ∧ ¬ C.Justified lX :=
  secession_by_part_rejected_of_sharesGain hS (hT.sharesGain hU fun s => (hloss s).le) hgain hout hloss

theorem veto_by_remainder_rejected_of_sharesGain [Nonempty C.State] {S R : Finset W.Being} (hR : R.Nonempty)
    {lU lX : C.Law} (hS : Contract.SharesGain C (S ∪ R) lU lX)
    (hkeep : ∀ b ∈ R, C.expWelfare lX b < C.expWelfare lU b)
    (hout : ∀ s b, b ∉ S ∪ R → C.welfare lU s b ≤ C.welfare lX s b)
    (hgain : ∀ s, Contract.total C (S ∪ R) lU s < Contract.total C (S ∪ R) lX s) :
    0 < Contract.margin C R lU lX ∧ ¬ C.Justified lU :=
  ⟨Contract.margin_pos_of_all hR hkeep, border_change_rejected_of_sharesGain hS hout ⟨Classical.arbitrary _, hgain _⟩⟩

theorem veto_by_remainder_rejected [Nonempty C.State] {S R : Finset W.Being} (hR : R.Nonempty)
    (hT : Transfers C (S ∪ R)) {lU lX : C.Law} (hX : lX ∈ C.feasible)
    (hkeep : ∀ b ∈ R, C.expWelfare lX b < C.expWelfare lU b)
    (hout : ∀ s b, b ∉ S ∪ R → C.welfare lU s b ≤ C.welfare lX s b)
    (hgain : ∀ s, total C (S ∪ R) lU s < total C (S ∪ R) lX s) :
    0 < margin C R lU lX ∧ ¬ C.Justified lU :=
  veto_by_remainder_rejected_of_sharesGain hR (hT.sharesGain hX fun s => (hgain s).le) hkeep hout hgain

theorem not_able_of_unreached {j : C.Level} {t : C.Task} {b : W.Being} (hb : b ∈ C.affected t)
    (hj : b ∉ C.scope j) : ¬ C.able j t :=
  fun h => hj (C.able_scope j t h hb)

theorem part_level_cannot_decide {V : Levels C} {t : C.Task} {j : C.Level} {b : W.Being} (hb : b ∈ C.affected t)
    (hj : b ∉ C.scope j) : ¬ Decides C V t j :=
  fun h => hj (h.1.1 hb)

theorem Justified.secession_level {l : C.Law} (h : C.Justified l) (hU : Subsidiarity.Unable C) {t : C.Task}
    {S R : Set W.Being} (hS : S ⊆ C.affected t) (hR : R ⊆ C.affected t) : S ∪ R ⊆ C.scope (C.assigned l t) :=
  fun _ hb => C.able_scope _ t (Subsidiarity.Justified.able_assigned h hU t) (Set.union_subset hS hR hb)

theorem subsidiary_secession_level {move : C.Law → C.Task → C.Level → C.Law} {can : C.Level → C.Task → Prop}
    {l : C.Law} (hP4 : C.SubsidiaryCapable move can l) {t : C.Task} {S R : Set W.Being} (hS : S ⊆ C.affected t)
    (hR : R ⊆ C.affected t) : S ∪ R ⊆ C.scope (C.assigned l t) :=
  fun _ hb => (hP4 t).1.1 (Set.union_subset hS hR hb)

theorem decides_reaches {V : Levels C} {t : C.Task} {j : C.Level} (h : Decides C V t j) :
    C.affected t ⊆ C.scope j :=
  h.1.1

theorem remainder_votes {V : Levels C} {t : C.Task} {j : C.Level} (h : Decides C V t j) {E : Finset W.Being}
    {b : W.Being} (hE : b ∈ E) (ha : b ∈ C.affected t) (hp : W.party b) : b ∈ electorate C t j E := by
  unfold electorate
  exact Finset.mem_filter.2 ⟨hE, ha, decides_reaches h ha, hp⟩

theorem recognition_no_weight {l l' : C.Law} (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l' s b = C.welfare l s b) : C.Justified l ↔ C.Justified l' :=
  General.justified_iff_congr hl hl' h

end Borders

theorem independence_iff {K τ N f : ℝ} (hτ : 0 < τ) (hN : 0 < N) :
    (1 - f) * N * τ < K ↔ 1 - K / (τ * N) < f := by
  have hτN : 0 < τ * N := mul_pos hτ hN
  have e : (1 - f) * N * τ = (1 - f) * (τ * N) := by ring
  rw [e, ← lt_div_iff₀ hτN]
  constructor <;> intro h <;> linarith

theorem independence_mono {K τ N f f' : ℝ} (hτ : 0 ≤ τ) (hN : 0 ≤ N) (h : (1 - f) * N * τ < K) (hf : f ≤ f') :
    (1 - f') * N * τ < K := by
  have : (1 - f') * N * τ ≤ (1 - f) * N * τ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN) hτ
  linarith

theorem independence_majority {K τ N f : ℝ} (hτ : 0 < τ) (hN : 0 < N) (h2 : 2 * K ≤ τ * N)
    (h : (1 - f) * N * τ < K) : 1 / 2 < f := by
  have h1 := (independence_iff hτ hN).1 h
  have h3 : K / (τ * N) ≤ 1 / 2 := by
    rw [div_le_iff₀ (mul_pos hτ hN)]
    linarith
  linarith

section Membership

open Classical

variable {W : World} {C : Contract W}

theorem stateless_not_justified {l l' : C.Law} {b : W.Being} (hl' : l' ∈ C.feasible) (hu : Unharmed C l l' b)
    (hself : ∀ s, C.welfare l s b ≤ C.welfare l' s b) (hgain : ∃ s, C.welfare l s b < C.welfare l' s b) :
    ¬ C.Justified l :=
  not_justified_of_unharmed hl' hu hself hgain

theorem dual_ban_rejected (L : Liberties C) {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x)
    (hf : L.lift l b x ∈ C.feasible) (hu : Unharmed C l (L.lift l b x) b)
    (hself : ∀ s, ¬ L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b)
    (hgain : ∃ s, C.welfare l s b < C.welfare (L.lift l b x) s b) :
    ¬ C.ExAnteFreedom L.competent L.lift l :=
  International.restriction_rejected L hx hf hu hself hgain

theorem electorate_territorial {terr : C.Level → Set Place} (hT : International.Territorial C terr) (t : C.Task)
    (j : C.Level) (E : Finset W.Being) (b : W.Being) :
    b ∈ electorate C t j E ↔ b ∈ E ∧ b ∈ C.affected t ∧ W.place b ∈ terr j ∧ W.party b := by
  unfold electorate
  rw [Finset.mem_filter, hT.scope_eq]

theorem same_place_same_electorate {terr : C.Level → Set Place} (hT : International.Territorial C terr)
    {t : C.Task} {E : Finset W.Being} {b b' : W.Being} (hp : W.place b = W.place b') (hE : b ∈ E) (hE' : b' ∈ E)
    (ha : b ∈ C.affected t) (ha' : b' ∈ C.affected t) (hb : W.party b) (hb' : W.party b') (j : C.Level) :
    b ∈ electorate C t j E ↔ b' ∈ electorate C t j E := by
  rw [electorate_territorial hT, electorate_territorial hT, hp]
  exact ⟨fun h => ⟨hE', ha', h.2.2.1, hb'⟩, fun h => ⟨hE, ha, h.2.2.1, hb⟩⟩

theorem electorate_in_territory {V : Levels C} (T : Territory V) {t : C.Task} {j : C.Level} {E : Finset W.Being}
    {b : W.Being} (h : b ∈ electorate C t j E) : W.place b ∈ T.territory j :=
  T.scope_in j b (Finset.mem_filter.1 h).2.2.1

theorem electorate_territory {V : Levels C} (T : Territory V) (hT : International.Territorial C T.territory)
    (t : C.Task) (j : C.Level) (E : Finset W.Being) (b : W.Being) :
    b ∈ electorate C t j E ↔ b ∈ E ∧ b ∈ C.affected t ∧ W.place b ∈ T.territory j ∧ W.party b :=
  electorate_territorial hT t j E b

end Membership

section Leave

open Classical

variable {W : World} {C : Contract W}

theorem leave_fails_weighing (L : Liberties C) {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x)
    (hf : L.lift l b x ∈ C.feasible) (hsov : ∀ s, C.welfare l s b ≤ C.welfare (L.lift l b x) s b) {τ : ℝ}
    (hfisc : ∀ T, W.gen b ≤ T → ∑ c ∈ (W.upto T).erase b,
      C.chance c * (C.expWelfare l c - C.expWelfare (L.lift l b x) c) ≤ C.chance b * τ)
    (hgain : τ ≤ C.expWelfare (L.lift l b x) b - C.expWelfare l b) :
    ¬ WeighedFreedomStrict C L.competent L.lift l := by
  intro h
  obtain ⟨T, hT, hTb⟩ := ((International.WeighedFreedomStrict.movement L h hx hf hsov).and
    (eventually_ge_atTop (W.gen b))).exists
  have h1 := hfisc T hTb
  have h2 := mul_le_mul_of_nonneg_left hgain (C.chance_pos b).le
  linarith

theorem charge_beats_ban {lB lK : C.Law} {b : W.Being} (hK : lK ∈ C.feasible) (hu : Unharmed C lB lK b)
    (hself : ∀ s, C.welfare lB s b ≤ C.welfare lK s b) (hgain : ∃ s, C.welfare lB s b < C.welfare lK s b) :
    ¬ C.Justified lB :=
  not_justified_of_unharmed hK hu hself hgain

end Leave

noncomputable def take (e x : ℝ) : ℝ := if x ≤ e then x else 0

theorem take_le_min {e X x : ℝ} (he : 0 ≤ e) (hx : x ≤ X) : take e x ≤ min X e := by
  unfold take
  split_ifs with h
  · exact le_min hx h
  · exact le_min (by linarith) he

theorem take_min {e X : ℝ} : take e (min X e) = min X e := by
  unfold take
  split_ifs with h
  · rfl
  · exact absurd (min_le_right X e) h

theorem effort_le (κ e : ℝ) : κ * e - e ^ 2 / 2 ≤ κ * κ - κ ^ 2 / 2 := by
  nlinarith [sq_nonneg (e - κ)]

theorem capacity_effort (a abar e : ℝ) :
    a + e + (abar - a) - e ^ 2 / 2 ≤ a + 1 + (abar - a) - 1 ^ 2 / 2 ∧ a + 1 + (abar - a) - 1 ^ 2 / 2 = abar + 1 / 2 :=
  ⟨by nlinarith [sq_nonneg (e - 1)], by ring⟩

theorem revenue_loss (θ : ℝ) : (1 * 1 - 1 ^ 2 / 2) - ((1 - θ) - (1 - θ) ^ 2 / 2) = θ ^ 2 / 2 := by
  ring

noncomputable def regionW (abar a θ : ℝ) : ℝ := abar + (1 - θ) * (a - abar) + (1 - θ ^ 2) / 2

theorem regionW_eq (abar a θ : ℝ) :
    (1 - θ) * (a + (1 - θ)) + θ * (abar + (1 - θ)) - (1 - θ) ^ 2 / 2 = regionW abar a θ := by
  unfold regionW
  ring

theorem full_revenue_dominated {abar a θ : ℝ} (hθ : θ < 1) (ha : 0 < a - abar + (1 + θ) / 2) :
    regionW abar a 1 < regionW abar a θ := by
  have e : regionW abar a θ - regionW abar a 1 = (1 - θ) * (a - abar + (1 + θ) / 2) := by
    unfold regionW
    ring
  have : 0 < (1 - θ) * (a - abar + (1 + θ) / 2) := mul_pos (by linarith) ha
  linarith

theorem pair_util_split {abar d θ : ℝ} (hθ : θ ≠ 0) :
    regionW abar (abar + d) θ + regionW abar (abar - d) θ < regionW abar (abar + d) 0 + regionW abar (abar - d) 0 := by
  have : 0 < θ ^ 2 := by positivity
  unfold regionW
  nlinarith

theorem maximin_split {abar d : ℝ} (hd : 0 < d) :
    regionW abar (abar - d) 0 < regionW abar (abar - d) d := by
  have e : regionW abar (abar - d) d - regionW abar (abar - d) 0 = d ^ 2 / 2 := by
    unfold regionW
    ring
  have : 0 < d ^ 2 / 2 := by positivity
  linarith

section Equalization

variable {W : World} {C : Contract W}

theorem capacity_mean {G : Finset W.Being} {l : C.Law} {c0 : C.State → ℝ} {a : W.Being → ℝ}
    {e τ : C.State → W.Being → ℝ}
    (hl : ∀ s, ∀ b ∈ G, C.welfare l s b = c0 s + a b + e s b - e s b ^ 2 / 2 + τ s b)
    (hτ : ∀ s, ∑ b ∈ G, τ s b = 0) (s : C.State) :
    ∑ b ∈ G, C.welfare l s b ≤ G.card * (c0 s + (∑ b ∈ G, a b) / G.card + 1 / 2) := by
  have h1 : ∑ b ∈ G, C.welfare l s b ≤ ∑ b ∈ G, (c0 s + 1 / 2 + a b + τ s b) :=
    Finset.sum_le_sum fun b hb => by rw [hl s b hb]; nlinarith [sq_nonneg (e s b - 1)]
  have h2 : ∑ b ∈ G, (c0 s + 1 / 2 + a b + τ s b) = G.card * (c0 s + 1 / 2) + ∑ b ∈ G, a b + ∑ b ∈ G, τ s b := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hτ s] at h2
  rcases G.eq_empty_or_nonempty with hG | hG
  · subst hG
    simp
  · have hc : (G.card : ℝ) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
    have h3 : (G.card : ℝ) * ((∑ b ∈ G, a b) / G.card) = ∑ b ∈ G, a b := mul_div_cancel₀ _ hc
    have h4 : (G.card : ℝ) * (c0 s + (∑ b ∈ G, a b) / G.card + 1 / 2) =
        G.card * (c0 s + 1 / 2) + G.card * ((∑ b ∈ G, a b) / G.card) := by ring
    rw [h4, h3]
    linarith

theorem capacity_equalization_prefers {G : Finset W.Being} {w0 : ℝ} (hch : ∀ b ∈ G, C.chance b = w0) {l lC : C.Law}
    {c0 : C.State → ℝ} {a : W.Being → ℝ} {e τ : C.State → W.Being → ℝ}
    (hl : ∀ s, ∀ b ∈ G, C.welfare l s b = c0 s + a b + e s b - e s b ^ 2 / 2 + τ s b)
    (hτ : ∀ s, ∑ b ∈ G, τ s b = 0)
    (hC : ∀ s, ∀ b ∈ G, C.welfare lC s b = c0 s + (∑ b ∈ G, a b) / G.card + 1 / 2)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare lC s b) : C.Prefers lC l :=
  prefers_of_equalize hch hC (capacity_mean hl hτ) hout

theorem capacity_equalization_superior {G : Finset W.Being} {w0 : ℝ} (hch : ∀ b ∈ G, C.chance b = w0)
    {l lC : C.Law} (hlC : lC ∈ C.feasible) {c0 : C.State → ℝ} {a : W.Being → ℝ} {e τ : C.State → W.Being → ℝ}
    (hl : ∀ s, ∀ b ∈ G, C.welfare l s b = c0 s + a b + e s b - e s b ^ 2 / 2 + τ s b)
    (hτ : ∀ s, ∑ b ∈ G, τ s b = 0)
    (hC : ∀ s, ∀ b ∈ G, C.welfare lC s b = c0 s + (∑ b ∈ G, a b) / G.card + 1 / 2)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare lC s b)
    (hgap : ∃ s, ∃ b ∈ G, C.welfare l s b < c0 s + (∑ b ∈ G, a b) / G.card + 1 / 2) :
    C.Superior lC l ∧ ¬ C.Justified l :=
  equal_shares_superior hch hlC hC (capacity_mean hl hτ) hout hgap

end Equalization

noncomputable def borrowNet (ρ D : ℝ) : ℝ := D - D ^ 2 / 2 - ρ * D

theorem borrow_le (ρ D : ℝ) : borrowNet ρ D ≤ borrowNet ρ (1 - ρ) := by
  unfold borrowNet
  nlinarith [sq_nonneg (D - (1 - ρ))]

noncomputable def perceived (R β : ℝ) (n : ℕ) : ℝ := R * (1 - β * (n - 1) / n)

theorem own_margin (R β : ℝ) {n : ℕ} (hn : (n : ℝ) ≠ 0) : (1 - β) * R + β * R / n = perceived R β n := by
  unfold perceived
  field_simp
  ring

theorem region_cost (R β D : ℝ) {n : ℕ} (hn : (n : ℝ) ≠ 0) : (1 - β) * R * D + β * R / n * (n * D) = R * D := by
  field_simp
  ring

theorem perceived_lt {R β : ℝ} {n : ℕ} (hR : 0 < R) (hβ : 0 < β) (hn : 2 ≤ n) : perceived R β n < R := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < β * (n - 1) / n := by
    have : (0 : ℝ) < n - 1 := by linarith
    positivity
  unfold perceived
  nlinarith

theorem soft_loss (R ρ : ℝ) : borrowNet R (1 - R) - borrowNet R (1 - ρ) = (R - ρ) ^ 2 / 2 := by
  unfold borrowNet
  ring

theorem bailout_tempting {φ : ℝ → ℝ} (hφ : Chooser φ) {L : ℝ} (hL : 0 ≤ L) :
    φ (-L) + φ 0 ≤ φ (-L / 2) + φ (-L / 2) :=
  spread_le hφ (by linarith) (by linarith) (by linarith)

theorem debt_limit {ρ R D : ℝ} (hρR : ρ ≤ R) (hD : D ≤ 1 - R) : borrowNet ρ D ≤ borrowNet ρ (1 - R) := by
  unfold borrowNet
  nlinarith [mul_nonneg (sub_nonneg.2 hD) (by linarith : (0 : ℝ) ≤ (1 - ρ) - ((1 - R) + D) / 2)]

section SoftBudget

variable {W : World} {C : Contract W}

structure SoftBudget (C : Contract W) (lS lH : C.Law) (G : Finset W.Being) (R ρ : ℝ)
    (base : C.State → W.Being → ℝ) : Prop where
  soft : ∀ s, ∀ b ∈ G, C.welfare lS s b = base s b + borrowNet R (1 - ρ)
  hard : ∀ s, ∀ b ∈ G, C.welfare lH s b = base s b + borrowNet R (1 - R)
  out : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lH s b

namespace SoftBudget

variable {lS lH : C.Law} {G : Finset W.Being} {R ρ : ℝ} {base : C.State → W.Being → ℝ}

theorem paretoBetter [Nonempty C.State] (h : SoftBudget C lS lH G R ρ base) (hG : G.Nonempty) (hρ : ρ ≠ R) :
    C.ParetoBetter lH lS := by
  have hgap : 0 < (R - ρ) ^ 2 / 2 := by
    have : R - ρ ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
    positivity
  have key : borrowNet R (1 - ρ) < borrowNet R (1 - R) := by linarith [soft_loss R ρ]
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ G
    · rw [h.soft s b hb, h.hard s b hb]
      linarith
    · rw [h.out s b hb]
  · obtain ⟨b, hb⟩ := hG
    exact ⟨Classical.arbitrary _, b, by rw [h.soft _ b hb, h.hard _ b hb]; linarith⟩

theorem not_justified [Nonempty C.State] (h : SoftBudget C lS lH G R ρ base) (hG : G.Nonempty) (hρ : ρ ≠ R)
    (hH : lH ∈ C.feasible) : ¬ C.Justified lS :=
  fun hj => hj.efficient ⟨lH, hH, h.paretoBetter hG hρ⟩

theorem idle (h : SoftBudget C lS lH G R ρ base) (hρ : ρ = R) : ¬ C.Superior lH lS := by
  refine not_superior_of_le fun s b => ?_
  by_cases hb : b ∈ G
  · rw [h.soft s b hb, h.hard s b hb, hρ]
  · rw [h.out s b hb]

end SoftBudget

end SoftBudget

theorem unfunded_ge {D : Set ℝ} {B : ℝ → ℝ} {c qF qU : ℝ} (hc : 0 < c) (hF : qF ∈ D) (hU : qU ∈ D)
    (hFmax : ∀ z ∈ D, B z - c * z ≤ B qF - c * qF) (hUmax : ∀ z ∈ D, B z ≤ B qU) : qF ≤ qU :=
  International.le_of_argmax (c := fun z => -B z) (β := -c) (β' := 0) (by linarith) hF hU
    (fun z hz => by have := hFmax z hz; simp only [neg_mul, sub_neg_eq_add]; linarith)
    (fun z hz => by have := hUmax z hz; simp only [zero_mul, sub_neg_eq_add]; linarith)

theorem mandate_loss (b c : ℝ) :
    (b * (b - c) - (b - c) ^ 2 / 2 - c * (b - c)) - (b * b - b ^ 2 / 2 - c * b) = c ^ 2 / 2 := by
  ring

theorem matching_choice (v m g : ℝ) :
    v * g - g ^ 2 / 2 - (1 - m) * g ≤ v * (v - 1 + m) - (v - 1 + m) ^ 2 / 2 - (1 - m) * (v - 1 + m) := by
  nlinarith [sq_nonneg (g - (v - 1 + m))]

theorem matching_loss (v m : ℝ) :
    (v * (v - 1) - (v - 1) ^ 2 / 2 - (v - 1)) - (v * (v - 1 + m) - (v - 1 + m) ^ 2 / 2 - (v - 1 + m)) =
      m ^ 2 / 2 := by
  ring

theorem formula_over_discretion {W : World} {C : Contract W} [Nonempty C.State] {lD lR : C.Law}
    (K : Elections.Contest C lD lR) (hR : lR ∈ C.feasible) : C.Superior lR lD ∧ ¬ C.Justified lD :=
  ⟨K.rule_superior, K.discretion_not_justified hR⟩

namespace Models

def kindP : Fin 4 → Kind := ![.human, .human, .ai, .human]

def substrateP : Fin 4 → Substrate := ![.body, .body, .cyber, .body]

def placeP : Fin 4 → Place := ![.earth, .earth, .earth, .colony 0]

def genP : Fin 4 → ℕ := ![0, 0, 0, 1]

abbrev world : World where
  Being := Fin 4
  Entity := Empty
  kind := kindP
  substrate := substrateP
  place := placeP
  gen := genP
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := ∅
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 4
  lineage b := b
  lives := fun b => by fin_cases b <;> simp [kindP, substrateP, Kind.Lives]
  entity_backed := fun e => e.elim
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun b hb => by fin_cases b <;> simp_all [kindP]
  earth_now := fun b hb => by fin_cases b <;> simp_all [genP, placeP]
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

def lvScope : Fin 5 → Finset (Fin 4) := ![{0}, {1, 2}, {0, 1, 2}, Finset.univ, {2}]

def tkAff : Fin 3 → Finset (Fin 4) := ![{0, 1, 2}, Finset.univ, {2}]

noncomputable abbrev mk (L : Type) (feas : Set L) (w : L → Fin 4 → Fin 4 → ℝ) (fr : L → Fin 4 → Unit → Prop) :
    Contract world :=
  Assemble.assemble L feas
    { State := Fin 4, states := Finset.univ, bad := fun s b => b = s, some_bad := fun s => ⟨s, rfl⟩
      some_good := fun s => ⟨s + 1, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => ⟨⟨b, rfl⟩, b + 1, by fin_cases b <;> decide⟩
      standing_split := fun L => by
        have : (world.finite_lineage L).toFinset = {L} := by ext; simp
        rw [this, Finset.sum_singleton]
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp_all [kindP] }
    (.table w fun _ _ _ h => (h trivial).elim)
    (N := { free := fr, Measure := Empty, without := fun _ m => m.elim, needs := fun _ _ => ∅
            Level := Fin 5, Task := Fin 3, smaller := fun j k => lvScope j ⊂ lvScope k
            scope := fun j => ↑(lvScope j), affected := fun t => ↑(tkAff t)
            able := fun j t => tkAff t ⊆ lvScope j, assigned := fun _ _ => 3
            smaller_scope := fun _ _ h => Finset.coe_subset.2 h.subset
            smaller_irrefl := fun _ h => ssubset_irrefl _ h, able_scope := fun _ _ h => Finset.coe_subset.2 h })

variable {L : Type} {feas : Set L} {w : L → Fin 4 → Fin 4 → ℝ} {fr : L → Fin 4 → Unit → Prop}

theorem mk_upto {T : ℕ} (hT : 1 ≤ T) : world.upto T = Finset.univ := by
  ext b
  refine ⟨fun _ => Finset.mem_univ b, fun _ => world.mem_upto.2 ?_⟩
  exact (show genP b ≤ 1 by fin_cases b <;> decide).trans hT

theorem mk_value {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : L) :
    (mk L feas w fr).value T φ l = ∑ s : Fin 4, ∑ b : Fin 4, φ (w l s b) := by
  unfold Contract.value
  rw [mk_upto hT]
  simp

theorem mk_expWelfare (l : L) (b : Fin 4) : (mk L feas w fr).expWelfare l b = ∑ s : Fin 4, w l s b := by
  simp [Contract.expWelfare]

theorem mk_pBad (b : Fin 4) : Contract.pBad (mk L feas w fr) b = 1 := by
  unfold Contract.pBad
  rw [Finset.sum_filter]
  fin_cases b <;> simp

theorem mk_badMinority : BadMinority (mk L feas w fr) :=
  ⟨fun b _ => by rw [mk_pBad]; simp; norm_num⟩

theorem levels_model :
    ¬ (mk L feas w fr).able 0 0 ∧ (mk L feas w fr).able 2 0 ∧ (mk L feas w fr).able 3 1 ∧
      (mk L feas w fr).able 4 2 ∧ (mk L feas w fr).smaller 4 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ¬ tkAff 0 ⊆ lvScope 0
    decide
  · show tkAff 0 ⊆ lvScope 2
    decide
  · show tkAff 1 ⊆ lvScope 3
    decide
  · show tkAff 2 ⊆ lvScope 4
    decide
  · show lvScope 4 ⊂ lvScope 1
    decide

abbrev TL := Bool × (Fin 4 → Fin 4 → ℝ)

def balanced : Set TL := {l | ∀ s, ∑ b, l.2 s b = 0}

noncomputable def tw (base : Bool → Fin 4 → ℝ) (l : TL) (s b : Fin 4) : ℝ := base l.1 b + l.2 s b

noncomputable abbrev mkT (base : Bool → Fin 4 → ℝ) : Contract world := mk TL balanced (tw base) (fun _ _ _ => True)

theorem mkT_transfers (base : Bool → Fin 4 → ℝ) (G : Finset (Fin 4)) : Transfers (mkT base) G := by
  intro l' hl' τ hτ
  refine ⟨(l'.1, fun s b => l'.2 s b + if b ∈ G then τ s b else 0), ?_, ?_⟩
  · intro s
    show ∑ b, (l'.2 s b + if b ∈ G then τ s b else 0) = 0
    rw [Finset.sum_add_distrib, hl' s, Finset.sum_ite_mem, Finset.univ_inter, zero_add]
    exact hτ s
  · intro s b
    show tw base _ s b = tw base l' s b + _
    simp only [tw]
    split_ifs <;> ring

theorem mkT_top {base : Bool → Fin 4 → ℝ} {m : ℝ} (hb : ∀ β, ∑ b, base β b ≤ 4 * m) :
    ∀ l' ∈ (mkT base).feasible, (∀ s b, m ≤ (mkT base).welfare l' s b) → ∀ s b, (mkT base).welfare l' s b = m := by
  intro l' hl' hge s b
  have hsum : ∑ c, tw base l' s c ≤ 4 * m := by
    simp only [tw, Finset.sum_add_distrib]
    rw [hl' s]
    linarith [hb l'.1]
  have h0 : m ≤ tw base l' s 0 := hge s 0
  have h1 : m ≤ tw base l' s 1 := hge s 1
  have h2 : m ≤ tw base l' s 2 := hge s 2
  have h3 : m ≤ tw base l' s 3 := hge s 3
  rw [Fin.sum_univ_four] at hsum
  show tw base l' s b = m
  fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

noncomputable def baseS (g : ℝ) : Bool → Fin 4 → ℝ
  | false => fun _ => 0
  | true => ![g, -1, -1, 0]

theorem s1_results :
    Transfers (mkT (baseS 1)) Finset.univ ∧ (mkT (baseS 1)).Justified (false, 0) ∧
      0 < margin (mkT (baseS 1)) {0} (true, 0) (false, 0) ∧ ¬ (mkT (baseS 1)).Justified (true, 0) ∧
      BadMinority (mkT (baseS 1)) := by
  have hT := mkT_transfers (baseS 1) Finset.univ
  have hU : ((false, 0) : TL) ∈ (mkT (baseS 1)).feasible := fun s => by simp
  refine ⟨hT, ?_, ?_, ?_, mk_badMinority⟩
  · refine justified_of_equal hU (m := 0) (fun s b => by simp [tw, baseS]) (mkT_top fun β => ?_)
    cases β <;> simp [baseS, Fin.sum_univ_four]
  · refine margin_pos_of_all ⟨(0 : Fin 4), by simp⟩ fun b hb => ?_
    rw [Finset.mem_singleton] at hb
    subst hb
    rw [mk_expWelfare, mk_expWelfare]
    simp [tw, baseS]
  · refine border_change_rejected hT hU (fun s b hb => absurd (Finset.mem_univ b) hb) (fun s => ?_) ⟨0, ?_⟩ <;>
      simp [Contract.total, tw, baseS, Fin.sum_univ_four]

noncomputable def τ3 : Fin 4 → Fin 4 → ℝ := fun _ => ![1 / 4 - 3, 1 / 4 + 1, 1 / 4 + 1, 1 / 4]

theorem s3_results :
    (mkT (baseS 3)).Justified (true, τ3) ∧ 0 < margin (mkT (baseS 3)) {1, 2} (false, 0) (true, 0) ∧
      ¬ (mkT (baseS 3)).Justified (false, 0) := by
  have hT := mkT_transfers (baseS 3) Finset.univ
  have hX0 : ((true, 0) : TL) ∈ (mkT (baseS 3)).feasible := fun s => by simp
  have hX : ((true, τ3) : TL) ∈ (mkT (baseS 3)).feasible := fun s => by
    show ∑ b, τ3 s b = 0
    simp [τ3, Fin.sum_univ_four]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · refine justified_of_equal hX (m := 1 / 4) (fun s b => ?_) (mkT_top fun β => ?_)
    · show baseS 3 true b + τ3 s b = 1 / 4
      fin_cases b <;> simp [baseS, τ3]
    · cases β <;> simp [baseS, Fin.sum_univ_four]
      norm_num
  · refine margin_pos_of_all ⟨(1 : Fin 4), by simp⟩ fun b hb => ?_
    rw [mk_expWelfare, mk_expWelfare]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [tw, baseS]
  · refine border_change_rejected hT hX0 (fun s b hb => absurd (Finset.mem_univ b) hb) (fun s => ?_) ⟨0, ?_⟩ <;>
      simp [Contract.total, tw, baseS, Fin.sum_univ_four] <;> norm_num

noncomputable def wN (l : Bool) (_ : Fin 4) (b : Fin 4) : ℝ := if l then ![2, 2, -1, 0] b else 0

theorem n_both_justified :
    (mk Bool Set.univ wN (fun _ _ _ => True)).Justified false ∧
      (mk Bool Set.univ wN (fun _ _ _ => True)).Justified true := by
  have hlow : ∃ s b, (mk Bool Set.univ wN (fun _ _ _ => True)).welfare true s b < 0 :=
    ⟨0, 2, by simp [wN]⟩
  have hval : ∀ᶠ T in atTop, (mk Bool Set.univ wN (fun _ _ _ => True)).value T id false <
      (mk Bool Set.univ wN (fun _ _ _ => True)).value T id true :=
    (eventually_ge_atTop 1).mono fun T hT => by
      rw [mk_value hT, mk_value hT]
      simp [wN, Fin.sum_univ_four]
      norm_num
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact superior_irrefl _
    · exact not_superior_of_floor (t := 0) (fun s b => by simp [wN]) hlow
  · cases l'
    · exact not_superior_of_lt chooser_id hval
    · exact superior_irrefl _

noncomputable def wX (e : ℝ) (l : Bool) (s : Fin 4) (b : Fin 4) : ℝ :=
  if b = 2 then -(if l then min (if s = 1 then 2 else 0) e else (if s = 1 then 2 else 0)) else 0

noncomputable abbrev cX (e : ℝ) : Contract world := mk Bool Set.univ (wX e) (fun _ _ _ => True)

theorem x_exitCap (e : ℝ) :
    ExitCap (cX e) false true {2} e (fun _ _ => 0) (fun s _ => if s = 1 then 2 else 0) where
  stay s r hr := by
    rw [Finset.mem_singleton] at hr
    subst hr
    simp [wX]
  leave s r hr := by
    rw [Finset.mem_singleton] at hr
    subst hr
    simp [wX]
  out s b hb := by
    rw [Finset.mem_singleton] at hb
    simp [wX, hb]

theorem x_results : (cX 1).Superior true false ∧ ¬ (cX 1).Justified false ∧ BadMinority (cX 1) := by
  have h := (x_exitCap 1).hirschman (g := 1) trivial ⟨2, by simp⟩ (fun s hs r _ => by
    have : (1 : Fin 4) = s := hs
    subst this
    norm_num)
  exact ⟨h, not_justified_of_superior (Set.mem_univ _) h, mk_badMinority⟩

theorem x_idle : ¬ (cX 3).Superior true false ∧ (cX 3).Justified false ∧ (cX 3).Justified true := by
  have hidle := (x_exitCap 3).idle fun s r _ => by split_ifs <;> norm_num
  have heq : ∀ s b, (cX 3).welfare true s b = (cX 3).welfare false s b := fun s b => by
    show wX 3 true s b = wX 3 false s b
    unfold wX
    split_ifs <;> norm_num
  have hrev : ¬ (cX 3).Superior false true := not_superior_of_le fun s b => (heq s b).ge
  refine ⟨hidle, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact superior_irrefl _
    · exact hidle
  · cases l'
    · exact hrev
    · exact superior_irrefl _

def frM (l : Bool) (b : Fin 4) (_ : Unit) : Prop := l = true ∨ b ≠ 0

noncomputable def wM (k : ℝ) (l : Bool) (_ : Fin 4) (b : Fin 4) : ℝ := if l then ![1, -k, -k, 0] b else 0

noncomputable abbrev cM (k : ℝ) : Contract world := mk Bool Set.univ (wM k) frM

def libM (k : ℝ) : Liberties (cM k) where
  lift _ _ _ := true
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  competent _ _ := True
  exact l b x hx _ :=
    { frees := Or.inl rfl
      free_else := fun c y hc => iff_of_true (Or.inl rfl)
        (Or.inr fun e => hx (Or.inr fun e' => hc ⟨e.trans e'.symm, Subsingleton.elim _ _⟩))
      holds_eq := fun _ _ => Iff.rfl
      checks_eq := fun _ _ => Iff.rfl
      needs_eq := fun _ => rfl
      assigned_eq := fun _ => rfl
      inForce_eq := fun _ => Iff.rfl }
  feasible_of_exact _ _ _ _ _ _ _ _ := Set.mem_univ _

theorem m_curtailed (k : ℝ) : ¬ (cM k).free false 0 () := by
  show ¬ (false = true ∨ (0 : Fin 4) ≠ 0)
  simp

theorem m0_unharmed : Unharmed (cM 0) false true 0 := fun s c hc => by
  show wM 0 false s c ≤ wM 0 true s c
  fin_cases c <;> simp_all [wM]

theorem m0_results :
    ¬ (cM 0).ExAnteFreedom (libM 0).competent (libM 0).lift false ∧
      ¬ WeighedFreedomStrict (cM 0) (libM 0).competent (libM 0).lift false ∧ ¬ (cM 0).Justified false ∧
      BadMinority (cM 0) := by
  have hgain : ∃ s, (cM 0).welfare false s 0 < (cM 0).welfare true s 0 := ⟨0, by simp [wM]⟩
  refine ⟨dual_ban_rejected (libM 0) (m_curtailed 0) (Set.mem_univ _) m0_unharmed (fun _ h => (h trivial).elim)
      hgain, International.ban_fails_freedom_step (libM 0) (m_curtailed 0) (Set.mem_univ _) m0_unharmed
      (fun _ h => (h trivial).elim),
    stateless_not_justified (Set.mem_univ true) m0_unharmed (fun s => by simp [wM]) hgain, mk_badMinority⟩

theorem m0_leave : ¬ WeighedFreedomStrict (cM 0) (libM 0).competent (libM 0).lift false := by
  refine leave_fails_weighing (libM 0) (m_curtailed 0) (Set.mem_univ _) (fun s => by simp [wM, libM]) (τ := 0)
    (fun T _ => ?_) ?_
  · rw [mul_zero]
    refine Finset.sum_nonpos fun c _ => ?_
    show (1 : ℝ) * ((cM 0).expWelfare false c - (cM 0).expWelfare true c) ≤ 0
    rw [mk_expWelfare, mk_expWelfare]
    fin_cases c <;> simp [wM]
  · show (0 : ℝ) ≤ (cM 0).expWelfare true 0 - (cM 0).expWelfare false 0
    rw [mk_expWelfare, mk_expWelfare]
    simp [wM]

theorem m1_results : WeighedFreedomStrict (cM 1) (libM 1).competent (libM 1).lift false ∧ (cM 1).Justified false := by
  refine ⟨fun b x hx _ => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · have hb : b = 0 := by
      by_contra hb
      exact hx (Or.inr hb)
    subst hb
    refine (eventually_ge_atTop 1).mono fun T hT => ?_
    rw [mk_value hT]
    unfold valueP judged
    rw [mk_upto hT]
    simp [wM, Fin.sum_univ_four, libM]
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt chooser_id ((eventually_ge_atTop 1).mono fun T hT => ?_)
      rw [mk_value hT, mk_value hT]
      simp [wM, Fin.sum_univ_four]

noncomputable def wE (l : Fin 3) (_ : Fin 4) (b : Fin 4) : ℝ :=
  ![![5 / 2, 5 / 2, 5 / 2, 0], ![1 / 2, 7 / 2, 7 / 2, 0], ![11 / 8, 23 / 8, 23 / 8, 0]] l b

noncomputable abbrev cE (feas : Set (Fin 3)) : Contract world := mk (Fin 3) feas wE (fun _ _ _ => True)

def capE : Fin 4 → ℝ := ![0, 3, 3, 0]

def GE : Finset (Fin 4) := {0, 1, 2}

theorem wE_regionW : wE 2 0 0 = regionW 2 0 (1 / 2) ∧ wE 2 0 1 = regionW 2 3 (1 / 2) := by
  simp [wE, regionW]
  norm_num

theorem e_results :
    (cE Set.univ).Superior 0 1 ∧ (cE Set.univ).Superior 0 2 ∧ ¬ (cE Set.univ).Justified 1 ∧
      ¬ (cE Set.univ).Justified 2 ∧ (cE Set.univ).Justified 0 ∧ BadMinority (cE Set.univ) := by
  have hch : ∀ b ∈ GE, (cE Set.univ).chance b = 1 := fun _ _ => rfl
  have hsumA : (∑ b ∈ GE, capE b) / (GE.card : ℝ) = 2 := by
    simp [GE, capE]
    norm_num
  have hC : ∀ s, ∀ b ∈ GE, (cE Set.univ).welfare 0 s b = 0 + (∑ b ∈ GE, capE b) / GE.card + 1 / 2 := by
    intro s b hb
    rw [hsumA]
    simp only [GE, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> simp [wE] <;> norm_num
  have hout : ∀ (l : Fin 3) s b, b ∉ GE → (cE Set.univ).welfare l s b = (cE Set.univ).welfare 0 s b := by
    intro l s b hb
    have : b = 3 := by
      fin_cases b <;> simp_all [GE]
    subst this
    fin_cases l <;> simp [wE]
  have h1 := capacity_equalization_superior (C := cE Set.univ) hch (Set.mem_univ 0) (l := 1) (c0 := fun _ => 0)
    (a := capE) (e := fun _ _ => 1) (τ := fun _ _ => 0)
    (fun s b hb => by
      simp only [GE, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> simp [wE, capE] <;> norm_num)
    (fun s => by simp) hC (hout 1) ⟨0, 0, by simp [GE], by rw [hsumA]; simp [wE]⟩
  have hτ2 : ∀ _s : Fin 4, ∑ b ∈ GE, (![1, -1 / 2, -1 / 2, 0] : Fin 4 → ℝ) b = 0 := fun _ => by
    simp [GE]
  have h2 := capacity_equalization_superior (C := cE Set.univ) hch (Set.mem_univ 0) (l := 2) (c0 := fun _ => 0)
    (a := capE) (e := fun _ _ => 1 / 2) (τ := fun _ b => ![1, -1 / 2, -1 / 2, 0] b)
    (fun s b hb => by
      simp only [GE, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> simp [wE, capE] <;> norm_num)
    hτ2 hC (hout 2) ⟨0, 0, by simp [GE], by rw [hsumA]; simp [wE]; norm_num⟩
  refine ⟨h1.1, h2.1, h1.2, h2.2, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  have hfl : ∀ s, ∀ b ∈ GE, (5 / 2 : ℝ) ≤ (cE Set.univ).welfare 0 s b := fun s b hb => by
    rw [hC s b hb, hsumA]
    norm_num
  fin_cases l'
  · exact superior_irrefl _
  · exact not_superior_of_floorOn (hout 1) (fun s b hb => hfl s b hb) ⟨0, 0, by simp [GE], by simp [wE]; norm_num⟩
  · exact not_superior_of_floorOn (hout 2) (fun s b hb => hfl s b hb) ⟨0, 0, by simp [GE], by simp [wE]; norm_num⟩

theorem e_split : (cE {1, 2}).Justified 1 ∧ (cE {1, 2}).Justified 2 := by
  have hout : ∀ (l l' : Fin 3) s b, b ∉ GE → (cE {1, 2}).welfare l s b = (cE {1, 2}).welfare l' s b := by
    intro l l' s b hb
    have : b = 3 := by
      fin_cases b <;> simp_all [GE]
    subst this
    fin_cases l <;> fin_cases l' <;> simp [wE]
  refine ⟨⟨by simp, fun l' hl' => ?_⟩, ⟨by simp, fun l' hl' => ?_⟩⟩
  · rcases hl' with rfl | hl'
    · exact superior_irrefl _
    · rw [Set.mem_singleton_iff] at hl'
      subst hl'
      refine not_superior_of_lt chooser_id ((eventually_ge_atTop 1).mono fun T hT => ?_)
      rw [mk_value hT, mk_value hT]
      simp [wE, Fin.sum_univ_four]
      norm_num
  · rcases hl' with rfl | hl'
    · refine not_superior_of_floorOn (G := GE) (t := 11 / 8) (hout 1 2) (fun s b hb => ?_)
        ⟨0, 0, by simp [GE], by simp [wE]; norm_num⟩
      simp only [GE, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> simp [wE] <;> norm_num
    · rw [Set.mem_singleton_iff] at hl'
      subst hl'
      exact superior_irrefl _

noncomputable def wB (l : Bool) (_ : Fin 4) (b : Fin 4) : ℝ := if b = 3 then 0 else if l then 1 / 8 else 3 / 32

noncomputable abbrev cB : Contract world := mk Bool Set.univ wB (fun _ _ _ => True)

theorem b_results :
    perceived (1 / 2) 1 2 = 1 / 4 ∧ SoftBudget cB false true {0, 1, 2} (1 / 2) (1 / 4) (fun _ _ => 0) ∧
      cB.ParetoBetter true false ∧ ¬ cB.Justified false ∧ BadMinority cB := by
  have hS : SoftBudget cB false true {0, 1, 2} (1 / 2) (1 / 4) (fun _ _ => 0) := by
    refine ⟨fun s b hb => ?_, fun s b hb => ?_, fun s b hb => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> simp [wB, borrowNet] <;> norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> simp [wB, borrowNet] <;> norm_num
    · have : b = 3 := by
        fin_cases b <;> simp_all
      subst this
      simp [wB]
  refine ⟨by unfold perceived; norm_num, hS, hS.paretoBetter ⟨0, by simp⟩ (by norm_num),
    hS.not_justified ⟨0, by simp⟩ (by norm_num) (Set.mem_univ _), mk_badMinority⟩

theorem independence_example (f : ℝ) : (1 - f) * 10 * 1 < 3 ↔ 7 / 10 < f := by
  rw [independence_iff one_pos (by norm_num : (0 : ℝ) < 10)]
  norm_num

end Models

@[deprecated (since := "2026-12-11")] alias justified_of_equal := Contract.justified_of_equal
@[deprecated (since := "2026-12-11")] alias margin_pos_of_all := Contract.margin_pos_of_all
@[deprecated (since := "2026-12-11")] alias Unharmed := Contract.Unharmed
@[deprecated (since := "2026-12-11")] alias not_justified_of_unharmed := Contract.not_justified_of_unharmed
@[deprecated (since := "2026-12-11")] alias ban_fails_freedom_step := International.ban_fails_freedom_step

@[deprecated (since := "2026-12-11")] alias ExitCap := Contract.ExitCap
@[deprecated (since := "2026-12-11")] alias ExitCap.le := Contract.ExitCap.le
@[deprecated (since := "2026-12-11")] alias ExitCap.prefers := Contract.ExitCap.prefers
@[deprecated (since := "2026-12-11")] alias ExitCap.superior := Contract.ExitCap.superior
@[deprecated (since := "2026-12-11")] alias ExitCap.not_justified := Contract.ExitCap.not_justified
@[deprecated (since := "2026-12-11")] alias ExitCap.hirschman := Contract.ExitCap.hirschman
@[deprecated (since := "2026-12-11")] alias ExitCap.idle := Contract.ExitCap.idle

end Lex.Polities
