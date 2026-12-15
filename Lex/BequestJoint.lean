import Lex.BenchmarkGapsII
import Lex.Lineages
import Lex.SharesGain

open Finset

namespace Lex.BequestJoint

open BenchmarkGapsII (bq famTot tauStar)

section Economy

noncomputable def grant (Ab kb β σ τ : ℝ) : ℝ := σ * Ab + τ * bq β kb τ

noncomputable def heirW (A k Ab kb β σ τ : ℝ) : ℝ := (1 - σ) * A + (1 - τ) * bq β k τ + grant Ab kb β σ τ

noncomputable def giverW (A k Ab kb β σ τ : ℝ) : ℝ := β * heirW A k Ab kb β σ τ - bq β k τ ^ 2 / (2 * k)

theorem giver_choice {A k Ab kb β σ τ : ℝ} (hk : 0 < k) (b : ℝ) :
    β * ((1 - σ) * A + (1 - τ) * b + grant Ab kb β σ τ) - b ^ 2 / (2 * k) ≤ giverW A k Ab kb β σ τ := by
  have h := BenchmarkGapsII.altruist_best (β := β) (τ := τ) hk b
  unfold giverW heirW
  linarith

theorem cost_eq {β k τ : ℝ} (hk : 0 ≤ k) : bq β k τ ^ 2 / (2 * k) = β ^ 2 * (1 - τ) ^ 2 * k / 2 := by
  rcases hk.eq_or_lt with rfl | hk
  · simp [bq]
  · unfold bq; field_simp

theorem heirW_eq (A k Ab kb β σ τ : ℝ) :
    heirW A k Ab kb β σ τ = (1 - σ) * A + σ * Ab + β * ((1 - τ) ^ 2 * k + τ * (1 - τ) * kb) := by
  unfold heirW grant bq; ring

theorem giverW_eq {A k Ab kb β σ τ : ℝ} (hk : 0 ≤ k) :
    giverW A k Ab kb β σ τ =
      β * ((1 - σ) * A + σ * Ab) + β ^ 2 * ((1 - τ) ^ 2 * k / 2 + τ * (1 - τ) * kb) := by
  unfold giverW; rw [cost_eq hk, heirW_eq]; ring

theorem heirW_single (A k Ab kb β τ : ℝ) : heirW A k Ab kb β τ τ = Tax.heirE A (β * k) Ab (β * kb) τ := by
  unfold heirW grant bq Tax.heirE; ring

variable {ι : Type*} [Fintype ι]

theorem budget [Nonempty ι] (A k : ι → ℝ) (β σ τ : ℝ) :
    ∑ i, heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ τ = ∑ i, (A i + bq β (k i) τ) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hp : ∀ i, heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ τ =
      (1 - σ) * A i + (β * (1 - τ) ^ 2) * k i +
        (σ * MarketFailures.avg A + τ * (β * (1 - τ) * MarketFailures.avg k)) := fun i => by
    unfold heirW grant bq; ring
  have hq : ∀ i, A i + bq β (k i) τ = A i + (β * (1 - τ)) * k i := fun i => by unfold bq; ring
  simp_rw [hp, hq]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  unfold MarketFailures.avg
  field_simp
  ring

theorem total_eq [Nonempty ι] (A k : ι → ℝ) (β σ τ : ℝ) :
    ∑ i, (heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ τ +
      giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ τ) =
      ∑ i, famTot 1 1 β (k i) τ + (1 + β) * ∑ i, A i := by
  have hp : ∀ i, heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ τ +
      giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ τ =
      (1 + β) * heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ τ -
        bq β (k i) τ ^ 2 / (2 * k i) := fun i => by unfold giverW; ring
  simp_rw [hp]
  rw [sum_sub_distrib, ← mul_sum, budget]
  simp only [famTot]
  rw [sum_add_distrib, sum_sub_distrib, mul_add, ← mul_sum]
  ring

theorem famTot_no_response (η ω β τ : ℝ) : famTot η ω β 0 τ = 0 := by simp [famTot, bq]

theorem fam_le {η ω β k τ : ℝ} (hk : 0 ≤ k) (hβ : β ≠ 0) : famTot η ω β k τ ≤ famTot η ω β k (tauStar η ω β) := by
  rcases hk.eq_or_lt with rfl | hk
  · simp [famTot_no_response]
  · by_cases h : τ = tauStar η ω β
    · rw [h]
    · exact (BenchmarkGapsII.fam_lt hk hβ h).le

theorem total_lt [Nonempty ι] {A k : ι → ℝ} (hk : ∀ i, 0 ≤ k i) (hk1 : ∃ i, 0 < k i) {β : ℝ} (hβ : 0 < β)
    (σ σ' : ℝ) {τ : ℝ} (hτ : τ ≠ -1 / β) :
    ∑ i, (heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ τ +
      giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ τ) <
    ∑ i, (heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ' (-1 / β) +
      giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ' (-1 / β)) := by
  rw [total_eq, total_eq]
  have hs : tauStar 1 1 β = -1 / β := (BenchmarkGapsII.tauStar_veil hβ).1
  have : ∑ i, famTot 1 1 β (k i) τ < ∑ i, famTot 1 1 β (k i) (-1 / β) := by
    obtain ⟨i0, hi0⟩ := hk1
    refine Finset.sum_lt_sum (fun i _ => hs ▸ fam_le (hk i) hβ.ne') ⟨i0, mem_univ _, ?_⟩
    rw [← hs]
    exact BenchmarkGapsII.fam_lt hi0 hβ.ne' (hs ▸ hτ)
  linarith

end Economy

section Transfers

variable {W : World} {C : Contract W} {ι : Type*} [Fintype ι]

theorem rate_not_justified_of_sharesGain [Nonempty C.State] {ι : Type*} [Fintype ι] [Nonempty ι] {A k : ι → ℝ}
    (hk : ∀ i, 0 ≤ k i) (hk1 : ∃ i, 0 < k i) {β : ℝ} (hβ : 0 < β) {σ : ℝ → ℝ} {G : Finset W.Being}
    {inhL : ℝ → C.Law} {κ : C.State → ℝ} {τ : ℝ} (hS : Contract.SharesGain C G (inhL τ) (inhL (-1 / β)))
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s +
      ∑ i, (heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ +
        giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ))
    (hτ : τ ≠ -1 / β) : ¬ C.Justified (inhL τ) :=
  hS.not_justified_of_total (fun s b hb => (hout _ _ s b hb).le) (htot τ) (htot _)
    (total_lt hk hk1 hβ (σ τ) (σ (-1 / β)) hτ)

theorem rate_not_justified [Nonempty C.State] [Nonempty ι] {A k : ι → ℝ} (hk : ∀ i, 0 ≤ k i)
    (hk1 : ∃ i, 0 < k i) {β : ℝ} (hβ : 0 < β) {σ : ℝ → ℝ} {G : Finset W.Being} {inhL : ℝ → C.Law}
    {κ : C.State → ℝ} (hT : Contract.Transfers C G) (hf : inhL (-1 / β) ∈ C.feasible)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s +
      ∑ i, (heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ +
        giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ))
    {τ : ℝ} (hτ : τ ≠ -1 / β) : ¬ C.Justified (inhL τ) :=
  rate_not_justified_of_sharesGain hk hk1 hβ
    (hT.sharesGain hf fun s => by
      rw [htot τ s, htot _ s]; linarith [total_lt (A := A) hk hk1 hβ (σ τ) (σ (-1 / β)) hτ])
    hout htot hτ

end Transfers

section Upper

noncomputable def tauU (kmin kb : ℝ) : ℝ := (kb - kmin) / (2 * kb - kmin)

theorem one_sub_tauU {kmin kb : ℝ} (hD : 0 < 2 * kb - kmin) : (1 - tauU kmin kb) * (2 * kb - kmin) = kb := by
  unfold tauU
  rw [sub_mul, div_mul_cancel₀ _ hD.ne']
  ring

theorem tauU_zero {kb : ℝ} (hk : 0 < kb) : tauU 0 kb = 1 / 2 := by
  unfold tauU; field_simp; ring

theorem tauU_le_half {kmin kb : ℝ} (h0 : 0 ≤ kmin) (hD : 0 < 2 * kb - kmin) : tauU kmin kb ≤ 1 / 2 ∧ tauU kb kb = 0 := by
  unfold tauU
  refine ⟨?_, by simp⟩
  rw [div_le_iff₀ hD]; linarith

theorem tauU_lt_half {kmin kb : ℝ} (h0 : 0 < kmin) (hD : 0 < 2 * kb - kmin) : tauU kmin kb < 1 / 2 := by
  unfold tauU
  rw [div_lt_iff₀ hD]; linarith

theorem heirW_sub (A k Ab kb β σ τ τ' : ℝ) :
    heirW A k Ab kb β σ τ' - heirW A k Ab kb β σ τ =
      β * ((1 - τ') - (1 - τ)) * (kb + ((1 - τ') + (1 - τ)) * (k - kb)) := by
  rw [heirW_eq, heirW_eq]; ring

theorem giverW_sub {A k Ab kb β σ : ℝ} (hk : 0 ≤ k) (τ τ' : ℝ) :
    giverW A k Ab kb β σ τ' - giverW A k Ab kb β σ τ =
      β ^ 2 * ((1 - τ') - (1 - τ)) * (kb + ((1 - τ') + (1 - τ)) * (k / 2 - kb)) := by
  rw [giverW_eq hk, giverW_eq hk]; ring

theorem above_tauU {A k Ab kb β σ kmin τ : ℝ} (hβ : 0 < β) (h0 : 0 ≤ kmin) (hkm : kmin ≤ k)
    (hD : 0 < 2 * kb - kmin) (h1 : tauU kmin kb < τ) (h2 : τ ≤ 1) :
    heirW A k Ab kb β σ τ < heirW A k Ab kb β σ (tauU kmin kb) ∧
      giverW A k Ab kb β σ τ < giverW A k Ab kb β σ (tauU kmin kb) := by
  have hu := one_sub_tauU hD
  set u := tauU kmin kb
  have hk : 0 ≤ k := h0.trans hkm
  have hgap : 0 < (1 - u) - (1 - τ) := by linarith
  have hs : 0 ≤ (1 - u) + (1 - τ) := by linarith

  have hbr : 0 < kb + ((1 - u) + (1 - τ)) * (k / 2 - kb) := by
    have e : kb + ((1 - u) + (1 - τ)) * (k / 2 - kb) =
        ((1 - u) - (1 - τ)) * (2 * kb - kmin) / 2 + ((1 - u) + (1 - τ)) * (k - kmin) / 2 := by
      linear_combination (-1 : ℝ) * hu
    rw [e]
    have := mul_pos hgap hD
    have := mul_nonneg hs (sub_nonneg.2 hkm)
    linarith
  have hbr' : 0 < kb + ((1 - u) + (1 - τ)) * (k - kb) := by
    have := mul_nonneg hs hk
    nlinarith
  constructor
  · have e := heirW_sub A k Ab kb β σ τ u
    have : 0 < β * ((1 - u) - (1 - τ)) * (kb + ((1 - u) + (1 - τ)) * (k - kb)) :=
      mul_pos (mul_pos hβ hgap) hbr'
    linarith
  · have e := giverW_sub (A := A) (Ab := Ab) (kb := kb) (β := β) (σ := σ) hk τ u
    have : 0 < β ^ 2 * ((1 - u) - (1 - τ)) * (kb + ((1 - u) + (1 - τ)) * (k / 2 - kb)) :=
      mul_pos (mul_pos (by positivity) hgap) hbr
    linarith

theorem undominated {A0 A1 k0 k1 Ab kb β σ τ τ' : ℝ} (hβ : 0 < β) (hk0 : 0 ≤ k0) (hD : 0 < 2 * kb - k0)
    (hkb : 0 < kb) (hk1 : kb ≤ k1) (hτu : τ ≤ tauU k0 kb) (hτ' : τ' ≤ 1) (hne : τ' ≠ τ) :
    giverW A0 k0 Ab kb β σ τ' < giverW A0 k0 Ab kb β σ τ ∨
      heirW A1 k1 Ab kb β σ τ' < heirW A1 k1 Ab kb β σ τ := by
  have hu := one_sub_tauU hD
  set u := tauU k0 kb
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    have e := giverW_sub (A := A0) (Ab := Ab) (kb := kb) (β := β) (σ := σ) hk0 τ τ'

    have hbr : kb + ((1 - τ') + (1 - τ)) * (k0 / 2 - kb) < 0 := by
      have e2 : kb + ((1 - τ') + (1 - τ)) * (k0 / 2 - kb) =
          -(((1 - τ') - (1 - u)) + ((1 - τ) - (1 - u))) * (2 * kb - k0) / 2 := by
        linear_combination (-1 : ℝ) * hu
      rw [e2]
      have : 0 < (((1 - τ') - (1 - u)) + ((1 - τ) - (1 - u))) * (2 * kb - k0) :=
        mul_pos (by linarith) hD
      linarith
    have : 0 < β ^ 2 * ((1 - τ') - (1 - τ)) * -(kb + ((1 - τ') + (1 - τ)) * (k0 / 2 - kb)) :=
      mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
    nlinarith
  · right
    have e := heirW_sub A1 k1 Ab kb β σ τ τ'
    have hbr : 0 < kb + ((1 - τ') + (1 - τ)) * (k1 - kb) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ (1 - τ') + (1 - τ)) (sub_nonneg.2 hk1)
      linarith
    have : 0 < β * ((1 - τ) - (1 - τ')) * (kb + ((1 - τ') + (1 - τ)) * (k1 - kb)) :=
      mul_pos (mul_pos hβ (by linarith)) hbr
    nlinarith

theorem single_laffer {A k Ab kb β τ : ℝ} (hβ : 0 < β) (hkb : 0 < kb) (hA : 0 ≤ A) (hk : 0 ≤ k)
    (h1 : Tax.tauMax Ab (β * kb) < τ) (h2 : τ ≤ 1) :
    heirW A k Ab kb β τ τ < heirW A k Ab kb β (Tax.tauMax Ab (β * kb)) (Tax.tauMax Ab (β * kb)) ∧
      giverW A k Ab kb β τ τ < giverW A k Ab kb β (Tax.tauMax Ab (β * kb)) (Tax.tauMax Ab (β * kb)) := by
  have hbk : 0 < β * kb := mul_pos hβ hkb
  set m := Tax.tauMax Ab (β * kb) with hm
  have hbk' : β * kb ≠ 0 := hbk.ne'
  have hm2 : 2 * (β * kb) * m = Ab + β * kb := by rw [hm, Tax.tauMax]; field_simp
  constructor
  · rw [heirW_single, heirW_single]
    exact (Tax.inheritance_laffer hbk hA (mul_nonneg hβ.le hk) h1 h2).1
  · have e : giverW A k Ab kb β m m - giverW A k Ab kb β τ τ =
        β * ((1 - m) - (1 - τ)) * (A + β * ((1 - m) + (1 - τ)) * k / 2 + β * kb * ((1 - m) - (1 - τ))) := by
      rw [giverW_eq hk, giverW_eq hk]
      linear_combination β * ((1 - m) - (1 - τ)) * hm2
    have hgap : 0 < (1 - m) - (1 - τ) := by linarith
    have : 0 ≤ β * ((1 - m) + (1 - τ)) * k / 2 := by
      have : 0 ≤ (1 - m) + (1 - τ) := by linarith
      positivity
    have : 0 < A + β * ((1 - m) + (1 - τ)) * k / 2 + β * kb * ((1 - m) - (1 - τ)) := by
      have := mul_pos hbk hgap
      linarith
    have := mul_pos (mul_pos hβ hgap) this
    linarith

variable {W : World} {C : Contract W} {ι : Type*}

theorem above_tauU_not_justified [Nonempty C.State] {G : Finset W.Being} {inhL : ℝ → C.Law}
    {pos : W.Being → Bool × ι} {base : W.Being → ℝ} {A k : ι → ℝ} {Ab kb β σ kmin : ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inhL τ) s b = base b +
      if (pos b).1 then heirW (A (pos b).2) (k (pos b).2) Ab kb β σ τ
      else giverW (A (pos b).2) (k (pos b).2) Ab kb β σ τ)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (hβ : 0 < β) (h0 : 0 ≤ kmin) (hkm : ∀ i, kmin ≤ k i) (hD : 0 < 2 * kb - kmin) (hG : G.Nonempty)
    (hfeas : inhL (tauU kmin kb) ∈ C.feasible) {τ : ℝ} (h1 : tauU kmin kb < τ) (h2 : τ ≤ 1) :
    ¬ C.Justified (inhL τ) := by
  intro h
  obtain ⟨b0, hb0⟩ := hG
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  have hlt : ∀ s b, b ∈ G → C.welfare (inhL τ) s b < C.welfare (inhL (tauU kmin kb)) s b := by
    intro s b hb
    have key := above_tauU (A := A (pos b).2) (Ab := Ab) (σ := σ) hβ h0 (hkm (pos b).2) hD h1 h2
    rw [hin _ s b hb, hin _ s b hb]
    split_ifs
    · linarith [key.1]
    · linarith [key.2]
  refine h.efficient ⟨_, hfeas, fun s b => ?_, s0, b0, hlt s0 b0 hb0⟩
  by_cases hb : b ∈ G
  · exact (hlt s b hb).le
  · exact (hout _ _ s b hb).le

theorem responsive_rate_le_half [Nonempty C.State] {G : Finset W.Being} {inhL : ℝ → C.Law}
    {pos : W.Being → Bool × ι} {base : W.Being → ℝ} {A k : ι → ℝ} {Ab kb β σ : ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inhL τ) s b = base b +
      if (pos b).1 then heirW (A (pos b).2) (k (pos b).2) Ab kb β σ τ
      else giverW (A (pos b).2) (k (pos b).2) Ab kb β σ τ)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (hβ : 0 < β) (hk : ∀ i, 0 ≤ k i) (hkb : 0 < kb) (hG : G.Nonempty)
    (hfeas : inhL (1 / 2) ∈ C.feasible) {τ : ℝ} (hτ : τ ≤ 1) (h : C.Justified (inhL τ)) : τ ≤ 1 / 2 := by
  by_contra hlt
  push Not at hlt
  have hz := tauU_zero hkb
  exact above_tauU_not_justified (kmin := 0) hin hout hβ le_rfl hk (by linarith) hG (hz ▸ hfeas)
    (hz ▸ hlt) hτ h

theorem single_above_tauMax_not_justified [Nonempty C.State] {G : Finset W.Being} {inhL : ℝ → C.Law}
    {pos : W.Being → Bool × ι} {base : W.Being → ℝ} {A k : ι → ℝ} {Ab kb β : ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inhL τ) s b = base b +
      if (pos b).1 then heirW (A (pos b).2) (k (pos b).2) Ab kb β τ τ
      else giverW (A (pos b).2) (k (pos b).2) Ab kb β τ τ)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (hβ : 0 < β) (hA : ∀ i, 0 ≤ A i) (hk : ∀ i, 0 ≤ k i) (hkb : 0 < kb) (hG : G.Nonempty)
    (hfeas : inhL (Tax.tauMax Ab (β * kb)) ∈ C.feasible) {τ : ℝ} (h1 : Tax.tauMax Ab (β * kb) < τ)
    (h2 : τ ≤ 1) : ¬ C.Justified (inhL τ) := by
  intro h
  obtain ⟨b0, hb0⟩ := hG
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  have hlt : ∀ s b, b ∈ G → C.welfare (inhL τ) s b < C.welfare (inhL (Tax.tauMax Ab (β * kb))) s b := by
    intro s b hb
    have key := single_laffer (A := A (pos b).2) (k := k (pos b).2) hβ hkb (hA _) (hk _) h1 h2
    rw [hin _ s b hb, hin _ s b hb]
    split_ifs
    · linarith [key.1]
    · linarith [key.2]
  refine h.efficient ⟨_, hfeas, fun s b => ?_, s0, b0, hlt s0 b0 hb0⟩
  by_cases hb : b ∈ G
  · exact (hlt s b hb).le
  · exact (hout _ _ s b hb).le

theorem not_paretoBetter {G : Finset W.Being} {inhL : ℝ → C.Law}
    {pos : W.Being → Bool × ι} {base : W.Being → ℝ} {A k : ι → ℝ} {Ab kb β σ : ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inhL τ) s b = base b +
      if (pos b).1 then heirW (A (pos b).2) (k (pos b).2) Ab kb β σ τ
      else giverW (A (pos b).2) (k (pos b).2) Ab kb β σ τ)
    (hβ : 0 < β) (hkb : 0 < kb) {b0 b1 : W.Being} (hb0 : b0 ∈ G) (hb1 : b1 ∈ G) (hp0 : (pos b0).1 = false)
    (hp1 : (pos b1).1 = true) (hk0 : 0 ≤ k (pos b0).2) (hD : 0 < 2 * kb - k (pos b0).2) (hk1 : kb ≤ k (pos b1).2)
    (s : C.State) {τ τ' : ℝ} (hτu : τ ≤ tauU (k (pos b0).2) kb) (hτ' : τ' ≤ 1) (hne : τ' ≠ τ) :
    ¬ C.ParetoBetter (inhL τ') (inhL τ) := by
  rintro ⟨hle, -⟩
  have h0 := hle s b0
  have h1 := hle s b1
  rw [hin _ s b0 hb0, hin _ s b0 hb0, hp0] at h0
  rw [hin _ s b1 hb1, hin _ s b1 hb1, hp1] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
  rcases undominated (A0 := A (pos b0).2) (A1 := A (pos b1).2) (Ab := Ab) (σ := σ) hβ hk0 hD hkb hk1 hτu hτ' hne
    with h | h <;> linarith

end Upper

section Lower

theorem poorer_givers {φ : ℝ → ℝ} (hφ : Chooser φ) {A k β σ σ' cg ch τ : ℝ} (hβ : 0 < β) (hk : 0 < k)
    (hτ : τ < -1 / β) (hpoor : cg + giverW A k A k β σ' (-1 / β) ≤ ch + heirW A k A k β σ' (-1 / β)) :
    φ (cg + giverW A k A k β σ τ) + φ (ch + heirW A k A k β σ τ) ≤
      φ (cg + giverW A k A k β σ' (-1 / β)) + φ (ch + heirW A k A k β σ' (-1 / β)) ∧
    cg + giverW A k A k β σ τ + (ch + heirW A k A k β σ τ) <
      cg + giverW A k A k β σ' (-1 / β) + (ch + heirW A k A k β σ' (-1 / β)) := by
  set t := -1 / β with ht
  have hbt : β * t = -1 := by rw [ht]; field_simp

  have hH : ∀ s r, heirW A k A k β s r = A + β * (1 - r) * k := fun s r => by rw [heirW_eq]; ring
  have hGv : ∀ s r, giverW A k A k β s r = β * A + β ^ 2 * (1 - r) * k - β ^ 2 * (1 - r) ^ 2 * k / 2 :=
    fun s r => by rw [giverW_eq hk.le]; ring
  set d := β * k * (t - τ) with hd
  set g := giverW A k A k β σ' t - giverW A k A k β σ τ with hg
  have hdpos : 0 < d := mul_pos (mul_pos hβ hk) (by linarith)
  have hdh : heirW A k A k β σ τ - heirW A k A k β σ' t = d := by rw [hH, hH, hd]; ring

  have hgd : g - d = β ^ 2 * k * (t - τ) ^ 2 / 2 := by
    rw [hg, hd, hGv, hGv]
    linear_combination (β * k * (τ - t)) * hbt
  have hgd' : d < g := by
    have : 0 < β ^ 2 * k * (t - τ) ^ 2 / 2 := by
      have : 0 < t - τ := by linarith
      positivity
    linarith
  have ex : cg + giverW A k A k β σ' t = (cg + giverW A k A k β σ τ) + g := by rw [hg]; ring
  have ey : ch + heirW A k A k β σ' t = (ch + heirW A k A k β σ τ) - d := by linarith
  rw [ex, ey] at hpoor ⊢
  refine ⟨?_, by linarith⟩
  have hgl := Contract.gain_loss hφ (x := cg + giverW A k A k β σ τ) (g := g) (y := ch + heirW A k A k β σ τ)
    (d := d) (by linarith) hdpos.le (by linarith) (by linarith)
  have hm : 0 ≤ φ (ch + heirW A k A k β σ τ) - φ (ch + heirW A k A k β σ τ - d) := sub_nonneg.2 (hφ.1 (by linarith))
  have h3 := mul_le_mul_of_nonneg_left hgd'.le hm
  have h4 := le_of_mul_le_mul_right (h3.trans hgl) hdpos
  linarith

end Lower

namespace SplitModel

open Worlds.Tab3

theorem economy_values (σ : ℝ) :
    heirW 0 1 0 1 1 σ (-1) = 2 ∧ giverW 0 1 0 1 1 σ (-1) = 0 ∧
      heirW 0 1 0 1 1 σ (-2) = 3 ∧ giverW 0 1 0 1 1 σ (-2) = -3 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [heirW, giverW, grant, bq]

noncomputable def wS (l : Bool) (_s b : Fin 3) : ℝ := if l then ![-2 + -3 / 2, -10 + 3, 0] b else ![-2 + 0, -10 + 2, 0] b

theorem wS_nonpos (l : Bool) (s b : Fin 3) : wS l s b ≤ 0 := by
  unfold wS; cases l <;> fin_cases b <;> norm_num

theorem split :
    (mk3 Bool wS wS_nonpos).Justified false ∧ (mk3 Bool wS wS_nonpos).Justified true ∧
      BadMinority (mk3 Bool wS wS_nonpos) := by
  refine ⟨justified_bool (l := false) chooser_id ?_, justified_bool (l := true) (chooser_min (-7)) ?_,
    badMinority_mk3⟩
  · simp [wS, Fin.sum_univ_three]; norm_num
  · simp [wS, Fin.sum_univ_three, min_def]; norm_num

end SplitModel

section Annual

theorem annualRate_equiv_lt_one {τ : ℝ} (hτ1 : τ < 1) {G : ℕ} (hG : 0 < G) :
    (1 - Lineages.annualRate τ G) ^ G = 1 - τ := by
  have h0 : (0 : ℝ) < 1 - τ := by linarith
  have hG' : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  unfold Lineages.annualRate
  rw [sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, one_div_mul_cancel hG', Real.rpow_one]

theorem annualRate_neg {τ : ℝ} (hτ : τ < 0) {G : ℕ} (hG : 0 < G) :
    (1 - Lineages.annualRate τ G) ^ G = 1 - τ ∧ τ ≤ Lineages.annualRate τ G ∧ Lineages.annualRate τ G < 0 := by
  have h1 : (1 : ℝ) < 1 - τ := by linarith
  have hG1 : (1 : ℝ) ≤ G := by exact_mod_cast hG
  refine ⟨annualRate_equiv_lt_one (by linarith) hG, ?_, ?_⟩
  · unfold Lineages.annualRate
    have : (1 - τ) ^ (1 / (G : ℝ)) ≤ (1 - τ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1.le ((div_le_one (by linarith)).2 hG1)
    rw [Real.rpow_one] at this
    linarith
  · unfold Lineages.annualRate
    have : 1 < (1 - τ) ^ (1 / (G : ℝ)) := Real.one_lt_rpow h1 (by positivity)
    linarith

end Annual

end Lex.BequestJoint
