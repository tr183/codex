import Lex.MarketGapsII
import Lex.Utilities
import Lex.SharesGain

open Finset Filter

namespace Lex.MarketGapsIII

open Contract

variable {W : World} {C : Contract W}

section SelfPref

theorem selfpref_incentive (p₀ k₀ f p₁ : ℝ) : f * p₁ < p₀ - k₀ ↔ 0 < (p₀ - k₀) - f * p₁ := sub_pos.symm

theorem selfpref_surplus (v₀ k₀ p₀ : ℝ) : (p₀ - k₀) + (v₀ - p₀) = v₀ - k₀ := by ring

theorem neutral_surplus (v₁ k₁ p₁ f e : ℝ) : (f * p₁ - e) + ((1 - f) * p₁ - k₁) + (v₁ - p₁) = (v₁ - k₁) - e := by ring

theorem selfpref_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lFree lRule : C.Law} {v₀ k₀ v₁ k₁ e : ℝ} (hS : Contract.SharesGain C G lFree lRule)
    (hF : Contract.Surplus C G k0 lFree (v₀ - k₀)) (hRu : Contract.Surplus C G k0 lRule ((v₁ - k₁) - e))
    (hout : ∀ s b, b ∉ G → C.welfare lFree s b ≤ C.welfare lRule s b) (he : e < (v₁ - k₁) - (v₀ - k₀)) :
    ¬ C.Justified lFree :=
  hS.not_justified_of_surplus hF hRu hout (by linarith)

theorem selfpref_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lFree lRule : C.Law}
    {v₀ k₀ v₁ k₁ e : ℝ} (hT : Contract.Transfers C G) (hR : lRule ∈ C.feasible)
    (hF : Contract.Surplus C G k0 lFree (v₀ - k₀)) (hRu : Contract.Surplus C G k0 lRule ((v₁ - k₁) - e))
    (hout : ∀ s b, b ∉ G → C.welfare lFree s b ≤ C.welfare lRule s b) (he : e < (v₁ - k₁) - (v₀ - k₀)) :
    ¬ C.Justified lFree :=
  selfpref_not_justified_of_sharesGain (hT.sharesGain hR (Contract.Surplus.toWaste hF hRu hout (by linarith)).le)
    hF hRu hout he

end SelfPref

section Reset

theorem invests_with_reset_iff {ρ σ Δ T k : ℝ} : Utilities.Invests ((1 - ρ) * σ) Δ T k ↔ k ≤ (1 - ρ) * σ * Δ * T :=
  Iff.rfl

theorem holdup {ρ σ Δ T k : ℝ} (hc : k ≤ σ * Δ * T) (hd : (1 - ρ) * σ * Δ * T < k) :
    Utilities.Invests σ Δ T k ∧ ¬ Utilities.Invests ((1 - ρ) * σ) Δ T k :=
  ⟨hc, not_le.2 hd⟩

theorem holdup_exists {ρ σ Δ T : ℝ} (hρ : 0 < ρ) (hpos : 0 < σ * Δ * T) :
    ∃ k, Utilities.Invests σ Δ T k ∧ ¬ Utilities.Invests ((1 - ρ) * σ) Δ T k :=
  ⟨σ * Δ * T, le_rfl, not_le.2 (by nlinarith)⟩

theorem discretion_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lDisc lCommit : C.Law} {x Δ H k : ℝ} (hS : Contract.SharesGain C G lDisc lCommit)
    (hD : Contract.Surplus C G k0 lDisc x) (hCs : Contract.Surplus C G k0 lCommit (x + Δ * H - k))
    (hout : ∀ s b, b ∉ G → C.welfare lDisc s b ≤ C.welfare lCommit s b) (hk : k < Δ * H) :
    ¬ C.Justified lDisc :=
  hS.not_justified_of_surplus hD hCs hout (by linarith)

theorem discretion_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lDisc lCommit : C.Law}
    {x Δ H k : ℝ} (hT : Contract.Transfers C G) (hC : lCommit ∈ C.feasible)
    (hD : Contract.Surplus C G k0 lDisc x) (hCs : Contract.Surplus C G k0 lCommit (x + Δ * H - k))
    (hout : ∀ s b, b ∉ G → C.welfare lDisc s b ≤ C.welfare lCommit s b) (hk : k < Δ * H) :
    ¬ C.Justified lDisc :=
  discretion_not_justified_of_sharesGain (hT.sharesGain hC (Contract.Surplus.toWaste hD hCs hout (by linarith)).le)
    hD hCs hout hk

open Classical in

theorem capture_regulation {G : Finset W.Being} {lMono lReg : C.Law} {base : W.Being → ℝ} {DWL c : ℝ}
    {captured : C.State → Prop}
    (hM : ∀ s b, b ∈ G → C.welfare lMono s b = base b - DWL)
    (hR : ∀ s b, b ∈ G → C.welfare lReg s b = base b - c - if captured s then DWL else 0)
    (hout : ∀ s b, b ∉ G → C.welfare lReg s b = C.welfare lMono s b) :
    Contract.Regulation C G lMono lReg base (-DWL) (fun s => -c - if captured s then DWL else 0) where
  market s b hb := by rw [hM s b hb]; ring
  regulated s b hb := by rw [hR s b hb]; ring
  outside := hout

open Classical in

theorem capture_gain {DWL c : ℝ} {captured : C.State → Prop} :
    ∑ s ∈ C.states, C.prob s * (-c - if captured s then DWL else 0) - (∑ s ∈ C.states, C.prob s) * (-DWL) =
      (mass C - ∑ s ∈ C.states with captured s, C.prob s) * DWL - c * mass C := by
  have h := sum_ite_prop (C := C) captured DWL 0
  have e : ∑ s ∈ C.states, C.prob s * (-c - if captured s then DWL else 0) =
      -(c * mass C) - ∑ s ∈ C.states, C.prob s * (if captured s then DWL else 0) := by
    rw [mass, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e, h, ← mass]
  ring

end Reset

section Aid

variable {π₁ π₂ B₁ B₂ lam : ℝ}

theorem race_misplaces_iff (hlam : 0 ≤ lam) :
    (π₂ + B₂ < π₁ + B₁ ∧ π₁ + B₁ / (1 + lam) < π₂ + B₂ / (1 + lam)) ↔
      ((B₁ - B₂) / (1 + lam) < π₂ - π₁ ∧ π₂ - π₁ < B₁ - B₂) := by
  have h1 : (0 : ℝ) < 1 + lam := by linarith
  have e : B₁ / (1 + lam) - B₂ / (1 + lam) = (B₁ - B₂) / (1 + lam) := by ring
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h, h'⟩
    exact ⟨by linarith, by linarith⟩

theorem race_efficient_of_lumpSum (h : π₂ + B₂ / (1 + 0) < π₁ + B₁ / (1 + 0)) : π₂ + B₂ < π₁ + B₁ := by
  simpa using h

theorem race_misplaces_example :
    (4 : ℝ) + 5 < 0 + 10 ∧ (0 : ℝ) + 10 / (1 + 1) < 4 + 5 / (1 + 1) := by norm_num

theorem coordinated_ge_race {πr πl Br Bl : ℝ} (hlam : 0 ≤ lam) (hBr : 0 ≤ Br) (hBl : 0 ≤ Bl)
    (hr : πl + Bl / (1 + lam) ≤ πr + Br / (1 + lam)) :
    max 0 (πl - πr) ≤ Br ∧ πl ≤ πr + max 0 (πl - πr) ∧
      πr + Br - lam * max 0 (πl + Bl / (1 + lam) - πr) ≤ πr + Br - lam * max 0 (πl - πr) ∧
      (0 < lam → 0 < Bl → 0 < πl + Bl / (1 + lam) - πr →
        πr + Br - lam * max 0 (πl + Bl / (1 + lam) - πr) < πr + Br - lam * max 0 (πl - πr)) := by
  have h1 : (0 : ℝ) < 1 + lam := by linarith
  have hBl' : 0 ≤ Bl / (1 + lam) := div_nonneg hBl h1.le
  have hBr' : Br / (1 + lam) ≤ Br := div_le_self hBr (by linarith)
  have hmono : max 0 (πl - πr) ≤ max 0 (πl + Bl / (1 + lam) - πr) := max_le_max le_rfl (by linarith)
  refine ⟨max_le hBr (by linarith), by linarith [le_max_right 0 (πl - πr)], ?_, fun hl hB hpos => ?_⟩
  · nlinarith
  · have hBl'' : 0 < Bl / (1 + lam) := div_pos hB h1
    have hlt : max 0 (πl - πr) < max 0 (πl + Bl / (1 + lam) - πr) := by
      rw [max_eq_right hpos.le]
      exact max_lt hpos (by linarith)
    nlinarith

theorem full_pigou_can_lose :
    (4 : ℝ) + max 0 ((0 : ℝ) + 10 / (1 + 1) - 4) = 0 + 10 / (1 + 1) + 0 ∧
      (0 : ℝ) + 10 - 1 * 10 < 4 + 5 - 1 * max 0 ((0 : ℝ) + 10 / (1 + 1) - 4) := by
  norm_num

end Aid

namespace Models

open Classical
open Worlds.Kinds (worldK mkF mkF_badMinority Tr mkT mkT_transfers)

noncomputable def wP : Bool → Fin 3 → Fin 3 → ℝ
  | true, _, b => if b = 0 then 2 else if b = 1 then 0 else 1
  | false, _, b => if b = 0 then 1 / 2 else if b = 1 then 1 else 4

noncomputable abbrev cP : Contract worldK := mkT Bool Set.univ wP

instance : Nonempty cP.State := ⟨(0 : Fin 3)⟩

theorem cP_surplus (l : Bool) (τ : Tr) (hτ : ∀ s, ∑ b, τ s b = 0) :
    Contract.Surplus cP univ (fun _ => 0) (l, τ) (if l then 5 - 2 else (8 - 2) - 1 / 2) := by
  intro s
  show ∑ b ∈ univ, (wP l s b + τ s b) = 0 + _
  rw [Finset.sum_add_distrib, hτ s]
  cases l <;> norm_num [wP, Fin.sum_univ_three]

noncomputable def eqP : Tr := fun s b => 11 / 6 - wP false s b

theorem selfpref_results :
    Contract.Transfers cP univ ∧ (1 / 4 : ℝ) * 4 < 4 - 2 ∧
      (∀ τ : Tr, (∀ s, ∑ b, τ s b = 0) → ¬ cP.Justified (true, τ)) ∧ cP.Justified (false, eqP) ∧
      BadMinority cP := by
  have hR : ((false, (0 : Tr)) : cP.Law) ∈ cP.feasible := ⟨Set.mem_univ _, fun s => by simp⟩
  refine ⟨mkT_transfers, by norm_num, fun τ hτ => ?_, ?_, mkF_badMinority⟩
  · exact selfpref_not_justified mkT_transfers hR (by simpa using cP_surplus true τ hτ)
      (by simpa using cP_surplus false 0 (fun s => by simp)) (fun s b hb => absurd (mem_univ b) hb)
      (by norm_num)
  · refine MarketGapsII.justified_of_equal_split (G := univ) (m := fun _ => 11 / 6) (w0 := 1)
      ⟨Set.mem_univ _, fun s => ?_⟩ (fun _ _ => rfl) (fun s b _ => ?_) ?_
      (fun _ _ _ b hb => absurd (mem_univ b) hb)
    · show ∑ b, (11 / 6 - wP false s b) = 0
      norm_num [wP, Fin.sum_univ_three]
    · show wP false s b + (11 / 6 - wP false s b) = 11 / 6
      ring
    · rintro ⟨l, τ⟩ ⟨-, hτ⟩ s
      show ∑ b ∈ univ, (wP l s b + τ s b) ≤ ((univ : Finset (Fin 3)).card : ℝ) * (11 / 6)
      rw [Finset.sum_add_distrib, hτ s]
      cases l <;> norm_num [wP, Fin.sum_univ_three]

end Models

end Lex.MarketGapsIII
