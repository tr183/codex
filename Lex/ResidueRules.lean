import Lex.Step1Veiled
import Lex.VeilAnimals

open Finset Filter

namespace Lex.ResidueRules

open Contract

section General

variable {W : World} {C : Contract W}

theorem dropped_of_fails {S : Set C.Law} {P : C.Law → Prop} {l l' : C.Law} (hl' : l' ∈ S) (hP : P l')
    (hn : ¬ P l) : l ∉ filterOr C S P :=
  fun h => hn (filterOr_of_exists ⟨l', hl', hP⟩ h)

theorem credit_mean_le {p g L r D : ℝ} (hp : 0 ≤ p) (hrD : r ≤ D) :
    (1 - p) * (g - p * (L - r)) + p * (g - p * (L - r) - D) ≤ g - p * L := by
  nlinarith [mul_nonneg hp (sub_nonneg.2 hrD)]

theorem credit_mean_lt {p g L r D : ℝ} (hp : 0 < p) (hrD : r < D) :
    (1 - p) * (g - p * (L - r)) + p * (g - p * (L - r) - D) < g - p * L := by
  nlinarith [mul_pos hp (sub_pos.2 hrD)]

theorem pricedDischarge_superior {lE lN : C.Law}
    (hfl : ∀ s b, (∑ t ∈ C.states, C.prob t * C.welfare lE t b) / mass C ≤ C.welfare lN s b)
    {b0 : W.Being} (hu : C.expect id lE b0 < C.expect id lN b0) : C.Superior lN lE :=
  superior_of_expect' (fun _ hφ b => expect_le_of_mean_floor hφ fun s => hfl s b) chooser_id hu

theorem pricedDischarge_not_justified {lE lN : C.Law} (hN : lN ∈ C.feasible)
    (hfl : ∀ s b, (∑ t ∈ C.states, C.prob t * C.welfare lE t b) / mass C ≤ C.welfare lN s b)
    {b0 : W.Being} (hu : C.expect id lE b0 < C.expect id lN b0) : ¬ C.Justified lE :=
  not_justified_of_superior hN (pricedDischarge_superior hfl hu)

theorem bondage_fails_step1 {lE lN : C.Law} (hN : lN ∈ C.feasible) {A : Finset W.Being}
    (hA : ∀ s b, b ∉ A → C.suffering lE s b = C.suffering lN s b)
    (hle : ∀ s b, C.suffering lN s b ≤ C.suffering lE s b) {s₀ : C.State} {x : W.Being}
    (hx : C.suffering lN s₀ x < C.suffering lE s₀ x) : ¬ Step1Veiled.VeiledProtects C lE :=
  Step1Veiled.bystander_fails hN hA hle hx

theorem bondage_dropped {S : Set C.Law} {lE lN : C.Law} (hN : lN ∈ C.feasible) (hNS : lN ∈ S)
    (hNp : Step1Veiled.VeiledProtects C lN) {A : Finset W.Being}
    (hA : ∀ s b, b ∉ A → C.suffering lE s b = C.suffering lN s b)
    (hle : ∀ s b, C.suffering lN s b ≤ C.suffering lE s b) {s₀ : C.State} {x : W.Being}
    (hx : C.suffering lN s₀ x < C.suffering lE s₀ x) : lE ∉ Step1Veiled.stepVeiled C S := by
  unfold Step1Veiled.stepVeiled
  exact dropped_of_fails hNS hNp (bondage_fails_step1 hN hA hle hx)

def AWM (C : Contract W) (totalBan : C.Law → Prop) : Prop :=
  ∀ l ∈ C.feasible, totalBan l → ∃ l' ∈ C.feasible, ¬ totalBan l' ∧
    ∃ cost concern : C.State → W.Being → ℝ, _root_.VeilAnimals.AWL C l l' cost concern

theorem carveout_beats_total {lT lC : C.Law} {cost concern : C.State → W.Being → ℝ}
    (h : _root_.VeilAnimals.AWL C lT lC cost concern) : RankedRules.Verdict C lC lT :=
  _root_.VeilAnimals.total_ban_rejected h

theorem limit_b_idle_of_AWM {totalBan : C.Law → Prop} (h : AWM C totalBan) {l : C.Law} :
    C.JustifiedWithin {l | ¬ totalBan l} l ↔ C.Justified l ∧ ¬ totalBan l :=
  _root_.VeilAnimals.limit_b_idle h

structure AppealOption (C : Contract W) (lA lF : C.Law) where
  gain : C.State → W.Being → ℝ
  gain_nonneg : ∀ s b, 0 ≤ gain s b
  welfare_eq : ∀ s b, C.welfare lA s b = C.welfare lF s b + gain s b

namespace AppealOption

variable {lA lF : C.Law} (h : AppealOption C lA lF)

include h in

theorem prefers : C.Prefers lA lF :=
  prefers_of_le fun s b => by rw [h.welfare_eq]; linarith [h.gain_nonneg s b]

include h in

theorem superior (hp : ∃ s b, 0 < h.gain s b) : C.Superior lA lF :=
  superior_of_paretoBetter ⟨fun s b => by rw [h.welfare_eq]; linarith [h.gain_nonneg s b],
    let ⟨s, b, hb⟩ := hp; ⟨s, b, by rw [h.welfare_eq]; linarith⟩⟩

include h in

theorem final_not_justified (hp : ∃ s b, 0 < h.gain s b) (hA : lA ∈ C.feasible) : ¬ C.Justified lF :=
  not_justified_of_superior hA (h.superior hp)

include h in

theorem idle (h0 : ∀ s b, h.gain s b = 0) : ¬ C.Superior lA lF ∧ ¬ C.Superior lF lA :=
  ⟨not_superior_of_le fun s b => by rw [h.welfare_eq, h0]; simp,
    not_superior_of_le fun s b => by rw [h.welfare_eq, h0]; simp⟩

end AppealOption

theorem final_dropped {S : Set C.Law} {P : C.Law → Prop} {lA lF : C.Law} (hA : lA ∈ S) (hPA : P lA) (hPF : ¬ P lF) :
    lF ∉ filterOr C S P :=
  dropped_of_fails hA hPA hPF

end General

theorem regime_region_sub {H D χ φ : ℝ} (hle : φ ≤ χ) (h : D + χ < H + φ) : D < H := by linarith

theorem regime_region_grows {H D χ φ : ℝ} (hlt : χ < φ) (h : H = D) : D + χ < H + φ := by linarith

theorem threat_pays_iff {τ v δ d ε e : ℝ} : 0 < τ * v - δ * (d + ε * e) ↔ δ * (d + ε * e) < τ * v := by
  constructor <;> intro h <;> linarith

section Six

variable {W : World} {C : Contract W}

theorem torture_sanction_rejected {L : Ledger C} {lR lI : C.Law} (E : Sanctions.ErrorSanction L lR lI)
    (hR : lR ∈ C.feasible)
    (herr : ∃ s b, E.wrong s b ∧ ((0 < E.κ ∧ 0 < E.served s b) ∨ E.served s b < E.D b)) :
    C.Superior lR lI ∧ ¬ C.Justified lI :=
  ⟨E.superior herr, E.irreversible_not_justified hR herr⟩

structure OfficeConsent (C : Contract W) (lP lB : C.Law) where
  u : C.State → W.Being → ℝ
  a : C.State → W.Being → ℝ
  u_nonpos : ∀ s b, u s b ≤ 0
  a_nonneg : ∀ s b, 0 ≤ a s b
  welfare_eq : ∀ s b, C.welfare lP s b = C.welfare lB s b + u s b - a s b

theorem OfficeConsent.superior {lP lB : C.Law} (h : OfficeConsent C lP lB) (ha : ∃ s b, 0 < h.a s b) :
    C.Superior lB lP :=
  superior_of_paretoBetter ⟨fun s b => by rw [h.welfare_eq]; linarith [h.u_nonpos s b, h.a_nonneg s b],
    let ⟨s, b, hb⟩ := ha; ⟨s, b, by rw [h.welfare_eq]; linarith [h.u_nonpos s b]⟩⟩

theorem OfficeConsent.not_justified {lP lB : C.Law} (h : OfficeConsent C lP lB) (ha : ∃ s b, 0 < h.a s b)
    (hB : lB ∈ C.feasible) : ¬ C.Justified lP :=
  not_justified_of_superior hB (h.superior ha)

theorem rank_idle_of_derived {S : Set C.Law}
    (h : ∀ l ∈ C.feasible, l ∉ S → ∃ l' ∈ C.feasible, l' ∈ S ∧ RankedRules.Verdict C l' l) {l : C.Law} :
    C.JustifiedWithin S l ↔ C.Justified l ∧ l ∈ S :=
  RankedRules.rule_idle h

end Six

namespace Models

open Worlds Tab3

set_option linter.unusedSimpArgs false

noncomputable def wR (l : Bool) (s b : Fin 3) : ℝ :=
  if l then (if b = 0 then (if s = 0 then -4 else 0) else 0) else (if b = 0 then -3 / 2 else 0)

theorem wR_nonpos (l : Bool) (s b : Fin 3) : wR l s b ≤ 0 := by
  unfold wR; split_ifs <;> norm_num

theorem rationed_split : (mk3 Bool wR wR_nonpos).Justified true ∧ (mk3 Bool wR wR_nonpos).Justified false := by
  refine ⟨justified_bool chooser_id ?_, justified_bool (chooser_min (-3 / 2)) ?_⟩
  · simp [wR, Fin.sum_univ_three]; norm_num
  · simp [wR, Fin.sum_univ_three]; norm_num

noncomputable def wP (l : Bool) (s b : Fin 3) : ℝ :=
  if l then (if b = 0 then (if s = 0 then -4 else 0) else 0) else (if b = 0 then -1 else 0)

theorem wP_nonpos (l : Bool) (s b : Fin 3) : wP l s b ≤ 0 := by
  unfold wP; split_ifs <;> norm_num

theorem priced_wins : (mk3 Bool wP wP_nonpos).Superior false true ∧ ¬ (mk3 Bool wP wP_nonpos).Justified true := by
  have hsup : (mk3 Bool wP wP_nonpos).Superior false true := by
    refine pricedDischarge_superior (b0 := 0) (fun s b => ?_) ?_
    · rw [mass_mk3]
      simp only [welfare_mk3, prob_mk3, one_mul]
      fin_cases s <;> fin_cases b <;> simp [wP, Fin.sum_univ_three] <;> norm_num
    · unfold Contract.expect
      simp only [welfare_mk3, prob_mk3, one_mul, id]
      simp [wP, Fin.sum_univ_three]
      norm_num
  exact ⟨hsup, not_justified_of_superior (Set.mem_univ _) hsup⟩

theorem g3 : BadMinority (mk3 Bool wR wR_nonpos) ∧ BadMinority (mk3 Bool wP wP_nonpos) :=
  ⟨badMinority_mk3, badMinority_mk3⟩

end Models

end Lex.ResidueRules
