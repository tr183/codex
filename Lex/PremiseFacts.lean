import Lex.Concentration
import Lex.Torts
import Lex.General.Shared

open Finset

namespace Lex.PremiseFacts

open Lex.Concentration (lv)

section Exposure

open Classical

variable {W : World} {C : Contract W}

noncomputable def expChance (exposed : C.State → W.Being → Prop) (b : W.Being) : ℝ :=
  (∑ s ∈ C.states.filter (exposed · b), C.prob s) / Contract.mass C

theorem expect_eq_exposure {exposed : C.State → W.Being → Prop} {l : C.Law} {g w : W.Being → ℝ}
    (hl : ∀ s b, C.welfare l s b = if exposed s b then w b else g b) (hm : 0 < Contract.mass C)
    (φ : ℝ → ℝ) (b : W.Being) :
    Contract.expect C φ l b = Contract.mass C * lv φ (expChance exposed b) (g b) (w b) := by
  unfold Contract.expect
  have hsplit := Finset.sum_filter_add_sum_filter_not C.states (fun s => exposed s b)
    (fun s => C.prob s * φ (C.welfare l s b))
  have hsplit' := Finset.sum_filter_add_sum_filter_not C.states (fun s => exposed s b) C.prob
  have h1 : ∑ s ∈ C.states.filter (fun s => exposed s b), C.prob s * φ (C.welfare l s b) =
      (∑ s ∈ C.states.filter (fun s => exposed s b), C.prob s) * φ (w b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hl s b, if_pos (Finset.mem_filter.1 hs).2]
  have h2 : ∑ s ∈ C.states.filter (fun s => ¬ exposed s b), C.prob s * φ (C.welfare l s b) =
      (∑ s ∈ C.states.filter (fun s => ¬ exposed s b), C.prob s) * φ (g b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hl s b, if_neg (Finset.mem_filter.1 hs).2]
  have hmass : Contract.mass C = ∑ s ∈ C.states, C.prob s := rfl
  rw [← hsplit, h1, h2]
  unfold lv expChance
  set q := ∑ s ∈ C.states.filter (fun s => exposed s b), C.prob s
  set r := ∑ s ∈ C.states.filter (fun s => ¬ exposed s b), C.prob s
  have hr : r = Contract.mass C - q := by rw [hmass]; linarith
  rw [hr]
  field_simp
  ring

theorem value_eq_exposure {exposed : C.State → W.Being → Prop} {l : C.Law} {g w : W.Being → ℝ}
    (hl : ∀ s b, C.welfare l s b = if exposed s b then w b else g b) (hm : 0 < Contract.mass C)
    (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l = Contract.mass C * ∑ b ∈ W.upto T, C.chance b * lv φ (expChance exposed b) (g b) (w b) := by
  rw [Contract.value_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [expect_eq_exposure hl hm φ b]
  ring

theorem prefers_of_band {exposed : C.State → W.Being → Prop} {l l' : C.Law} {g w g' w' : W.Being → ℝ}
    (hl : ∀ s b, C.welfare l s b = if exposed s b then w b else g b)
    (hl' : ∀ s b, C.welfare l' s b = if exposed s b then w' b else g' b) (hm : 0 < Contract.mass C) {a a' : ℝ}
    (hband : ∀ b, expChance exposed b ∈ Set.Icc a a')
    (hcmp : ∀ p ∈ Set.Icc a a', ∀ b, ∀ φ, Chooser φ → lv φ p (g' b) (w' b) ≤ lv φ p (g b) (w b)) :
    C.Prefers l l' :=
  Contract.prefers_of_expect fun φ hφ b => by
    rw [expect_eq_exposure hl hm, expect_eq_exposure hl' hm]
    exact mul_le_mul_of_nonneg_left (hcmp _ (hband b) b φ hφ) hm.le

theorem value_eq_mean {exposed : C.State → W.Being → Prop} {l : C.Law} {g w : ℝ}
    (hl : ∀ s b, C.welfare l s b = if exposed s b then w else g) (hm : 0 < Contract.mass C) (T : ℕ)
    (hS : 0 < ∑ b ∈ W.upto T, C.chance b) (φ : ℝ → ℝ) :
    C.value T φ l = Contract.mass C * (∑ b ∈ W.upto T, C.chance b) *
      lv φ ((∑ b ∈ W.upto T, C.chance b * expChance exposed b) / ∑ b ∈ W.upto T, C.chance b) g w := by
  rw [value_eq_exposure (g := fun _ => g) (w := fun _ => w) hl hm T φ]
  have hlin : ∀ b, C.chance b * lv φ (expChance exposed b) g w =
      C.chance b * φ g + C.chance b * expChance exposed b * (φ w - φ g) := fun b => by unfold lv; ring
  rw [Finset.sum_congr rfl fun b _ => hlin b]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  unfold lv
  field_simp
  ring

theorem expChance_of_exposure (E : Concentration.Exposure C) (b : W.Being) : expChance E.exposed b = E.p := by
  unfold expChance
  have hm : 0 < Contract.mass C := E.mass_pos
  have hu := E.uniform b
  have : ∑ s ∈ C.states, C.prob s = Contract.mass C := rfl
  rw [this] at hu
  convert (div_eq_iff hm.ne').2 hu using 2

end Exposure

section Reciprocal

variable {W : World} {C : Contract W}

structure LikeStart (C : Contract W) (G : Finset W.Being) (l : C.Law) (β K : ℝ) (t : W.Being → ℝ) : Prop where
  mean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b = Contract.mass C * (β - K + t b)
  cancel : ∑ b ∈ G, C.chance b * t b = 0

alias sure_ge_lottery := General.Shared.sure_ge_lottery

theorem likeStart_group_le {G : Finset W.Being} {l : C.Law} {β K K' : ℝ} {t : W.Being → ℝ}
    (hL : LikeStart C G l β K t) (hK : K' ≤ K) (hm : 0 < Contract.mass C) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ b ∈ G, C.chance b * Contract.expect C φ l b ≤ ∑ b ∈ G, C.chance b * (Contract.mass C * φ (β - K')) := by
  rcases G.eq_empty_or_nonempty with hG | hG
  · simp [hG]
  set S := ∑ b ∈ G, C.chance b with hSdef
  have hS : 0 < S := Finset.sum_pos (fun b _ => C.chance_pos b) hG
  have hSM : 0 < S * Contract.mass C := mul_pos hS hm

  let wt : W.Being × C.State → ℝ := fun i => C.chance i.1 * C.prob i.2 / (S * Contract.mass C)
  let x : W.Being × C.State → ℝ := fun i => C.welfare l i.2 i.1
  have hw : ∀ i ∈ G ×ˢ C.states, 0 ≤ wt i := fun i _ =>
    div_nonneg (mul_nonneg (C.chance_pos _).le (C.prob_pos _).le) hSM.le
  have hsumprod : ∀ f : W.Being → C.State → ℝ,
      ∑ i ∈ G ×ˢ C.states, f i.1 i.2 = ∑ b ∈ G, ∑ s ∈ C.states, f b s := fun f => Finset.sum_product _ _ _
  have h1 : ∑ i ∈ G ×ˢ C.states, wt i = 1 := by
    rw [hsumprod (fun b s => C.chance b * C.prob s / (S * Contract.mass C))]
    have : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s / (S * Contract.mass C) = (S * Contract.mass C) / (S * Contract.mass C) := by
      rw [hSdef, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_div, ← Finset.mul_sum]
      rfl
    rw [this, div_self hSM.ne']
  have hmean : ∑ i ∈ G ×ˢ C.states, wt i * x i ≤ β - K' := by
    rw [hsumprod (fun b s => C.chance b * C.prob s / (S * Contract.mass C) * C.welfare l s b)]
    have hb : ∀ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s / (S * Contract.mass C) * C.welfare l s b =
        C.chance b * (β - K + t b) / S := fun b hb => by
      have : ∑ s ∈ C.states, C.chance b * C.prob s / (S * Contract.mass C) * C.welfare l s b =
          C.chance b / (S * Contract.mass C) * ∑ s ∈ C.states, C.prob s * C.welfare l s b := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [this, hL.mean b hb]
      field_simp
    rw [Finset.sum_congr rfl hb, ← Finset.sum_div]
    have hsplit : ∑ b ∈ G, C.chance b * (β - K + t b) = S * (β - K) + ∑ b ∈ G, C.chance b * t b := by
      rw [hSdef, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hsplit, hL.cancel, add_zero, mul_div_cancel_left₀ _ hS.ne']
    linarith
  have hj := sure_ge_lottery hφ hw h1 hmean
  rw [hsumprod (fun b s => C.chance b * C.prob s / (S * Contract.mass C) * φ (C.welfare l s b))] at hj
  have hl : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s / (S * Contract.mass C) * φ (C.welfare l s b) =
      (∑ b ∈ G, C.chance b * Contract.expect C φ l b) / (S * Contract.mass C) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold Contract.expect
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hr : ∑ b ∈ G, C.chance b * (Contract.mass C * φ (β - K')) = S * Contract.mass C * φ (β - K') := by
    rw [hSdef, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hl, div_le_iff₀ hSM] at hj
  rw [hr]
  linarith

theorem likeStart_prefers {G : Finset W.Being} {l l' : C.Law} {β K K' : ℝ} {t : W.Being → ℝ}
    (hL : LikeStart C G l β K t) (hK : K' ≤ K) (hm : 0 < Contract.mass C)
    (hI : ∀ s, ∀ b ∈ G, C.welfare l' s b = β - K')
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) : C.Prefers l' l := by
  classical
  refine Contract.Prefers.of_ge (G.sup W.gen) fun T hT φ hφ => ?_
  have hsub : G ⊆ W.upto T := fun b hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT)
  rw [Contract.value_eq, Contract.value_eq]
  rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub (f := fun b => C.chance b * Contract.expect C φ l' b)]
  have hrest : ∑ b ∈ W.upto T \ G, C.chance b * Contract.expect C φ l b =
      ∑ b ∈ W.upto T \ G, C.chance b * Contract.expect C φ l' b := by
    refine Finset.sum_congr rfl fun b hb => ?_
    unfold Contract.expect
    congr 1
    exact Finset.sum_congr rfl fun s _ => by rw [hout s b (Finset.mem_sdiff.1 hb).2]
  have hG' : ∑ b ∈ G, C.chance b * Contract.expect C φ l' b =
      ∑ b ∈ G, C.chance b * (Contract.mass C * φ (β - K')) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    unfold Contract.expect
    rw [Finset.sum_congr rfl fun s _ => by rw [hI s b hb], ← Finset.sum_mul]
    rfl
  rw [hrest, hG']
  linarith [likeStart_group_le hL hK hm hφ]

theorem progressive_split :
    (1 / 2 * id (-1 / 2 : ℝ) + 1 / 2 * id (17 / 2) < 1 / 2 * id (-9 / 10 : ℝ) + 1 / 2 * id (91 / 10)) ∧
    (1 / 2 * min (-9 / 10 : ℝ) 0 + 1 / 2 * min (91 / 10 : ℝ) 0 <
      1 / 2 * min (-1 / 2 : ℝ) 0 + 1 / 2 * min (17 / 2 : ℝ) 0) ∧ Chooser id ∧ Chooser (fun x : ℝ => min x 0) := by
  refine ⟨by norm_num, ?_, chooser_id, chooser_min 0⟩
  rw [min_eq_left (by norm_num), min_eq_right (by norm_num), min_eq_left (by norm_num),
    min_eq_right (by norm_num)]
  norm_num

end Reciprocal

section CareUnchanged

variable {W : World} {C : Contract W}

theorem fullRecovery_prefers_of_ge {lV lF : C.Law}
    (h : ∀ s b, (∑ t ∈ C.states, C.prob t * C.welfare lV t b) / Contract.mass C ≤ C.welfare lF s b) :
    C.Prefers lF lV :=
  Contract.prefers_of_expect fun _ hφ _ => Contract.expect_le_of_mean_floor hφ fun s => h s _

theorem fullRecovery_superior_of_ge {lV lF : C.Law}
    (h : ∀ s b, (∑ t ∈ C.states, C.prob t * C.welfare lV t b) / Contract.mass C ≤ C.welfare lF s b)
    {s0 : C.State} {b0 : W.Being}
    (h0 : (∑ t ∈ C.states, C.prob t * C.welfare lV t b0) / Contract.mass C < C.welfare lF s0 b0)
    (hf : lF ∈ C.feasible) : C.Superior lF lV ∧ ¬ C.Justified lV := by
  have hm : 0 < Contract.mass C := Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s0, C.mem_states s0⟩
  have hsup : C.Superior lF lV := by
    refine Contract.superior_of_expect (fun _ hφ _ => Contract.expect_le_of_mean_floor hφ fun s => h s _)
      ⟨b0, ?_⟩
    unfold Contract.expect
    simp only [id]
    set μ := (∑ t ∈ C.states, C.prob t * C.welfare lV t b0) / Contract.mass C
    have hμ : ∑ t ∈ C.states, C.prob t * C.welfare lV t b0 = ∑ s ∈ C.states, C.prob s * μ := by
      rw [← Finset.sum_mul]
      change _ = Contract.mass C * μ
      rw [mul_div_cancel₀ _ hm.ne']
    rw [hμ]
    exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (h s b0) (C.prob_pos s).le)
      ⟨s0, C.mem_states s0, mul_lt_mul_of_pos_left h0 (C.prob_pos s0)⟩
  exact ⟨hsup, Contract.not_justified_of_superior hf hsup⟩

end CareUnchanged

theorem panel_safer_iff {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : 3 * p ^ 2 - 2 * p ^ 3 < p ↔ p < 1 / 2 := by
  have key : p - (3 * p ^ 2 - 2 * p ^ 3) = p * (1 - p) * (1 - 2 * p) := by ring
  have hpos : 0 < p * (1 - p) := mul_pos h0 (by linarith)
  constructor
  · intro h
    by_contra hc
    have : p * (1 - p) * (1 - 2 * p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
    linarith
  · intro h
    have : 0 < p * (1 - p) * (1 - 2 * p) := mul_pos hpos (by linarith)
    linarith

theorem panel_safer_at_47 : 3 * (47 / 100 : ℝ) ^ 2 - 2 * (47 / 100) ^ 3 < 47 / 100 :=
  (panel_safer_iff (by norm_num) (by norm_num)).2 (by norm_num)

theorem panel_worse_at_65 : 65 / 100 < 3 * (65 / 100 : ℝ) ^ 2 - 2 * (65 / 100) ^ 3 := by norm_num

theorem twoKey_iff {p q : ℝ} : p ^ 2 ≤ q ↔ 0 ≤ q - p * p := by
  constructor <;> intro h <;> nlinarith

theorem twoKey_L {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : p ^ 2 ≤ p := by nlinarith

end Lex.PremiseFacts
