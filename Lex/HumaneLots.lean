import Lex.Sanctions
import Lex.Step1Veiled
import Lex.APBridge

open Finset Filter

namespace Lex
namespace HumaneLots

open Contract (not_superior_of_lt)
open Worlds (mk3 mk3_value mk3_justified_iff)

section HC

open Step1Veiled Suffering

variable {W : World} {C : Contract W}

theorem humane_kept {lM lH : C.Law} (huniv : ∀ k, k = lM ∨ k = lH) (hM : lM ∈ C.feasible) (hJM : C.Justified lM)
    {A : Finset W.Being} (hA : ∀ s b, b ∉ A → C.suffering lH s b = C.suffering lM s b)
    (hle : ∀ s b, C.suffering lM s b ≤ C.suffering lH s b) {s₀ : C.State} {x : W.Being}
    (hx : C.suffering lM s₀ x < C.suffering lH s₀ x) (I : Institutions C) (t : ℝ) :
    ¬ VeiledProtects C lH ∧ VeiledProtects C lM ∧ CascadeV C I t = {lM} := by
  have hfail : ¬ VeiledProtects C lH := bystander_fails hM hA hle hx
  have hsup : VSuperior C lM lH := vSuperior_of_le hA hle hx
  have hpass : VeiledProtects C lM :=
    General.Cascade.not_rel_of_pair vSuperior_irrefl vSuperior_asymm (fun k _ => huniv k) hsup
  refine ⟨hfail, hpass, ?_⟩
  have h1 : stepVeiled C {l | C.Justified l} = {lM} :=
    General.Cascade.filterOr_eq_of_cover (P := VeiledProtects C) hJM (fun k _ => huniv k) hpass hfail
  unfold CascadeV
  rw [h1, stepsAfter_singleton]

noncomputable def hcV (k n : ℕ) (s d g : ℝ) (hk : 0 < k) (hn : 0 < n) (hd : 0 < d) (hds : d ≤ s) (hg : 0 ≤ g) :
    TGData := ⟨k, n, s, d, g, hk, hn, hd, hds, hg⟩

noncomputable def hcD (k n : ℕ) (s d g : ℝ) (hk : 0 < k) (hn : 0 < n) (hs : 0 < s) (hsd : s ≤ d) (hg : 0 ≤ g) :
    TGData := ⟨n, k, d, s, g, hn, hk, hs, hsd, hg⟩

theorem hc_victims_graver (k n : ℕ) (s d g : ℝ) (hk : 0 < k) (hn : 0 < n) (hd : 0 < d) (hds : d < s) (hg : 0 ≤ g)
    {t : ℝ} (ht0 : t ≤ 0) (hts : t ≤ g - s) :
    ((k : ℝ) * s < n * d →
      step6 (contract (hcV k n s d g hk hn hd hds.le hg).spec)
        (Finset.univ : Finset (Fin 2 ⊕ (Fin k ⊕ Fin n)))
        (CascadeV (contract (hcV k n s d g hk hn hd hds.le hg).spec)
          (StepOrder.instOf (hcV k n s d g hk hn hd hds.le hg).spec) t) = {true}) ∧
    ((n : ℝ) * d ≤ k * s →
      step6 (contract (hcV k n s d g hk hn hd hds.le hg).spec)
        (Finset.univ : Finset (Fin 2 ⊕ (Fin k ⊕ Fin n)))
        (CascadeV (contract (hcV k n s d g hk hn hd hds.le hg).spec)
          (StepOrder.instOf (hcV k n s d g hk hn hd hds.le hg).spec) t) = {false}) :=
  (hcV k n s d g hk hn hd hds.le hg).order_veiled ht0 hts hds

theorem hc_detainees_graver (k n : ℕ) (s d g : ℝ) (hk : 0 < k) (hn : 0 < n) (hs : 0 < s) (hsd : s < d) (hg : 0 ≤ g)
    {t : ℝ} (ht0 : t ≤ 0) (htd : t ≤ g - d) :
    ((n : ℝ) * d < k * s →
      step6 (contract (hcD k n s d g hk hn hs hsd.le hg).spec)
        (Finset.univ : Finset (Fin 2 ⊕ (Fin n ⊕ Fin k)))
        (CascadeV (contract (hcD k n s d g hk hn hs hsd.le hg).spec)
          (StepOrder.instOf (hcD k n s d g hk hn hs hsd.le hg).spec) t) = {true}) ∧
    ((k : ℝ) * s ≤ n * d →
      step6 (contract (hcD k n s d g hk hn hs hsd.le hg).spec)
        (Finset.univ : Finset (Fin 2 ⊕ (Fin n ⊕ Fin k)))
        (CascadeV (contract (hcD k n s d g hk hn hs hsd.le hg).spec)
          (StepOrder.instOf (hcD k n s d g hk hn hs hsd.le hg).spec) t) = {false}) :=
  (hcD k n s d g hk hn hs hsd.le hg).order_veiled ht0 htd hsd

theorem hc_equal_burden (M : TGData) (hxy : M.x = M.y) (hmn : M.m < M.n) (t : ℝ) :
    CascadeV (contract M.spec) (StepOrder.instOf M.spec) t = {true} :=
  cascadeV_single M.spec t (M.kill_J hxy hmn)

theorem hc_rate_iff {k n s d : ℝ} (hn : 0 < n) (hs : 0 < s) : k * s < n * d ↔ k / n < d / s := by
  rw [div_lt_div_iff₀ hn hs, mul_comm d n]

theorem hc_range {lo hi s d : ℝ} (hs : 0 < s) :
    ((∀ ρ, lo ≤ ρ → ρ ≤ hi → ρ * s < d) ↔ (lo ≤ hi → hi * s < d)) ∧
    ((∀ ρ, lo ≤ ρ → ρ ≤ hi → d < ρ * s) ↔ (lo ≤ hi → d < lo * s)) := by
  refine ⟨⟨fun h hlh => h hi hlh le_rfl, fun h ρ h1 h2 => ?_⟩, ⟨fun h hlh => h lo le_rfl hlh, fun h ρ h1 h2 => ?_⟩⟩
  · have := h (h1.trans h2); nlinarith [mul_le_mul_of_nonneg_right h2 hs.le]
  · have := h (h1.trans h2); nlinarith [mul_le_mul_of_nonneg_right h1 hs.le]

end HC

section AP

open HybridRisk

variable {W : World} {C : Contract W}

abbrev capAll : W.Being → Prop := fun _ => True

theorem pos_all (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) (b : W.Being) :
    pos C capAll φ w b = φ (ex C w b) := by
  simp [pos]

theorem prefersH_all_of_ex {w w' : C.State → W.Being → ℝ} (h : ∀ b, ex C w' b ≤ ex C w b) :
    PrefersH C capAll w w' :=
  Filter.Eventually.of_forall fun T φ hφ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (by rw [pos_all, pos_all]; exact hφ.1 (h b)) (C.chance_pos b).le

theorem superiorH_all_of_ex {w w' : C.State → W.Being → ℝ} (h : ∀ b, ex C w' b ≤ ex C w b) {b₀ : W.Being}
    (h0 : ex C w' b₀ < ex C w b₀) : SuperiorH C capAll w w' := by
  refine ⟨prefersH_all_of_ex h, id, chooser_id, ?_⟩
  refine (eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
  unfold valueH
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.chance_pos b₀)⟩
  · rw [APBridge.pos_id, APBridge.pos_id]; exact h b
  · rw [APBridge.pos_id, APBridge.pos_id]; exact h0

theorem valueH_alike {w : C.State → W.Being → ℝ} {μ : ℝ} (hw : ∀ b, ex C w b = μ) (T : ℕ) :
    valueH C capAll T id w = ∑ b ∈ W.upto T, C.chance b * μ := by
  unfold valueH
  exact Finset.sum_congr rfl fun b _ => by rw [APBridge.pos_id, hw]

theorem valueH_alike_lt {w w' : C.State → W.Being → ℝ} {μ μ' : ℝ} (hw : ∀ b, ex C w b = μ)
    (hw' : ∀ b, ex C w' b = μ') (hlt : μ < μ') {b₀ : W.Being} {T : ℕ} (hT : W.gen b₀ ≤ T) :
    valueH C capAll T id w < valueH C capAll T id w' := by
  rw [valueH_alike hw, valueH_alike hw']
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left hlt.le (C.chance_pos b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hlt (C.chance_pos b₀)⟩

theorem alike_prefersH_iff (b₀ : W.Being) {w w' : C.State → W.Being → ℝ} {μ μ' : ℝ} (hw : ∀ b, ex C w b = μ)
    (hw' : ∀ b, ex C w' b = μ') : PrefersH C capAll w w' ↔ μ' ≤ μ := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨T, hT, hg⟩ := (h.and (eventually_ge_atTop (W.gen b₀))).exists
    exact absurd (hT id chooser_id) (not_le.2 (valueH_alike_lt hw hw' (not_le.1 hc) hg))
  · intro h
    exact prefersH_all_of_ex fun b => by rw [hw, hw']; exact h

theorem alike_superiorH_iff (b₀ : W.Being) {w w' : C.State → W.Being → ℝ} {μ μ' : ℝ} (hw : ∀ b, ex C w b = μ)
    (hw' : ∀ b, ex C w' b = μ') : SuperiorH C capAll w w' ↔ μ' < μ := by
  constructor
  · rintro ⟨-, φ, hφ, hs⟩
    by_contra hc
    have hp := (alike_prefersH_iff b₀ hw' hw).2 (not_lt.1 hc)
    obtain ⟨T, h1, h2⟩ := (hp.and hs).exists
    exact absurd (h1 φ hφ) (not_le.2 h2)
  · intro h
    exact superiorH_all_of_ex (b₀ := b₀) (fun b => by rw [hw, hw']; exact h.le) (by rw [hw, hw']; exact h)

theorem regime_ap_iff (b₀ : W.Being) {wB wP : C.State → W.Being → ℝ} {μ c Δ : ℝ} (hc : 0 < c)
    (hB : ∀ b, ex C wB b = μ) (hP : ∀ b, ex C wP b = μ + c * Δ) :
    (SuperiorH C capAll wB wP ↔ Δ < 0) ∧ (SuperiorH C capAll wP wB ↔ 0 < Δ) := by
  rw [alike_superiorH_iff b₀ hB hP, alike_superiorH_iff b₀ hP hB]
  constructor
  · constructor
    · intro h; by_contra h'; nlinarith [mul_nonneg hc.le (not_lt.1 h')]
    · intro h; nlinarith [mul_neg_of_pos_of_neg hc h]
  · constructor
    · intro h; by_contra h'; nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.1 h')]
    · intro h; nlinarith [mul_pos hc h]

end AP

section LOT1

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable def wLot (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ := if l then (if b = s.1 then -3 else 2) else 0

noncomputable abbrev cLot : Contract (Worlds.pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit Bool Unit wLot (fun _ _ _ => ()) (fun _ _ => True)

theorem ex_lot (b : Fin 3) : HybridRisk.ex (cLot (kd := kd) (hna := hna)) ((cLot (kd := kd) (hna := hna)).welfare true) b = 1 := by
  fin_cases b <;> simp [HybridRisk.ex, wLot, Fintype.sum_prod_type, Fin.sum_univ_three] <;> norm_num

theorem ex_noLot (b : Fin 3) : HybridRisk.ex (cLot (kd := kd) (hna := hna)) ((cLot (kd := kd) (hna := hna)).welfare false) b = 0 := by
  simp [HybridRisk.ex, wLot]

theorem lot_model :
    APBridge.SuperiorHL (cLot (kd := kd) (hna := hna)) capAll true false ∧
      ¬ APBridge.JustifiedH (cLot (kd := kd) (hna := hna)) capAll false ∧
      (cLot (kd := kd) (hna := hna)).Justified true ∧ (cLot (kd := kd) (hna := hna)).Justified false ∧
      (∀ T, (cLot (kd := kd) (hna := hna)).value T id false < (cLot (kd := kd) (hna := hna)).value T id true) ∧
      (∀ T, (cLot (kd := kd) (hna := hna)).value T (fun x => min x 0) true <
        (cLot (kd := kd) (hna := hna)).value T (fun x => min x 0) false) := by
  have hsup : APBridge.SuperiorHL (cLot (kd := kd) (hna := hna)) capAll true false :=
    superiorH_all_of_ex (b₀ := (0 : Fin 3)) (fun b => by rw [ex_lot, ex_noLot]; norm_num)
      (by rw [ex_lot, ex_noLot]; norm_num)
  have hid : ∀ T, (cLot (kd := kd) (hna := hna)).value T id false < (cLot (kd := kd) (hna := hna)).value T id true :=
    fun T => by
      rw [mk3_value, mk3_value]
      simp [wLot, Fintype.sum_prod_type, Fin.sum_univ_three]
      norm_num
  have hmin : ∀ T, (cLot (kd := kd) (hna := hna)).value T (fun x => min x 0) true <
      (cLot (kd := kd) (hna := hna)).value T (fun x => min x 0) false := fun T => by
    rw [mk3_value, mk3_value]
    simp [wLot, Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num
  refine ⟨hsup, APBridge.not_justifiedH_of_superiorHL (Set.mem_univ _) hsup,
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hid)),
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min 0) (Filter.Eventually.of_forall hmin)), hid, hmin⟩

end LOT1

section Real

theorem necessity_expost {φ : ℝ → ℝ} (hφ : Chooser φ) {D p r : ℝ} (hD : 0 ≤ D) (hpr : p ≤ r) :
    r * φ (-D) + (1 - r) * φ 0 ≤ p * φ (-D) + (1 - p) * φ 0 := by
  have h := hφ.1 (show -D ≤ 0 by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hpr) (sub_nonneg.2 h)]

theorem necessity_ap {φ : ℝ → ℝ} (hφ : Chooser φ) {D p r : ℝ} (hD : 0 ≤ D) (hpr : p ≤ r) :
    φ (-(r * D)) ≤ φ (-(p * D)) :=
  hφ.1 (by nlinarith [mul_le_mul_of_nonneg_right hpr hD])

theorem necessity_strict {D p r : ℝ} (hD : 0 < D) (hrp : r < p) :
    p * (-D) + (1 - p) * 0 < r * (-D) + (1 - r) * 0 := by nlinarith [mul_lt_mul_of_pos_right hrp hD]

def permitGain (t e b D δ : ℝ) : ℝ := t * e - (1 - t + b) * D - δ

theorem permit_pos_iff {t e b D δ : ℝ} (heD : 0 < e + D) :
    0 < permitGain t e b D δ ↔ ((1 + b) * D + δ) / (e + D) < t := by
  rw [div_lt_iff₀ heD]
  unfold permitGain
  constructor <;> intro h <;> nlinarith

theorem permit_never {t e b D δ : ℝ} (hD : 0 ≤ D) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (he : e ≤ b * D + δ) (hb : 0 ≤ b)
    (hδ : 0 ≤ δ) : permitGain t e b D δ ≤ 0 := by
  unfold permitGain
  nlinarith [mul_nonneg (sub_nonneg.2 ht1) hD, mul_nonneg ht0 (sub_nonneg.2 he),
    mul_nonneg (sub_nonneg.2 ht1) (mul_nonneg hb hD), mul_nonneg (sub_nonneg.2 ht1) hδ]

theorem sl_ap_ban {P Q D d n : ℝ} (hPQ : P ≤ Q) (hD : 0 ≤ D) (hd : 0 < d) (hn : 0 < n) :
    -(Q - P) * D - n * d < 0 := by
  nlinarith [mul_nonneg (sub_nonneg.2 hPQ) hD, mul_pos hn hd]

end Real

end HumaneLots
end Lex
