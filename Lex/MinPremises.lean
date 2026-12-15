import Lex.AbstractPremises
import Lex.SecondGrounds
import Lex.IntlItems

open Finset

namespace Lex.MinPremises

open Unverifiable

section CX

def CX (ε aW aL : ℝ) : Prop := ε * aW ≤ aL

def CXFamily {I : Type*} (ε : ℝ) (aW aL : I → ℝ) : Prop := ∀ i, CX ε (aW i) (aL i)

theorem sec_of_cx (Lc : Licence) {ε aW : ℝ} (hcx : CX ε aW Lc.avoid)
    (hneed : Lc.gross ≤ ε * aW + Lc.enforce) : Lc.SEC := by
  unfold CX at hcx; unfold Licence.SEC Licence.material; linarith

theorem av_of_cx (W : OneOffKilling.Pop) (p : OneOffKilling.Perm) (hF : W.Fits p) {ε aW : ℝ}
    (hcx : CX ε aW W.a) (hneed : W.N * p.yield ≤ ε * aW) :
    ∀ φ, Chooser φ → OneOffKilling.lv W.n (W.Q p) W.D (W.d p) φ ≤ OneOffKilling.lv W.n (W.P p) W.D 0 φ :=
  SecondGrounds.ban_of_avoidance W p hF (le_trans hneed hcx)

theorem cx_gives_sec_and_av {I : Type*} {ε εS εA : ℝ} {aW aL : I → ℝ} (hcx : CXFamily ε aW aL)
    (i j : I) (hW : ∀ k, 0 ≤ aW k) (hS : εS ≤ ε) (hA : εA ≤ ε)
    (Lc : Licence) (hLc : Lc.avoid = aL i) (hneedS : Lc.gross ≤ εS * aW i + Lc.enforce)
    (W : OneOffKilling.Pop) (p : OneOffKilling.Perm) (hF : W.Fits p) (hWa : W.a = aL j)
    (hneedA : W.N * p.yield ≤ εA * aW j) :
    Lc.SEC ∧
      ∀ φ, Chooser φ → OneOffKilling.lv W.n (W.Q p) W.D (W.d p) φ ≤ OneOffKilling.lv W.n (W.P p) W.D 0 φ := by
  refine ⟨sec_of_cx Lc (ε := ε) (aW := aW i) (hLc ▸ hcx i) ?_, av_of_cx W p hF (ε := ε) (aW := aW j) (hWa ▸ hcx j) ?_⟩
  · have := mul_le_mul_of_nonneg_right hS (hW i); linarith
  · have := mul_le_mul_of_nonneg_right hA (hW j); linarith

theorem sec_iff_ratio (Lc : Licence) {aW aL : ℝ} (haW : 0 < aW) (hav : Lc.avoid = aL) :
    Lc.SEC ↔ (Lc.gross - Lc.enforce) / aW ≤ aL / aW := by
  rw [div_le_div_iff_of_pos_right haW]
  unfold Licence.SEC Licence.material; rw [hav]
  constructor <;> intro h <;> linarith

theorem av_iff_ratio (W : OneOffKilling.Pop) (p : OneOffKilling.Perm) (hF : W.Fits p) (hδ0 : W.δ = 0) {aW : ℝ}
    (haW : 0 < aW) :
    (∀ φ, Chooser φ → OneOffKilling.lv W.n (W.Q p) W.D (W.d p) φ ≤ OneOffKilling.lv W.n (W.P p) W.D 0 φ) ↔
      W.N * p.yield / aW ≤ W.a / aW := by
  rw [SecondGrounds.avoidance_exact W p hF hδ0, div_le_div_iff_of_pos_right haW]

theorem cx_mono {ε ε' aW aL : ℝ} (h : CX ε aW aL) (hε : ε' ≤ ε) (haW : 0 ≤ aW) : CX ε' aW aL := by
  unfold CX at *; nlinarith [mul_le_mul_of_nonneg_right hε haW]

theorem cx_one_of_belief {ι : Type*} (s : Finset ι) (v m : ι → ℝ) (hm : ∀ i ∈ s, 0 ≤ m i) {L τW τL β : ℝ}
    (hL : 0 ≤ L) (hβ : β * τW ≤ τL) :
    CX 1 (AbstractPremises.avoidLoss s v m (β * τW) L) (AbstractPremises.avoidLoss s v m τL L) := by
  unfold CX; rw [one_mul]; exact AbstractPremises.avoidLoss_mono s v hm hL hβ

theorem net_nonpos_of_dread (Lc : Licence) {k m : ℝ} (hgain : Lc.gain = k * Lc.loss)
    (hdread : Lc.dread = m * Lc.loss) (hloss : 0 ≤ Lc.loss) (hkm : k - 1 ≤ m) (hmat : 0 ≤ Lc.material) :
    Lc.gross - (Lc.material + Lc.dread) ≤ 0 := by
  unfold Licence.gross
  rw [hgain, hdread]
  nlinarith [mul_le_mul_of_nonneg_right hkm hloss]

theorem sec_of_rate (Lc : Licence) {T g η : ℝ} (hT : 0 ≤ T) (hgross : Lc.gross = g * T)
    (havoid : Lc.avoid = η * T) (henf : 0 ≤ Lc.enforce) (hgη : g ≤ η) : Lc.SEC := by
  unfold Licence.SEC Licence.material
  rw [hgross, havoid]
  nlinarith [mul_le_mul_of_nonneg_right hgη hT]

theorem av_of_rate (W : OneOffKilling.Pop) (p : OneOffKilling.Perm) (hF : W.Fits p) {η : ℝ}
    (ha : W.a = η * W.N) (hyη : p.yield ≤ η) :
    ∀ φ, Chooser φ → OneOffKilling.lv W.n (W.Q p) W.D (W.d p) φ ≤ OneOffKilling.lv W.n (W.P p) W.D 0 φ := by
  refine SecondGrounds.ban_of_avoidance W p hF ?_
  rw [ha, mul_comm η]
  exact mul_le_mul_of_nonneg_left hyη W.N_pos.le

theorem sec_av_of_rate (Lc : Licence) {T g η : ℝ} (hT : 0 ≤ T) (hgross : Lc.gross = g * T)
    (havoid : Lc.avoid = η * T) (henf : 0 ≤ Lc.enforce) (W : OneOffKilling.Pop) (p : OneOffKilling.Perm)
    (hF : W.Fits p) (ha : W.a = η * W.N) (hgη : g ≤ η) (hyη : p.yield ≤ η) :
    Lc.SEC ∧
      ∀ φ, Chooser φ → OneOffKilling.lv W.n (W.Q p) W.D (W.d p) φ ≤ OneOffKilling.lv W.n (W.P p) W.D 0 φ :=
  ⟨sec_of_rate Lc hT hgross havoid henf hgη, av_of_rate W p hF ha hyη⟩

theorem avoidLoss_mono_loss {ι : Type*} (s : Finset ι) (v : ι → ℝ) {m : ι → ℝ} (hm : ∀ i ∈ s, 0 ≤ m i)
    {τ L L' : ℝ} (hτ : 0 ≤ τ) (hL : L ≤ L') :
    AbstractPremises.avoidLoss s v m τ L ≤ AbstractPremises.avoidLoss s v m τ L' := by
  unfold AbstractPremises.avoidLoss AbstractPremises.avoiders
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ => hm i (Finset.mem_filter.1 hi).1
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_lt_of_le hi.2 (mul_le_mul_of_nonneg_left hL hτ)⟩

end CX

section NVRecord

theorem zero_record_consistent {ε α : ℝ} {n : ℕ} (h1 : ε ≤ 1) (hn : (n : ℝ) * ε ≤ 1 - α) :
    α ≤ (1 - ε) ^ n := by
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -ε by linarith) n
  have e : (1 : ℝ) + -ε = 1 - ε := by ring
  have e2 : (n : ℝ) * -ε = -((n : ℝ) * ε) := by ring
  rw [e, e2] at hb
  linarith

theorem nv_record_insufficient {k D h b α : ℝ} {n : ℕ} (hk : 0 < k) (hD : 0 < D)
    (hle : (1 + b) * h ≤ k * D) (hn : (n : ℝ) * ((1 + b) * h / (k * D)) ≤ 1 - α) :
    α ≤ (1 - (1 + b) * h / (k * D)) ^ n := by
  have hkD : 0 < k * D := mul_pos hk hD
  refine zero_record_consistent ?_ hn
  rw [div_le_one hkD]; exact hle

end NVRecord

section CL

variable {Z : Type*}

theorem nnc_of_cond_ge (s : Finset Z) (w p q : Z → ℝ) (hw : ∀ z ∈ s, 0 ≤ w z) (hsum : ∑ z ∈ s, w z = 1)
    (hq : ∀ z ∈ s, p z * p z ≤ q z) :
    (∑ z ∈ s, w z * p z) * (∑ z ∈ s, w z * p z) ≤ ∑ z ∈ s, w z * q z :=
  le_trans (AbstractPremises.copies_nnc s w p hw hsum)
    (Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hq z hz) (hw z hz))

theorem nnc_of_mixture (s : Finset Z) (w p c : Z → ℝ) (hw : ∀ z ∈ s, 0 ≤ w z) (hsum : ∑ z ∈ s, w z = 1)
    (hp0 : ∀ z ∈ s, 0 ≤ p z) (hp1 : ∀ z ∈ s, p z ≤ 1) (hc0 : ∀ z ∈ s, 0 ≤ c z) :
    (∑ z ∈ s, w z * p z) * (∑ z ∈ s, w z * p z) ≤
      ∑ z ∈ s, w z * (c z * p z + (1 - c z) * (p z * p z)) := by
  refine nnc_of_cond_ge s w p _ hw hsum fun z hz => ?_
  have h1 : 0 ≤ c z * (p z * (1 - p z)) :=
    mul_nonneg (hc0 z hz) (mul_nonneg (hp0 z hz) (by linarith [hp1 z hz]))
  nlinarith

theorem mixture_between {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * p ≤ c * p + (1 - c) * (p * p) ∧ c * p + (1 - c) * (p * p) ≤ p := by
  have h1 : 0 ≤ c * (p * (1 - p)) := mul_nonneg hc0 (mul_nonneg hp0 (by linarith))
  have h2 : 0 ≤ (1 - c) * (p * (1 - p)) := mul_nonneg (by linarith) (mul_nonneg hp0 (by linarith))
  constructor <;> nlinarith

theorem notNegCorr_of_cond_ge {W : World} {C : Contract W} {a₁ a₂ : W.Being} (s : Finset Z)
    (w p q : Z → ℝ) (hw : ∀ z ∈ s, 0 ≤ w z) (hsum : ∑ z ∈ s, w z = 1) (hq : ∀ z ∈ s, p z * p z ≤ q z)
    (h1 : RankFree.pBad C a₁ = ∑ z ∈ s, w z * p z) (h2 : RankFree.pBad C a₂ = ∑ z ∈ s, w z * p z)
    (h12 : RankFree.pBoth C a₁ a₂ = ∑ z ∈ s, w z * q z) : RankFree.NotNegCorr C a₁ a₂ := by
  unfold RankFree.NotNegCorr; rw [h1, h2, h12]; exact nnc_of_cond_ge s w p q hw hsum hq

end CL

section CT

theorem ct_of_si {p gB gG : ℝ} (hB : 0 < gB) (hG : 0 < gG) :
    IntlItems.post p (if 0 < gB then 1 else 0) (if 0 < gG then 1 else 0) = p := by
  simp only [hB, hG, ↓reduceIte]; exact IntlItems.cheap_assurance_post one_pos

end CT

section Band

theorem private_value_band {v mv L U A τ : ℝ} (hlo : L * mv ≤ v) (hhi : v ≤ U * mv) :
    (U * mv ≤ A → v ≤ A) ∧ (τ ≤ L * mv → τ ≤ v) :=
  ⟨fun h => le_trans hhi h, fun h => le_trans h hlo⟩

end Band

end Lex.MinPremises
