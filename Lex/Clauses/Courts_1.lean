import Lex.Courts
import Lex.CourtsGaps
import Lex.LiabilityPayer
import Lex.Administration
import Lex.CorrelatedBenches
import Lex.CourtsChain
import Lex.CriminalProcedure
import Lex.Accountability
import Lex.Adjudication
import Lex.Majority

open Finset

namespace Lex
namespace Clauses
namespace Courts

variable {W : World} {C : Contract W}

section General

theorem reform_iff {l l' : C.Law} (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' X : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = E * case b ∧ Lex.Courts.mass C R.wrong' b = E' * case b)
    (hE : E' ≤ E) (hX : (E - E') * R.stake case = X) (hpos : 0 < X) :
    R.burden ≤ X ↔ C.Superior l' l := by
  subst hX
  exact ⟨fun hle => R.superior_rates_le hp h hE hc hle hpos,
    fun hs => le_of_not_gt fun hn => R.not_superior_rates h hn hs⟩

theorem reform_lt_gap {x y : ℝ} {P : Prop} (hP : x ≤ y ↔ P) : ((x < y) ↔ P) ↔ x ≠ y := by
  rw [← hP]
  constructor
  · intro h he
    have := h.2 (le_of_eq he)
    rw [he] at this
    exact lt_irrefl _ this
  · intro hne
    exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle hne⟩

theorem first_unique {g : ℕ → ℝ} {B : ℝ} {k k' : ℕ} (h1 : ∀ j < k, B ≤ g j) (h2 : g k < B)
    (h1' : ∀ j < k', B ≤ g j) (h2' : g k' < B) : k = k' := by
  rcases lt_trichotomy k k' with h | h | h
  · exact absurd (h1' k h) (not_le.2 h2)
  · exact h
  · exact absurd (h1 k' h) (not_le.2 h2')

end General

section K1

variable {l l' : C.Law}

def K1_1 (fall stake cost : ℝ) : Prop := cost ≤ fall * stake

theorem K1_1_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ e₁ : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = e₀ * case b ∧ Lex.Courts.mass C R.wrong' b = e₁ * case b)
    (he : e₁ ≤ e₀) (hpos : 0 < (e₀ - e₁) * R.stake case) :
    K1_1 (e₀ - e₁) (R.stake case) R.burden ↔ C.Superior l' l :=
  reform_iff R hp hc h he rfl hpos

def K1_2 (fall stake cost : ℝ) : Prop := fall * stake < cost

theorem K1_2_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ e₁ : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = e₀ * case b ∧ Lex.Courts.mass C R.wrong' b = e₁ * case b)
    (he : e₁ ≤ e₀) (hpos : 0 < (e₀ - e₁) * R.stake case) :
    K1_2 (e₀ - e₁) (R.stake case) R.burden ↔ ¬ C.Superior l' l := by
  rw [← reform_iff R hp hc h he rfl hpos, K1_2, not_le]

theorem K1_2_any_payer (R : Lex.Courts.Reform C l l') {case : W.Being → ℝ} {e₀ e₁ : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = e₀ * case b ∧ Lex.Courts.mass C R.wrong' b = e₁ * case b)
    (h2 : K1_2 (e₀ - e₁) (R.stake case) R.burden) : ¬ C.Superior l' l :=
  R.not_superior_rates h h2

end K1

section K2

def K2_1 (π D H : ℝ) : Prop := D / (D + H) < π

theorem K2_1_iff {π D H : ℝ} (h : 0 < D + H) : K2_1 π D H ↔ 0 < CourtsGaps.measureGain π H 0 D := by
  have := CourtsGaps.measureGain_pos_iff (π := π) (V := H) (AG := 0) (AI := D) (by rw [sub_zero]; exact h)
  rw [sub_zero] at this
  exact this.symm

end K2

section K3

variable {l l' : C.Law}

def K3_2 (levy relief : ℝ) : Prop := levy ≤ relief

theorem K3_2_iff (R : Lex.Courts.Transfer C l l') (hp : R.Progressive) (hr : 0 < R.relief) :
    K3_2 R.levy R.relief ↔ C.Superior l' l :=
  ⟨fun h => R.superior hp h hr, fun hs => (R.prefers_iff hp).1 hs.1⟩

def K3_3 {ι : Type*} (t : Finset ι) (w fee : ι → ℝ) (τ : ℝ) : Prop := τ ≤ ∑ i ∈ t, w i * fee i

theorem K3_3_iff {ι : Type*} {t : Finset ι} {w fee : ι → ℝ} (hw : ∀ i ∈ t, 0 ≤ w i) (h1 : ∑ i ∈ t, w i = 1)
    (x τ : ℝ) :
    K3_3 t w fee τ ↔ ∀ φ, Chooser φ → ∑ i ∈ t, w i * φ (x - fee i) ≤ φ (x - τ) := by
  constructor
  · intro h φ hφ
    exact LiabilityPayer.levy_prefers hφ hw h1 h
  · intro h
    have hid := h id chooser_id
    simp only [id] at hid
    have : ∑ i ∈ t, w i * (x - fee i) = x - ∑ i ∈ t, w i * fee i := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
    unfold K3_3
    linarith

def K3_5 (k L : ℝ) : Prop := k ≤ L

theorem K3_5_iff (k L : ℝ) : K3_5 k L ↔ ∀ w : ℝ, w - L + k ≤ w := by
  constructor
  · intro h w
    exact Administration.bounded_no_gain h
  · intro h
    have := h 0
    unfold K3_5
    linarith

end K3

section K5

variable {l l' : C.Law}

def K5_3_before (cost β e₀ stake : ℝ) : Prop := cost < β * (1 - e₀) * stake

def K5_3 (cost β e₀ stake : ℝ) : Prop := cost ≤ β * (1 - e₀) * stake

theorem K5_3_rates {β e₀ : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1) : e₀ ≤ e₀ + β * (1 - e₀) := by nlinarith

theorem K5_3_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
      Lex.Courts.mass C R.wrong' b = e₀ * case b)
    (hpos : 0 < β * (1 - e₀) * R.stake case) :
    K5_3 R.burden β e₀ (R.stake case) ↔ C.Superior l' l :=
  reform_iff R hp hc h (K5_3_rates hβ he₀) (by rw [Lex.Courts.dependence_rate]) hpos

theorem K5_3_before_gap (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
      Lex.Courts.mass C R.wrong' b = e₀ * case b)
    (hpos : 0 < β * (1 - e₀) * R.stake case) :
    (K5_3_before R.burden β e₀ (R.stake case) ↔ C.Superior l' l) ↔ R.burden ≠ β * (1 - e₀) * R.stake case :=
  reform_lt_gap (K5_3_iff R hp hc hβ he₀ h hpos)

end K5

section K8

variable {l l' : C.Law}

def K8_2_before (cost p N e₀ stake : ℝ) : Prop := cost < p * (1 - 1 / N) * (1 - e₀) * stake

def K8_2 (cost p N e₀ stake : ℝ) : Prop := cost ≤ p * (1 - 1 / N) * (1 - e₀) * stake

theorem K8_2_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p e₀ N : ℝ} (hp0 : 0 ≤ p) (he₀ : e₀ ≤ 1) (hN : 1 ≤ N)
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (p + (1 - p) * e₀) * case b ∧
      Lex.Courts.mass C R.wrong' b = (p / N + (1 - p / N) * e₀) * case b)
    (hpos : 0 < p * (1 - 1 / N) * (1 - e₀) * R.stake case) :
    K8_2 R.burden p N e₀ (R.stake case) ↔ C.Superior l' l := by
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨h1, -⟩ := Lex.Courts.assignment_rates p e₀ hN0.ne'
  have k1 : 0 ≤ 1 - 1 / N := by rw [sub_nonneg, div_le_one hN0]; exact hN
  have hE : p / N + (1 - p / N) * e₀ ≤ p + (1 - p) * e₀ := by
    have := mul_nonneg (mul_nonneg hp0 k1) (sub_nonneg.2 he₀)
    linarith
  exact reform_iff R hp hc h hE (by rw [h1]) hpos

theorem K8_2_before_gap (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p e₀ N : ℝ} (hp0 : 0 ≤ p) (he₀ : e₀ ≤ 1) (hN : 1 ≤ N)
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (p + (1 - p) * e₀) * case b ∧
      Lex.Courts.mass C R.wrong' b = (p / N + (1 - p / N) * e₀) * case b)
    (hpos : 0 < p * (1 - 1 / N) * (1 - e₀) * R.stake case) :
    (K8_2_before R.burden p N e₀ (R.stake case) ↔ C.Superior l' l) ↔
      R.burden ≠ p * (1 - 1 / N) * (1 - e₀) * R.stake case :=
  reform_lt_gap (K8_2_iff R hp hc hp0 he₀ hN h hpos)

end K8

section K9

variable {l l' : C.Law}

def K9_3_before (cost p N e₀ stake : ℝ) : Prop := cost < p / N * (1 - e₀) * stake

def K9_3 (cost p N e₀ stake : ℝ) : Prop := cost ≤ p / N * (1 - e₀) * stake

theorem K9_3_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p e₀ N : ℝ} (hp0 : 0 ≤ p) (he₀ : e₀ ≤ 1) (hN : 0 < N)
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (p / N + (1 - p / N) * e₀) * case b ∧
      Lex.Courts.mass C R.wrong' b = e₀ * case b)
    (hpos : 0 < p / N * (1 - e₀) * R.stake case) :
    K9_3 R.burden p N e₀ (R.stake case) ↔ C.Superior l' l := by
  obtain ⟨-, h2⟩ := Lex.Courts.assignment_rates p e₀ hN.ne'
  have hE : e₀ ≤ p / N + (1 - p / N) * e₀ := by
    have := mul_nonneg (div_nonneg hp0 hN.le) (sub_nonneg.2 he₀)
    linarith
  exact reform_iff R hp hc h hE (by rw [h2]) hpos

theorem K9_3_before_gap (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p e₀ N : ℝ} (hp0 : 0 ≤ p) (he₀ : e₀ ≤ 1) (hN : 0 < N)
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (p / N + (1 - p / N) * e₀) * case b ∧
      Lex.Courts.mass C R.wrong' b = e₀ * case b)
    (hpos : 0 < p / N * (1 - e₀) * R.stake case) :
    (K9_3_before R.burden p N e₀ (R.stake case) ↔ C.Superior l' l) ↔ R.burden ≠ p / N * (1 - e₀) * R.stake case :=
  reform_lt_gap (K9_3_iff R hp hc hp0 he₀ hN h hpos)

def K9_5_bias (δ p k β : ℝ) : Prop := δ < p * k * (1 - p) * β

theorem K9_5_bias_iff (e₀ p k β δ : ℝ) :
    K9_5_bias δ p k β ↔ CourtsGaps.challengeRate e₀ p k β δ < e₀ + p * β :=
  (CourtsGaps.challenges_lower_iff e₀ p k β δ).symm

def K9_5_before (cost fall stake : ℝ) : Prop := cost < fall * stake

def K9_5 (cost fall stake : ℝ) : Prop := cost ≤ fall * stake

theorem K9_5_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ p k β δ : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + p * β) * case b ∧
      Lex.Courts.mass C R.wrong' b = CourtsGaps.challengeRate e₀ p k β δ * case b)
    (hb : K9_5_bias δ p k β) (hs : 0 < R.stake case) :
    K9_5 R.burden (p * k * (1 - p) * β - δ) (R.stake case) ↔ C.Superior l' l := by
  have hg := CourtsGaps.challenge_gap e₀ p k β δ
  have hf : 0 < p * k * (1 - p) * β - δ := by unfold K9_5_bias at hb; linarith
  exact reform_iff R hp hc h (by linarith) (by rw [hg]) (mul_pos hf hs)

theorem K9_5_before_gap (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ p k β δ : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + p * β) * case b ∧
      Lex.Courts.mass C R.wrong' b = CourtsGaps.challengeRate e₀ p k β δ * case b)
    (hb : K9_5_bias δ p k β) (hs : 0 < R.stake case) :
    (K9_5_before R.burden (p * k * (1 - p) * β - δ) (R.stake case) ↔ C.Superior l' l) ↔
      R.burden ≠ (p * k * (1 - p) * β - δ) * R.stake case :=
  reform_lt_gap (K9_5_iff R hp hc h hb hs)

end K9

section K11

def K11_2 (Δ : ℕ → ℝ) (V B : ℝ) (K n : ℕ) : Prop :=
  ∃ k, (∀ j < k, B ≤ V * Δ j) ∧ V * Δ k < B ∧ min k K ≤ n ∧ n ≤ K

theorem K11_2_iff (Lad : Lex.Courts.Ladder C) {q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1)
    (hE : Lad.E = fun m => 1 - Majority.jury q m) (hp : Lad.Progressive) (hV : 0 < Lad.stake)
    (hB : 0 < Lad.perRung) (n : ℕ) :
    K11_2 (fun j => Majority.jury q (j + 1) - Majority.jury q j) Lad.stake Lad.perRung Lad.K n ↔
      n ≤ Lad.K ∧ C.Justified (Lad.lay n) := by
  obtain ⟨k₀, h1, h2, h3⟩ := Lex.Courts.bench_size_jury Lad hq hq1 hE hp hV hB
  constructor
  · rintro ⟨k, hk1, hk2, hmin, hn⟩
    have := first_unique (g := fun j => Lad.stake * (Majority.jury q (j + 1) - Majority.jury q j))
      hk1 hk2 h1 h2
    subst this
    exact ⟨hn, (h3 n hn).2 hmin⟩
  · rintro ⟨hn, hj⟩
    exact ⟨k₀, h1, h2, (h3 n hn).1 hj, hn⟩

def K11_5 (V B ρ q : ℝ) : Prop := B ≤ V * ((1 - ρ) * q * (1 - q) * (2 * q - 1))

theorem K11_5_iff {V B ρ q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hB : 0 < B) :
    K11_5 V B ρ q ↔ 1 ≤ CorrelatedBenches.floorPairs V B ρ q := by
  have e : (1 - ρ) * q * (1 - q) * (2 * q - 1) = (1 - ρ) * (q * (1 - q) * (2 * q - 1)) := by ring
  rw [CorrelatedBenches.one_le_floorPairs_iff hq hq1 hB, K11_5, e]

end K11

section K13

variable {l l' : C.Law}

def K13_1 (fall stake cost : ℝ) : Prop := cost ≤ fall * stake

theorem K13_1_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = E * case b ∧ Lex.Courts.mass C R.wrong' b = E' * case b)
    (hE : E' ≤ E) (hpos : 0 < (E - E') * R.stake case) :
    K13_1 (E - E') (R.stake case) R.burden ↔ C.Superior l' l :=
  reform_iff R hp hc h hE rfl hpos

def K13_4 (ρ e r e' c : ℝ) : Prop := 1 - (c + (1 - e) * e') / (e * r) < ρ

theorem K13_4_iff {ρ e r e' c : ℝ} (h : 0 < e * r) :
    K13_4 ρ e r e' c ↔ Lex.Courts.drop (Lex.Courts.errAfter e ((1 - ρ) * r) e') 0 < c := by
  rw [Adjudication.corr_review_value, K13_4, sub_lt_comm, lt_div_iff₀ h]
  constructor <;> intro hh <;> nlinarith [hh]

end K13

section K14

def K14_1 (V B dis q : ℝ) : Prop := B ≤ V * (dis / 2) * (2 * q - 1)

theorem K14_1_iff {V B dis ρ q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hB : 0 < B)
    (hdis : dis = 2 * ((1 - ρ) * (q * (1 - q)))) :
    K14_1 V B dis q ↔ 1 ≤ CorrelatedBenches.floorPairs V B ρ q := by
  have e : V * (dis / 2) * (2 * q - 1) = V * ((1 - ρ) * (q * (1 - q) * (2 * q - 1))) := by rw [hdis]; ring
  rw [CorrelatedBenches.one_le_floorPairs_iff hq hq1 hB, K14_1, e]

def K14_2s (x rs es e₀ : ℝ) : Prop := (1 - x) * es * e₀ < x * rs * (1 - e₀)

theorem K14_2s_iff (x rs es e₀ cs ct : ℝ) :
    K14_2s x rs es e₀ ↔ (CourtsChain.Stage.remand rs es e₀ cs ct).apply x < x := by
  rw [CourtsChain.Stage.remand_lowers_iff, K14_2s]
  constructor <;> intro h <;> linarith

def K14_2l (fall e r e' : ℝ) : Prop := fall = e * r - (1 - e) * e'

theorem K14_2l_iff (fall e r e' : ℝ) :
    K14_2l fall e r e' ↔ fall = Lex.Courts.drop (Lex.Courts.errAfter e r e') 0 := by
  rw [Lex.Courts.drop_errAfter_zero, K14_2l]

end K14

section K15

def K15_1 (Δ : ℕ → ℝ) (V B : ℝ) (K n : ℕ) : Prop :=
  ∃ k, (∀ j < k, B ≤ V * Δ j) ∧ V * Δ k < B ∧ min k K ≤ n ∧ n ≤ K

theorem K15_1_iff (Lad : Lex.Courts.Ladder C) {e r e' : ℝ} (hE : Lad.E = Lex.Courts.errAfter e r e')
    (hp : Lad.Progressive) (hD : 0 < e * r - (1 - e) * e') (hρ0 : 0 < 1 - r - e') (hρ1 : 1 - r - e' < 1)
    (hV : 0 < Lad.stake) (hB : 0 < Lad.perRung) (n : ℕ) :
    K15_1 (Lex.Courts.drop (Lex.Courts.errAfter e r e')) Lad.stake Lad.perRung Lad.K n ↔
      n ≤ Lad.K ∧ C.Justified (Lad.lay n) := by
  obtain ⟨k₀, h1, h2, h3⟩ := Lex.Courts.appeal_layers Lad hE hp hD hρ0 hρ1 hV hB
  constructor
  · rintro ⟨k, hk1, hk2, hmin, hn⟩
    have := first_unique (g := fun j => Lad.stake * Lex.Courts.drop (Lex.Courts.errAfter e r e') j)
      hk1 hk2 h1 h2
    subst this
    exact ⟨hn, (h3 n hn).2 hmin⟩
  · rintro ⟨hn, hj⟩
    exact ⟨k₀, h1, h2, (h3 n hn).1 hj, hn⟩

end K15

section K16

def K16_2 (ρ : ℝ) : Prop := ρ < 1 / 2

theorem K16_2_iff {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : K16_2 ρ ↔ Majority.panelErr ρ < ρ := by
  constructor
  · intro h
    exact Majority.lot_panel_lt h0 h
  · intro h
    rw [Majority.panelErr_eq] at h
    by_contra hc
    rw [K16_2, not_lt] at hc
    have : 0 ≤ ρ * (1 - ρ) * (2 * ρ - 1) := mul_nonneg (mul_nonneg h0.le (by linarith)) (by linarith)
    nlinarith [this]

end K16

section K18

def K18_1 (p c₁ c₂ : ℝ) : Prop := p < c₁ / (c₁ + c₂)

theorem K18_1_iff {p c₁ c₂ : ℝ} (hc : 0 < c₁ + c₂) : K18_1 p c₁ c₂ ↔ 0 < (1 - p) * c₁ - p * c₂ :=
  (CriminalProcedure.setAside_iff hc).symm

def K18_2 (p c₁ c₂ h : ℝ) : Prop := (c₁ + h) / (c₁ + c₂) < p

theorem K18_2_iff {p c₁ c₂ h : ℝ} (hc : 0 < c₁ + c₂) :
    K18_2 p c₁ c₂ h ↔ 0 < CriminalProcedure.reopenGain p c₁ c₂ h :=
  (CriminalProcedure.reopen_iff hc).symm

end K18

section K19

def K19_3 (p H c : ℝ) : Prop := c < p * (1 - p) * H

theorem K19_3_iff (p H c : ℝ) : K19_3 p H c ↔ p * p * H + c < p * H :=
  (Accountability.check_worth_iff p H c).symm

end K19

section K20

def K20_2 (f α β : ℝ) : Prop := f * α < β

theorem K20_2_iff (f α β : ℝ) : K20_2 f α β ↔ (1 - β) / 2 < (1 - f * α) / 2 := by
  unfold K20_2
  constructor <;> intro h <;> linarith

def K20_3 (f α β : ℝ) : Prop := β < f * α

theorem K20_3_iff (f α β : ℝ) : K20_3 f α β ↔ (1 - f * α) / 2 < (1 - β) / 2 :=
  (Lex.Courts.procedure_rates f α β).2.symm

def K20_3c (α β : ℝ) : Prop := β ≤ α

theorem K20_3c_iff (α β : ℝ) : K20_3c α β ↔ (1 - 1 * α) / 2 ≤ (1 - β) / 2 := by
  unfold K20_3c
  constructor <;> intro h <;> linarith

end K20

end Courts
end Clauses
end Lex
