import Lex.RulesPresumptions

open Finset

set_option linter.unusedSectionVars false

namespace Lex.ProcedureError

open RulesPresumptions

section Retrial

noncomputable def retrialValue (π β α V S τ k : ℝ) : ℝ :=
  (1 - τ) * (π * (1 - β) * V - (1 - π) * α * S) - τ * α * S - k

noncomputable def post (π β α : ℝ) : ℝ := π * (1 - β) / (π * (1 - β) + (1 - π) * α)

noncomputable def truePost (π β α τ : ℝ) : ℝ :=
  (1 - τ) * π * (1 - β) / ((1 - τ) * π * (1 - β) + ((1 - τ) * (1 - π) + τ) * α)

theorem retrialValue_pos_iff_post {π β α V S : ℝ} (hg : 0 < π * (1 - β)) (hi : 0 ≤ (1 - π) * α) (hV : 0 < V)
    (hS : 0 < S) : 0 < retrialValue π β α V S 0 0 ↔ S / (S + V) < post π β α := by
  unfold Lex.ProcedureError.retrialValue Lex.ProcedureError.post
  rw [← Chooser.posterior_lt_iff (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

theorem truePost_le {π β α τ : ℝ} (hg : 0 < π * (1 - β)) (hπ : π ≤ 1) (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hτ1 : τ < 1) :
    truePost π β α τ ≤ post π β α := by
  have hd : 0 < π * (1 - β) + (1 - π) * α := by nlinarith
  have hd' : 0 < (1 - τ) * π * (1 - β) + ((1 - τ) * (1 - π) + τ) * α := by nlinarith
  unfold truePost post
  rw [div_le_div_iff₀ hd' hd]
  nlinarith [mul_nonneg (mul_nonneg hτ hα) hg.le]

theorem retrialValue_anti_targeting {π β α V S k τ τ' : ℝ} (hπ : 0 ≤ π) (hβ : β ≤ 1) (hα : 0 ≤ α) (hV : 0 ≤ V)
    (hS : 0 ≤ S) (hττ : τ ≤ τ') : retrialValue π β α V S τ' k ≤ retrialValue π β α V S τ k := by
  unfold retrialValue
  have : 0 ≤ π * (1 - β) * V + π * α * S := by
    have h1 : 0 ≤ π * (1 - β) * V := mul_nonneg (mul_nonneg hπ (by linarith)) hV
    have h2 : 0 ≤ π * α * S := mul_nonneg (mul_nonneg hπ hα) hS
    linarith
  nlinarith

theorem bar_every_chooser_iff {w k q q' H : ℝ} (hk : 0 ≤ k) (hkH : k ≤ H) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hq' : 0 ≤ q') (hq'1 : q' ≤ 1) :
    (∀ φ, Chooser φ → inq φ w k q' H ≤ lot φ w q H) ↔ q * (H - k) ≤ q' * H :=
  rule_unanimous_iff hk hkH hq hq1 hq' hq'1

theorem retrial_never_every_chooser {w k q q' H S : ℝ} (hk : 0 < k) (hH : 0 ≤ H) (hHS : H ≤ S) (hq' : 0 < q')
    (hq'1 : q' ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    inq (fun x => min x (w - H)) w k q' S < lot (fun x => min x (w - H)) w q H :=
  lt_of_le_of_lt (inq_anti_loss (chooser_min (w - H)) hq'.le hHS) (cautious_rule hk hH hq' hq'1 hq1 hq)

namespace Models

theorem margin_not_enough :
    (1 : ℝ) / (1 + 1) < post (1 / 2) (1 / 2) (1 / 10) ∧ retrialValue (1 / 2) (1 / 2) (1 / 10) 1 1 0 (1 / 4) < 0 := by
  unfold post retrialValue
  norm_num

theorem targeting_turns :
    0 < retrialValue (1 / 2) (1 / 2) (1 / 10) 1 1 0 0 ∧ retrialValue (1 / 2) (1 / 2) (1 / 10) 1 1 (9 / 10) 0 < 0 := by
  unfold retrialValue
  norm_num

theorem retrial_pays : 0 < retrialValue (1 / 2) (1 / 10) (1 / 100) 1 1 0 (1 / 10) := by
  unfold retrialValue
  norm_num

end Models

end Retrial

section Hearing

theorem hearing_every_chooser_iff {w v k eH eO L : ℝ} (hvk : k ≤ v) (hL : v - k ≤ L) (heH : 0 ≤ eH) (heH1 : eH ≤ 1)
    (heO : 0 ≤ eO) (heO1 : eO ≤ 1) :
    (∀ φ, Chooser φ → lot φ w eO L ≤ lot φ (w + (v - k)) eH L) ↔ eH * (L - (v - k)) ≤ eO * L := by
  have e : ∀ φ, inq φ (w + (v - k)) (v - k) eO L = lot φ w eO L := fun φ => by
    simp only [inq, lot]; ring_nf
  have := rule_unanimous_iff (w := w + (v - k)) (sub_nonneg.2 hvk) hL heH heH1 heO heO1
  simp only [e] at this
  exact this

theorem online_every_chooser_iff {w v k eH eO L : ℝ} (hvk : v ≤ k) (hL : k - v ≤ L) (heH : 0 ≤ eH) (heH1 : eH ≤ 1)
    (heO : 0 ≤ eO) (heO1 : eO ≤ 1) :
    (∀ φ, Chooser φ → lot φ (w + (v - k)) eH L ≤ lot φ w eO L) ↔ eO * (L - (k - v)) ≤ eH * L := by
  have e : ∀ φ, inq φ w (k - v) eH L = lot φ (w + (v - k)) eH L := fun φ => by
    simp only [inq, lot]; ring_nf
  have := rule_unanimous_iff (w := w) (sub_nonneg.2 hvk) hL heO heO1 heH heH1
  simp only [e] at this
  exact this

theorem hearing_costly_every_chooser_iff {w v k eH eO L : ℝ} (hvk : v < k) (hL : 0 < L) (heH : 0 ≤ eH)
    (heH1 : eH ≤ 1) (heO : 0 ≤ eO) (heO1 : eO ≤ 1) :
    (∀ φ, Chooser φ → lot φ w eO L ≤ lot φ (w + (v - k)) eH L) ↔ eH = 0 ∧ k - v ≤ eO * L := by
  have e : ∀ φ, inq φ w (k - v) eH L = lot φ (w + (v - k)) eH L := fun φ => by
    simp only [inq, lot]; ring_nf
  have := inquiry_unanimous_iff (w := w) (sub_pos.2 hvk) hL heO heO1 heH heH1
  simp only [e] at this
  exact this

theorem hearing_util_iff {w v k eH eO L : ℝ} :
    lot id w eO L ≤ lot id (w + (v - k)) eH L ↔ (eH - eO) * L ≤ v - k := by
  simp only [lot, id]
  constructor <;> intro h <;> nlinarith

theorem fewer_errors_step1 {eH eO L : ℝ} (heH : 0 ≤ eH) (heH1 : eH ≤ 1) (heO : 0 ≤ eO) (heO1 : eO ≤ 1) (hL : 0 < L)
    (hlt : eO ≤ eH) : ∀ φ, Chooser φ → lot φ 0 eH L ≤ lot φ 0 eO L :=
  (two_lotteries_iff heO heO1 heH heH1 hL.le hL.le).2 (Or.inr ⟨le_rfl, mul_le_mul_of_nonneg_right hlt hL.le⟩)

end Hearing

section Abroad

theorem fewer_errors_cheaper {w k₁ k₂ e₁ e₂ L : ℝ} (hk : k₁ ≤ k₂) (he : e₁ ≤ e₂) (he₁ : 0 ≤ e₁) (he₂1 : e₂ ≤ 1)
    (hL : 0 ≤ L) {φ : ℝ → ℝ} (hφ : Chooser φ) : lot φ (w - k₂) e₂ L ≤ lot φ (w - k₁) e₁ L := by
  have h1 := hφ.1 (by linarith : w - k₂ - L ≤ w - k₁ - L)
  have h2 := hφ.1 (by linarith : w - k₂ ≤ w - k₁)
  have h3 := hφ.1 (by linarith : w - k₁ - L ≤ w - k₁)
  simp only [lot]
  nlinarith

theorem command_errs_more {e₀ β : ℝ} (he : e₀ < 1) (hβ : 0 < β) : e₀ < e₀ + β * (1 - e₀) := by
  nlinarith

end Abroad

section Appeal

theorem own_costs_respondent_loses {wF kR : ℝ} (hk : 0 < kR) : wF - kR < wF := by linarith

theorem respondent_costs_covered (wF kR : ℝ) : wF - kR + kR = wF := by ring

def Appeals (p G kA charge : ℝ) : Prop := kA + charge ≤ p * G

theorem abuse_charge_no_chill {p G kA F : ℝ} (abuse : Prop) [Decidable abuse] (hna : ¬ abuse) :
    Appeals p G kA (if abuse then F else 0) ↔ Appeals p G kA 0 := by
  simp [hna]

theorem abuse_charge_deters {G kA F : ℝ} (hkA : 0 ≤ kA) (hF : 0 < F) : ¬ Appeals 0 G kA F := by
  unfold Appeals
  intro h
  simp only [zero_mul] at h
  linarith

theorem loser_pays_chills {p G kA kR : ℝ} (h0 : kA ≤ p * G) (h1 : p * G < kA + (1 - p) * kR) :
    Appeals p G kA 0 ∧ ¬ Appeals p G kA ((1 - p) * kR) := by
  unfold Appeals
  exact ⟨by linarith, by linarith⟩

theorem interest_needed {x r : ℝ} {T : ℕ} (hx : 0 < x) (hr : 0 < r) (hT : 1 ≤ T) : x < x * (1 + r) ^ T := by
  have : 1 < (1 + r) ^ T := one_lt_pow₀ (by linarith) (by omega)
  nlinarith

end Appeal

end Lex.ProcedureError
