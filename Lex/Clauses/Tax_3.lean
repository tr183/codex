import Lex.Clauses.Tax_2
import Lex.Clauses.Tax
import Lex.TaxSchedules
import Lex.BequestJoint
import Lex.BequestFinite

open Finset

namespace Lex
namespace Clauses
namespace Tax

section X7

def X7_1 (τ : ℝ) : Prop := τ = 0

theorem X7_1_iff (a w r τ : ℝ) (hr : 0 < 1 + r) (hr0 : r ≠ 0) :
    X7_1 τ ↔
      Lex.Tax.Uq a (a - (1 + r)) ((1 + r) * ((w - (w - (a - (1 + r * (1 - τ)))) * r * τ / (1 + r)) - (a - (1 + r)))) -
        Lex.Tax.Uq a (a - (1 + r * (1 - τ))) ((w - (a - (1 + r * (1 - τ)))) * (1 + r * (1 - τ))) = 0 := by
  rw [Lex.Tax.saving_tax_loss a w r τ hr]
  unfold X7_1
  constructor
  · intro h; rw [h]; ring
  · intro h
    have : (r * τ) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hr0
    · exact h1

end X7

section X17

def X17_1a (r α : ℝ) : Prop := α = r

theorem X17_1a_iff {r τ I R α : ℝ} (hr : 0 < 1 + r) (hτ : τ ≠ 0) (hI : I ≠ 0) :
    X17_1a r α ↔ -I + (R - τ * (R - (1 + α) * I)) / (1 + r) = (1 - τ) * TaxBases.npv r I R := by
  rw [← TaxBases.ace_eq_cashflow (τ := τ) (I := I) (R := R) hr.ne']
  unfold X17_1a
  constructor
  · intro h; rw [h]
  · intro h
    have h1 : (R - τ * (R - (1 + α) * I)) / (1 + r) = (R - τ * (R - (1 + r) * I)) / (1 + r) := by linarith
    have h2 := (div_left_inj' hr.ne').1 h1
    have : τ * I * (α - r) = 0 := by linarith
    rcases mul_eq_zero.1 this with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 hτ
      · exact absurd h4 hI
    · linarith

end X17

section X8

def X8_2a_pt (β θ τ : ℝ) : Prop := τ = -1 / (θ * β)

theorem X8_2a_pt_iff {β θ τ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) : X8_2a_pt β θ τ ↔ Lex.Clauses.X8_2a β θ 1 τ :=
  Lex.Clauses.X8_2a_pt_fix_iff hβ hθ

theorem X8_2a_pt_one (β τ : ℝ) : X8_2a_pt β 1 τ ↔ τ = -1 / β := by unfold X8_2a_pt; rw [one_mul]

def X8_2b_before (Ab kb β τ : ℝ) : Prop := τ ≤ min 1 (Lex.Tax.tauMax Ab (β * kb))

def X8_2b (A0 k0 Ab kb β τ : ℝ) : Prop := τ ≤ min 1 (TaxSchedules.capWS 1 A0 k0 Ab kb β)

def X8_2b_fix (A0 k0 Ab kb β τ : ℝ) : Prop := τ ≤ min 1 (TaxSchedules.capWS 1 A0 k0 Ab kb β)

def X8_2b_derived (A0 k0 A1 k1 Ab kb β τ : ℝ) : Prop :=
  τ ≤ 1 ∧ ¬ ∃ τ', τ' ≤ 1 ∧
    BequestFinite.giverE 1 A0 k0 Ab kb β τ τ < BequestFinite.giverE 1 A0 k0 Ab kb β τ' τ' ∧
    BequestFinite.heirE 1 A1 k1 Ab kb β τ τ < BequestFinite.heirE 1 A1 k1 Ab kb β τ' τ'

theorem X8_2b_fix_iff {A0 k0 A1 k1 Ab kb β τ : ℝ} (hβ : 0 < β) (hk0 : 0 ≤ k0) (hD : 0 < 2 * kb - k0)
    (hkb : 0 < kb) (hA0 : A0 ≤ Ab) (hk0b : k0 ≤ kb) (hA1 : Ab ≤ A1) (hk1 : kb ≤ k1) :
    X8_2b_fix A0 k0 Ab kb β τ ↔ X8_2b_derived A0 k0 A1 k1 Ab kb β τ := by
  have hD' : 0 < 2 * kb - (2 - 1) * k0 := by linarith
  unfold X8_2b_fix X8_2b_derived
  rw [le_min_iff]
  constructor
  · rintro ⟨h1, hc⟩
    refine ⟨h1, ?_⟩
    rintro ⟨τ', hτ', hg, hh⟩
    have hne : τ' ≠ τ := by rintro rfl; exact lt_irrefl _ hg
    rcases TaxSchedules.undominatedWS (A1 := A1) (k1 := k1) one_pos le_rfl hβ hD' hkb hA1 hk1 hc hτ' hne with
      h | h
    · exact lt_asymm hg h
    · exact lt_asymm hh h
  · rintro ⟨h1, hn⟩
    refine ⟨h1, ?_⟩
    by_contra hc
    have hlt : TaxSchedules.capWS 1 A0 k0 Ab kb β < τ := lt_of_not_ge hc
    have g0 := (TaxSchedules.whole_above_capWS (A := A0) (k := k0) one_pos le_rfl hβ hk0 hD' le_rfl le_rfl
      hlt h1).2
    have g1 := (TaxSchedules.whole_above_capWS (A := A1) (k := k1) one_pos le_rfl hβ hk0 hD'
      (hA0.trans hA1) (hk0b.trans hk1) hlt h1).1
    have hcap1 : TaxSchedules.capWS 1 A0 k0 Ab kb β ≤ 1 := hlt.le.trans h1
    exact hn ⟨_, hcap1, g0, g1⟩

theorem X8_2b_iff {A0 k0 A1 k1 Ab kb β τ : ℝ} (hβ : 0 < β) (hk0 : 0 ≤ k0) (hD : 0 < 2 * kb - k0)
    (hkb : 0 < kb) (hA0 : A0 ≤ Ab) (hk0b : k0 ≤ kb) (hA1 : Ab ≤ A1) (hk1 : kb ≤ k1) :
    X8_2b A0 k0 Ab kb β τ ↔ X8_2b_derived A0 k0 A1 k1 Ab kb β τ :=
  X8_2b_fix_iff hβ hk0 hD hkb hA0 hk0b hA1 hk1

theorem X8_2b_gap (A0 k0 Ab kb β : ℝ) :
    (∀ τ, X8_2b_before Ab kb β τ ↔ X8_2b_fix A0 k0 Ab kb β τ) ↔
      min 1 (Lex.Tax.tauMax Ab (β * kb)) = min 1 (TaxSchedules.capWS 1 A0 k0 Ab kb β) := by
  unfold X8_2b_before X8_2b_fix
  constructor
  · intro h
    exact le_antisymm ((h _).1 le_rfl) ((h _).2 le_rfl)
  · intro h τ; rw [h]

theorem X8_2b_agree {Ab kb β : ℝ} (hβ : 0 < β) (hkb : 0 < kb) :
    TaxSchedules.capWS 1 0 0 Ab kb β = Lex.Tax.tauMax Ab (β * kb) := by
  rw [TaxSchedules.capWS_zero]
  unfold Lex.Tax.tauMax
  have : β * kb ≠ 0 := (mul_pos hβ hkb).ne'
  field_simp

theorem X8_2b_strict {A0 k0 Ab kb β : ℝ} (hβ : 0 < β) (hkb : 0 < kb) (hA : 0 ≤ A0) (hk : 0 ≤ k0)
    (hpos : 0 < A0 ∨ 0 < k0) (hD : 0 < 2 * kb - k0) (hcap : Lex.Tax.tauMax Ab (β * kb) < 1) :
    TaxSchedules.capWS 1 A0 k0 Ab kb β < Lex.Tax.tauMax Ab (β * kb) := by
  have e : Lex.Tax.tauMax Ab (β * kb) = (Ab + β * kb) / (2 * 1 * β * kb) := by
    unfold Lex.Tax.tauMax; congr 1; ring
  rw [e] at hcap ⊢
  exact TaxSchedules.capWS_lt_cap one_pos le_rfl hβ hkb hA hk hpos (by linarith) hcap

def X8_3 (kmin kb τ : ℝ) : Prop := τ ≤ BequestJoint.tauU kmin kb

theorem X8_3_iff {A0 A1 k0 k1 Ab kb β σ τ : ℝ} (hβ : 0 < β) (hk0 : 0 ≤ k0) (hD : 0 < 2 * kb - k0)
    (hkb : 0 < kb) (hk0b : k0 ≤ kb) (hk1 : kb ≤ k1) (hτ1 : τ ≤ 1) :
    X8_3 k0 kb τ ↔ ¬ ∃ τ', τ' ≤ 1 ∧
      BequestJoint.giverW A0 k0 Ab kb β σ τ < BequestJoint.giverW A0 k0 Ab kb β σ τ' ∧
      BequestJoint.heirW A1 k1 Ab kb β σ τ < BequestJoint.heirW A1 k1 Ab kb β σ τ' := by
  unfold X8_3
  constructor
  · rintro hc ⟨τ', hτ', hg, hh⟩
    have hne : τ' ≠ τ := by rintro rfl; exact lt_irrefl _ hg
    rcases BequestJoint.undominated (A0 := A0) (A1 := A1) (σ := σ) hβ hk0 hD hkb hk1 hc hτ' hne with h | h
    · exact lt_asymm hg h
    · exact lt_asymm hh h
  · intro hn
    by_contra hc
    have hlt : BequestJoint.tauU k0 kb < τ := lt_of_not_ge hc
    have g0 := (BequestJoint.above_tauU (A := A0) (Ab := Ab) (σ := σ) hβ hk0 le_rfl hD hlt hτ1).2
    have g1 := (BequestJoint.above_tauU (A := A1) (Ab := Ab) (σ := σ) hβ hk0 (hk0b.trans hk1) hD hlt hτ1).1
    exact hn ⟨_, hlt.le.trans hτ1, g0, g1⟩

def X8_2d_US (θ kmin kb τ : ℝ) : Prop := τ ≤ min 1 (BequestFinite.tauUS θ kmin kb)

theorem X8_2d_US_iff {θ A0 A1 k0 k1 Ab kb β σ τ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hk0 : 0 ≤ k0)
    (hD : 0 < 2 * kb - (2 - θ) * k0) (hkb : 0 < kb) (hk0b : k0 ≤ kb) (hk1 : kb ≤ k1) :
    X8_2d_US θ k0 kb τ ↔ τ ≤ 1 ∧ ¬ ∃ τ', τ' ≤ 1 ∧
      BequestFinite.giverE θ A0 k0 Ab kb β σ τ < BequestFinite.giverE θ A0 k0 Ab kb β σ τ' ∧
      BequestFinite.heirE θ A1 k1 Ab kb β σ τ < BequestFinite.heirE θ A1 k1 Ab kb β σ τ' := by
  unfold X8_2d_US
  rw [le_min_iff]
  constructor
  · rintro ⟨h1, hc⟩
    refine ⟨h1, ?_⟩
    rintro ⟨τ', hτ', hg, hh⟩
    have hne : τ' ≠ τ := by rintro rfl; exact lt_irrefl _ hg
    rcases BequestFinite.undominatedS (A0 := A0) (A1 := A1) (σ := σ) hθ hβ hk0 hD hkb hk1 hc hτ' hne with h | h
    · exact lt_asymm hg h
    · exact lt_asymm hh h
  · rintro ⟨h1, hn⟩
    refine ⟨h1, ?_⟩
    by_contra hc
    have hlt : BequestFinite.tauUS θ k0 kb < τ := lt_of_not_ge hc
    have g0 := (BequestFinite.above_tauUS (A := A0) (Ab := Ab) (σ := σ) hθ hθ1 hβ hk0 le_rfl hD hlt h1).2
    have g1 := (BequestFinite.above_tauUS (A := A1) (Ab := Ab) (σ := σ) hθ hθ1 hβ hk0 (hk0b.trans hk1) hD hlt
      h1).1
    exact hn ⟨_, hlt.le.trans h1, g0, g1⟩

def X8_2d_WS (θ A0 k0 Ab kb β τ : ℝ) : Prop := τ ≤ min 1 (TaxSchedules.capWS θ A0 k0 Ab kb β)

theorem X8_2d_WS_iff {θ A0 k0 A1 k1 Ab kb β τ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hk0 : 0 ≤ k0)
    (hD : 0 < 2 * kb - (2 - θ) * k0) (hkb : 0 < kb) (hA0 : A0 ≤ Ab) (hk0b : k0 ≤ kb) (hA1 : Ab ≤ A1)
    (hk1 : kb ≤ k1) :
    X8_2d_WS θ A0 k0 Ab kb β τ ↔ τ ≤ 1 ∧ ¬ ∃ τ', τ' ≤ 1 ∧
      BequestFinite.giverE θ A0 k0 Ab kb β τ τ < BequestFinite.giverE θ A0 k0 Ab kb β τ' τ' ∧
      BequestFinite.heirE θ A1 k1 Ab kb β τ τ < BequestFinite.heirE θ A1 k1 Ab kb β τ' τ' := by
  unfold X8_2d_WS
  rw [le_min_iff]
  constructor
  · rintro ⟨h1, hc⟩
    refine ⟨h1, ?_⟩
    rintro ⟨τ', hτ', hg, hh⟩
    have hne : τ' ≠ τ := by rintro rfl; exact lt_irrefl _ hg
    rcases TaxSchedules.undominatedWS (A1 := A1) (k1 := k1) hθ hθ1 hβ hD hkb hA1 hk1 hc hτ' hne with h | h
    · exact lt_asymm hg h
    · exact lt_asymm hh h
  · rintro ⟨h1, hn⟩
    refine ⟨h1, ?_⟩
    by_contra hc
    have hlt : TaxSchedules.capWS θ A0 k0 Ab kb β < τ := lt_of_not_ge hc
    have g0 := (TaxSchedules.whole_above_capWS (A := A0) (k := k0) hθ hθ1 hβ hk0 hD le_rfl le_rfl hlt h1).2
    have g1 := (TaxSchedules.whole_above_capWS (A := A1) (k := k1) hθ hθ1 hβ hk0 hD (hA0.trans hA1)
      (hk0b.trans hk1) hlt h1).1
    exact hn ⟨_, hlt.le.trans h1, g0, g1⟩

def X8_5 (T : ℝ → ℝ) (Gc : ℕ → ℝ) (tax : ℕ → ℝ) : Prop := ∀ k, tax k = T (Gc (k + 1)) - T (Gc k)

theorem X8_5_iff (T : ℝ → ℝ) (Gc : ℕ → ℝ) (tax : ℕ → ℝ) :
    X8_5 T Gc tax ↔ ∀ n, ∑ k ∈ Finset.range n, tax k = T (Gc n) - T (Gc 0) := by
  constructor
  · intro h n
    rw [Finset.sum_congr rfl fun k _ => h k]
    exact TaxBases.cumulation T Gc n
  · intro h k
    have h1 := h (k + 1)
    rw [Finset.sum_range_succ, h k] at h1
    linarith

def X8_8 (τ τg : ℝ) : Prop := τg = τ

theorem X8_8_iff {τ τg : ℝ} (hτ : τ ≠ 1) (X : ℝ) (hX : X ≠ 0) :
    X8_8 τ τg ↔ (1 - τ) * (1 - τg) * X = (1 - τ) * (1 - τ) * X := by
  rw [mul_left_inj' hX]
  exact (TaxBases.gst_equal hτ).symm

end X8

end Tax
end Clauses
end Lex
