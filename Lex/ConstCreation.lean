import Lex.Unverifiable

namespace Lex
namespace ConstCreation

open Unverifiable

def ccLicence (R : Standing) : Licence :=
  ⟨R.q * (R.ts * R.g), R.q * (1 + R.b) * R.c, R.avoid, R.adm, R.dread, True⟩

theorem sec_cc_iff (R : Standing) : (ccLicence R).SEC ↔ R.q * (R.ts * R.g - (1 + R.b) * R.c) ≤ R.avoid + R.adm := by
  simp only [Licence.SEC, Licence.gross, Licence.material, ccLicence]
  constructor <;> intro h <;> linarith

theorem cc_of_sec (R : Standing) (hsec : (ccLicence R).SEC) (hd : 0 ≤ R.dread) :
    R.q * (R.ts * R.g - (1 + R.b) * R.c) ≤ R.avoid + R.adm + R.dread := by
  have := (sec_cc_iff R).1 hsec
  linarith

theorem cc_ban_of_sec {W : World} {C : Contract W} {cap : W.Being → Prop} (hcap : ∀ b, cap b) (b₀ : W.Being)
    (R : Standing) {wV wC : C.State → W.Being → ℝ} {m : ℝ} (hV : ∀ b, HybridRisk.ex C wV b = m)
    (hC : ∀ b, HybridRisk.ex C wC b = m + R.net) (𝓛 : Set Licence) (hS : PremiseSEC 𝓛) (hL : ccLicence R ∈ 𝓛)
    (hd : 0 ≤ R.dread) : HybridRisk.PrefersH C cap wV wC :=
  (R.ban_iff hcap b₀ hV hC).2 (cc_of_sec R (hS _ hL trivial) hd)

theorem ccprime_sec (R : Standing) (hq : 0 ≤ R.q) (hts0 : 0 ≤ R.ts) (hts1 : R.ts ≤ 1) (hb : 0 ≤ R.b)
    (hc : 0 ≤ R.c) (hg : R.g ≤ R.c) (ha : 0 ≤ R.avoid) (hadm : 0 ≤ R.adm) : (ccLicence R).SEC := by
  rw [sec_cc_iff]
  have h1 : R.ts * R.g ≤ (1 + R.b) * R.c := by
    rcases le_total 0 R.g with hg0 | hg0
    · nlinarith
    · nlinarith
  nlinarith

theorem sec_cc_fails (R : Standing) (hq : 0 < R.q)
    (hbig : (R.avoid + R.adm) / R.q < R.ts * R.g - (1 + R.b) * R.c) : ¬ (ccLicence R).SEC := by
  rw [sec_cc_iff, not_le]
  rw [div_lt_iff₀ hq] at hbig
  linarith

theorem premiseSEC_refuted (R : Standing) (hq : 0 < R.q)
    (hbig : (R.avoid + R.adm) / R.q < R.ts * R.g - (1 + R.b) * R.c) (𝓛 : Set Licence) (hL : ccLicence R ∈ 𝓛) :
    ¬ PremiseSEC 𝓛 :=
  fun hS => sec_cc_fails R hq hbig (hS _ hL trivial)

def example1 : Standing := ⟨1, 1, 50, 1, 0, 6, 4, 0, 0⟩

theorem sec_cc_example : ¬ (ccLicence example1).SEC := by
  rw [sec_cc_iff]
  simp [example1]
  norm_num

theorem mandate_region {W : World} {C : Contract W} {cap : W.Being → Prop} (hcap : ∀ b, cap b) (b₀ : W.Being)
    (R : Standing) {wV wC : C.State → W.Being → ℝ} {m : ℝ} (hV : ∀ b, HybridRisk.ex C wV b = m)
    (hC : ∀ b, HybridRisk.ex C wC b = m + R.net)
    (hgt : R.avoid + R.adm + R.dread < R.q * (R.ts * R.g - (1 + R.b) * R.c)) :
    ¬ HybridRisk.PrefersH C cap wV wC := by
  rw [R.ban_iff hcap b₀ hV hC]
  linarith

theorem sec_cc_ratio (R : Standing) {ρ : ℝ} (hρ : R.avoid + R.adm = ρ * (R.q * (R.ts * R.g))) :
    (ccLicence R).SEC ↔ (1 - ρ) * (R.q * (R.ts * R.g)) ≤ R.q * ((1 + R.b) * R.c) := by
  rw [sec_cc_iff, hρ]
  constructor <;> intro h <;> nlinarith

theorem sec_cc_top (R : Standing) {ρ : ℝ} (hρ : R.avoid + R.adm = ρ * (R.q * (R.ts * R.g))) (h1 : 1 ≤ ρ)
    (hgain : 0 ≤ R.q * (R.ts * R.g)) (hloss : 0 ≤ R.q * ((1 + R.b) * R.c)) : (ccLicence R).SEC := by
  rw [sec_cc_ratio R hρ]
  nlinarith

theorem sec_cc_bottom (R : Standing) (hρ : R.avoid + R.adm = 1 / 10 * (R.q * (R.ts * R.g)))
    (hbig : R.q * ((1 + R.b) * R.c) < 9 / 10 * (R.q * (R.ts * R.g))) : ¬ (ccLicence R).SEC := by
  rw [sec_cc_ratio R hρ]
  intro h; linarith

end ConstCreation
end Lex
