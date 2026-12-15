import Lex.Clauses.Courts_1
import Lex.Policing
import Lex.Profession

open Finset

namespace Lex
namespace Clauses
namespace Courts

variable {W : World} {C : Contract W}

section K21

variable {l l' : C.Law}

def K21_3_expose (p d d' κ κ' β : ℝ) : Prop := (κ' - κ) * β < p * (d' - d)

theorem K21_3_expose_iff (p d d' κ κ' β : ℝ) :
    K21_3_expose p d d' κ κ' β ↔ p * (1 - d') + κ' * β < p * (1 - d) + κ * β :=
  (CourtsGaps.votes_lower_iff p d d' κ κ' β).symm

def K21_3_before (cost fall stake : ℝ) : Prop := cost < fall * stake

def K21_3 (cost fall stake : ℝ) : Prop := cost ≤ fall * stake

theorem K21_3_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p d d' κ κ' β : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (p * (1 - d) + κ * β) * case b ∧
      Lex.Courts.mass C R.wrong' b = (p * (1 - d') + κ' * β) * case b)
    (hx : K21_3_expose p d d' κ κ' β) (hs : 0 < R.stake case) :
    K21_3 R.burden (p * (d' - d) - (κ' - κ) * β) (R.stake case) ↔ C.Superior l' l := by
  have hg := CourtsGaps.votes_gap p d d' κ κ' β
  have hf : 0 < p * (d' - d) - (κ' - κ) * β := by unfold K21_3_expose at hx; linarith
  exact reform_iff R hp hc h (by linarith) (by rw [hg]) (mul_pos hf hs)

theorem K21_3_before_gap (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p d d' κ κ' β : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (p * (1 - d) + κ * β) * case b ∧
      Lex.Courts.mass C R.wrong' b = (p * (1 - d') + κ' * β) * case b)
    (hx : K21_3_expose p d d' κ κ' β) (hs : 0 < R.stake case) :
    (K21_3_before R.burden (p * (d' - d) - (κ' - κ) * β) (R.stake case) ↔ C.Superior l' l) ↔
      R.burden ≠ (p * (d' - d) - (κ' - κ) * β) * R.stake case :=
  reform_lt_gap (K21_3_iff R hp hc h hx hs)

end K21

section K23

def K23_1 (eG eS κG κS β r : ℝ) : Prop := (κS * (1 - r) - κG) * β < eG - eS

theorem K23_1_iff (eG eS κG κS β r : ℝ) :
    K23_1 eG eS κG κS β r ↔ eS + κS * β * (1 - r) < eG + κG * β :=
  Adjudication.special_lowers_iff.symm

end K23

section K24

variable {l l' : C.Law}

def K24_1 (cost eu ec stake : ℝ) : Prop := cost ≤ (eu - ec) * stake

theorem K24_1_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {eu ec : ℝ} (hle : ec ≤ eu)
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = eu * case b ∧ Lex.Courts.mass C R.wrong' b = ec * case b)
    (hpos : 0 < (eu - ec) * R.stake case) :
    K24_1 R.burden eu ec (R.stake case) ↔ C.Superior l' l :=
  reform_iff R hp hc h hle rfl hpos

end K24

section K25

def K25_1 (φ : ℝ → ℝ) (χA χV wA wV c h π : ℝ) : Prop := DueProcess.measureThr φ χA χV wA wV c h < π

theorem K25_1_iff (φ : ℝ → ℝ) {χA χV wA wV c h π : ℝ} (hV : 0 < χV * (φ wV - φ (wV - h))) :
    K25_1 φ χA χV wA wV c h π ↔
      0 < CourtsGaps.measureGain π (χV * (φ wV - φ (wV - h))) (χA * (φ wA - φ (wA - c)))
        (χA * (φ wA - φ (wA - c))) :=
  (CourtsGaps.measure_pays_iff φ hV).symm

def K25_3 (χA χV c h t : ℝ) : Prop := t = χA * c / (χV * h)

theorem K25_3_iff (χA χV wA wV c h t : ℝ) : K25_3 χA χV c h t ↔ t = DueProcess.measureThr id χA χV wA wV c h := by
  rw [DueProcess.measureThr_id, K25_3]

end K25

section K27

def K27_2 (h π c : ℝ) : Prop := c < h * π

theorem K27_2_iff {n π h c : ℝ} (hn : 0 < n) : K27_2 h π c ↔ 0 < Policing.searchAllNet n π h c := by
  rw [Policing.searchAll_pays_iff hn, K27_2, mul_comm]

end K27

section K30

def K30_2 (g q f : ℝ) : Prop := IsLeast {f' : ℝ | 0 ≤ f' ∧ g ≤ q * (1 + f')} f

theorem K30_2_iff {g q f D : ℝ} (hD : 0 < D) :
    K30_2 g q f ↔ IsLeast {f' : ℝ | 0 ≤ f' ∧
      ∀ d, 0 ≤ d → d ≤ D → Corporations.divert g q f' d ≤ Corporations.divert g q f' 0} f := by
  have e : {f' : ℝ | 0 ≤ f' ∧ g ≤ q * (1 + f')} = {f' : ℝ | 0 ≤ f' ∧
      ∀ d, 0 ≤ d → d ≤ D → Corporations.divert g q f' d ≤ Corporations.divert g q f' 0} :=
    Set.ext fun f' => and_congr_right fun _ => (Profession.loyalty_deterred_iff hD).symm
  rw [K30_2, e]

end K30

end Courts
end Clauses
end Lex
