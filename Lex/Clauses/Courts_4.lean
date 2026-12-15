import Lex.Clauses.Courts_3
import Lex.Remedies
import Lex.Space
import Lex.Leftovers

open Finset Filter

namespace Lex
namespace Clauses
namespace Courts

variable {W : World} {C : Contract W}

section K66

variable {l l' : C.Law}

def K66_4_corr (p r e' : ℝ) : Prop := (1 - p) * e' < p * r

theorem K66_4_corr_iff (p r e' : ℝ) :
    K66_4_corr p r e' ↔ Lex.Courts.errAfter p r e' 1 < Lex.Courts.errAfter p r e' 0 := by
  have := CourtsGaps.arbitral_gap p r e'
  unfold K66_4_corr
  constructor <;> intro h <;> linarith

def K66_4_before (cost fall stake : ℝ) : Prop := cost < fall * stake

def K66_4 (cost fall stake : ℝ) : Prop := cost ≤ fall * stake

theorem K66_4_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p r e' : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = Lex.Courts.errAfter p r e' 0 * case b ∧
      Lex.Courts.mass C R.wrong' b = Lex.Courts.errAfter p r e' 1 * case b)
    (hx : K66_4_corr p r e') (hs : 0 < R.stake case) :
    K66_4 R.burden (p * r - (1 - p) * e') (R.stake case) ↔ C.Superior l' l := by
  have hg := CourtsGaps.arbitral_gap p r e'
  have hf : 0 < p * r - (1 - p) * e' := by unfold K66_4_corr at hx; linarith
  exact reform_iff R hp hc h (by linarith) (by rw [hg]) (mul_pos hf hs)

theorem K66_4_before_gap (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p r e' : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = Lex.Courts.errAfter p r e' 0 * case b ∧
      Lex.Courts.mass C R.wrong' b = Lex.Courts.errAfter p r e' 1 * case b)
    (hx : K66_4_corr p r e') (hs : 0 < R.stake case) :
    (K66_4_before R.burden (p * r - (1 - p) * e') (R.stake case) ↔ C.Superior l' l) ↔
      R.burden ≠ (p * r - (1 - p) * e') * R.stake case :=
  reform_lt_gap (K66_4_iff R hp hc h hx hs)

end K66

section K68

def K68_1 (p Hp Hd : ℝ) : Prop := (1 - p) * Hd < p * Hp

theorem K68_1_iff (p Hp Hd : ℝ) : K68_1 p Hp Hd ↔ Remedies.errGrant p Hd < Remedies.errDeny p Hp := Iff.rfl

theorem K68_1_threshold {p Hp Hd : ℝ} (hs : 0 < Hp + Hd) : K68_1 p Hp Hd ↔ Hd / (Hp + Hd) < p :=
  Remedies.lp_threshold_iff hs

def K70_1 (q D H : ℝ) : Prop := D / (D + H) < q

theorem K70_1_iff {q D H : ℝ} (hs : 0 < H + D) : K70_1 q D H ↔ Remedies.errGrant q D < Remedies.errDeny q H := by
  rw [Remedies.protection_threshold hs, K70_1, add_comm H D]

end K68

section K69

def K69_2 (p Hp Hd c : ℝ) : Prop := (Hd + c) / (Hp + Hd) ≤ p

theorem K69_2_iff {p Hp Hd c : ℝ} (h : 0 < Hp + Hd) : K69_2 p Hp Hd c ↔ 0 ≤ Remedies.socialNet p Hp Hd c :=
  (Leftovers.screen_iff h).symm

end K69

section K71

def K71_3_before (q g f : ℝ) : Prop := IsLeast {f' : ℝ | g < q * f'} f

def K71_3 (q g f : ℝ) : Prop := IsLeast {f' : ℝ | g ≤ q * f'} f

theorem K71_3_iff {q g f : ℝ} (hq : 0 < q) : K71_3 q g f ↔ f = g / q := by
  have hl : IsLeast {f' : ℝ | g ≤ q * f'} (g / q) := (Remedies.least_fine hq)
  constructor
  · intro h; exact h.unique hl
  · rintro rfl; exact hl

theorem K71_3_before_gap {q g : ℝ} (hq : 0 < q) : (∀ f, ¬ K71_3_before q g f) ∧ K71_3 q g (g / q) := by
  refine ⟨fun f ⟨hf, hleast⟩ => ?_, (K71_3_iff hq).2 rfl⟩
  have hf' : g < q * f := hf
  have hmid : g < q * ((f + g / q) / 2) := by
    have e : q * (g / q) = g := by field_simp
    nlinarith
  have hle : f ≤ (f + g / q) / 2 := hleast (show (f + g / q) / 2 ∈ {f' : ℝ | g < q * f'} from hmid)
  have hfq : g / q < f := by
    rw [div_lt_iff₀ hq]; linarith
  linarith [hle, hfq]

end K71

section K77

variable {l l' : C.Law}

def K77_1 (fall stake cost : ℝ) : Prop := cost ≤ fall * stake

theorem K77_1_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ e₁ : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = e₀ * case b ∧ Lex.Courts.mass C R.wrong' b = e₁ * case b)
    (he : e₁ ≤ e₀) (hpos : 0 < (e₀ - e₁) * R.stake case) :
    K77_1 (e₀ - e₁) (R.stake case) R.burden ↔ C.Superior l' l :=
  reform_iff R hp hc h he rfl hpos

end K77

section K83

def K83_3 (χL χW EH ED : ℝ) : Prop := χW * ED < χL * EH

theorem K83_3_iff {le ls : C.Law} {L Wn : W.Being} (hne : L ≠ Wn) {hw dw : C.State → ℝ}
    (hL : ∀ s, C.welfare le s L = C.welfare ls s L - hw s) (hW : ∀ s, C.welfare le s Wn = C.welfare ls s Wn + dw s)
    (hrest : ∀ s b, b ≠ L → b ≠ Wn → C.welfare le s b = C.welfare ls s b) :
    K83_3 (C.chance L) (C.chance Wn) (∑ s ∈ C.states, C.prob s * hw s) (∑ s ∈ C.states, C.prob s * dw s) ↔
      ∀ᶠ T in atTop, C.value T id le < C.value T id ls :=
  (Space.stay_util_iff hne hL hW hrest).symm

end K83

end Courts
end Clauses
end Lex
