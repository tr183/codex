import Lex.Clauses.Qual.FeaturesCourts
import Lex.Litigation
import Lex.Contracts
import Lex.Insolvency
import Lex.Remedies

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Courts

variable {W : World} {C : Contract W}

section K66

def K66_1 (g h : ℝ) : Prop := ∃ ρ, h ≤ ρ ∧ ρ ≤ g

theorem K66_1_iff (g h : ℝ) : K66_1 g h ↔ h ≤ g := Litigation.arbitration_agreed_iff g h

def K66_2 (lA : C.Law) : Prop := ¬ C.Justified lA

theorem K66_2_imp {x y : W.Being} {g h : ℝ} {lA lT : C.Law}
    (hT : Contracts.ExploitativeTerm C x y g h lA lT) (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g)
    (hgh : g < h) (hx : W.actor x) (hf : lT ∈ C.feasible) : K66_2 lA :=
  Litigation.unread_clause_not_justified hT hxy hch hg hgh hx hf

def K66_3 (lR : C.Law) : Prop := ¬ C.Justified lR

theorem K66_3_imp {y : W.Being} {L : ℝ} {err : C.State → Prop} [DecidablePred err]
    {lR lL : C.Law} (h : Contract.WrongedOnly C y L err lR lL) (hL : 0 < L) (he : ∃ s, err s)
    (hf : lL ∈ C.feasible) : K66_3 lR :=
  Litigation.repeatPlayer_not_justified h hL he hf

def K66_5 (qp qd x cp cd S : ℝ) : Prop := 0 ≤ S - (qp * x - cp) ∧ 0 ≤ (qd * x + cd) - S

theorem K66_5_iff (qp qd x cp cd S : ℝ) : K66_5 qp qd x cp cd S ↔ qp * x - cp ≤ S ∧ S ≤ qd * x + cd :=
  ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => Litigation.mediated_in_range h.1 h.2⟩

end K66

section K67

def K67_1 (lN lD : C.Law) : Prop := C.Superior lD lN

theorem K67_1_imp {D : Finset W.Being} {lN lD : C.Law} {t : W.Being → ℝ} {b₀ : W.Being} {s₀ : C.State}
    (h : Contract.Cut C D lN lD t) (hb₀ : b₀ ∈ D) (hs₀ : C.welfare lN s₀ b₀ < t b₀) : K67_1 lN lD :=
  Insolvency.exemption_superior h hb₀ hs₀

def K67_2 (lR : C.Law) : Prop := ¬ C.Justified lR

theorem K67_2_imp {G : Finset W.Being} {lR lS : C.Law} {m : C.State → ℝ} {w0 : ℝ}
    (h : Insolvency.Race C G lR lS m w0) (hrace : ∃ s, ∃ b ∈ G, C.welfare lR s b < m s)
    (hf : lS ∈ C.feasible) : K67_2 lR :=
  h.not_justified hrace hf

end K67

section K68

def K68_2 (p Hd : ℝ) : Prop := Remedies.errDeny p 0 < Remedies.errGrant p Hd

theorem K68_2_iff (p Hd : ℝ) : K68_2 p Hd ↔ 0 < (1 - p) * Hd := by
  unfold K68_2 Remedies.errDeny Remedies.errGrant
  simp only [mul_zero]

def K68_3 (q D₁ D₂ e₁ e₂ H : ℝ) : Prop := Remedies.measureCost q D₁ e₁ H ≤ Remedies.measureCost q D₂ e₂ H

theorem K68_3_imp {q D₁ D₂ e₁ e₂ H : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hH : 0 ≤ H) (hD : D₁ ≤ D₂)
    (he : e₂ ≤ e₁) : K68_3 q D₁ D₂ e₁ e₂ H :=
  Remedies.lighter_dominates hq0 hq1 hH hD he

def K68_4 (p Hp Hd : ℝ) : Prop := Remedies.errGrant p Hd < Remedies.errDeny p Hp

theorem K68_4_iff {p Hp Hd : ℝ} (hs : 0 < Hp + Hd) : K68_4 p Hp Hd ↔ Hd / (Hp + Hd) < p :=
  Remedies.lp_threshold_iff hs

end K68

section K69

def K69_1 (p Hp Hd c L : ℝ) : Prop := Remedies.privateNet p Hp c L = Remedies.socialNet p Hp Hd c

theorem K69_1_iff {p Hp Hd c L : ℝ} (hp : p < 1) : K69_1 p Hp Hd c L ↔ L = Hd := by
  constructor
  · intro h
    unfold K69_1 Remedies.privateNet Remedies.socialNet at h
    have h0 : (1 - p) * (L - Hd) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 (by linarith)
    · linarith
  · rintro rfl; exact Remedies.full_liability_aligns p Hp L c

def K69_1v (l' : C.Law) : Prop := ¬ C.Justified l'

theorem K69_1v_imp {l l' : C.Law} (hp : Remedies.Burdens C l l') (hl : l ∈ C.feasible) : K69_1v l' :=
  Remedies.Burdens.not_justified hp hl

end K69

end Courts
end Qual
end Clauses
end Lex
