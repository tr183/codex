import Lex.Clauses.Qual.FeaturesCourts
import Lex.Profession
import Lex.Administration

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Courts

variable {W : World} {C : Contract W}

def K30_1 (g q f D : ℝ) : Prop :=
  ∀ d, 0 ≤ d → d ≤ D → Corporations.divert g q f d ≤ Corporations.divert g q f 0

theorem K30_1_iff {g q f D : ℝ} (hD : 0 < D) : K30_1 g q f D ↔ g ≤ q * (1 + f) :=
  Profession.loyalty_deterred_iff hD

section K31

def K31_1 (lI lC : C.Law) : Prop := C.Superior lC lI ∧ (lC ∈ C.feasible → ¬ C.Justified lI)

theorem K31_1_imp {a x y : W.Being} {lI lC : C.Law} {t : C.State → ℝ} (h : Obligations.BothSides C a a x y lI lC t)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (ha : W.actor a) : K31_1 lI lC :=
  ⟨Profession.one_counsel_superior h hxy hch ha, fun hf => Profession.one_counsel_not_justified h hxy hch ha hf⟩

def K31_3 (lI lC : C.Law) : Prop := C.Superior lC lI

theorem K31_3_imp {a₁ a₂ x y : W.Being} {lI lC : C.Law} {t : C.State → ℝ}
    (h : Obligations.BothSides C a₁ a₂ x y lI lC t) (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hL : Corporations.LineageControl C) (K : Control C) (hown : ∀ s b, C.bad s b ↔ C.bad s (K.owner (.inl b)))
    (hS : K.Same a₁ a₂) (ha : W.actor a₁) : K31_3 lI lC :=
  Profession.firm_conflict_superior h hxy hch hL K hown hS ha

end K31

section K32

def K32_1 (a k e : ℝ) : Prop :=
  Profession.evidence false a k e = Profession.evidence true a k e ∧
    Profession.advice false a k ≤ Profession.advice true a k

theorem K32_1_imp {a k e : ℝ} (hk : a < k) (ha : 0 ≤ a) : K32_1 a k e :=
  Profession.nothing_lost_from_unwilling hk ha

def K32_2 (lA lE : C.Law) : Prop := C.Superior lE lA ∧ (lE ∈ C.feasible → ¬ C.Justified lA)

theorem K32_2_imp {c v : W.Being} {lA lE : C.Law} (h : Profession.FutureHarm C c v lA lE) : K32_2 lA lE :=
  ⟨h.superior, fun hf => h.not_justified hf⟩

def K32_2duty (k q S : ℝ) : Prop := -(q * S) ≤ -k

theorem K32_2duty_iff {k q S : ℝ} : K32_2duty k q S ↔ k ≤ q * S := Profession.duty_discloses_iff

theorem K32_2_permission {l : C.Law} {s : C.State} {k : W.Being} (hk : W.actor k) (hs : C.selfish s k)
    {disclose silent : C.Action} (hlt : C.payoffIf l s k disclose < C.payoffIf l s k silent) :
    C.act l s k ≠ disclose :=
  Profession.selfish_counsel_silent hk hs hlt

end K32

section K33

def K33_1 (lN lK : C.Law) : Prop := C.Superior lK lN ∧ (lK ∈ C.feasible → ¬ C.Justified lN)

theorem K33_1_imp {F : Windfalls C} {opp cl : W.Being} {lN lK : C.Law} {t : C.State → ℝ}
    (h : Obligations.MistakenPayment C F opp cl lN lK t) : K33_1 lN lK :=
  ⟨Profession.candour_superior h, fun hf => Profession.candour_not_justified h hf⟩

end K33

def K34 (sH sL h : ℝ) : Prop := sL - max sH 0 < h

theorem K34_iff (sH sL h : ℝ) : K34 sH sL h ↔ sL - h < max sH 0 :=
  Administration.licensing_better_iff_harm.symm

section K35

def K35_1 (lR : C.Law) : Prop := ¬ C.Justified lR

theorem K35_1_imp {lR lC : C.Law} (h : Administration.Informed C lR lC) (hf : lC ∈ C.feasible) : K35_1 lR :=
  Profession.reserve_not_justified h hf

def K35_3 (lB : C.Law) : Prop := ¬ C.Justified lB

theorem K35_3_imp {cl : W.Being} {lB lO : C.Law} (h : Profession.OwnerLiability C cl lB lO) (hf : lO ∈ C.feasible) :
    K35_3 lB :=
  h.ban_not_justified hf

def K35_4 (a b c : ℝ) : Prop :=
  (∀ q, (a - b * q - c) * q ≤ (a - b * ((a - c) / (2 * b)) - c) * ((a - c) / (2 * b))) ∧
    (a - c) / (2 * b) < (a - c) / b ∧ 0 < (a - c) ^ 2 / (8 * b)

theorem K35_4_imp {a b c : ℝ} (hb : 0 < b) (hac : c < a) : K35_4 a b c :=
  Administration.board_restricts hb hac

end K35

end Courts
end Qual
end Clauses
end Lex
