import Lex.Clauses.Qual.Market_23
import Lex.EducationII
import Lex.Adjudication
import Lex.Regulation
import Lex.EqualityII

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

section Scholars

variable {W : World} {C : Contract W}

def M136_1 (l l' : C.Law) : Prop := C.Superior l' l ∧ Void l

theorem M136_1_iff {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b)
    (hlt : R.burden < β * (1 - e₀) * R.stake case) (hf : l' ∈ C.feasible) : M136_1 l l' ↔ True :=
  iff_true_intro ⟨EducationII.academicFreedom_superior R hp hc hβ he₀ h hlt,
    EducationII.dependent_not_justified R hp hc hβ he₀ h hlt hf⟩

def M136_3 (I : Institutions C) (t : ℝ) (lF : C.Law) : Prop := KeptAlone I t lF

theorem M136_3_iff {I : Institutions C} {t : ℝ} {lK lF : C.Law} {b : W.Being} {x : W.Liberty}
    (hJ : {l | C.Justified l} = {lK, lF}) (hx : ¬ C.free lK b x) (hlift : I.lift lK b x = lF)
    (hfeas : lF ∈ C.feasible) (hu : ∀ᶠ T in atTop, C.value T id lK ≤ C.value T id lF)
    (hF : WeighedFreedomStrict C I.competent I.lift lF) (hP : ¬ (VeiledProtects C lK ∧ ¬ VeiledProtects C lF)) :
    M136_3 I t lF ↔ True :=
  iff_true_intro (freedom_keeps_lift hJ hx hlift hfeas hu hF hP)

def M137_1 (e : ℕ → ℝ) (K : ℕ) : Prop :=
  ∃ T, 0 < T ∧ T ≤ K ∧ ∀ T', 0 < T' → Adjudication.termErr e T ≤ Adjudication.termErr e T'

theorem M137_1_iff {e : ℕ → ℝ} {K : ℕ} (hK : 0 < K) (h : ∀ k, K ≤ k → Adjudication.termErr e K < e k) :
    M137_1 e K ↔ True :=
  iff_true_intro (Adjudication.exists_best_term hK h)

def M137_2 (l l' : C.Law) : Prop := C.Superior l' l

theorem M137_2_iff {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b)
    (hlt : R.burden < β * (1 - e₀) * R.stake case) : M137_2 l l' ↔ True :=
  iff_true_intro (Adjudication.nonrenewable_superior R hp hc hβ he₀ h hlt)

end Scholars

section M138

variable {W : World} {C : Contract W}

def M138_1 (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) : Prop :=
  ¬ C.WeighedFreedomStrict compt lift l

theorem M138_1_iff {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law}
    {b : W.Being} {x : W.Liberty} {k : W.Being} {err : C.State → Prop} {v : ℝ} (D : Disapproval C)
    (hcur : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) (hc : Speech.HolderCost C l (lift l b x) b k err v)
    (hv : 0 < v) (hD : D.Only l (lift l b x) b) : M138_1 compt lift l ↔ True :=
  iff_true_intro (EducationII.viewpoint_not_weighedStrict D hcur hf hc hv hD)

def M138_2 (l l' : C.Law) : Prop := C.Superior l' l ∧ Void l

theorem M138_2_iff (D : Disapproval C) {l l' : C.Law} {k t : W.Being} (hf : l' ∈ C.feasible)
    (hc : Speech.InterestedCensor C l l' k t) (hD : D.Only l l' t) : M138_2 l l' ↔ True :=
  iff_true_intro ⟨EducationII.viewpoint_superior D hc hD, EducationII.viewpoint_not_justified D hf hc hD⟩

def M138_3 (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) : Prop :=
  ¬ Contract.ExAnteFreedom C compt lift l

theorem M138_3_iff {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law}
    {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b) (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c)
    (hgain : ∃ s, C.welfare l s b < C.welfare (lift l b x) s b) : M138_3 compt lift l ↔ True :=
  iff_true_intro (Education.compulsion_ends_with_capacity hb hx hf hothers hgain)

end M138

section M139

variable {W : World} {C : Contract W}

def M139_3 (l l' : C.Law) : Prop := C.Superior l' l

theorem M139_3_iff {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p β e : ℝ} (hp1 : p < 1) (hβ : 0 < β) (he1 : e < 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = Courts.finalErr (p + (1 - p) * β) e * case b ∧
      Courts.mass C R.wrong' b = Courts.finalErr p e * case b)
    (hlt : R.burden < (Courts.finalErr (p + (1 - p) * β) e - Courts.finalErr p e) * R.stake case) :
    M139_3 l l' ↔ True :=
  iff_true_intro (Regulation.separation_superior R hp hc hp1 hβ he1 h hlt)

def M139_3w (e₀ e₁ L h : ℝ) : Prop :=
  (e₀ - e₁) * L < h → ¬ Courts.mathewsLoss e₁ L h < Courts.mathewsLoss e₀ L 0

theorem M139_3w_iff (e₀ e₁ L h : ℝ) : M139_3w e₀ e₁ L h ↔ True :=
  iff_true_intro fun hgt hlt => absurd ((Courts.mathews_iff e₀ e₁ L h).1 hlt) (not_lt.2 hgt.le)

end M139

section M140

variable {W : World} {C : Contract W}

def M140_2 (α v c c₀ : ℝ) : Prop := ∀ m, m < c - α * v ∨ c₀ < m

theorem M140_2_iff {α v c c₀ : ℝ} (h : c₀ < c - α * v) : M140_2 α v c c₀ ↔ True :=
  iff_true_intro (EducationII.school_led_fails h)

def M140_2c (lT lB : C.Law) : Prop := C.Superior lB lT ∧ Void lT

theorem M140_2c_iff {α : Type*} [Nonempty C.State] {G : Finset W.Being} {lT lB : C.Law} {a q : ℝ}
    (τ : W.Being → α) (ρ : α → ℝ) (hT : ∀ s, ∀ b ∈ G, C.welfare lT s b = a - ρ (τ b))
    (hB : ∀ s, ∀ b ∈ G, C.welfare lB s b = a - q) (hbud : ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (τ b))
    (hout : ∀ s b, b ∉ G → C.welfare lT s b = C.welfare lB s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hdiff : q < ρ (τ b₀)) (hf : lB ∈ C.feasible) : M140_2c lT lB ↔ True :=
  iff_true_intro (EqualityII.ownCost_not_justified τ ρ hT hB hbud hout hb₀ hdiff hf)

def M140_3 (lS : C.Law) : Prop := Void lS

theorem M140_3_iff {lS lI : C.Law} {b₀ : W.Being} (hI : lI ∈ C.feasible)
    (hle : ∀ s b, C.welfare lS s b ≤ C.welfare lI s b) {s₀ : C.State}
    (hlt : C.welfare lS s₀ b₀ < C.welfare lI s₀ b₀) : M140_3 lS ↔ True :=
  iff_true_intro (EqualityII.separation_not_justified hI hle hlt)

end M140

end Market
end Qual
end Clauses
end Lex
