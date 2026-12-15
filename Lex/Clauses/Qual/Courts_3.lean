import Lex.Clauses.Qual.FeaturesCourts
import Lex.Adjudication
import Lex.Lineages
import Lex.CourtsGaps
import Lex.ConflictOfLaws
import Lex.CriminalProcedure
import Lex.OrgansII
import Lex.Checks

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Courts

variable {W : World} {C : Contract W}

section K11

open Classical in

def K11_4 (c₁ c₂ j : W.Being) : Prop :=
  ∑ s ∈ C.states, C.prob s * (if 2 ≤ Lineages.bad3 C s c₁ c₂ j then 1 else 0) = Contract.pBad C c₁

theorem K11_4_imp (hL : Corporations.LineageControl C) {c₁ c₂ j : W.Being} (h12 : W.lineage c₁ = W.lineage c₂) :
    K11_4 (C := C) c₁ c₂ j :=
  Lineages.bench_copies_rate hL h12

end K11

section K12

def K12_2 {ι : Type*} (S : Finset ι) (EP EM w : ι → ℝ) : Prop :=
  ∑ i ∈ S, w i * min (EP i) (EM i) ≤ ∑ i ∈ S, w i * EP i ∧
    ∑ i ∈ S, w i * min (EP i) (EM i) ≤ ∑ i ∈ S, w i * EM i

theorem K12_2_iff {ι : Type*} (S : Finset ι) (EP EM w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    K12_2 S EP EM w ↔ True :=
  ⟨fun _ => trivial, fun _ => Adjudication.placement_best S EP EM w hw⟩

def K12_3 (ρ : ℝ) : Prop := 1 - Majority.jury (1 - ρ) 1 < ρ

theorem K12_3_imp {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1 / 2) : K12_3 ρ :=
  Adjudication.lay_panel_capture h0 h1

def K12_4 (g L₁ L₂ eJ eB aJ aB e a : ℝ) : Prop :=
  g * L₂ * (max aJ aB - a) < (1 - g) * L₁ * (e - min eJ eB)

theorem K12_4_iff (g L₁ L₂ eJ eB aJ aB e a : ℝ) :
    K12_4 g L₁ L₂ eJ eB aJ aB e a ↔
      CourtsGaps.choiceLoss g L₁ L₂ eJ eB aJ aB < CourtsGaps.caseLoss g L₁ L₂ e a :=
  (CourtsGaps.choice_lowers_iff g L₁ L₂ eJ eB aJ aB e a).symm

end K12

section K13

variable {l l' : C.Law}

def K13_1bar (l : C.Law) : Prop := ¬ C.Justified l

theorem K13_1bar_imp (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = E * case b ∧ Lex.Courts.mass C R.wrong' b = E' * case b)
    (hE : E' ≤ E) (hlt : R.burden < (E - E') * R.stake case) (hf : l' ∈ C.feasible) : K13_1bar l :=
  Adjudication.ai_bar_not_justified R hp hc h hE hlt hf

def K13_3 (PG PI : ℝ) : Prop :=
  ∀ π, 0 < π → π < 1 → ∃ α β, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ Evidence.reportPost PG PI α β = π

theorem K13_3_iff {PG PI : ℝ} (hG : 0 < PG) (hI : 0 < PI) : K13_3 PG PI ↔ True :=
  ⟨fun _ => trivial, fun _ _ h0 h1 => Adjudication.undisclosed_any_weight hG hI h0 h1⟩

def K13_4c (e e' : ℝ) : Prop := ¬ Lex.Courts.errAfter e 0 e' 1 < Lex.Courts.errAfter e 0 e' 0

theorem K13_4c_iff {e e' : ℝ} (he1 : e ≤ 1) (he' : 0 ≤ e') : K13_4c e e' ↔ True :=
  ⟨fun _ => trivial, fun _ => Adjudication.copy_review_useless he1 he'⟩

end K13

section K16

def K16_2single (p rg eg : ℝ) : Prop := p * ((1 - p) * rg) - (1 - p) * (p + (1 - p) * eg) ≤ 0

theorem K16_2single_iff {p rg eg : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hrg : rg ≤ 1) (heg : 0 ≤ eg) :
    K16_2single p rg eg ↔ True :=
  ⟨fun _ => trivial, fun _ => Lex.Courts.single_reviewer_same_pool hp0 hp1 hrg heg⟩

def K16_1 (p P : ℝ) : Prop := 0 < p * (1 - P) - (1 - p) * P

theorem K16_1_iff (p P : ℝ) : K16_1 p P ↔ P < p := by
  rw [K16_1, Lex.Courts.appeal_value_panel]; constructor <;> intro h <;> linarith

end K16

section K17

def K17_3 (f₁ f₂ : ℝ) : Prop := f₁ + max (f₂ - f₁) 0 = max f₁ f₂

theorem K17_3_iff (f₁ f₂ : ℝ) : K17_3 f₁ f₂ ↔ True :=
  ⟨fun _ => trivial, fun _ => ConflictOfLaws.credit_restores f₁ f₂⟩

def K17_3bar (lU : C.Law) : Prop := ¬ C.Justified lU

theorem K17_3bar_imp {k t : W.Being} {lU lC : C.Law} (h : Contract.Harms C k t lU lC) (hk : W.actor k)
    (hf : lC ∈ C.feasible) : K17_3bar lU :=
  ConflictOfLaws.unconditional_recognition_rejected h hk hf

def K17_4 (S : ℕ → ℝ) : Prop := ∀ k, 1 ≤ k → S k = S 1

theorem K17_4_iff (S : ℕ → ℝ) :
    K17_4 S ↔ ((∀ g, Lineages.DeterredL g S ↔ g ≤ S 1) ∧ ∀ k, 1 ≤ k → S k ≤ S 1) :=
  Lineages.one_offender_iff.symm

def K17_5 (e B c : ℝ) (n : ℕ) : Prop :=
  CriminalProcedure.retryValue e B c n < CriminalProcedure.retryValue e B c (n + 1) ↔
    CriminalProcedure.retryValue e B c 0 < CriminalProcedure.retryValue e B c 1

theorem K17_5_iff {e B c : ℝ} (h1 : e < 1) (n : ℕ) : K17_5 e B c n ↔ True :=
  ⟨fun _ => trivial, fun _ => CriminalProcedure.relitigate_more_iff h1 n⟩

end K17

section K18

variable {l l' : C.Law}

def K18_3 (R : Lex.Courts.Transfer C l l') : Prop := R.Progressive

theorem K18_3_imp (R : Lex.Courts.Transfer C l l') (h : K18_3 R) (hl : R.levy ≤ R.relief) (hr : 0 < R.relief) :
    C.Superior l' l :=
  CriminalProcedure.compensation_superior R h hl hr

def K18_4 (l l' : C.Law) : Prop := C.Superior l' l

theorem K18_4_imp (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e r p c β : ℝ} (he : 0 ≤ e) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : 0 ≤ c)
    (hβ : 0 ≤ β) (hr : (1 - p) * c ≤ r) (hr1 : r ≤ 1)
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = OrgansII.rate1 e p c β * case b ∧
      Lex.Courts.mass C R.wrong' b = OrgansII.rate2 e r p c β * case b)
    (hlt : R.burden < p * (1 - p) * β * R.stake case) : K18_4 l l' :=
  OrgansII.clemency_superior R hp hc he hp0 hp1 hc0 hβ hr hr1 h hlt

def K18_4self (l : C.Law) (s : C.State) (h : W.Being) (refuse : C.Action) : Prop :=
  HasStake C l s h refuse → C.act l s h ≠ refuse

theorem K18_4self_iff {l : C.Law} {s : C.State} {h : W.Being} {refuse : C.Action} (hh : W.actor h)
    (hs : C.selfish s h) : K18_4self l s h refuse ↔ True :=
  ⟨fun _ => trivial, fun _ ⟨_, ha⟩ => OrgansII.self_pardon hh hs ha⟩

end K18

section K19

def K19_1 (holder : C.Office → W.Being) (K : Control C) (l : C.Law) : Prop :=
  ∀ a, C.coercive a → ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a

theorem K19_1_imp {holder : C.Office → W.Being} {K : Control C} {l : C.Law} (h : C.Justified l)
    (P : Checks.CheckPremiseC C holder K) : K19_1 holder K l :=
  (Checks.justified_checkedC h P).2.1

def K19_2 {holder : C.Office → W.Being} {l l' : C.Law} (_R : Checks.Remedy C holder l l') : Prop :=
  ¬ C.Superior l' l

theorem K19_2_imp {holder : C.Office → W.Being} {l l' : C.Law} (R : Checks.Remedy C holder l l')
    (h : holder R.checking = holder R.acting) : K19_2 R :=
  R.same_holder_not_superior h

end K19

section K20

variable {l l' : C.Law}

def K20_1 (l l' : C.Law) : Prop := C.Superior l' l

theorem K20_1_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {α β : ℝ} (hαβ : β ≤ α)
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (1 - β) / 2 * case b ∧
      Lex.Courts.mass C R.wrong' b = (1 - 1 * α) / 2 * case b)
    (hpos : 0 < (α - β) / 2 * R.stake case) :
    K20_1 l l' ↔ R.burden ≤ (α - β) / 2 * R.stake case :=
  reformRates_iff' R hp hc h (by linarith) (by ring) hpos

end K20

end Courts
end Qual
end Clauses
end Lex
