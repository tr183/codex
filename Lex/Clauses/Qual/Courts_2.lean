import Lex.Clauses.Qual.FeaturesCourts
import Lex.Adjudication
import Lex.Accountability
import Lex.SpecialPart
import Lex.ChecksOrder
import Lex.Litigation
import Lex.Lineages
import Lex.NationalSecurity
import Lex.ProcedureError
import Lex.RulesPresumptions
import Lex.Majority

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Courts

variable {W : World} {C : Contract W}

section K6

variable {l l' : C.Law}

def K6_1 (l l' : C.Law) : Prop := C.Superior l' l

theorem K6_1_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + p * β * (1 - e₀)) * case b ∧
      Lex.Courts.mass C R.wrong' b = (e₀ + p ^ 2 * β * (1 - e₀)) * case b)
    (hpos : 0 < p * (1 - p) * β * (1 - e₀) * R.stake case) :
    K6_1 l l' ↔ R.burden ≤ p * (1 - p) * β * (1 - e₀) * R.stake case := by
  have hE : e₀ + p ^ 2 * β * (1 - e₀) ≤ e₀ + p * β * (1 - e₀) := by
    have : 0 ≤ p * (1 - p) * β * (1 - e₀) :=
      mul_nonneg (mul_nonneg (mul_nonneg hp0 (by linarith)) hβ) (by linarith)
    linarith [Adjudication.concurrence_gap e₀ β p]
  exact reformRates_iff' R hp hc h hE (by rw [Adjudication.concurrence_gap]) hpos

open Classical in

theorem K6_1_needed {K : Control C} (hC : Corporations.ControlTogether C K) {a b : W.Being} (hab : K.Same a b) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s a ∧ C.bad s b then 1 else 0) = C.pBad a :=
  Adjudication.same_control_concur hC hab

def K6_4 (ρ κ : ℝ) : Prop := 1 - Majority.jury (1 - ρ) 1 < κ

theorem K6_4_imp {ρ κ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1 / 2) (hκ : ρ ≤ κ) : K6_4 ρ κ :=
  Adjudication.lot_panel_beats_body h0 h1 hκ

theorem K6_4_iff (ρ κ : ℝ) : K6_4 ρ κ ↔ 3 * ρ ^ 2 - 2 * ρ ^ 3 < κ := by
  rw [K6_4, Majority.lot_panel_err]

end K6

section K7

variable {l l' : C.Law}

def K7_1 (l l' : C.Law) : Prop := C.Superior l' l

theorem K7_1_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {σ α E : ℝ} (hσ : 0 ≤ σ) (hE : E ≤ 1 - α)
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = Adjudication.electedErr σ α E * case b ∧
      Lex.Courts.mass C R.wrong' b = E * case b)
    (hpos : 0 < σ * ((1 - α) - E) * R.stake case) :
    K7_1 l l' ↔ R.burden ≤ σ * ((1 - α) - E) * R.stake case := by
  have h1 := Adjudication.electedErr_sub σ α E
  have hE' : E ≤ Adjudication.electedErr σ α E := by
    have := mul_nonneg hσ (by linarith : 0 ≤ (1 - α) - E); linarith
  exact reformRates_iff' R hp hc h hE' (by rw [h1]) hpos

theorem K7_1_panders {l : C.Law} {s : C.State} {j : W.Being} (hj : W.actor j) (hs : C.selfish s j)
    {merits : C.Action} (h : HasStake C l s j merits) : C.act l s j ≠ merits :=
  h.not_merits hj hs

variable {E : Type} [DecidableEq E]

def K7_2b (R : Accountability.Removal C E) : Prop :=
  ∀ r, C.Justified (R.law r) → ∀ e, 0 < R.net e → e ∈ r

theorem K7_2b_imp (R : Accountability.Removal C E) (hprog : R.g ≤ R.w - R.L) :
    K7_2b R ∧ (∀ e, 0 < R.net e → ¬ C.Justified (R.law ∅)) :=
  ⟨fun _ hj _ hn => R.justified_removes hprog hj hn, fun _ hn => R.keep_not_justified hprog hn⟩

def K7_3 (l : C.Law) (j : W.Being) (merits : C.State → C.Action) : Prop :=
  ∀ s, C.selfish s j → Insulated C l s j (merits s)

theorem K7_3_imp {l : C.Law} {j : W.Being} (hj : W.actor j) {merits : C.State → C.Action} (h : K7_3 l j merits) :
    ∀ s, C.selfish s j → C.act l s j = merits s :=
  fun s hs => Lex.Courts.merits_of_insulated hj hs (h s hs)

def K7_4 (e δ H : ℝ) : Prop := δ * H ≤ (1 - e) * H

theorem K7_4_iff {e δ H : ℝ} (hH : 0 ≤ H) (h : e + δ ≤ 1) : K7_4 e δ H ↔ True :=
  ⟨fun _ => trivial, fun _ => SpecialPart.perversion_ge_perjury hH h⟩

end K7

section K8

variable {l l' : C.Law}

def K8_1 (l l' : C.Law) : Prop := C.Superior l' l

theorem K8_1_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p e₀ N : ℝ} (hp0 : 0 ≤ p) (he₀ : e₀ ≤ 1) (hN : 1 ≤ N)
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b =
        ((1 - p) * (p / N + (1 - p / N) * e₀) + p * (p + (1 - p) * e₀)) * case b ∧
      Lex.Courts.mass C R.wrong' b = (p / N + (1 - p / N) * e₀) * case b)
    (hpos : 0 < p * (p * (1 - 1 / N) * (1 - e₀)) * R.stake case) :
    K8_1 l l' ↔ R.burden ≤ p * (p * (1 - 1 / N) * (1 - e₀)) * R.stake case := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hg := ChecksOrder.official_rates_G p e₀ hN0.ne'
  have k1 : 0 ≤ 1 - 1 / N := by rw [sub_nonneg, div_le_one hN0]; exact hN
  have : 0 ≤ p * (p * (1 - 1 / N) * (1 - e₀)) :=
    mul_nonneg hp0 (mul_nonneg (mul_nonneg hp0 k1) (sub_nonneg.2 he₀))
  exact reformRates_iff' R hp hc h (by linarith) (by rw [hg]) hpos

theorem K8_1_party {l : C.Law} {s : C.State} {z : W.Being} (hz : W.actor z) (hs : C.selfish s z)
    {merits favour : C.Action} {fee R : ℝ} (hm : C.payoffIf l s z merits = fee)
    (hfav : C.payoffIf l s z favour = fee + R) (hR : 0 < R) : C.act l s z ≠ merits :=
  Litigation.selfish_arbitrator_favours hz hs hm hfav hR

end K8

section K9

def K9_1 (l : C.Law) (s : C.State) (j : W.Being) (merits : C.Action) : Prop :=
  HasStake C l s j merits → C.act l s j ≠ merits

theorem K9_1_iff {l : C.Law} {s : C.State} {j : W.Being} {m : C.Action} (hj : W.actor j) (hs : C.selfish s j) :
    K9_1 l s j m ↔ True :=
  ⟨fun _ => trivial, fun _ h => h.not_merits hj hs⟩

open Classical in

def K9_2 (j p : W.Being) (e₀ : ℝ) : Prop :=
  ∑ s ∈ C.states, C.prob s * (if C.bad s j then 1 else e₀) =
    C.pBad p + (∑ s ∈ C.states, C.prob s - C.pBad p) * e₀

open Classical in

theorem K9_2_imp {K : Control C} (hC : Corporations.ControlTogether C K) {j p : W.Being} (hjp : K.Same j p)
    (e₀ : ℝ) : K9_2 (C := C) j p e₀ := by
  unfold K9_2; convert Adjudication.controlled_judge_rate hC hjp e₀

open Classical in

def K9_4 (B : Bodies C) (o : C.Office) (b : W.Being) (hq : B.quota o ≤ ((B.members o).erase b).card) : Prop :=
  ∀ o', (B.recuse o b hq).errChance o' ≤ B.errChance o'

open Classical in

theorem K9_4_iff (B : Bodies C) (o : C.Office) (b : W.Being) (hq : B.quota o ≤ ((B.members o).erase b).card) :
    K9_4 B o b hq ↔ True :=
  ⟨fun _ => trivial, fun _ o' => B.errChance_recuse_le hq o'⟩

end K9

section K10

variable {l l' : C.Law}

def K10_1 (e₀ β L Kc Km : ℝ) : Prop := e₀ * L + Kc < (e₀ + β * (1 - e₀)) * L + Km

theorem K10_1_imp {e₀ β L Kc Km : ℝ} (hβ : 0 < β) (he₀ : e₀ < 1) (hL : 0 < L) (hK : Kc ≤ Km) :
    K10_1 e₀ β L Kc Km :=
  NationalSecurity.civil_court_at_home hβ he₀ hL hK

def K10_2 (l l' : C.Law) : Prop := C.Superior l' l

theorem K10_2_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
      Lex.Courts.mass C R.wrong' b = e₀ * case b)
    (hpos : 0 < β * (1 - e₀) * R.stake case) :
    K10_2 l l' ↔ R.burden ≤ β * (1 - e₀) * R.stake case := by
  have : 0 ≤ β * (1 - e₀) := mul_nonneg hβ (by linarith)
  exact reformRates_iff' R hp hc h (by linarith) (by ring) hpos

def K10_2abroad (φ : ℝ → ℝ) (w k₁ k₂ e₁ e₂ L : ℝ) : Prop :=
  RulesPresumptions.lot φ (w - k₂) e₂ L ≤ RulesPresumptions.lot φ (w - k₁) e₁ L

theorem K10_2abroad_imp {φ : ℝ → ℝ} (hφ : Chooser φ) {w k₁ k₂ e₁ e₂ L : ℝ} (hk : k₁ ≤ k₂) (he : e₁ ≤ e₂)
    (he₁ : 0 ≤ e₁) (he₂1 : e₂ ≤ 1) (hL : 0 ≤ L) : K10_2abroad φ w k₁ k₂ e₁ e₂ L :=
  ProcedureError.fewer_errors_cheaper hk he he₁ he₂1 hL hφ

end K10

end Courts
end Qual
end Clauses
end Lex
