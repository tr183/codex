import Lex.Step1Veiled

open Finset Filter

set_option linter.unusedSectionVars false

namespace Lex.RulesPresumptions

section Lotteries

noncomputable def lot (φ : ℝ → ℝ) (w q H : ℝ) : ℝ := q * φ (w - H) + (1 - q) * φ w

theorem concave_three {φ : ℝ → ℝ} (hφ : Chooser φ) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (c - b) * φ a + (b - a) * φ c ≤ (c - a) * φ b :=
  Chooser.concave_three hφ hab hbc

theorem two_lotteries_iff {w q₁ q₂ H₁ H₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₁' : q₁ ≤ 1) (hq₂ : 0 ≤ q₂) (hq₂' : q₂ ≤ 1)
    (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) :
    (∀ φ, Chooser φ → lot φ w q₂ H₂ ≤ lot φ w q₁ H₁) ↔
      (q₁ = 0 ∨ H₁ = 0) ∨ (H₁ ≤ H₂ ∧ q₁ * H₁ ≤ q₂ * H₂) :=
  Chooser.two_lotteries_iff hq₁ hq₁' hq₂ hq₂' hH₁ hH₂

noncomputable def inq (φ : ℝ → ℝ) (w c q' H : ℝ) : ℝ := q' * φ (w - c - H) + (1 - q') * φ (w - c)

theorem rule_unanimous_iff {w c q q' H : ℝ} (hc : 0 ≤ c) (hcH : c ≤ H) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hq' : 0 ≤ q') (hq'1 : q' ≤ 1) :
    (∀ φ, Chooser φ → inq φ w c q' H ≤ lot φ w q H) ↔ q * (H - c) ≤ q' * H :=
  Chooser.sure_cost_iff hc hcH hq hq1 hq' hq'1

theorem rule_unanimous_of_ge {w c q q' H : ℝ} (hH : 0 ≤ H) (hcH : H ≤ c) (hq1 : q ≤ 1) (hq : 0 ≤ q)
    (hq' : 0 ≤ q') (hq'1 : q' ≤ 1) {φ : ℝ → ℝ} (hφ : Chooser φ) : inq φ w c q' H ≤ lot φ w q H :=
  Chooser.sure_cost_of_ge hH hcH hq1 hq hq' hq'1 hφ

theorem inquiry_unanimous_iff {w c q q' H : ℝ} (hc : 0 < c) (hH : 0 < H) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hq' : 0 ≤ q') (hq'1 : q' ≤ 1) :
    (∀ φ, Chooser φ → lot φ w q H ≤ inq φ w c q' H) ↔ q' = 0 ∧ c ≤ q * H :=
  Chooser.sure_cost_unanimous_iff hc hH hq hq1 hq' hq'1

theorem util_inquiry_iff {w c q q' H : ℝ} : lot id w q H ≤ inq id w c q' H ↔ c ≤ (q - q') * H :=
  Chooser.util_sure_cost_iff

theorem cautious_rule {w c q q' H : ℝ} (hc : 0 < c) (hH : 0 ≤ H) (hq' : 0 < q') (hq'1 : q' ≤ 1) (hq1 : q ≤ 1)
    (hq : 0 ≤ q) :
    inq (fun x => min x (w - H)) w c q' H < lot (fun x => min x (w - H)) w q H :=
  Chooser.cautious_sure_cost hc hH hq' hq'1 hq1 hq

theorem split_of {w c q q' H : ℝ}
    (hR : ¬ ∀ φ, Chooser φ → inq φ w c q' H ≤ lot φ w q H) (hI : ¬ ∀ φ, Chooser φ → lot φ w q H ≤ inq φ w c q' H) :
    (∃ φ, Chooser φ ∧ lot φ w q H < inq φ w c q' H) ∧ ∃ φ, Chooser φ ∧ inq φ w c q' H < lot φ w q H := by
  push_neg at hR hI
  exact ⟨hR, hI⟩

theorem regions {w c q q' H : ℝ} (hc : 0 < c) (hcH : c < H) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hq' : 0 < q')
    (hq'1 : q' ≤ 1) :
    ((∀ φ, Chooser φ → inq φ w c q' H ≤ lot φ w q H) ↔ q * (H - c) ≤ q' * H) ∧
    ¬ (∀ φ, Chooser φ → lot φ w q H ≤ inq φ w c q' H) ∧
    (lot id w q H ≤ inq id w c q' H ↔ c ≤ (q - q') * H) :=
  ⟨rule_unanimous_iff hc.le hcH.le hq hq1 hq'.le hq'1,
   fun h => absurd ((inquiry_unanimous_iff hc (by linarith) hq hq1 hq'.le hq'1).1 h).1 hq'.ne',
   util_inquiry_iff⟩

theorem inq_anti_loss {φ : ℝ → ℝ} (hφ : Chooser φ) {w c q' H S : ℝ} (hq' : 0 ≤ q') (hHS : H ≤ S) :
    inq φ w c q' S ≤ inq φ w c q' H := by
  have := hφ.1 (by linarith : w - c - S ≤ w - c - H)
  simp only [inq]
  nlinarith

end Lotteries

section Contract

variable {W : World} {C : Contract W}

structure CaseInquiry (C : Contract W) (lR lI : C.Law) where
  c : W.Being → ℝ
  eR : C.State → W.Being → ℝ
  eI : C.State → W.Being → ℝ
  wel : ∀ s b, C.welfare lI s b = C.welfare lR s b + eR s b - c b - eI s b

namespace CaseInquiry

variable {lR lI : C.Law} (X : CaseInquiry C lR lI)

theorem rule_not_justified (hI : lI ∈ C.feasible) (hle : ∀ s b, X.c b + X.eI s b ≤ X.eR s b)
    (hlt : ∃ s b, X.c b + X.eI s b < X.eR s b) : ¬ C.Justified lR :=
  Contract.not_justified_of_better hI (fun s b => by rw [X.wel]; linarith [hle s b])
    (by obtain ⟨s, b, h⟩ := hlt; exact ⟨s, b, by rw [X.wel]; linarith⟩)

theorem inquiry_not_justified (hR : lR ∈ C.feasible) (hle : ∀ s b, X.eR s b ≤ X.c b + X.eI s b)
    (hlt : ∃ s b, X.eR s b < X.c b + X.eI s b) : ¬ C.Justified lI :=
  Contract.not_justified_of_better hR (fun s b => by rw [X.wel]; linarith [hle s b])
    (by obtain ⟨s, b, h⟩ := hlt; exact ⟨s, b, by rw [X.wel]; linarith⟩)

end CaseInquiry

theorem rule_fails_step1 {lR lI : C.Law} (hI : lI ∈ C.feasible) {A : Finset W.Being}
    (hA : ∀ s b, b ∉ A → C.suffering lR s b = C.suffering lI s b)
    (hle : ∀ s b, C.suffering lI s b ≤ C.suffering lR s b) {s₀ : C.State} {x : W.Being}
    (hx : C.suffering lI s₀ x < C.suffering lR s₀ x) : ¬ Step1Veiled.VeiledProtects C lR :=
  Step1Veiled.bystander_fails hI hA hle hx

structure Presumption (C : Contract W) (lR lI lH : C.Law) where
  k : C.State → W.Being → ℝ
  hyb : ∀ s b, max (C.welfare lR s b) (C.welfare lI s b) - k s b ≤ C.welfare lH s b

namespace Presumption

variable {lR lI lH : C.Law} (P : Presumption C lR lI lH)

theorem hybrid_beats_both (hH : lH ∈ C.feasible) (hk : ∀ s b, P.k s b ≤ 0) :
    ((∃ s b, C.welfare lR s b < C.welfare lI s b) → ¬ C.Justified lR) ∧
    ((∃ s b, C.welfare lI s b < C.welfare lR s b) → ¬ C.Justified lI) := by
  constructor
  · rintro ⟨s₀, b₀, h⟩
    refine Contract.not_justified_of_better hH (fun s b => ?_) ⟨s₀, b₀, ?_⟩
    · linarith [P.hyb s b, le_max_left (C.welfare lR s b) (C.welfare lI s b), hk s b]
    · linarith [P.hyb s₀ b₀, le_max_right (C.welfare lR s₀ b₀) (C.welfare lI s₀ b₀), hk s₀ b₀]
  · rintro ⟨s₀, b₀, h⟩
    refine Contract.not_justified_of_better hH (fun s b => ?_) ⟨s₀, b₀, ?_⟩
    · linarith [P.hyb s b, le_max_right (C.welfare lR s b) (C.welfare lI s b), hk s b]
    · linarith [P.hyb s₀ b₀, le_max_left (C.welfare lR s₀ b₀) (C.welfare lI s₀ b₀), hk s₀ b₀]

theorem hybrid_beats_rule_of (hH : lH ∈ C.feasible)
    (hk : ∀ s b, P.k s b ≤ max 0 (C.welfare lI s b - C.welfare lR s b))
    (hlt : ∃ s b, P.k s b < max 0 (C.welfare lI s b - C.welfare lR s b)) : ¬ C.Justified lR := by
  have key : ∀ s b, C.welfare lR s b + max 0 (C.welfare lI s b - C.welfare lR s b) =
      max (C.welfare lR s b) (C.welfare lI s b) := fun s b => by
    rcases le_total (C.welfare lR s b) (C.welfare lI s b) with h | h
    · rw [max_eq_right (by linarith), max_eq_right h]; ring
    · rw [max_eq_left (by linarith), max_eq_left h]; ring
  refine Contract.not_justified_of_better hH (fun s b => ?_) ?_
  · linarith [P.hyb s b, key s b, hk s b]
  · obtain ⟨s, b, h⟩ := hlt
    exact ⟨s, b, by linarith [P.hyb s b, key s b]⟩

end Presumption

theorem system_test_superior {lSys lCase : C.Law} (hS : lSys ∈ C.feasible) (κ : C.State → W.Being → ℝ)
    (hwel : ∀ s b, C.welfare lCase s b = C.welfare lSys s b - κ s b) (hκ : ∀ s b, 0 ≤ κ s b)
    (hpos : ∃ s b, 0 < κ s b) : ¬ C.Justified lCase :=
  Contract.not_justified_of_better hS (fun s b => by rw [hwel]; linarith [hκ s b])
    (by obtain ⟨s, b, h⟩ := hpos; exact ⟨s, b, by rw [hwel]; linarith⟩)

end Contract

section Bench

theorem exists_perm_of_count {n : ℕ} (r r' : Fin n → Bool)
    (h : (univ.filter fun i => r i = true).card = (univ.filter fun i => r' i = true).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, r' i = r (σ i) := by
  classical
  have h1 : Fintype.card {i // r' i = true} = Fintype.card {i // r i = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, h]
  have h2 : Fintype.card {i // ¬ r' i = true} = Fintype.card {i // ¬ r i = true} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  let e1 := Fintype.equivOfCardEq h1
  let e2 := Fintype.equivOfCardEq h2
  refine ⟨Equiv.subtypeCongr e1 e2, fun i => ?_⟩
  by_cases hi : r' i = true
  · have := (e1 ⟨i, hi⟩).2
    have key : Equiv.subtypeCongr e1 e2 i = (e1 ⟨i, hi⟩ : Fin n) := by simp [Equiv.subtypeCongr, hi]
    rw [key, hi, this]
  · have := (e2 ⟨i, hi⟩).2
    have key : Equiv.subtypeCongr e1 e2 i = (e2 ⟨i, hi⟩ : Fin n) := by simp [Equiv.subtypeCongr, hi]
    rw [key]
    simp only [Bool.not_eq_true] at hi this
    rw [hi, this]

noncomputable def posterior {n : ℕ} (π : ℝ) (lg li : (Fin n → Bool) → ℝ) (r : Fin n → Bool) : ℝ :=
  π * lg r / (π * lg r + (1 - π) * li r)

theorem posterior_count {n : ℕ} (π : ℝ) (lg li : (Fin n → Bool) → ℝ)
    (hg : ∀ (σ : Equiv.Perm (Fin n)) r, lg (r ∘ σ) = lg r) (hi : ∀ (σ : Equiv.Perm (Fin n)) r, li (r ∘ σ) = li r)
    (r r' : Fin n → Bool)
    (h : (univ.filter fun i => r i = true).card = (univ.filter fun i => r' i = true).card) :
    posterior π lg li r' = posterior π lg li r := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_count r r' h
  have : r' = r ∘ σ := funext hσ
  rw [this, posterior, posterior, hg, hi]

theorem cheap_assurance {π l : ℝ} (hl : 0 < l) : π * l / (π * l + (1 - π) * l) = π := by
  have : π * l + (1 - π) * l = l := by ring
  rw [this, mul_div_assoc, div_self hl.ne', mul_one]

theorem verified_assurance {π d : ℝ} (hπ : 0 < π) (hπ1 : π < 1) (hd : 0 < d) (hd1 : d ≤ 1) :
    π < π * 1 / (π * 1 + (1 - π) * (1 - d)) := by
  have hden : 0 < π * 1 + (1 - π) * (1 - d) := by nlinarith
  rw [lt_div_iff₀ hden]
  have h1 : 0 < (1 - π) * d := mul_pos (sub_pos.2 hπ1) hd
  nlinarith [mul_pos hπ h1]

end Bench

end Lex.RulesPresumptions
