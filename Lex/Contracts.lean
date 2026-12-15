import Lex.Axioms
import Lex.Freedom
import Lex.SharesGain
import Lex.BoundedTransfers

open Finset Filter

namespace Lex.Contracts

open Contract (PairNoBetter prefers_of_pair value_id_lt_of_total superior_of_pair not_superior_of_lt act_ne_of_lt
  exists_selfish exists_good exists_bad Compensable Transfers NoSurrenderEnforced justifiedWithin_of_justified
  not_freestJustified_of_freer freestJustified_of_free)

section TrustGame

def sellerPay (p c D μ : ℝ) : Bool → ℝ
  | true => p - c
  | false => p - D + μ

def buyerPay (v p D : ℝ) : Bool → Bool → ℝ
  | true, true => v - p
  | true, false => D - p
  | false, _ => 0

def sellerWelfare (p c D : ℝ) : Bool → Bool → ℝ
  | true, true => p - c
  | true, false => p - D
  | false, _ => 0

def SPE (v p c D μ : ℝ) (trust perform : Bool) : Prop :=
  (∀ q, sellerPay p c D μ q ≤ sellerPay p c D μ perform) ∧
    ∀ t, buyerPay v p D t perform ≤ buyerPay v p D trust perform

theorem breach_pays {p c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) : sellerPay p c 0 μ true < sellerPay p c 0 μ false := by
  simp only [sellerPay]
  linarith

theorem spe_no_enforcement {v p c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ) (hp : 0 < p) (t q : Bool) :
    SPE v p c 0 μ t q ↔ t = false ∧ q = false := by
  constructor
  · rintro ⟨hs, hb⟩
    have hq : q = false := by
      cases q
      · rfl
      · have := hs false
        simp only [sellerPay] at this
        linarith
    subst hq
    refine ⟨?_, rfl⟩
    cases t
    · rfl
    · have := hb false
      simp only [buyerPay] at this
      linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun q => ?_, fun t => ?_⟩
    · cases q <;> simp only [sellerPay] <;> linarith
    · cases t <;> simp only [buyerPay] <;> linarith

theorem spe_enforced {v p c D μ : ℝ} (hD : c + μ < D) (hv : p < v) (t q : Bool) :
    SPE v p c D μ t q ↔ t = true ∧ q = true := by
  constructor
  · rintro ⟨hs, hb⟩
    have hq : q = true := by
      cases q
      · have := hs true
        simp only [sellerPay] at this
        linarith
      · rfl
    subst hq
    refine ⟨?_, rfl⟩
    cases t
    · have := hb true
      simp only [buyerPay] at this
      linarith
    · rfl
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun q => ?_, fun t => ?_⟩
    · cases q <;> simp only [sellerPay] <;> linarith
    · cases t <;> simp only [buyerPay] <;> linarith

theorem spe_totals (v p c D : ℝ) :
    buyerPay v p 0 false false + sellerWelfare p c 0 false false = 0 ∧
      buyerPay v p D true true + sellerWelfare p c D true true = v - c := by
  simp only [buyerPay, sellerWelfare]
  constructor <;> ring

variable {W : World} {C : Contract W}

theorem seller_breaches {l : C.Law} {se : W.Being} (hse : W.actor se) {perf brch : C.Action} {p c : ℝ}
    {μ : C.State → ℝ} (hperf : ∀ s, C.payoffIf l s se perf = p - c)
    (hbrch : ∀ s, C.payoffIf l s se brch = p + μ s) (hc : 0 < c) (hμ : ∀ s, 0 ≤ μ s) :
    (∀ s, C.selfish s se → C.act l s se ≠ perf) ∧ ∃ s, C.act l s se ≠ perf := by
  have h : ∀ s, C.selfish s se → C.act l s se ≠ perf := fun s hs =>
    act_ne_of_lt hse hs (a' := brch) (by rw [hperf, hbrch]; linarith [hμ s])
  obtain ⟨s, hs⟩ := exists_selfish (C := C) hse
  exact ⟨h, s, h s hs⟩

structure Trade (C : Contract W) (bu se : W.Being) (v p c : ℝ) (dmg : C.Law → ℝ) (μ : C.Law → C.State → ℝ)
    (trust : C.Law → Bool) (perf : C.Law → C.State → Bool) (l : C.Law) : Prop where
  seller_best : ∀ s q, sellerPay p c (dmg l) (μ l s) q ≤ sellerPay p c (dmg l) (μ l s) (perf l s)
  buyer_best : ∀ t, ∑ s ∈ C.states, C.prob s * buyerPay v p (dmg l) t (perf l s) ≤
    ∑ s ∈ C.states, C.prob s * buyerPay v p (dmg l) (trust l) (perf l s)
  welfare_bu : ∀ s, C.welfare l s bu = buyerPay v p (dmg l) (trust l) (perf l s)
  welfare_se : ∀ s, C.welfare l s se = sellerWelfare p c (dmg l) (trust l) (perf l s)

variable {bu se : W.Being} {v p c : ℝ} {dmg : C.Law → ℝ} {μ : C.Law → C.State → ℝ} {trust : C.Law → Bool}
  {perf : C.Law → C.State → Bool}

theorem prob_sum_pos {b : W.Being} (hb : W.actor b) : 0 < ∑ s ∈ C.states, C.prob s := by
  obtain ⟨s, -⟩ := exists_bad (C := C) hb
  exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, C.mem_states s⟩

theorem sum_buyerPay_false (l : C.Law) :
    ∑ s ∈ C.states, C.prob s * buyerPay v p (dmg l) false (perf l s) = 0 :=
  Finset.sum_eq_zero fun s _ => by simp only [buyerPay, mul_zero]

theorem Trade.no_trade {l : C.Law} (h : Trade C bu se v p c dmg μ trust perf l) (hse : W.actor se)
    (hD : dmg l = 0) (hc : 0 < c) (hp : 0 < p) (hμ : ∀ s, 0 ≤ μ l s) :
    trust l = false ∧ ∀ s, C.welfare l s bu = 0 ∧ C.welfare l s se = 0 := by
  have hq : ∀ s, perf l s = false := fun s => by
    have hs := h.seller_best s false
    rw [hD] at hs
    cases hperf : perf l s
    · rfl
    · rw [hperf] at hs
      simp only [sellerPay] at hs
      linarith [hμ s]
  have ht : trust l = false := by
    cases htr : trust l
    · rfl
    · have hb := h.buyer_best false
      rw [htr] at hb
      have e2 : ∑ s ∈ C.states, C.prob s * buyerPay v p (dmg l) true (perf l s) =
          -p * ∑ s ∈ C.states, C.prob s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hq s, hD]
        simp only [buyerPay]
        ring
      rw [sum_buyerPay_false, e2] at hb
      nlinarith [prob_sum_pos (C := C) hse]
  refine ⟨ht, fun s => ⟨?_, ?_⟩⟩
  · rw [h.welfare_bu, ht]
    simp only [buyerPay]
  · rw [h.welfare_se, ht]
    simp only [sellerWelfare]

theorem Trade.restitution {l : C.Law} (h : Trade C bu se v p c dmg μ trust perf l) (hse : W.actor se)
    (hD : dmg l = p) (hcp : c < p) (hpv : p < v) (hμg : ∀ s, ¬ C.bad s se → μ l s = 0) :
    trust l = true ∧ (∀ s, ¬ C.bad s se → perf l s = true) ∧
      ∀ s, 0 ≤ C.welfare l s bu ∧ 0 ≤ C.welfare l s se := by
  have hgood : ∀ s, ¬ C.bad s se → perf l s = true := fun s hs => by
    have h1 := h.seller_best s true
    rw [hD, hμg s hs] at h1
    cases hperf : perf l s
    · rw [hperf] at h1
      simp only [sellerPay] at h1
      linarith
    · rfl
  have hnn : ∀ q, 0 ≤ buyerPay v p (dmg l) true q := fun q => by
    rw [hD]; cases q <;> simp only [buyerPay] <;> linarith
  have ht : trust l = true := by
    cases htr : trust l
    · have hb := h.buyer_best true
      rw [htr, sum_buyerPay_false] at hb
      obtain ⟨s₀, hs₀⟩ := exists_good (C := C) hse
      have hpos : 0 < ∑ s ∈ C.states, C.prob s * buyerPay v p (dmg l) true (perf l s) := by
        refine Finset.sum_pos' (fun s _ => mul_nonneg (C.prob_pos s).le (hnn _)) ⟨s₀, C.mem_states s₀, ?_⟩
        rw [hgood s₀ hs₀, hD]
        simp only [buyerPay]
        exact mul_pos (C.prob_pos s₀) (by linarith)
      linarith
    · rfl
  refine ⟨ht, hgood, fun s => ⟨?_, ?_⟩⟩
  · rw [h.welfare_bu, ht]
    exact hnn _
  · rw [h.welfare_se, ht, hD]
    cases perf l s <;> simp only [sellerWelfare] <;> linarith

theorem Trade.deterred {l : C.Law} (h : Trade C bu se v p c dmg μ trust perf l) (hse : W.actor se)
    (hpv : p < v) (hdet : ∀ s, c + μ l s < dmg l) :
    trust l = true ∧ (∀ s, perf l s = true) ∧ ∀ s, C.welfare l s bu = v - p ∧ C.welfare l s se = p - c := by
  have hq : ∀ s, perf l s = true := fun s => by
    have h1 := h.seller_best s true
    cases hperf : perf l s
    · rw [hperf] at h1
      simp only [sellerPay] at h1
      linarith [hdet s]
    · rfl
  have ht : trust l = true := by
    cases htr : trust l
    · have hb := h.buyer_best true
      rw [htr, sum_buyerPay_false] at hb
      have e2 : ∑ s ∈ C.states, C.prob s * buyerPay v p (dmg l) true (perf l s) =
          (v - p) * ∑ s ∈ C.states, C.prob s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hq s]
        simp only [buyerPay]
        ring
      rw [e2] at hb
      nlinarith [prob_sum_pos (C := C) hse]
    · rfl
  refine ⟨ht, hq, fun s => ⟨?_, ?_⟩⟩
  · rw [h.welfare_bu, ht, hq s]
    simp only [buyerPay]
  · rw [h.welfare_se, ht, hq s]
    simp only [sellerWelfare]

theorem enforcement_paretoBetter {lN lE : C.Law} (hN : Trade C bu se v p c dmg μ trust perf lN)
    (hE : Trade C bu se v p c dmg μ trust perf lE) (hse : W.actor se) (hc : 0 < c)
    (hcp : c < p) (hpv : p < v) (hμ : ∀ s, 0 ≤ μ lN s) (hμg : ∀ s, ¬ C.bad s se → μ lE s = 0)
    (hdN : dmg lN = 0) (hdE : dmg lE = p)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lN s b ≤ C.welfare lE s b) : C.ParetoBetter lE lN := by
  obtain ⟨-, hN0⟩ := hN.no_trade hse hdN hc (by linarith) hμ
  obtain ⟨htE, hgood, hE0⟩ := hE.restitution hse hdE hcp hpv hμg
  obtain ⟨s₀, hs₀⟩ := exists_good (C := C) hse
  refine Contract.paretoBetter_of_pair (fun s => by rw [(hN0 s).1]; exact (hE0 s).1)
    (fun s => by rw [(hN0 s).2]; exact (hE0 s).2) hrest ⟨s₀, Or.inl ?_⟩
  rw [(hN0 s₀).1, hE.welfare_bu, htE, hgood s₀ hs₀]
  simp only [buyerPay]
  linarith

theorem not_justified_no_enforcement {lN lE : C.Law} (hN : Trade C bu se v p c dmg μ trust perf lN)
    (hE : Trade C bu se v p c dmg μ trust perf lE) (hlE : lE ∈ C.feasible) (hse : W.actor se)
    (hc : 0 < c) (hcp : c < p) (hpv : p < v) (hμ : ∀ s, 0 ≤ μ lN s) (hμg : ∀ s, ¬ C.bad s se → μ lE s = 0)
    (hdN : dmg lN = 0) (hdE : dmg lE = p)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lN s b ≤ C.welfare lE s b) : ¬ C.Justified lN := fun h =>
  h.2 lE hlE (Contract.superior_of_paretoBetter
    (enforcement_paretoBetter hN hE hse hc hcp hpv hμ hμg hdN hdE hrest))

theorem enforcement_paretoBetter_deterred {lN lE : C.Law} (hN : Trade C bu se v p c dmg μ trust perf lN)
    (hE : Trade C bu se v p c dmg μ trust perf lE) (hse : W.actor se) (hc : 0 < c)
    (hcp : c < p) (hpv : p < v) (hμ : ∀ s, 0 ≤ μ lN s) (hdN : dmg lN = 0) (hdet : ∀ s, c + μ lE s < dmg lE)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lN s b ≤ C.welfare lE s b) : C.ParetoBetter lE lN := by
  obtain ⟨-, hN0⟩ := hN.no_trade hse hdN hc (by linarith) hμ
  obtain ⟨-, -, hE1⟩ := hE.deterred hse hpv hdet
  obtain ⟨s₀, -⟩ := exists_good (C := C) hse
  exact Contract.paretoBetter_of_pair (fun s => by rw [(hN0 s).1, (hE1 s).1]; linarith)
    (fun s => by rw [(hN0 s).2, (hE1 s).2]; linarith) hrest
    ⟨s₀, Or.inl (by rw [(hN0 s₀).1, (hE1 s₀).1]; linarith)⟩

theorem expectation_deters {v c κ μ D : ℝ} (hD : D = v) (hμ : μ ≤ κ * (v - D)) (hc : c < v) : c + μ < D := by
  rw [hD, sub_self, mul_zero] at hμ
  rw [hD]
  linarith

theorem enforcement_paretoBetter_expectation {lN lE : C.Law} (hN : Trade C bu se v p c dmg μ trust perf lN)
    (hE : Trade C bu se v p c dmg μ trust perf lE) (hse : W.actor se) (hc : 0 < c)
    (hcp : c < p) (hpv : p < v) (hμ : ∀ s, 0 ≤ μ lN s) (hdN : dmg lN = 0) (hdE : dmg lE = v) (κ : ℝ)
    (hharm : ∀ s, μ lE s ≤ κ * (v - dmg lE))
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lN s b ≤ C.welfare lE s b) : C.ParetoBetter lE lN :=
  enforcement_paretoBetter_deterred hN hE hse hc hcp hpv hμ hdN
    (fun s => expectation_deters hdE (hharm s) (by linarith)) hrest

theorem expectation_paretoBetter_restitution {lR lE : C.Law} (hR : Trade C bu se v p c dmg μ trust perf lR)
    (hE : Trade C bu se v p c dmg μ trust perf lE) (hse : W.actor se) (hcp : c < p) (hpv : p < v)
    (hμg : ∀ s, ¬ C.bad s se → μ lR s = 0) (hdR : dmg lR = p) (hdE : dmg lE = v) (κ : ℝ)
    (hharm : ∀ s, μ lE s ≤ κ * (v - dmg lE)) (hbreach : ∃ s, perf lR s = false)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lR s b ≤ C.welfare lE s b) : C.ParetoBetter lE lR := by
  obtain ⟨htR, -, -⟩ := hR.restitution hse hdR hcp hpv hμg
  obtain ⟨-, -, hE1⟩ := hE.deterred hse hpv (fun s => expectation_deters hdE (hharm s) (by linarith))
  obtain ⟨s₁, hs₁⟩ := hbreach
  refine Contract.paretoBetter_of_pair (fun s => ?_) (fun s => ?_) hrest ⟨s₁, Or.inl ?_⟩
  · rw [hR.welfare_bu, htR, hdR, (hE1 s).1]
    cases perf lR s <;> simp only [buyerPay] <;> linarith
  · rw [hR.welfare_se, htR, hdR, (hE1 s).2]
    cases perf lR s <;> simp only [sellerWelfare] <;> linarith
  · rw [hR.welfare_bu, htR, hdR, hs₁, (hE1 s₁).1]
    simp only [buyerPay]
    linarith

end TrustGame

section Remedies

theorem performs_iff {p c D : ℝ} : sellerPay p c D 0 false ≤ sellerPay p c D 0 true ↔ c ≤ D := by
  simp only [sellerPay]
  constructor <;> intro h <;> linarith

theorem efficient_breach {p c v : ℝ} : sellerPay p c v 0 true < sellerPay p c v 0 false ↔ v < c := by
  simp only [sellerPay]
  constructor <;> intro h <;> linarith

open Classical in

noncomputable def joint (v c D : ℝ) : ℝ := if c ≤ D then v - c else 0

open Classical in

theorem joint_eq (v p c D : ℝ) :
    buyerPay v p D true (decide (c ≤ D)) + sellerWelfare p c D true (decide (c ≤ D)) = joint v c D := by
  unfold joint
  by_cases h : c ≤ D
  · rw [decide_eq_true h, ite_eq_left h]
    simp only [buyerPay, sellerWelfare]
    ring
  · rw [decide_eq_false h, ite_eq_right h]
    simp only [buyerPay, sellerWelfare]
    ring

theorem pair_le_max (v p c D : ℝ) (t q : Bool) :
    buyerPay v p D t q + sellerWelfare p c D t q ≤ max (v - c) 0 := by
  have h1 := le_max_left (v - c) 0
  have h2 := le_max_right (v - c) 0
  cases t <;> cases q <;> simp only [buyerPay, sellerWelfare] <;> linarith

theorem joint_expectation (v c : ℝ) : joint v c v = max (v - c) 0 := by
  unfold joint
  by_cases h : c ≤ v
  · rw [ite_eq_left h, max_eq_left (by linarith)]
  · rw [ite_eq_right h, max_eq_right (by linarith)]

theorem joint_le_expectation (v c D : ℝ) : joint v c D ≤ joint v c v := by
  rw [joint_expectation]
  unfold joint
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem joint_lt_expectation {v c D : ℝ} (h : D < c ∧ c < v ∨ v < c ∧ c ≤ D) : joint v c D < joint v c v := by
  unfold joint
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_right (not_le.2 h1), ite_eq_left h2.le]
    linarith
  · rw [ite_eq_left h2, ite_eq_right (not_le.2 h1)]
    linarith

theorem expectation_unique {v D : ℝ} : (∀ c, joint v c D = joint v c v) ↔ D = v := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := joint_lt_expectation (v := v) (c := (D + v) / 2) (D := D) (Or.inl ⟨by linarith, by linarith⟩)
      rw [h] at this
      exact lt_irrefl _ this
    · have := joint_lt_expectation (v := v) (c := (D + v) / 2) (D := D) (Or.inr ⟨by linarith, by linarith⟩)
      rw [h] at this
      exact lt_irrefl _ this
  · rintro rfl _
    rfl

theorem reliance_fails {v p r : ℝ} (h : p + r < v) :
    ∃ c, p + r < c ∧ c < v ∧ joint v c (p + r) < joint v c v :=
  ⟨(p + r + v) / 2, by linarith, by linarith, joint_lt_expectation (Or.inl ⟨by linarith, by linarith⟩)⟩

theorem no_damages_fails {v : ℝ} (hv : 0 < v) : ∃ c, 0 < c ∧ c < v ∧ joint v c 0 < joint v c v :=
  ⟨v / 2, by linarith, by linarith, joint_lt_expectation (Or.inl ⟨by linarith, by linarith⟩)⟩

theorem specific_fails {v c : ℝ} (h : v < c) : v - c < joint v c v := by
  rw [joint_expectation, max_eq_right (by linarith)]
  linarith

theorem specific_le (v c : ℝ) : v - c ≤ joint v c v := by
  rw [joint_expectation]
  exact le_max_left _ _

theorem buyerPay_expectation (v p : ℝ) (q : Bool) : buyerPay v p v true q = v - p := by
  cases q <;> rfl

open Classical in

theorem exit_ge (v p c : ℝ) :
    p - c ≤ sellerWelfare p c v true (decide (c ≤ v)) ∧ buyerPay v p v true (decide (c ≤ v)) = v - p := by
  refine ⟨?_, buyerPay_expectation v p _⟩
  by_cases h : c ≤ v
  · rw [decide_eq_true h]
    exact le_rfl
  · rw [decide_eq_false h]
    simp only [sellerWelfare]
    linarith [not_le.1 h]

variable {W : World} {C : Contract W}

def Plays (C : Contract W) (bu se : W.Being) (v p : ℝ) (cost : C.State → ℝ) (l : C.Law) (D : ℝ) (t : Bool)
    (q : C.State → Bool) : Prop :=
  ∀ s, C.welfare l s bu = buyerPay v p D t (q s) ∧ C.welfare l s se = sellerWelfare p (cost s) D t (q s)

open Classical in

def ExpectationPlays (C : Contract W) (bu se : W.Being) (v p : ℝ) (cost : C.State → ℝ) (lE : C.Law) : Prop :=
  Plays C bu se v p cost lE v true fun s => decide (cost s ≤ v)

theorem pair_le_expectation {lX lE : C.Law} {bu se : W.Being} {v pX pE D : ℝ} {cost : C.State → ℝ} {t : Bool}
    {q : C.State → Bool} (hX : Plays C bu se v pX cost lX D t q) (hE : ExpectationPlays C bu se v pE cost lE)
    (s : C.State) : C.welfare lX s bu + C.welfare lX s se ≤ C.welfare lE s bu + C.welfare lE s se := by
  rw [(hX s).1, (hX s).2, (hE s).1, (hE s).2, joint_eq, joint_expectation]
  exact pair_le_max v pX (cost s) D t (q s)

theorem expectation_paretoBetter_specific {lS lE : C.Law} {bu se : W.Being} {v p : ℝ} {cost : C.State → ℝ}
    (hbs : bu ≠ se) (hS : Plays C bu se v p cost lS 0 true fun _ => true)
    (hE : ExpectationPlays C bu se v p cost lE)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lS s b ≤ C.welfare lE s b) (hc : ∃ s, v < cost s) :
    C.ParetoBetter lE lS := by
  classical
  have hbu : ∀ s, C.welfare lS s bu ≤ C.welfare lE s bu := fun s => by
    rw [(hS s).1, (hE s).1]
    dsimp only
    rw [buyerPay_expectation]
    exact le_rfl
  have hse : ∀ s, C.welfare lS s se ≤ C.welfare lE s se := fun s => by
    rw [(hS s).2, (hE s).2]
    dsimp only
    exact (exit_ge v p (cost s)).1
  obtain ⟨s, hs⟩ := hc
  refine Contract.paretoBetter_of_pair hbu hse hrest ⟨s, Or.inr ?_⟩
  rw [(hS s).2, (hE s).2]
  dsimp only
  rw [decide_eq_false (not_le.2 hs)]
  simp only [sellerWelfare]
  linarith

open Classical in

theorem compensable_of_transfers {bu se : W.Being} (h : Transfers C {bu, se}) (hne : bu ≠ se) {lX lE : C.Law}
    (hlE : lE ∈ C.feasible) : ∃ lC, Compensable C bu se lX lE lC :=
  h.compensable hne hlE

theorem not_justified_of_total {lX lE lC : C.Law} {bu se : W.Being}
    (htot : ∀ s, C.welfare lX s bu + C.welfare lX s se ≤ C.welfare lE s bu + C.welfare lE s se)
    (hlt : ∃ s, C.welfare lX s bu + C.welfare lX s se < C.welfare lE s bu + C.welfare lE s se)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lX s b ≤ C.welfare lE s b)
    (hcomp : Compensable C bu se lX lE lC) : ¬ C.Justified lX := by
  intro hj
  refine hj.2 lC hcomp.1 (Contract.superior_of_paretoBetter (Contract.paretoBetter_of_pair (x := bu) (y := se)
    (fun s => ?_) (fun s => ?_) (fun s b hb hb' => ?_) ?_))
  · obtain ⟨h1, -, -⟩ := hcomp.2 s; rw [h1]; linarith [htot s]
  · obtain ⟨-, h2, -⟩ := hcomp.2 s; rw [h2]; linarith [htot s]
  · obtain ⟨-, -, h3⟩ := hcomp.2 s; rw [h3 b hb hb']; exact hrest s b hb hb'
  · obtain ⟨s, hs⟩ := hlt
    obtain ⟨h1, -, -⟩ := hcomp.2 s
    exact ⟨s, Or.inl (by rw [h1]; linarith)⟩

theorem remedy_not_justified {lX lE lC : C.Law} {bu se : W.Being} {v pX pE D : ℝ} {cost : C.State → ℝ}
    {t : Bool} {q : C.State → Bool} (hX : Plays C bu se v pX cost lX D t q)
    (hE : ExpectationPlays C bu se v pE cost lE)
    (hlt : ∃ s, C.welfare lX s bu + C.welfare lX s se < C.welfare lE s bu + C.welfare lE s se)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lX s b ≤ C.welfare lE s b)
    (hcomp : Compensable C bu se lX lE lC) : ¬ C.Justified lX :=
  not_justified_of_total (pair_le_expectation hX hE) hlt hrest hcomp

theorem justified_remedy_efficient {lX lE lC : C.Law} {bu se : W.Being} {v pX pE D : ℝ} {cost : C.State → ℝ}
    {t : Bool} {q : C.State → Bool} (hj : C.Justified lX) (hX : Plays C bu se v pX cost lX D t q)
    (hE : ExpectationPlays C bu se v pE cost lE)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lX s b ≤ C.welfare lE s b)
    (hcomp : Compensable C bu se lX lE lC) :
    ∀ s, C.welfare lX s bu + C.welfare lX s se = C.welfare lE s bu + C.welfare lE s se := by
  by_contra h
  push Not at h
  obtain ⟨s, hs⟩ := h
  exact remedy_not_justified hX hE ⟨s, lt_of_le_of_ne (pair_le_expectation hX hE s) hs⟩ hrest hcomp hj

open Classical in

theorem justified_remedy_efficient_of_sharesGain {lX lE : C.Law} {bu se : W.Being} {v pX pE D : ℝ}
    {cost : C.State → ℝ} {t : Bool} {q : C.State → Bool} (hj : C.Justified lX) (hX : Plays C bu se v pX cost lX D t q)
    (hE : ExpectationPlays C bu se v pE cost lE) (hS : Contract.SharesGain C {bu, se} lX lE)
    (hbs : bu ≠ se) (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lX s b ≤ C.welfare lE s b) :
    ∀ s, C.welfare lX s bu + C.welfare lX s se = C.welfare lE s bu + C.welfare lE s se := by
  by_contra h
  push Not at h
  obtain ⟨s, hs⟩ := h
  have hle := pair_le_expectation hX hE
  have hpair : ∀ l s, Contract.total C {bu, se} l s = C.welfare l s bu + C.welfare l s se := fun l s => by
    rw [Contract.total, Finset.sum_pair hbs]
  refine hS.not_justified (fun s b hb => hrest s b ?_ ?_) ⟨s, ?_⟩ hj
  · exact fun e => hb (by simp [e])
  · exact fun e => hb (by simp [e])
  · rw [hpair, hpair]; exact lt_of_le_of_ne (hle s) hs

open Classical in

theorem justified_remedy_efficient_of_transfers {lX lE : C.Law} {bu se : W.Being} {v pX pE D : ℝ}
    {cost : C.State → ℝ} {t : Bool} {q : C.State → Bool} (hj : C.Justified lX) (hX : Plays C bu se v pX cost lX D t q)
    (hE : ExpectationPlays C bu se v pE cost lE) (hlE : lE ∈ C.feasible) (htr : Transfers C {bu, se})
    (hbs : bu ≠ se) (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lX s b ≤ C.welfare lE s b) :
    ∀ s, C.welfare lX s bu + C.welfare lX s se = C.welfare lE s bu + C.welfare lE s se :=
  justified_remedy_efficient_of_sharesGain hj hX hE (htr.sharesGain hlE fun s => by
    rw [Contract.total, Contract.total, Finset.sum_pair hbs, Finset.sum_pair hbs]; exact pair_le_expectation hX hE s)
    hbs hrest

theorem expectation_not_beaten {lX lE : C.Law} {bu se : W.Being} {v pX pE D : ℝ} {cost : C.State → ℝ}
    {t : Bool} {q : C.State → Bool} (hbs : bu ≠ se) (hch : C.chance bu = C.chance se)
    (hX : Plays C bu se v pX cost lX D t q) (hE : ExpectationPlays C bu se v pE cost lE)
    (hlt : ∃ s, C.welfare lX s bu + C.welfare lX s se < C.welfare lE s bu + C.welfare lE s se)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lX s b ≤ C.welfare lE s b) : ¬ C.Superior lX lE :=
  not_superior_of_lt chooser_id (value_id_lt_of_total hbs hch (pair_le_expectation hX hE) hlt hrest)

open Classical in

theorem damages_misallocate {lX lE : C.Law} {bu se : W.Being} {v pX pE D : ℝ} {cost : C.State → ℝ}
    (hX : Plays C bu se v pX cost lX D true fun s => decide (cost s ≤ D))
    (hE : ExpectationPlays C bu se v pE cost lE)
    (hc : ∃ s, D < cost s ∧ cost s < v ∨ v < cost s ∧ cost s ≤ D) :
    ∃ s, C.welfare lX s bu + C.welfare lX s se < C.welfare lE s bu + C.welfare lE s se := by
  obtain ⟨s, hs⟩ := hc
  refine ⟨s, ?_⟩
  rw [(hX s).1, (hX s).2, (hE s).1, (hE s).2, joint_eq, joint_eq]
  exact joint_lt_expectation hs

end Remedies

section Consent

theorem fraud {p v₀ c₀ k : ℝ} (hv : v₀ < p) (hk : 0 < k) (hng : v₀ ≤ c₀ + k) :
    v₀ - p < 0 ∧ (v₀ - p) + (p - c₀ - k) ≤ 0 ∧ -k < 0 :=
  ⟨by linarith, by linarith, by linarith⟩

theorem fraud_unravels {π v v₀ p : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π < 1) (hv₀ : v₀ < p) (hvp : p < v) :
    (1 - π) * (v - p) + π * (v₀ - p) ≤ (1 - π) * (v - p) ∧ 0 < (1 - π) * (v - p) := by
  constructor
  · nlinarith
  · exact mul_pos (by linarith) (by linarith)

theorem duress {h t k : ℝ} (hk : 0 < k) : ((-h ≤ -t) ↔ t ≤ h) ∧ -t + (t - k) < 0 ∧ -k < 0 :=
  ⟨⟨fun h' => by linarith, fun h' => by linarith⟩, by linarith, by linarith⟩

variable {W : World} {C : Contract W}

structure ConsentDefect (C : Contract W) (x y : W.Being) (lE lV : C.Law) : Prop where
  victim_low : ∀ s, C.bad s x → C.welfare lE s y ≤ C.welfare lV s x ∧ C.welfare lE s y ≤ C.welfare lV s y
  no_gain : ∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y ≤ C.welfare lV s x + C.welfare lV s y
  else_le : ∀ s, ¬ C.bad s x → C.welfare lE s x ≤ C.welfare lV s x ∧ C.welfare lE s y ≤ C.welfare lV s y
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lE s b ≤ C.welfare lV s b

variable {x y : W.Being} {lE lV : C.Law}

theorem ConsentDefect.pair (h : ConsentDefect C x y lE lV) (s : C.State) : PairNoBetter C lE lV x y s := by
  by_cases hs : C.bad s x
  · exact Or.inr ⟨Or.inl (h.victim_low s hs), h.no_gain s hs⟩
  · exact Or.inl (h.else_le s hs)

theorem ConsentDefect.prefers (h : ConsentDefect C x y lE lV) (hxy : x ≠ y) (hch : C.chance x = C.chance y) :
    C.Prefers lV lE :=
  prefers_of_pair hxy hch h.pair h.rest

theorem ConsentDefect.superior (h : ConsentDefect C x y lE lV) (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hx : W.actor x)
    (hloss : ∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y) :
    C.Superior lV lE := by
  obtain ⟨s, hs⟩ := exists_bad (C := C) hx
  exact superior_of_pair hxy hch h.pair h.rest ⟨s, hloss s hs⟩

theorem ConsentDefect.not_justified (h : ConsentDefect C x y lE lV) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) (hx : W.actor x)
    (hloss : ∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y)
    (hlV : lV ∈ C.feasible) : ¬ C.Justified lE := fun hj =>
  hj.2 lV hlV (h.superior hxy hch hx hloss)

end Consent

section Terms

theorem informed_agree {g h : ℝ} : (∃ ρ, h ≤ ρ ∧ ρ ≤ g) ↔ h ≤ g :=
  ⟨fun ⟨_, h1, h2⟩ => h1.trans h2, fun hg => ⟨h, le_rfl, hg⟩⟩

open Classical in

noncomputable def termGain (g h : ℝ) (E : Prop) : ℝ := if E ∧ 0 < g then g - h else 0

theorem termGain_le_veil (g h : ℝ) (E : Prop) : termGain g h E ≤ termGain g h (h ≤ g) := by
  unfold termGain
  by_cases h2 : h ≤ g ∧ 0 < g
  · rw [ite_eq_left h2]
    split_ifs
    · exact le_rfl
    · linarith [h2.1]
  · rw [ite_eq_right h2]
    split_ifs with h1
    · have : ¬ h ≤ g := fun hh => h2 ⟨hh, h1.2⟩
      linarith [not_le.1 this]
    · exact le_rfl

theorem enforce_all_loses {g h : ℝ} (hg : 0 < g) (hgh : g < h) : termGain g h True < termGain g h (h ≤ g) := by
  unfold termGain
  rw [ite_eq_left ⟨trivial, hg⟩, ite_eq_right fun h' => absurd h'.1 (not_le.2 hgh)]
  linarith

theorem enforce_none_loses {g h : ℝ} (h0 : 0 ≤ h) (hgh : h < g) : termGain g h False < termGain g h (h ≤ g) := by
  unfold termGain
  rw [ite_eq_right fun h' => h'.1, ite_eq_left ⟨hgh.le, by linarith⟩]
  linarith

open Classical in

noncomputable def termsValue (lam v h sF p : ℝ) : ℝ := if sF ≤ p then lam * v + (1 - lam) * (v - h) else v - h

theorem terms_unravel {lam v h sF : ℝ} (hfail : lam * v + (1 - lam) * (v - h) < sF) :
    ∀ p, p = termsValue lam v h sF p → p < sF := by
  intro p hp
  by_contra hc
  push Not at hc
  simp only [termsValue, hc, ↓reduceIte] at hp
  linarith

theorem terms_trade_iff {lam v h sF : ℝ} :
    (∃ p, p = termsValue lam v h sF p ∧ sF ≤ p) ↔ sF ≤ lam * v + (1 - lam) * (v - h) := by
  constructor
  · rintro ⟨p, hp, hsp⟩
    simp only [termsValue, hsp, ↓reduceIte] at hp
    linarith
  · intro hc
    refine ⟨lam * v + (1 - lam) * (v - h), ?_, hc⟩
    simp only [termsValue, hc, ↓reduceIte]

theorem terms_restored {lam v sF : ℝ} (hlam : 0 < lam) (hs : sF < v) : 0 < lam * (v - sF) :=
  mul_pos hlam (by linarith)

variable {W : World} {C : Contract W}

structure ExploitativeTerm (C : Contract W) (x y : W.Being) (g h : ℝ) (lA lT : C.Law) : Prop where
  drafter : ∀ s, C.welfare lA s x = C.welfare lT s x + g
  reader : ∀ s, C.welfare lA s y = C.welfare lT s y - h
  weaker : ∀ s, C.welfare lT s y - h ≤ C.welfare lT s x
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lA s b ≤ C.welfare lT s b

theorem ExploitativeTerm.superior {x y : W.Being} {g h : ℝ} {lA lT : C.Law}
    (hT : ExploitativeTerm C x y g h lA lT) (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g)
    (hgh : g < h) (hx : W.actor x) : C.Superior lT lA := by
  have hpair : ∀ s, PairNoBetter C lA lT x y s := fun s =>
    Or.inr ⟨Or.inl ⟨by rw [hT.reader]; exact hT.weaker s, by rw [hT.reader]; linarith⟩,
      by rw [hT.reader, hT.drafter]; linarith⟩
  obtain ⟨s, -⟩ := exists_bad (C := C) hx
  exact superior_of_pair hxy hch hpair hT.rest ⟨s, by rw [hT.reader, hT.drafter]; linarith⟩

theorem ExploitativeTerm.not_justified {x y : W.Being} {g h : ℝ} {lA lT : C.Law}
    (hT : ExploitativeTerm C x y g h lA lT) (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g)
    (hgh : g < h) (hx : W.actor x) (hlT : lT ∈ C.feasible) : ¬ C.Justified lA := fun hj =>
  hj.2 lT hlT (hT.superior hxy hch hg hgh hx)

theorem efficientTerm_paretoBetter {lT lN : C.Law} {x y : W.Being} {g h ρ : ℝ} (hxy : x ≠ y)
    (hdx : ∀ s, C.welfare lT s x = C.welfare lN s x + (g - ρ))
    (hdy : ∀ s, C.welfare lT s y = C.welfare lN s y + (ρ - h))
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lT s b) (hρ1 : h ≤ ρ) (hρ2 : ρ ≤ g)
    (hstrict : h < ρ ∨ ρ < g) (s₀ : C.State) : C.ParetoBetter lT lN :=
  Contract.paretoBetter_of_pair (fun s => by rw [hdx]; linarith) (fun s => by rw [hdy]; linarith) hrest
    ⟨s₀, hstrict.symm.imp (fun h1 => by rw [hdx]; linarith) fun h1 => by rw [hdy]; linarith⟩

end Terms

section Surrender

theorem holdout {v c μ : ℝ} (h : c < v + μ) : ¬ ∃ R, v + μ ≤ R ∧ R ≤ c := fun ⟨_, h1, h2⟩ => by linarith

variable {W : World} {C : Contract W}

open Classical in

structure Surrender (C : Contract W) (x y : W.Being) (v p : ℝ) (cost : C.State → ℝ) (z : W.Liberty)
    (lS lD : C.Law) : Prop where
  bound_y : ∀ s, C.welfare lS s y = p - cost s
  bound_x : ∀ s, C.welfare lS s x = v - p
  exit_y : ∀ s, C.welfare lD s y = sellerWelfare p (cost s) v true (decide (cost s ≤ v))
  exit_x : ∀ s, C.welfare lD s x = buyerPay v p v true (decide (cost s ≤ v))
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lS s b ≤ C.welfare lD s b
  curtails : ¬ C.free lS y z
  frees : C.free lD y z
  keeps : ∀ b w, C.free lS b w → C.free lD b w

variable {x y : W.Being} {v p : ℝ} {cost : C.State → ℝ} {z : W.Liberty} {lS lD : C.Law}

theorem Surrender.paretoBetter (h : Surrender C x y v p cost z lS lD) (hxy : x ≠ y) (hc : ∃ s, v < cost s) :
    C.ParetoBetter lD lS := by
  obtain ⟨s₁, hs⟩ := hc
  refine Contract.paretoBetter_of_pair (fun s => by rw [h.bound_x, h.exit_x, (exit_ge v p (cost s)).2])
    (fun s => by rw [h.bound_y, h.exit_y]; exact (exit_ge v p (cost s)).1) h.rest ⟨s₁, Or.inr ?_⟩
  rw [h.bound_y, h.exit_y, decide_eq_false (not_le.2 hs)]
  simp only [sellerWelfare]
  linarith

theorem Surrender.not_justified (h : Surrender C x y v p cost z lS lD) (hxy : x ≠ y) (hx : W.actor x)
    (habuse : ∀ s, C.bad s x → v < cost s) (hlD : lD ∈ C.feasible) : ¬ C.Justified lS := by
  obtain ⟨s, hs⟩ := exists_bad (C := C) hx
  exact fun hj => hj.2 lD hlD (Contract.superior_of_paretoBetter (h.paretoBetter hxy ⟨s, habuse s hs⟩))

theorem Surrender.freer (h : Surrender C x y v p cost z lS lD) :
    (∀ b w, C.free lS b w → C.free lD b w) ∧ C.free lD y z ∧ ¬ C.free lS y z :=
  ⟨h.keeps, h.frees, h.curtails⟩

theorem Surrender.breaks_rule {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    (h : Surrender C x y v p cost z lS lD) (hby : bySurrender lS y z) (hirr : irreversible lS y z) :
    ¬ NoSurrenderEnforced C bySurrender irreversible lS := fun hr => hr y z h.curtails hby hirr

theorem Surrender.reversible_ok {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    (h : Surrender C x y v p cost z lS lD) (hrev : ∀ b w, bySurrender lD b w → ¬ irreversible lD b w)
    (hby : bySurrender lS y z) (hirr : irreversible lS y z) :
    NoSurrenderEnforced C bySurrender irreversible lD ∧ ¬ NoSurrenderEnforced C bySurrender irreversible lS :=
  ⟨fun b w _ hb => hrev b w hb, h.breaks_rule hby hirr⟩

theorem Surrender.exit_justifiedWithin {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    (hrev : ∀ b w, bySurrender lD b w → ¬ irreversible lD b w) (hj : C.Justified lD) :
    C.JustifiedWithin {l | NoSurrenderEnforced C bySurrender irreversible l} lD :=
  justifiedWithin_of_justified hj fun b w _ hb => hrev b w hb

end Surrender

namespace Small

export Freedom.Small (B3 S4 kind3 world3 bad3 chance3 mk upto3 V3 value_mk valueP_mk not_superior_mk)

variable {L : Type} {feas : Set L} {w : L → S4 → B3 → ℝ} {fr : L → B3 → Unit → Prop}

theorem sum_states (f : S4 → ℝ) :
    ∑ s ∈ (mk L feas w fr).states, (mk L feas w fr).prob s * f s = ∑ s : S4, f s := by
  show ∑ s ∈ (Finset.univ : Finset S4), (1 : ℝ) * f s = _
  simp

theorem chance01 : (mk L feas w fr).chance 0 = (mk L feas w fr).chance 1 := by
  show chance3 0 = chance3 1
  simp [chance3]

inductive TLaw
  | none
  | restitution
  | expectation
  deriving DecidableEq

def tDmg : TLaw → ℝ
  | .none => 0
  | .restitution => 2
  | .expectation => 4

noncomputable def tMal (l : TLaw) (s : S4) : ℝ := if s.1 = 1 then 3 * (4 - tDmg l) else 0

def tTrust : TLaw → Bool
  | .none => false
  | _ => true

def tPerf : TLaw → S4 → Bool
  | .none, _ => false
  | .restitution, s => decide (s.1 = 0)
  | .expectation, _ => true

noncomputable def tW (l : TLaw) (s : S4) (b : B3) : ℝ :=
  if b = 0 then buyerPay 4 2 (tDmg l) (tTrust l) (tPerf l s)
  else if b = 1 then sellerWelfare 2 1 (tDmg l) (tTrust l) (tPerf l s) else 0

noncomputable abbrev trustM : Contract world3 := mk TLaw Set.univ tW fun _ _ _ => True

theorem trust_trade (l : TLaw) : Trade trustM 0 1 4 2 1 tDmg tMal tTrust tPerf l := by
  refine ⟨fun s q => ?_, fun t => ?_, fun s => by simp [tW], fun s => by simp [tW]⟩
  · rcases s with ⟨i, j⟩
    cases l <;> fin_cases i <;> fin_cases j <;> cases q <;> norm_num [sellerPay, tMal, tDmg, tPerf]
  · rw [sum_states, sum_states]
    cases l <;> cases t <;>
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, buyerPay, tDmg, tPerf, tTrust]

theorem trust_world :
    ¬ trustM.Justified .none ∧ trustM.ParetoBetter .expectation .restitution ∧
      trustM.ParetoBetter .expectation .none ∧ trustM.Justified .expectation := by
  have hse : world3.actor 1 := by decide
  have hrestNE : ∀ (l l' : TLaw) s b, b ≠ 0 → b ≠ 1 → trustM.welfare l s b ≤ trustM.welfare l' s b := by
    intro l l' s b h0 h1
    fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [tW]
  have hgood : ∀ (l : TLaw) s, ¬ trustM.bad s 1 → tMal l s = 0 := by
    intro l s hs
    have : s.1 ≠ 1 := fun h => hs (Or.inr ⟨h, rfl⟩)
    simp [tMal, this]
  have hnn : ∀ s, 0 ≤ tMal .none s := fun s => by unfold tMal; split_ifs <;> norm_num [tDmg]
  have hharm : ∀ s, tMal .expectation s ≤ 3 * (4 - tDmg .expectation) := fun s => by
    unfold tMal; split_ifs <;> norm_num [tDmg]
  have hER : trustM.ParetoBetter .expectation .restitution :=
    expectation_paretoBetter_restitution (trust_trade .restitution) (trust_trade .expectation) hse
      (by norm_num) (by norm_num) (hgood .restitution) rfl rfl 3 hharm
      ⟨((1 : Fin 2), (0 : Fin 2)), by decide⟩ (hrestNE _ _)
  have hEN : trustM.ParetoBetter .expectation .none :=
    enforcement_paretoBetter_expectation (trust_trade .none) (trust_trade .expectation) hse (by norm_num)
      (by norm_num) (by norm_num) hnn rfl rfl 3 hharm (hrestNE _ _)
  refine ⟨not_justified_no_enforcement (trust_trade .none) (trust_trade .restitution) (Set.mem_univ _) hse
    (by norm_num) (by norm_num) (by norm_num) hnn (hgood .restitution) rfl rfl (hrestNE _ _), hER, hEN,
    Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.not_superior_of_le hEN.1
  · exact Contract.not_superior_of_le hER.1
  · exact Contract.superior_irrefl _

noncomputable def tMal' (_ : TLaw) (s : S4) : ℝ := if s.1 = 1 then 5 else 0

def tPerf' : TLaw → S4 → Bool
  | .none, _ => false
  | _, s => decide (s.1 = 0)

noncomputable def tW' (l : TLaw) (s : S4) (b : B3) : ℝ :=
  if b = 0 then buyerPay 4 2 (tDmg l) (tTrust l) (tPerf' l s)
  else if b = 1 then sellerWelfare 2 1 (tDmg l) (tTrust l) (tPerf' l s) else 0

noncomputable abbrev trustM' : Contract world3 := mk TLaw Set.univ tW' fun _ _ _ => True

theorem trust_trade' (l : TLaw) : Trade trustM' 0 1 4 2 1 tDmg tMal' tTrust tPerf' l := by
  refine ⟨fun s q => ?_, fun t => ?_, fun s => by simp [tW'], fun s => by simp [tW']⟩
  · rcases s with ⟨i, j⟩
    cases l <;> fin_cases i <;> fin_cases j <;> cases q <;> norm_num [sellerPay, tMal', tDmg, tPerf']
  · rw [sum_states, sum_states]
    cases l <;> cases t <;>
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, buyerPay, tDmg, tPerf', tTrust]

theorem trust_world_malice :
    ¬ trustM'.Justified .none ∧ ¬ trustM'.Superior .expectation .none := by
  have hse : world3.actor 1 := by decide
  refine ⟨not_justified_no_enforcement (trust_trade' .none) (trust_trade' .restitution) (Set.mem_univ _) hse
    (by norm_num) (by norm_num) (by norm_num) (fun s => by unfold tMal'; split_ifs <;> norm_num)
    (fun s hs => by
      have : s.1 ≠ 1 := fun h => hs (Or.inr ⟨h, rfl⟩)
      simp [tMal', this]) rfl rfl
    (fun s b h0 h1 => by fin_cases b <;> simp_all [tW']), ?_⟩
  exact not_superior_mk ⟨fun x => min x 0, chooser_min 0, by
    norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, tW', buyerPay, sellerWelfare, tDmg, tPerf', tTrust]⟩

inductive RLaw
  | expectation
  | restitution
  | specific
  | compensated
  deriving DecidableEq

noncomputable def rCost (s : S4) : ℝ := if s.2 = 0 then 1 else if s.1 = 0 then 5 else 8

noncomputable def rPlay (D : ℝ) (q : S4 → Bool) (s : S4) (b : B3) : ℝ :=
  if b = 0 then buyerPay 6 4 D true (q s) else if b = 1 then sellerWelfare 4 (rCost s) D true (q s) else 0

noncomputable def rE : S4 → B3 → ℝ := rPlay 6 fun s => decide (rCost s ≤ 6)

noncomputable def rR : S4 → B3 → ℝ := rPlay 4 fun s => decide (rCost s ≤ 4)

noncomputable def rW : RLaw → S4 → B3 → ℝ
  | .expectation => rE
  | .restitution => rR
  | .specific => rPlay 0 fun _ => true
  | .compensated => fun s b => if b = 2 then 0 else rR s b + (rE s 0 + rE s 1 - (rR s 0 + rR s 1)) / 2

noncomputable abbrev remM (F : Set RLaw) : Contract world3 := mk RLaw F rW fun _ _ _ => True

theorem rem_expectation (F : Set RLaw) : ExpectationPlays (remM F) 0 1 6 4 rCost .expectation :=
  fun s => ⟨by simp [rW, rE, rPlay], by simp [rW, rE, rPlay]⟩

theorem rem_restitution (F : Set RLaw) :
    Plays (remM F) 0 1 6 4 rCost .restitution 4 true fun s => decide (rCost s ≤ 4) :=
  fun s => ⟨by simp [rW, rR, rPlay], by simp [rW, rR, rPlay]⟩

theorem rem_specific (F : Set RLaw) : Plays (remM F) 0 1 6 4 rCost .specific 0 true fun _ => true :=
  fun s => ⟨by simp [rW, rPlay], by simp [rW, rPlay]⟩

theorem rem_misallocates (F : Set RLaw) :
    ∃ s, (remM F).welfare .restitution s 0 + (remM F).welfare .restitution s 1 <
      (remM F).welfare .expectation s 0 + (remM F).welfare .expectation s 1 :=
  damages_misallocate (rem_restitution F) (rem_expectation F)
    ⟨((0 : Fin 2), (1 : Fin 2)), Or.inl ⟨by norm_num [rCost], by norm_num [rCost]⟩⟩

theorem rem_rest (F : Set RLaw) (l l' : RLaw) :
    ∀ s b, b ≠ 0 → b ≠ 1 → (remM F).welfare l s b ≤ (remM F).welfare l' s b := by
  intro s b h0 h1
  fin_cases b
  · exact absurd rfl h0
  · exact absurd rfl h1
  · cases l <;> cases l' <;> simp [rW, rE, rR, rPlay]

theorem remedies_without_compensation :
    (remM {.expectation, .restitution}).Justified .expectation ∧
      (remM {.expectation, .restitution}).Justified .restitution := by
  have hnb := expectation_not_beaten (C := remM {.expectation, .restitution}) (by decide) chance01
    (rem_restitution _) (rem_expectation _) (rem_misallocates _) (rem_rest _ _ _)
  refine ⟨⟨by simp, fun l' hl' => ?_⟩, ⟨by simp, fun l' hl' => ?_⟩⟩
  · rcases hl' with rfl | rfl
    · exact Contract.superior_irrefl _
    · exact hnb
  · rcases hl' with rfl | rfl
    · exact not_superior_mk ⟨fun x => min x 0, chooser_min 0, by
        norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, rW, rE, rR, rPlay, rCost, buyerPay, sellerWelfare]⟩
    · exact Contract.superior_irrefl _

theorem remedies_with_compensation :
    ¬ (remM Set.univ).Justified .restitution ∧ ¬ (remM Set.univ).Justified .specific := by
  refine ⟨remedy_not_justified (lC := .compensated) (rem_restitution _) (rem_expectation _) (rem_misallocates _)
    (rem_rest _ _ _) ⟨Set.mem_univ _, fun s => ⟨by simp [rW], by simp [rW], fun b h0 h1 => ?_⟩⟩, fun hj => ?_⟩
  · fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [rW, rE, rPlay]
  · exact hj.2 .expectation (Set.mem_univ _) (Contract.superior_of_paretoBetter
      (expectation_paretoBetter_specific (by decide) (rem_specific _) (rem_expectation _) (rem_rest _ _ _)
        ⟨((1 : Fin 2), (1 : Fin 2)), by norm_num [rCost]⟩))

inductive FLaw
  | enforce
  | voidable
  deriving DecidableEq

noncomputable def fW : FLaw → S4 → B3 → ℝ
  | .enforce, s, b => if b = 2 then 1 else if s.1 = 1 then (if b = 0 then -2 else 1) else 2
  | .voidable, s, b => if b = 2 then 1 else if s.1 = 1 then 0 else 2

noncomputable abbrev fraudM : Contract world3 := mk FLaw Set.univ fW fun _ _ _ => True

theorem fraud_world :
    ConsentDefect fraudM 1 0 .enforce .voidable ∧ ¬ fraudM.Justified .enforce ∧ fraudM.Justified .voidable := by
  have hbad : ∀ s, fraudM.bad s 1 → s.1 = 1 := fun s hs => by
    rcases hs with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact h
  have hD : ConsentDefect fraudM 1 0 .enforce .voidable := by
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s b h1 h0 => ?_⟩
    · have := hbad s hs; simp [fW, this]
    · have := hbad s hs; norm_num [fW, this]
    · have : s.1 ≠ 1 := fun h => hs (Or.inr ⟨h, rfl⟩)
      simp [fW, this]
    · fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · simp [fW]
  have hs := hD.superior (by decide) chance01.symm (by decide) (fun s hs => by
    have := hbad s hs; norm_num [fW, this])
  refine ⟨hD, fun hj => hj.2 .voidable (Set.mem_univ _) hs, Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_asymm hs
  · exact Contract.superior_irrefl _

inductive DLaw
  | all
  | veil
  | none
  deriving DecidableEq

noncomputable def dW : DLaw → S4 → B3 → ℝ
  | .all, _, b => if b = 0 then 1 else if b = 1 then 4 else 1
  | .veil, _, b => if b = 2 then 1 else 3
  | .none, _, b => if b = 2 then 1 else 2

noncomputable abbrev termsM : Contract world3 := mk DLaw Set.univ dW fun _ _ _ => True

theorem terms_world :
    ExploitativeTerm termsM 1 0 1 2 .all .veil ∧ ¬ termsM.Justified .all ∧ ¬ termsM.Justified .none ∧
      termsM.Justified .veil := by
  have hX : ExploitativeTerm termsM 1 0 1 2 .all .veil := by
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s b h1 h0 => ?_⟩
    · norm_num [dW]
    · norm_num [dW]
    · norm_num [dW]
    · fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · simp [dW]
  have hsup := hX.superior (by decide) chance01.symm (by norm_num) (by norm_num) (by decide)
  have hP : termsM.ParetoBetter .veil .none :=
    efficientTerm_paretoBetter (x := 1) (y := 0) (g := 3) (h := 1) (ρ := 2) (by decide)
      (fun s => by norm_num [dW]) (fun s => by norm_num [dW])
      (fun s b h1 h0 => by fin_cases b <;> simp_all [dW]) (by norm_num) (by norm_num) (Or.inl (by norm_num))
      ((0 : Fin 2), (0 : Fin 2))
  refine ⟨hX, fun hj => hj.2 .veil (Set.mem_univ _) hsup,
    fun hj => hj.2 .veil (Set.mem_univ _) (Contract.superior_of_paretoBetter hP), Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_asymm hsup
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_le hP.1

noncomputable def dW' : Bool → S4 → B3 → ℝ
  | true, _, b => if b = 0 then 10 else if b = 1 then 0 else 1
  | false, _, b => if b = 0 then 8 else if b = 1 then 1 else 1

noncomputable abbrev termsM' : Contract world3 := mk Bool Set.univ dW' fun _ _ _ => True

theorem terms_weaker_needed :
    (∀ s, termsM'.welfare false s 1 = termsM'.welfare true s 1 + 1) ∧
      (∀ s, termsM'.welfare false s 0 = termsM'.welfare true s 0 - 2) ∧
      ¬ (∀ s, termsM'.welfare true s 0 - 2 ≤ termsM'.welfare true s 1) ∧ termsM'.Justified false := by
  refine ⟨fun s => by norm_num [dW'], fun s => by norm_num [dW'], fun h => ?_, Set.mem_univ _, fun l' _ => ?_⟩
  · have := h ((0 : Fin 2), (0 : Fin 2))
    norm_num [dW'] at this
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨fun x => min x 1, chooser_min 1, by
        norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, dW']⟩

inductive SLaw
  | compel
  | exit
  | void
  deriving DecidableEq

noncomputable def sCost (s : S4) : ℝ := if s.1 = 1 then 9 / 2 else 1

noncomputable def sW : SLaw → S4 → B3 → ℝ
  | .compel, s, b => if b = 0 then 3 - sCost s else if b = 1 then 1 else 0
  | .exit, s, b => if b = 0 then sellerWelfare 3 (sCost s) 4 true (decide (sCost s ≤ 4))
      else if b = 1 then buyerPay 4 3 4 true (decide (sCost s ≤ 4)) else 0
  | .void, _, _ => 0

def sFree : SLaw → B3 → Unit → Prop
  | .compel, b, _ => b ≠ 0
  | _, _, _ => True

def sBy (l : SLaw) (b : B3) (_ : Unit) : Prop := l = .compel ∧ b = 0

def sIrr (l : SLaw) (b : B3) (_ : Unit) : Prop := l = .compel ∧ b = 0

noncomputable abbrev surM (F : Set SLaw) : Contract world3 := mk SLaw F sW sFree

theorem sur_premise (F : Set SLaw) : Surrender (surM F) 1 0 4 3 sCost () .compel .exit := by
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s b h1 h0 => ?_, ?_, trivial, fun b w _ => trivial⟩
  · simp [sW]
  · norm_num [sW]
  · simp [sW]
  · simp [sW]
  · fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [sW]
  · simp [sFree]

theorem surrender_world :
    ¬ (surM Set.univ).Justified .compel ∧ (surM Set.univ).FreestJustified .exit ∧
      (surM Set.univ).FreestJustified .void ∧
      (surM Set.univ).JustifiedWithin {l | NoSurrenderEnforced (surM Set.univ) sBy sIrr l} .exit ∧
      (surM Set.univ).JustifiedWithin {l | NoSurrenderEnforced (surM Set.univ) sBy sIrr l} .void ∧
      ¬ NoSurrenderEnforced (surM Set.univ) sBy sIrr .compel := by
  have hP := sur_premise Set.univ
  have hbad : ∀ s, (surM Set.univ).bad s 1 → 4 < sCost s := fun s hs => by
    rcases hs with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · simp [sCost, h]; norm_num
  have hPar := hP.paretoBetter (by decide) ⟨((1 : Fin 2), (0 : Fin 2)), hbad _ (Or.inr ⟨rfl, rfl⟩)⟩
  have hEx : (surM Set.univ).Justified .exit := by
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l'
    · exact Contract.not_superior_of_le hPar.1
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨id, chooser_id, by
        norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, sW, sCost, buyerPay, sellerWelfare]⟩
  have hVo : (surM Set.univ).Justified .void := by
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l'
    · exact not_superior_mk ⟨fun x => min x 0, chooser_min 0, by
        norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, sW, sCost]⟩
    · exact not_superior_mk ⟨fun x => min x 0, chooser_min 0, by
        norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, sW, sCost, buyerPay, sellerWelfare]⟩
    · exact Contract.superior_irrefl _
  have hruleEx : NoSurrenderEnforced (surM Set.univ) sBy sIrr .exit := fun b w hb _ _ => hb trivial
  have hruleVo : NoSurrenderEnforced (surM Set.univ) sBy sIrr .void := fun b w hb _ _ => hb trivial
  exact ⟨hP.not_justified (by decide) (by decide) hbad (Set.mem_univ _),
    freestJustified_of_free hEx fun _ _ => trivial, freestJustified_of_free hVo fun _ _ => trivial,
    justifiedWithin_of_justified hEx hruleEx, justifiedWithin_of_justified hVo hruleVo,
    hP.breaks_rule ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩

theorem irreversible_world :
    (surM {.compel, .void}).Justified .compel ∧ (surM {.compel, .void}).Justified .void ∧
      (surM {.compel, .void}).FreestJustified .void ∧ ¬ (surM {.compel, .void}).FreestJustified .compel ∧
      (surM {.compel, .void}).JustifiedWithin {l | NoSurrenderEnforced (surM {.compel, .void}) sBy sIrr l} .void ∧
      ¬ NoSurrenderEnforced (surM {.compel, .void}) sBy sIrr .compel := by
  have hC : (surM {.compel, .void}).Justified .compel := by
    refine ⟨by simp, fun l' hl' => ?_⟩
    rcases hl' with rfl | rfl
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨id, chooser_id, by norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, sW, sCost]⟩
  have hV : (surM {.compel, .void}).Justified .void := by
    refine ⟨by simp, fun l' hl' => ?_⟩
    rcases hl' with rfl | rfl
    · exact not_superior_mk ⟨fun x => min x 0, chooser_min 0, by
        norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, sW, sCost]⟩
    · exact Contract.superior_irrefl _
  have hP := sur_premise {.compel, .void}
  exact ⟨hC, hV, freestJustified_of_free hV fun _ _ => trivial,
    not_freestJustified_of_freer hV (fun _ _ _ => trivial) trivial hP.curtails,
    justifiedWithin_of_justified hV fun b w hb _ _ => hb trivial, hP.breaks_rule ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩

theorem irreversible_weighedStrict :
    Contract.WeighedFreedomStrict (surM {.compel, .void}) (fun _ _ => True) (fun _ _ _ => .void) .compel := by
  intro b x hb _
  have hb0 : b = 0 := by
    by_contra h
    exact hb h
  subst hb0
  refine Filter.Eventually.of_forall fun T => ?_
  rw [valueP_mk, value_mk]
  unfold Contract.judged
  norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, sW, sCost]

theorem irreversible_weighed :
    Contract.WeighedFreedom (surM {.compel, .void}) (fun _ _ => True) (fun _ _ _ => .void) .compel :=
  irreversible_weighedStrict.weighed

end Small

end Lex.Contracts

namespace Lex.Contracts
open Contract (PairNoBetter prefers_of_pair value_id_lt_of_total superior_of_pair not_superior_of_lt act_ne_of_lt
  exists_selfish exists_good exists_bad Compensable Transfers NoSurrenderEnforced justifiedWithin_of_justified
  not_freestJustified_of_freer freestJustified_of_free)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

open Classical in

theorem compensable_of_boundedTransfers {bu se : W.Being} (h : BoundedTransfers C {bu, se}) (hne : bu ≠ se) {lX lE : C.Law}
    (hlE : lE ∈ C.feasible)
    (hreach : ∀ s,
      Contract.WithinReach C s bu (C.welfare lX s bu + (C.welfare lE s bu + C.welfare lE s se -
        (C.welfare lX s bu + C.welfare lX s se)) / 2) ∧
      Contract.WithinReach C s se (C.welfare lX s se + (C.welfare lE s bu + C.welfare lE s se -
        (C.welfare lX s bu + C.welfare lX s se)) / 2)) : ∃ lC, Compensable C bu se lX lE lC :=
  h.compensable hne hlE hreach

end Lex.Contracts
