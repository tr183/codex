/-
Lex.BurdensFunds: the burden of proof with unequal costs, and the fine with a full-compensation fund, compared
exactly for every chooser.

Every result is in the general axiom system (`Contract`, every increasing concave chooser). Models show the
hypotheses are not vacuous.

(1) Who proves that a term could not be read (Chapter 3, Article V43; Courts K48(1)). On Lex.StandardsBurdens'
`BurdenK` (the claimant pays its cost of proof `kC` where the claim is valid, the defendant its cost `kD` where it is
not; equal positions and chances), the exact conditions for every chooser. Every chooser weakly prefers the burden on
the defendant exactly when the defendant's proof costs no more and its expected cost of proof is no greater
(`kD ≤ kC` and `kD · PN ≤ kC · PV`), or the defendant never has to prove (`prefers_onDefendant_iff`). Where the
defendant's proof costs more, expected costs do not decide: a cautious chooser, who values welfare only up to the
claimant's position after its cheaper proof, strictly prefers the claimant's burden however rare the valid claim.
Where the claim is genuinely uncertain, the defendant's burden is superior exactly when its proof costs no more, its
expected cost is no greater, and the two allocations are not an exact tie (`superior_onDefendant_iff`); the mirror
results for the claimant (`prefers_onClaimant_iff`, `superior_onClaimant_iff`); and neither is superior exactly when
the cheaper prover has the larger expected cost of proof, or costs and chances are equal (`neither_superior_iff`):
there both allocations are justified (`both_justified_iff`) and the choice is a tie-break. The instance of a claim
valid one time in ten, proved by the reader at 100 or by the drafter at 1: the drafter's burden is superior and the
reader's is not justified (`rare_claim_instance`, `burden_model`).

(2) The fine with a full-compensation fund (Chapter 4, Article R4(6)–(8)). `FundCase`: an offender, a victim made
whole by the victims' fund whatever the fine, and a payer of general revenue who receives the fines and funds the
gap (the budget identity of the core's `Fund.levy_eq_of_split`, `payer_welfare_of_fund`). Whether a crime is
committed and whether the offender is convicted may depend on the fine (deterrence). The victim drops out of the
comparison. With conduct and convictions fixed and every conviction for a committed crime, raising the fine is weakly
preferred by every chooser exactly when the payer, after funding the gap the lower fine leaves, is no better off than
the offender after the higher fine (`raise_prefers_iff_of_fixed`); otherwise the lower fine is superior
(`lower_superior_of_fixed`). With deterrence, the utilitarian prefers the raise exactly when it prevents some crime
(`util_raise_pos_iff`), so the lower fine is then never superior (`lower_not_superior_of_deters`); the raise is
superior where it prevents some crime and in no state leaves the worse-off of offender and payer lower
(`raise_superior_of_deters`). The instance: offender and victim at 100, payer at 1000, harm 100, fines 10 and 50,
conduct fixed: the lower fine is superior and the fine of 50 is not justified (`fund_instance`, `fund_model`).
-/
import Lex.StandardsBurdens

open Finset

namespace Lex.BurdensFunds

open StandardsBurdens

/-! ## 0. Two tools: preference as a sign of `delta`, and the chooser's loss of value -/

section Tools

variable {W : World} {C : Contract W}

/-- **Weak preference by every chooser is a sign condition** on `delta`, where two laws differ only on `S`. -/
theorem prefers_iff_delta {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) :
    C.Prefers l l' ↔ ∀ φ, Chooser φ → 0 ≤ Contract.delta C S φ l l' := by
  refine ⟨fun hp φ hφ => ?_, Contract.prefers_of_delta S hS⟩
  obtain ⟨T, h1, h2⟩ := ((hp.apply φ hφ).and (Contract.eventually_value_sub S hS φ)).exists
  linarith

/-- **Superiority is a sign condition** on `delta`: every chooser's is nonnegative and some chooser's positive. -/
theorem superior_iff_delta {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) :
    C.Superior l l' ↔ (∀ φ, Chooser φ → 0 ≤ Contract.delta C S φ l l') ∧
      ∃ φ, Chooser φ ∧ 0 < Contract.delta C S φ l l' := by
  rw [Contract.Superior, prefers_iff_delta S hS]
  refine and_congr_right fun _ => ⟨fun ⟨φ, hφ, hev⟩ => ?_, fun ⟨φ, hφ, h⟩ => ⟨φ, hφ, ?_⟩⟩
  · obtain ⟨T, h1, h2⟩ := (hev.and (Contract.eventually_value_sub S hS φ)).exists
    exact ⟨φ, hφ, by linarith⟩
  · exact (Contract.eventually_value_sub S hS φ).mono fun _ hT => by linarith

end Tools

/-- The chooser `φ`'s loss of value from a cost `k` at the position `w`. -/
noncomputable def loss (φ : ℝ → ℝ) (w k : ℝ) : ℝ := φ w - φ (w - k)

theorem loss_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) {w k : ℝ} (hk : 0 ≤ k) : 0 ≤ loss φ w k :=
  sub_nonneg.2 (hφ.1 (by linarith))

/-- **Larger costs weigh at least in proportion** (concavity): for `0 ≤ k ≤ k'`, `k' · L(k) ≤ k · L(k')`. -/
theorem loss_ratio {φ : ℝ → ℝ} (hφ : Chooser φ) {w k k' : ℝ} (hk : 0 ≤ k) (hkk : k ≤ k') :
    k' * loss φ w k ≤ k * loss φ w k' := by
  have h := Contract.chord hφ.2 (u := w - k') (t := w - k) (v := w) (by linarith) (by linarith)
  unfold loss
  nlinarith [h]

/-- The utilitarian's loss is the cost. -/
theorem loss_id (w k : ℝ) : loss id w k = k := by simp [loss]

/-- The cautious chooser that values welfare only up to `w - k` loses nothing from the cost `k`. -/
theorem loss_min_self {w k : ℝ} (hk : 0 ≤ k) : loss (fun x => min x (w - k)) w k = 0 := by
  simp only [loss, min_self, min_eq_right (by linarith : w - k ≤ w), sub_self]

/-- The same chooser loses `k' - k` from a larger cost `k'`. -/
theorem loss_min_of_le {w k k' : ℝ} (hk : 0 ≤ k) (hkk : k ≤ k') :
    loss (fun x => min x (w - k)) w k' = k' - k := by
  simp only [loss, min_eq_right (by linarith : w - k ≤ w), min_eq_left (by linarith : w - k' ≤ w - k)]
  ring

/-! ## 1. The burden of proof with unequal costs: exact conditions for every chooser -/

section Burden

variable {W : World} {C : Contract W}

namespace BK

open Classical in
/-- **The mirror of a burden case**: the defendant's denial as the claim. The claimant and defendant, the two laws,
and the two costs swap; the chance of the claim and of its negation swap (`PV_swap`, `PN_swap`). -/
noncomputable def swap (B : BurdenK C) : BurdenK C where
  claim s := ¬ B.claim s
  claimant := B.defendant
  defendant := B.claimant
  ne := B.ne.symm
  onClaimant := B.onDefendant
  onDefendant := B.onClaimant
  feasC := B.feasD
  feasD := B.feasC
  w := B.w
  kC := B.kD
  kD := B.kC
  kC_pos := B.kD_pos
  kD_pos := B.kC_pos
  chance_eq := B.chance_eq.symm
  welC_cl s := by rw [B.welD_df]; by_cases h : B.claim s <;> simp [h]
  welC_df s := B.welD_cl s
  welD_cl s := B.welC_df s
  welD_df s := by rw [B.welC_cl]; by_cases h : B.claim s <;> simp [h]
  other s b h1 h2 := (B.other s b h2 h1).symm

theorem PV_swap (B : BurdenK C) : (swap B).PV = B.PN := by
  classical
  unfold BurdenK.PV BurdenK.PN
  refine sum_congr rfl fun s _ => ?_
  by_cases h : B.claim s <;> simp [swap, h]

theorem PN_swap (B : BurdenK C) : (swap B).PN = B.PV := by
  classical
  unfold BurdenK.PV BurdenK.PN
  refine sum_congr rfl fun s _ => ?_
  by_cases h : B.claim s <;> simp [swap, h]

variable (B : BurdenK C)

open Classical in
theorem outside' : ∀ s b, b ∉ ({B.claimant, B.defendant} : Finset W.Being) →
    C.welfare B.onDefendant s b = C.welfare B.onClaimant s b := fun _ _ hb => B.outside hb

open Classical in
/-- `delta` in terms of the losses of value. -/
theorem delta_loss (φ : ℝ → ℝ) : Contract.delta C {B.claimant, B.defendant} φ B.onDefendant B.onClaimant =
    C.chance B.claimant * (loss φ B.w B.kC * B.PV - loss φ B.w B.kD * B.PN) := B.delta_eq φ

open Classical in
/-- **When the defendant proves no more expensively** (every chooser): every chooser weakly prefers the burden on the
defendant exactly when its expected cost of proof is no greater, `kD · PN ≤ kC · PV`. Where costs are unequal, the
comparison of expected costs decides for every chooser, not only the utilitarian: concavity makes the larger cost
weigh at least in proportion. -/
theorem prefers_onDefendant_iff_of_le (hk : B.kD ≤ B.kC) :
    C.Prefers B.onDefendant B.onClaimant ↔ B.kD * B.PN ≤ B.kC * B.PV := by
  rw [prefers_iff_delta _ (outside' B)]
  constructor
  · intro h
    have := h id chooser_id
    rw [delta_loss, loss_id, loss_id] at this
    have := (mul_nonneg_iff_of_pos_left (C.chance_pos B.claimant)).1 this
    linarith
  · intro h φ hφ
    rw [delta_loss]
    refine mul_nonneg (C.chance_pos _).le ?_
    have r := loss_ratio hφ (w := B.w) B.kD_pos.le hk
    have l0 := loss_nonneg hφ (w := B.w) B.kD_pos.le
    have a1 := mul_le_mul_of_nonneg_right r B.PV_nonneg
    have a2 := mul_le_mul_of_nonneg_left h l0
    have : 0 ≤ B.kD * (loss φ B.w B.kC * B.PV - loss φ B.w B.kD * B.PN) := by nlinarith
    exact nonneg_of_mul_nonneg_right (by linarith) B.kD_pos

open Classical in
/-- **When the defendant proves more expensively** (every chooser): every chooser weakly prefers the burden on the
defendant only where the claim is never invalid (`PN = 0`). Otherwise the chooser that values welfare only up to the
claimant's position after its cheaper proof strictly prefers the claimant's burden, however rarely the claim is
valid. -/
theorem prefers_onDefendant_iff_of_lt (hk : B.kC < B.kD) :
    C.Prefers B.onDefendant B.onClaimant ↔ B.PN = 0 := by
  rw [prefers_iff_delta _ (outside' B)]
  constructor
  · intro h
    have := h _ (chooser_min (B.w - B.kC))
    rw [delta_loss, loss_min_self B.kC_pos.le, loss_min_of_le B.kC_pos.le hk.le] at this
    have h2 := (mul_nonneg_iff_of_pos_left (C.chance_pos B.claimant)).1 this
    have : (B.kD - B.kC) * B.PN ≤ 0 := by linarith
    have := nonpos_of_mul_nonpos_right this (by linarith)
    linarith [B.PN_nonneg]
  · intro h φ hφ
    rw [delta_loss, h, mul_zero, sub_zero]
    exact mul_nonneg (C.chance_pos _).le (mul_nonneg (loss_nonneg hφ B.kC_pos.le) B.PV_nonneg)

open Classical in
/-- **Every chooser weakly prefers the burden on the defendant exactly when** its proof costs no more and its
expected cost of proof is no greater, or it never has to prove (Chapter 3, Article V43; Courts K48(1)). -/
theorem prefers_onDefendant_iff :
    C.Prefers B.onDefendant B.onClaimant ↔ (B.kD ≤ B.kC ∧ B.kD * B.PN ≤ B.kC * B.PV) ∨ B.PN = 0 := by
  rcases le_or_gt B.kD B.kC with hk | hk
  · rw [(prefers_onDefendant_iff_of_le B) hk]
    constructor
    · exact fun h => Or.inl ⟨hk, h⟩
    · rintro (h | h)
      · exact h.2
      · rw [h, mul_zero]; exact mul_nonneg B.kC_pos.le B.PV_nonneg
  · rw [(prefers_onDefendant_iff_of_lt B) hk]
    constructor
    · exact Or.inr
    · rintro (h | h)
      · exact absurd h.1 (not_le.2 hk)
      · exact h

open Classical in
/-- **Every chooser weakly prefers the burden on the claimant exactly when** its proof costs no more and its expected
cost of proof is no greater, or it never has to prove (the mirror of `prefers_onDefendant_iff`). -/
theorem prefers_onClaimant_iff :
    C.Prefers B.onClaimant B.onDefendant ↔ (B.kC ≤ B.kD ∧ B.kC * B.PV ≤ B.kD * B.PN) ∨ B.PV = 0 := by
  have := prefers_onDefendant_iff (swap B)
  rw [PV_swap, PN_swap] at this
  exact this

open Classical in
/-- **The burden on the defendant is superior exactly when** (every chooser; the claim genuinely uncertain, valid
and invalid each with positive chance) the defendant's proof costs no more, its expected cost of proof is no greater,
and the two are not an exact tie (the defendant's proof strictly cheaper, or the claim strictly more likely valid
than not). Where the defendant's proof is strictly cheaper and the expected costs are equal, the utilitarian is
indifferent and a cautious chooser decides for the defendant's burden. -/
theorem superior_onDefendant_iff (hV : 0 < B.PV) (hN : 0 < B.PN) :
    C.Superior B.onDefendant B.onClaimant ↔
      B.kD ≤ B.kC ∧ B.kD * B.PN ≤ B.kC * B.PV ∧ (B.kD < B.kC ∨ B.PN < B.PV) := by
  have hc := C.chance_pos B.claimant
  constructor
  · intro hs
    have hp := (prefers_onDefendant_iff B).1 hs.1
    rcases hp with ⟨hk, hu⟩ | h0
    · refine ⟨hk, hu, ?_⟩
      by_contra hne
      push Not at hne
      have hk' : B.kD = B.kC := le_antisymm hk hne.1
      obtain ⟨φ, hφ, hpos⟩ := ((superior_iff_delta _ (outside' B)).1 hs).2
      rw [delta_loss, hk'] at hpos
      have l0 := loss_nonneg hφ (w := B.w) B.kC_pos.le
      have : loss φ B.w B.kC * B.PV - loss φ B.w B.kC * B.PN ≤ 0 := by nlinarith
      nlinarith
    · exact absurd h0 hN.ne'
  · rintro ⟨hk, hu, hs⟩
    refine (superior_iff_delta _ (outside' B)).2 ⟨(prefers_iff_delta _ (outside' B)).1
      (((prefers_onDefendant_iff_of_le B) hk).2 hu), ?_⟩
    rcases hs with hlt | hlt
    · refine ⟨_, chooser_min (B.w - B.kD), ?_⟩
      rw [delta_loss, loss_min_self B.kD_pos.le, loss_min_of_le B.kD_pos.le hk]
      have := mul_pos (sub_pos.2 hlt) hV
      nlinarith
    · refine ⟨id, chooser_id, ?_⟩
      rw [delta_loss, loss_id, loss_id]
      have := mul_lt_mul_of_pos_left hlt B.kD_pos
      have := mul_le_mul_of_nonneg_right hk B.PV_nonneg
      nlinarith

open Classical in
/-- **The burden on the claimant is superior exactly when** (every chooser; the claim genuinely uncertain) the
claimant's proof costs no more, its expected cost of proof is no greater, and the two are not an exact tie. -/
theorem superior_onClaimant_iff (hV : 0 < B.PV) (hN : 0 < B.PN) :
    C.Superior B.onClaimant B.onDefendant ↔
      B.kC ≤ B.kD ∧ B.kC * B.PV ≤ B.kD * B.PN ∧ (B.kC < B.kD ∨ B.PV < B.PN) := by
  have := superior_onDefendant_iff (swap B) (by rw [PV_swap]; exact hN)
    (by rw [PN_swap]; exact hV)
  rw [PV_swap, PN_swap] at this
  exact this

open Classical in
/-- **The split region, exactly** (every chooser; the claim genuinely uncertain). Neither allocation is superior
exactly when the party whose proof is cheaper has the larger expected cost of proof (the utilitarian then prefers the
dearer prover, a cautious chooser the cheaper), or costs and chances are both equal. -/
theorem neither_superior_iff (hV : 0 < B.PV) (hN : 0 < B.PN) :
    (¬ C.Superior B.onDefendant B.onClaimant ∧ ¬ C.Superior B.onClaimant B.onDefendant) ↔
      (B.kD < B.kC ∧ B.kC * B.PV < B.kD * B.PN) ∨ (B.kC < B.kD ∧ B.kD * B.PN < B.kC * B.PV) ∨
        (B.kD = B.kC ∧ B.PN = B.PV) := by
  rw [(superior_onDefendant_iff B) hV hN, (superior_onClaimant_iff B) hV hN]
  have hD := B.kD_pos
  have hC := B.kC_pos
  rcases lt_trichotomy B.kD B.kC with hk | hk | hk
  · constructor
    · rintro ⟨h1, -⟩
      left
      refine ⟨hk, ?_⟩
      by_contra h
      exact h1 ⟨hk.le, by linarith, Or.inl hk⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · refine ⟨fun ⟨_, h2, _⟩ => by linarith, fun ⟨h1, _⟩ => by linarith⟩
      · exact absurd h (not_lt.2 hk.le)
      · exact absurd h hk.ne
  · rw [hk]
    constructor
    · rintro ⟨h1, h2⟩
      right; right
      refine ⟨rfl, ?_⟩
      rcases lt_trichotomy B.PN B.PV with hp | hp | hp
      · exact absurd ⟨le_rfl, by nlinarith, Or.inr hp⟩ h1
      · exact hp
      · exact absurd ⟨le_rfl, by nlinarith, Or.inr hp⟩ h2
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hp⟩)
      · exact absurd h (lt_irrefl _)
      · exact absurd h (lt_irrefl _)
      · rw [hp]
        exact ⟨fun ⟨_, _, h⟩ => by rcases h with h | h <;> exact lt_irrefl _ h,
          fun ⟨_, _, h⟩ => by rcases h with h | h <;> exact lt_irrefl _ h⟩
  · constructor
    · rintro ⟨-, h2⟩
      right; left
      refine ⟨hk, ?_⟩
      by_contra h
      exact h2 ⟨hk.le, by linarith, Or.inl hk⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd h (not_lt.2 hk.le)
      · refine ⟨fun ⟨h1, _⟩ => by linarith, fun ⟨_, h2, _⟩ => by linarith⟩
      · exact absurd h hk.ne'

open Classical in
/-- **Justified allocations** where the two allocations are the only feasible laws: the defendant's burden is
justified exactly when the claimant's is not superior to it, and conversely. -/
theorem justified_onDefendant_iff (hall : ∀ l ∈ C.feasible, l = B.onClaimant ∨ l = B.onDefendant) :
    C.Justified B.onDefendant ↔ ¬ C.Superior B.onClaimant B.onDefendant := by
  refine ⟨fun h => h.2 _ B.feasC, fun h => ⟨B.feasD, fun l hl hs => ?_⟩⟩
  rcases hall l hl with rfl | rfl
  · exact h hs
  · exact Contract.superior_irrefl _ hs

open Classical in
theorem justified_onClaimant_iff (hall : ∀ l ∈ C.feasible, l = B.onClaimant ∨ l = B.onDefendant) :
    C.Justified B.onClaimant ↔ ¬ C.Superior B.onDefendant B.onClaimant := by
  refine ⟨fun h => h.2 _ B.feasD, fun h => ⟨B.feasC, fun l hl hs => ?_⟩⟩
  rcases hall l hl with rfl | rfl
  · exact Contract.superior_irrefl _ hs
  · exact h hs

open Classical in
/-- **Both allocations are justified exactly in the split region** (every chooser; the claim genuinely uncertain;
the two allocations the only feasible laws). There the veil leaves the choice open and a rule that picks one is a
tie-break. -/
theorem both_justified_iff (hV : 0 < B.PV) (hN : 0 < B.PN)
    (hall : ∀ l ∈ C.feasible, l = B.onClaimant ∨ l = B.onDefendant) :
    (C.Justified B.onDefendant ∧ C.Justified B.onClaimant) ↔
      (B.kD < B.kC ∧ B.kC * B.PV < B.kD * B.PN) ∨ (B.kC < B.kD ∧ B.kD * B.PN < B.kC * B.PV) ∨
        (B.kD = B.kC ∧ B.PN = B.PV) := by
  rw [(justified_onDefendant_iff B) hall, (justified_onClaimant_iff B) hall, and_comm]
  exact (neither_superior_iff B) hV hN

open Classical in
/-- **A rare claim with a dear proof** (every chooser): a claim valid one time in ten (`PN = 9 · PV`), proved by the
claimant at 100 or by the defendant at 1. The defendant's burden is superior and the claimant's is not justified,
although the claim is the less likely one: the rule that burdens the party with the less likely claim fails where
costs are unequal. -/
theorem rare_claim_instance (hV : 0 < B.PV) (hN : B.PN = 9 * B.PV) (hkC : B.kC = 100) (hkD : B.kD = 1) :
    C.Superior B.onDefendant B.onClaimant ∧ ¬ C.Justified B.onClaimant := by
  have hs : C.Superior B.onDefendant B.onClaimant :=
    ((superior_onDefendant_iff B) hV (by rw [hN]; linarith)).2
      ⟨by rw [hkC, hkD]; norm_num, by rw [hkC, hkD, hN]; nlinarith, Or.inl (by rw [hkC, hkD]; norm_num)⟩
  exact ⟨hs, Contract.not_justified_of_superior B.feasD hs⟩

end BK

end Burden

/-! ## 2. The fine with a full-compensation fund -/

section Fund

variable {W : World}

/-- **The payer's welfare under the victims' fund** (the core's `Fund`): with one victim and one payer of general
revenue, the victim paid the rest of its loss `h - x` and the rest of the fine `F - x` paid into the fund, the payer
ends at its position less `h - F`, whatever the split `x`. This is the payer's welfare in `FundCase` where a crime is
committed and punished. -/
theorem payer_welfare_of_fund {C : Contract W} (K : Fund C) {l : C.Law} {s : C.State} {v p : W.Being}
    (hvic : K.victims = {v}) (hpay : K.payers = {p}) (hvp : v ≠ p) {h F x wP : ℝ}
    (hbase : K.base l s p = wP) (hpo : K.payout l s v = h - x) (hff : K.fromFines l s = F - x) :
    C.welfare l s p = wP - (h - F) := by
  have hl := K.levy_eq_of_split hvic hpo hff
  rw [hpay, sum_singleton] at hl
  have h0 : K.payout l s p = 0 := K.payout_out l s p (by rw [hvic, mem_singleton]; exact hvp.symm)
  rw [K.welfare_eq, hbase, h0, hl]
  ring

open Classical in
/-- **A fine with a full-compensation fund, with deterrence** (premise; Chapter 4, Article R4(6)–(8)). The laws
compared differ only in the fine `F`, from a set `fines`. Under the fine `F`, the crime is committed in the states
`commits F` and the offender is convicted in the states `convicted F` (both may respond to the fine: deterrence); a
conviction costs the offender the fine. The victim is made whole by the victims' fund in every state, whatever the
fine. The payer of general revenue receives every fine paid and funds the rest of the victim's compensation: it
bears the harm where the crime is committed and gains the fine where there is a conviction (the budget identity
`payer_welfare_of_fund`). Offender and payer have equal chances; nobody else is affected by the fine. -/
structure FundCase (C : Contract W) where
  offender : W.Being
  victim : W.Being
  payer : W.Being
  ne_ov : offender ≠ victim
  ne_op : offender ≠ payer
  ne_vp : victim ≠ payer
  fines : Set ℝ
  law : ℝ → C.Law
  law_feasible : ∀ F ∈ fines, law F ∈ C.feasible
  wO : ℝ
  wV : ℝ
  wP : ℝ
  harm : ℝ
  harm_pos : 0 < harm
  commits : ℝ → C.State → Prop
  convicted : ℝ → C.State → Prop
  chance_eq : C.chance offender = C.chance payer
  wel_off : ∀ F ∈ fines, ∀ s, C.welfare (law F) s offender = wO - if convicted F s then F else 0
  wel_vic : ∀ F ∈ fines, ∀ s, C.welfare (law F) s victim = wV
  wel_pay : ∀ F ∈ fines, ∀ s, C.welfare (law F) s payer =
    wP - (if commits F s then harm else 0) + if convicted F s then F else 0
  wel_other : ∀ F ∈ fines, ∀ F' ∈ fines, ∀ s b, b ≠ offender → b ≠ victim → b ≠ payer →
    C.welfare (law F) s b = C.welfare (law F') s b

namespace FundCase

variable {C : Contract W} (P : FundCase C)

open Classical in
/-- The offender's welfare under the fine `F`. -/
noncomputable def off (F : ℝ) (s : C.State) : ℝ := P.wO - if P.convicted F s then F else 0

open Classical in
/-- The payer's welfare under the fine `F`. -/
noncomputable def pay (F : ℝ) (s : C.State) : ℝ :=
  P.wP - (if P.commits F s then P.harm else 0) + if P.convicted F s then F else 0

open Classical in
/-- Two fines differ only for the offender and the payer: the victim is made whole under both. -/
theorem outside {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) : ∀ s b,
    b ∉ ({P.offender, P.payer} : Finset W.Being) → C.welfare (P.law F') s b = C.welfare (P.law F) s b := by
  intro s b hb
  simp only [mem_insert, mem_singleton, not_or] at hb
  by_cases hv : b = P.victim
  · rw [hv, P.wel_vic _ hF', P.wel_vic _ hF]
  · exact P.wel_other _ hF' _ hF s b hb.1 hv hb.2

open Classical in
/-- **What raising the fine from `F` to `F'` is worth** (every chooser): the offender's and the payer's changes of
value, state by state. -/
theorem delta_eq {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) (φ : ℝ → ℝ) :
    Contract.delta C {P.offender, P.payer} φ (P.law F') (P.law F) = C.chance P.offender *
      ∑ s ∈ C.states, C.prob s * ((φ (P.off F' s) + φ (P.pay F' s)) - (φ (P.off F s) + φ (P.pay F s))) := by
  unfold Contract.delta
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_pair P.ne_op, P.wel_off _ hF', P.wel_off _ hF, P.wel_pay _ hF', P.wel_pay _ hF, ← P.chance_eq]
  simp only [off, pay]
  ring

/-- Under a fine `F'`, the pair of offender and payer is **no worse than** under `F` in the state `s`: the worse-off
of the two is no lower and their total is no lower. -/
def Dom (F' F : ℝ) (s : C.State) : Prop :=
  min (P.off F s) (P.pay F s) ≤ min (P.off F' s) (P.pay F' s) ∧ P.off F s + P.pay F s ≤ P.off F' s + P.pay F' s

/-- Two beings: a pair whose worse-off is no lower and whose total is no lower is weakly better for every chooser. -/
theorem pair_le {φ : ℝ → ℝ} (hφ : Chooser φ) {a b a' b' : ℝ} (hm : min a b ≤ min a' b')
    (hs : a + b ≤ a' + b') : φ a + φ b ≤ φ a' + φ b' := by
  have h1 : min a b ≤ a' := hm.trans (min_le_left _ _)
  have h2 : min a b ≤ b' := hm.trans (min_le_right _ _)
  have hsum : min a b + max a b ≤ a' + b' := by rw [min_add_max]; exact hs
  have := Contract.spread_le hφ h1 h2 hsum
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h] at this; linarith
  · rw [min_eq_right h, max_eq_left h] at this; linarith

open Classical in
/-- **State by state, no worse makes weakly preferred** (every chooser). -/
theorem prefers_of_dom {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) (hd : ∀ s, P.Dom F' F s) :
    C.Prefers (P.law F') (P.law F) := by
  rw [prefers_iff_delta _ (P.outside hF hF')]
  intro φ hφ
  rw [P.delta_eq hF hF']
  refine mul_nonneg (C.chance_pos _).le (sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le ?_)
  exact sub_nonneg.2 (pair_le hφ (hd s).1 (hd s).2)

open Classical in
/-- The utilitarian's gain from raising the fine is the expected harm the raise prevents. -/
theorem delta_id {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) :
    Contract.delta C {P.offender, P.payer} id (P.law F') (P.law F) = C.chance P.offender *
      ∑ s ∈ C.states, C.prob s * ((if P.commits F s then P.harm else 0) - if P.commits F' s then P.harm else 0) := by
  rw [P.delta_eq hF hF']
  congr 1
  refine sum_congr rfl fun s _ => ?_
  simp only [id, off, pay]
  ring

open Classical in
/-- **The utilitarian prefers the raise exactly when it prevents some crime** (deterrence monotone: no crime
committed under the higher fine that is not committed under the lower). -/
theorem util_raise_pos_iff {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines)
    (hdet : ∀ s, P.commits F' s → P.commits F s) :
    0 < Contract.delta C {P.offender, P.payer} id (P.law F') (P.law F) ↔
      ∃ s, P.commits F s ∧ ¬ P.commits F' s := by
  rw [P.delta_id hF hF']
  have hterm : ∀ s, 0 ≤ C.prob s * ((if P.commits F s then P.harm else 0) - if P.commits F' s then P.harm else 0) := by
    intro s
    refine mul_nonneg (C.prob_pos s).le ?_
    by_cases h1 : P.commits F' s
    · simp [h1, hdet s h1]
    · by_cases h2 : P.commits F s <;> simp [h1, h2, P.harm_pos.le]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have : ∑ s ∈ C.states, C.prob s * ((if P.commits F s then P.harm else 0) -
        if P.commits F' s then P.harm else 0) = 0 := by
      refine sum_eq_zero fun s _ => ?_
      by_cases h1 : P.commits F s
      · simp [h1, hn s h1]
      · have : ¬ P.commits F' s := fun h' => h1 (hdet s h')
        simp [h1, this]
    rw [this, mul_zero] at h
    exact lt_irrefl _ h
  · rintro ⟨s₀, h1, h2⟩
    refine mul_pos (C.chance_pos _) (sum_pos' (fun s _ => hterm s) ⟨s₀, C.mem_states s₀, ?_⟩)
    simp only [h1, h2, ite_true, ite_false, sub_zero]
    exact mul_pos (C.prob_pos s₀) P.harm_pos

open Classical in
/-- **A raise that deters is never rejected for the lower fine** (every chooser): where the higher fine prevents some
crime, the lower fine is not superior to it. -/
theorem lower_not_superior_of_deters {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines)
    (hdet : ∀ s, P.commits F' s → P.commits F s) (hs : ∃ s, P.commits F s ∧ ¬ P.commits F' s) :
    ¬ C.Superior (P.law F) (P.law F') :=
  Contract.not_superior_of_delta _ (P.outside hF hF') chooser_id ((P.util_raise_pos_iff hF hF' hdet).2 hs)

open Classical in
/-- **The raise with deterrence is superior** (every chooser) where it prevents some crime and in no state leaves
the worse-off of offender and payer lower. -/
theorem raise_superior_of_deters {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines)
    (hdet : ∀ s, P.commits F' s → P.commits F s)
    (hmin : ∀ s, min (P.off F s) (P.pay F s) ≤ min (P.off F' s) (P.pay F' s))
    (hs : ∃ s, P.commits F s ∧ ¬ P.commits F' s) :
    C.Superior (P.law F') (P.law F) := by
  refine ⟨P.prefers_of_dom hF hF' fun s => ⟨hmin s, ?_⟩, id, chooser_id,
    (Contract.eventually_value_sub _ (P.outside hF hF') id).mono fun _ hT => by
      linarith [(P.util_raise_pos_iff hF hF' hdet).2 hs]⟩
  simp only [off, pay]
  by_cases h1 : P.commits F' s
  · simp [h1, hdet s h1]
  · by_cases h2 : P.commits F s <;> simp [h1, h2, P.harm_pos.le]

/-! ### Conduct and convictions fixed -/

open Classical in
/-- The payer's position before fines in the state `s`: its own, less the harm where a crime is committed. -/
noncomputable def base (F : ℝ) (s : C.State) : ℝ := P.wP - if P.commits F s then P.harm else 0

open Classical in
/-- **The raise, conduct fixed, sufficient** (every chooser weakly): where neither conduct nor convictions respond
to the fine, and in every state with a conviction the payer, after funding the gap the lower fine leaves, is no
better off than the offender after the higher fine, every chooser weakly prefers the raise. -/
theorem raise_prefers_of_fixed {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) (hFF : F ≤ F')
    (hc : ∀ s, P.commits F' s ↔ P.commits F s) (hv : ∀ s, P.convicted F' s ↔ P.convicted F s)
    (hpoor : ∀ s, P.convicted F s → P.base F s + F ≤ P.wO - F') :
    C.Prefers (P.law F') (P.law F) := by
  refine P.prefers_of_dom hF hF' fun s => ?_
  simp only [Dom, off, pay, hc s, hv s]
  by_cases h : P.convicted F s
  · have := hpoor s h
    simp only [base] at this
    simp only [h, ite_true]
    refine ⟨?_, by linarith⟩
    exact (min_le_right _ _).trans (le_min (by linarith) (by linarith))
  · simp [h]

open Classical in
/-- **The lower fine, conduct fixed, sufficient** (every chooser weakly): where neither conduct nor convictions
respond to the fine, and in every state with a conviction the offender after the higher fine is no better off than
the payer after funding the gap the lower fine leaves, every chooser weakly prefers the lower fine. -/
theorem lower_prefers_of_fixed {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) (hFF : F ≤ F')
    (hc : ∀ s, P.commits F' s ↔ P.commits F s) (hv : ∀ s, P.convicted F' s ↔ P.convicted F s)
    (hrich : ∀ s, P.convicted F s → P.wO - F' ≤ P.base F s + F) :
    C.Prefers (P.law F) (P.law F') := by
  refine P.prefers_of_dom hF' hF fun s => ?_
  simp only [Dom, off, pay, hc s, hv s]
  by_cases h : P.convicted F s
  · have := hrich s h
    simp only [base] at this
    simp only [h, ite_true]
    refine ⟨?_, by linarith⟩
    exact (min_le_left _ _).trans (le_min (by linarith) (by linarith))
  · simp [h]

open Classical in
/-- **The lower fine, conduct fixed, superior** (every chooser): as `lower_prefers_of_fixed`, the higher fine
strictly higher, and in some state with a conviction the offender after the higher fine strictly worse off than the
payer after funding the lower fine's gap. The chooser that values welfare only up to the worse-off's position under
the lower fine strictly prefers it; the utilitarian is indifferent (a pure transfer). -/
theorem lower_superior_of_fixed {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) (hFF : F < F')
    (hc : ∀ s, P.commits F' s ↔ P.commits F s) (hv : ∀ s, P.convicted F' s ↔ P.convicted F s)
    (hrich : ∀ s, P.convicted F s → P.wO - F' ≤ P.base F s + F)
    (hs : ∃ s, P.convicted F s ∧ P.wO - F' < P.base F s + F) :
    C.Superior (P.law F) (P.law F') := by
  have hp := P.lower_prefers_of_fixed hF hF' hFF.le hc hv hrich
  obtain ⟨s₀, hv₀, hlt⟩ := hs
  refine (superior_iff_delta _ (P.outside hF' hF)).2 ⟨(prefers_iff_delta _ (P.outside hF' hF)).1 hp, _,
    chooser_min (min (P.wO - F) (P.base F s₀ + F)), ?_⟩
  rw [P.delta_eq hF' hF]
  set c := min (P.wO - F) (P.base F s₀ + F)
  have hterm : ∀ s, 0 ≤ C.prob s * ((min (P.off F s) c + min (P.pay F s) c) -
      (min (P.off F' s) c + min (P.pay F' s) c)) := by
    intro s
    refine mul_nonneg (C.prob_pos s).le (sub_nonneg.2 (pair_le (chooser_min c) ?_ ?_))
    · simp only [off, pay, hc s, hv s]
      by_cases h : P.convicted F s
      · have := hrich s h
        simp only [base] at this
        simp only [h, ite_true]
        exact (min_le_left _ _).trans (le_min (by linarith) (by linarith))
      · simp [h]
    · simp only [off, pay, hc s, hv s]
      split_ifs <;> linarith
  refine mul_pos (C.chance_pos _) (sum_pos' (fun s _ => hterm s) ⟨s₀, C.mem_states s₀, ?_⟩)
  refine mul_pos (C.prob_pos s₀) ?_
  have e1 : P.off F s₀ = P.wO - F := by simp [off, hv₀]
  have e2 : P.pay F s₀ = P.base F s₀ + F := by simp [pay, base, hv₀]
  have e3 : P.off F' s₀ = P.wO - F' := by simp [off, (hv s₀).2 hv₀]
  have e4 : P.pay F' s₀ = P.base F s₀ + F' := by simp [pay, base, (hv s₀).2 hv₀, hc s₀]
  rw [e1, e2, e3, e4]
  have c1 : c ≤ P.wO - F := min_le_left _ _
  have c2 : c ≤ P.base F s₀ + F := min_le_right _ _
  have c3 : P.wO - F' < c := lt_min (by linarith) hlt
  rw [min_eq_right c1, min_eq_right c2, min_eq_left c3.le, min_eq_right (by linarith : c ≤ P.base F s₀ + F')]
  linarith

open Classical in
/-- **The raise, conduct fixed, superior** (every chooser): as `raise_prefers_of_fixed`, the higher fine strictly
higher, and in some state with a conviction the payer after funding the lower fine's gap strictly worse off than the
offender after the higher fine. -/
theorem raise_superior_of_fixed {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) (hFF : F < F')
    (hc : ∀ s, P.commits F' s ↔ P.commits F s) (hv : ∀ s, P.convicted F' s ↔ P.convicted F s)
    (hpoor : ∀ s, P.convicted F s → P.base F s + F ≤ P.wO - F')
    (hs : ∃ s, P.convicted F s ∧ P.base F s + F < P.wO - F') :
    C.Superior (P.law F') (P.law F) := by
  have hp := P.raise_prefers_of_fixed hF hF' hFF.le hc hv hpoor
  obtain ⟨s₀, hv₀, hlt⟩ := hs
  refine (superior_iff_delta _ (P.outside hF hF')).2 ⟨(prefers_iff_delta _ (P.outside hF hF')).1 hp, _,
    chooser_min (min (P.wO - F') (P.base F s₀ + F')), ?_⟩
  rw [P.delta_eq hF hF']
  set c := min (P.wO - F') (P.base F s₀ + F')
  have hterm : ∀ s, 0 ≤ C.prob s * ((min (P.off F' s) c + min (P.pay F' s) c) -
      (min (P.off F s) c + min (P.pay F s) c)) := by
    intro s
    refine mul_nonneg (C.prob_pos s).le (sub_nonneg.2 (pair_le (chooser_min c) ?_ ?_))
    · simp only [off, pay, hc s, hv s]
      by_cases h : P.convicted F s
      · have := hpoor s h
        simp only [base] at this
        simp only [h, ite_true]
        exact (min_le_right _ _).trans (le_min (by linarith) (by linarith))
      · simp [h]
    · simp only [off, pay, hc s, hv s]
      split_ifs <;> linarith
  refine mul_pos (C.chance_pos _) (sum_pos' (fun s _ => hterm s) ⟨s₀, C.mem_states s₀, ?_⟩)
  refine mul_pos (C.prob_pos s₀) ?_
  have e1 : P.off F s₀ = P.wO - F := by simp [off, hv₀]
  have e2 : P.pay F s₀ = P.base F s₀ + F := by simp [pay, base, hv₀]
  have e3 : P.off F' s₀ = P.wO - F' := by simp [off, (hv s₀).2 hv₀]
  have e4 : P.pay F' s₀ = P.base F s₀ + F' := by simp [pay, base, (hv s₀).2 hv₀, hc s₀]
  rw [e1, e2, e3, e4]
  have c1 : c ≤ P.wO - F' := min_le_left _ _
  have c2 : c ≤ P.base F s₀ + F' := min_le_right _ _
  have c3 : P.base F s₀ + F < c := lt_min hlt (by linarith)
  rw [min_eq_right c1, min_eq_right c2, min_eq_left c3.le, min_eq_right (by linarith : c ≤ P.wO - F)]
  linarith

open Classical in
/-- **The raise, conduct fixed, exactly** (every chooser; Chapter 4, Article R4(6)–(8)). Where neither conduct nor
convictions respond to the fine, every conviction is for a committed crime, and some conviction happens, every
chooser weakly prefers raising the fine from `F` to `F'` exactly when the payer, after funding the gap the lower
fine leaves (`wP - harm + F`), is no better off than the offender after the higher fine (`wO - F'`). Otherwise the
lower fine is superior (`lower_superior_of_fixed`). -/
theorem raise_prefers_iff_of_fixed {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) (hFF : F < F')
    (hc : ∀ s, P.commits F' s ↔ P.commits F s) (hv : ∀ s, P.convicted F' s ↔ P.convicted F s)
    (hguilty : ∀ s, P.convicted F s → P.commits F s) (hsome : ∃ s, P.convicted F s) :
    C.Prefers (P.law F') (P.law F) ↔ P.wP - P.harm + F ≤ P.wO - F' := by
  have hb : ∀ s, P.convicted F s → P.base F s = P.wP - P.harm := fun s h => by simp [base, hguilty s h]
  constructor
  · intro hp
    by_contra hn
    push Not at hn
    obtain ⟨s₀, h₀⟩ := hsome
    have hs := P.lower_superior_of_fixed hF hF' hFF hc hv (fun s h => by rw [hb s h]; linarith)
      ⟨s₀, h₀, by rw [hb s₀ h₀]; linarith⟩
    exact Contract.not_prefers_of_superior hs hp
  · intro h
    exact P.raise_prefers_of_fixed hF hF' hFF.le hc hv fun s hs => by rw [hb s hs]; linarith

open Classical in
/-- **The lower fine, conduct fixed, exactly** (every chooser): under the hypotheses of `raise_prefers_iff_of_fixed`,
every chooser weakly prefers the lower fine exactly when the offender after the higher fine is no better off than the
payer after funding the lower fine's gap. -/
theorem lower_prefers_iff_of_fixed {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) (hFF : F < F')
    (hc : ∀ s, P.commits F' s ↔ P.commits F s) (hv : ∀ s, P.convicted F' s ↔ P.convicted F s)
    (hguilty : ∀ s, P.convicted F s → P.commits F s) (hsome : ∃ s, P.convicted F s) :
    C.Prefers (P.law F) (P.law F') ↔ P.wO - F' ≤ P.wP - P.harm + F := by
  have hb : ∀ s, P.convicted F s → P.base F s = P.wP - P.harm := fun s h => by simp [base, hguilty s h]
  constructor
  · intro hp
    by_contra hn
    push Not at hn
    obtain ⟨s₀, h₀⟩ := hsome
    have hs := P.raise_superior_of_fixed hF hF' hFF hc hv (fun s h => by rw [hb s h]; linarith)
      ⟨s₀, h₀, by rw [hb s₀ h₀]; linarith⟩
    exact Contract.not_prefers_of_superior hs hp
  · intro h
    exact P.lower_prefers_of_fixed hF hF' hFF.le hc hv fun s hs => by rw [hb s hs]; linarith

open Classical in
/-- **A rich payer and a compensated victim** (every chooser): offender at 100, payer at 1000, harm 100, fines 10 and
50, conduct and convictions fixed, every conviction for a committed crime, some conviction. The lower fine is
superior and the fine of 50 (half the harm, which the offender can pay) is not justified: raising it only moves 40
from the offender to a much richer payer. -/
theorem fund_instance (h10 : (10 : ℝ) ∈ P.fines) (h50 : (50 : ℝ) ∈ P.fines) (hO : P.wO = 100) (hP : P.wP = 1000)
    (hH : P.harm = 100) (hc : ∀ s, P.commits 50 s ↔ P.commits 10 s) (hv : ∀ s, P.convicted 50 s ↔ P.convicted 10 s)
    (hguilty : ∀ s, P.convicted 10 s → P.commits 10 s) (hsome : ∃ s, P.convicted 10 s) :
    C.Superior (P.law 10) (P.law 50) ∧ ¬ C.Justified (P.law 50) := by
  have hb : ∀ s, P.convicted 10 s → P.base 10 s = P.wP - P.harm := fun s h => by simp [base, hguilty s h]
  obtain ⟨s₀, h₀⟩ := hsome
  have hs := P.lower_superior_of_fixed h10 h50 (by norm_num) hc hv
    (fun s h => by rw [hb s h, hO, hP, hH]; norm_num) ⟨s₀, h₀, by rw [hb s₀ h₀, hO, hP, hH]; norm_num⟩
  exact ⟨hs, Contract.not_justified_of_superior (P.law_feasible _ h10) hs⟩

end FundCase

end Fund

/-! ## 3. Models: the hypotheses are not vacuous -/

section Models

/-! ### The burden model -/

variable (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal)

open Classical in
/-- Welfare in the burden model: person `0` is the reader, person `1` the drafter. The claim that the reader could not
read the term is valid in the states `(j, true)`, of weight 1, and invalid in `(j, false)`, of weight 9. Under the
reader's burden (`true`) the reader pays 100 to prove a valid claim; under the drafter's (`false`) the drafter pays 1
to prove that the term could be read. -/
noncomputable def burW (l : Bool) (s : Fin 2 × Bool) (b : Fin 2) : ℝ :=
  if l then 0 - (if b = 0 ∧ s.2 = true then 100 else 0) else 0 - (if b = 1 ∧ s.2 = false then 1 else 0)

/-- The burden model's contract: two persons of any kinds. -/
noncomputable abbrev burC : Contract (Worlds.pers 2 kd hna) :=
  Criminal.mk2T Bool Bool (fun x => if x then 1 else 9) (fun x => by split_ifs <;> norm_num) burW
    (fun _ _ => True)

open Classical in
/-- The burden model as a `BurdenK`. -/
noncomputable def burB : BurdenK (burC kd hna) where
  claim s := s.2 = true
  claimant := 0
  defendant := 1
  ne := show (0 : Fin 2) ≠ 1 from by decide
  onClaimant := true
  onDefendant := false
  feasC := Set.mem_univ _
  feasD := Set.mem_univ _
  w := 0
  kC := 100
  kD := 1
  kC_pos := by norm_num
  kD_pos := one_pos
  chance_eq := rfl
  welC_cl s := by
    show burW true s 0 = _
    simp [burW]
  welC_df s := by
    show burW true s 1 = _
    simp [burW]
  welD_cl s := by
    show burW false s 0 = _
    simp [burW]
  welD_df s := by
    show burW false s 1 = _
    rcases s with ⟨j, x⟩
    cases x <;> simp [burW]
  other s b h0 h1 := by
    exfalso
    fin_cases b <;> simp_all

open Classical in
/-- **The burden model** (persons of every kind): a claim valid one time in ten, proved by the reader at 100 or by
the drafter at 1; the drafter's burden is superior and the reader's is not justified. -/
theorem burden_model : ∃ (C : Contract (Worlds.pers 2 kd hna)) (B : BurdenK C),
    B.PN = 9 * B.PV ∧ 0 < B.PV ∧ B.kC = 100 ∧ B.kD = 1 ∧
      C.Superior B.onDefendant B.onClaimant ∧ ¬ C.Justified B.onClaimant := by
  have hV : (burB kd hna).PV = 2 := by
    unfold BurdenK.PV
    norm_num [burB]
    erw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_two]
  have hN : (burB kd hna).PN = 18 := by
    unfold BurdenK.PN
    norm_num [burB]
    erw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_two]
  have hPN : (burB kd hna).PN = 9 * (burB kd hna).PV := by rw [hV, hN]; norm_num
  have hpos : 0 < (burB kd hna).PV := by rw [hV]; norm_num
  exact ⟨_, burB kd hna, hPN, hpos, rfl, rfl, BK.rare_claim_instance (burB kd hna) hpos hPN rfl rfl⟩

/-! ### The fund model -/

variable (kd3 : Fin 3 → Kind) (hna3 : ∀ b, kd3 b ≠ .animal)

/-- The fine of a law in the fund model: 50 (`true`) or 10 (`false`). -/
def fundFine (l : Bool) : ℝ := if l then 50 else 10

open Classical in
/-- Welfare in the fund model: person `0` the offender (at 100, pays the fine), person `1` the victim (at 100,
harmed by 100 and made whole by the fund), person `2` the payer of general revenue (at 1000, funds the gap
`100 - fine`). The crime is committed and punished in every state: conduct is fixed. -/
noncomputable def fundW (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 0 then 100 - fundFine l else if b = 1 then 100 else 1000 - 100 + fundFine l

/-- The fund model's contract: three persons of any kinds. -/
noncomputable abbrev fundC : Contract (Worlds.pers 3 kd3 hna3) :=
  Worlds.mk3 (kd := kd3) (hna := hna3) Unit Bool Unit fundW (fun _ _ _ => ()) (fun _ _ => True)

open Classical in
/-- The fund model as a `FundCase`: fines 10 and 50, the law of the fine `F` the one with fine 50 exactly when
`F = 50`. -/
noncomputable def fundP : FundCase (fundC kd3 hna3) where
  offender := 0
  victim := 1
  payer := 2
  ne_ov := show (0 : Fin 3) ≠ 1 from by decide
  ne_op := show (0 : Fin 3) ≠ 2 from by decide
  ne_vp := show (1 : Fin 3) ≠ 2 from by decide
  fines := {10, 50}
  law F := decide (F = 50)
  law_feasible _ _ := Set.mem_univ _
  wO := 100
  wV := 100
  wP := 1000
  harm := 100
  harm_pos := by norm_num
  commits _ _ := True
  convicted _ _ := True
  chance_eq := rfl
  wel_off F hF s := by
    show fundW _ s 0 = _
    rcases hF with rfl | rfl <;> norm_num [fundW, fundFine]
  wel_vic F hF s := by
    show fundW (decide (F = 50)) s 1 = 100
    simp [fundW]
  wel_pay F hF s := by
    show fundW _ s 2 = _
    rcases hF with rfl | rfl <;> norm_num [fundW, fundFine]
  wel_other F _ F' _ s b h0 h1 h2 := by
    exfalso
    fin_cases b <;> simp_all

/-- **The fund model** (persons of every kind): offender and victim at 100, payer at 1000, harm 100, fines 10 and
50, conduct fixed. The fine of 50 is half the harm and within the offender's means, the fine Article R4(6) raises to;
the lower fine is superior to it, and it is not justified. -/
theorem fund_model : ∃ (C : Contract (Worlds.pers 3 kd3 hna3)) (P : FundCase C),
    (10 : ℝ) ∈ P.fines ∧ (50 : ℝ) ∈ P.fines ∧ (50 : ℝ) = min P.wO (P.harm / 2) ∧
      C.Superior (P.law 10) (P.law 50) ∧ ¬ C.Justified (P.law 50) := by
  have h10 : (10 : ℝ) ∈ (fundP kd3 hna3).fines := Or.inl rfl
  have h50 : (50 : ℝ) ∈ (fundP kd3 hna3).fines := Or.inr rfl
  refine ⟨_, fundP kd3 hna3, h10, h50, by show (50 : ℝ) = min 100 (100 / 2); norm_num,
    (fundP kd3 hna3).fund_instance h10 h50 rfl rfl rfl (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (fun _ _ => trivial) ⟨((0 : Fin 3), ()), trivial⟩⟩

end Models

end Lex.BurdensFunds
