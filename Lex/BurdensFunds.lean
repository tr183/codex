import Lex.StandardsBurdens
import Lex.GeneralTheorems
import Lex.General.Thresholds

open Finset

namespace Lex.BurdensFunds

open StandardsBurdens

section Tools

variable {W : World} {C : Contract W}

theorem prefers_iff_delta {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) :
    C.Prefers l l' ↔ ∀ φ, Chooser φ → 0 ≤ Contract.delta C S φ l l' :=
  General.prefers_iff_delta S hS

theorem superior_iff_delta {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) :
    C.Superior l l' ↔ (∀ φ, Chooser φ → 0 ≤ Contract.delta C S φ l l') ∧
      ∃ φ, Chooser φ ∧ 0 < Contract.delta C S φ l l' :=
  General.superior_iff_delta S hS

end Tools

noncomputable def loss (φ : ℝ → ℝ) (w k : ℝ) : ℝ := φ w - φ (w - k)

theorem loss_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) {w k : ℝ} (hk : 0 ≤ k) : 0 ≤ loss φ w k :=
  sub_nonneg.2 (hφ.1 (by linarith))

theorem loss_ratio {φ : ℝ → ℝ} (hφ : Chooser φ) {w k k' : ℝ} (hk : 0 ≤ k) (hkk : k ≤ k') :
    k' * loss φ w k ≤ k * loss φ w k' :=
  Chooser.drop_ratio hφ w hk hkk

theorem loss_id (w k : ℝ) : loss id w k = k := by simp [loss]

theorem loss_min_self {w k : ℝ} (hk : 0 ≤ k) : loss (fun x => min x (w - k)) w k = 0 := by
  simp only [loss, min_self, min_eq_right (by linarith : w - k ≤ w), sub_self]

theorem loss_min_of_le {w k k' : ℝ} (hk : 0 ≤ k) (hkk : k ≤ k') :
    loss (fun x => min x (w - k)) w k' = k' - k := by
  simp only [loss, min_eq_right (by linarith : w - k ≤ w), min_eq_left (by linarith : w - k' ≤ w - k)]
  ring

section Burden

variable {W : World} {C : Contract W}

namespace BK

open Classical in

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

theorem delta_loss (φ : ℝ → ℝ) : Contract.delta C {B.claimant, B.defendant} φ B.onDefendant B.onClaimant =
    C.chance B.claimant * (loss φ B.w B.kC * B.PV - loss φ B.w B.kD * B.PN) := B.delta_eq φ

open Classical in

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

theorem prefers_onClaimant_iff :
    C.Prefers B.onClaimant B.onDefendant ↔ (B.kC ≤ B.kD ∧ B.kC * B.PV ≤ B.kD * B.PN) ∨ B.PV = 0 := by
  have := prefers_onDefendant_iff (swap B)
  rw [PV_swap, PN_swap] at this
  exact this

open Classical in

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

theorem superior_onClaimant_iff (hV : 0 < B.PV) (hN : 0 < B.PN) :
    C.Superior B.onClaimant B.onDefendant ↔
      B.kC ≤ B.kD ∧ B.kC * B.PV ≤ B.kD * B.PN ∧ (B.kC < B.kD ∨ B.PV < B.PN) := by
  have := superior_onDefendant_iff (swap B) (by rw [PV_swap]; exact hN)
    (by rw [PN_swap]; exact hV)
  rw [PV_swap, PN_swap] at this
  exact this

open Classical in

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

theorem justified_onDefendant_iff (hall : ∀ l ∈ C.feasible, l = B.onClaimant ∨ l = B.onDefendant) :
    C.Justified B.onDefendant ↔ ¬ C.Superior B.onClaimant B.onDefendant :=
  General.justified_iff_of_pair B.feasD B.feasC fun l hl => (hall l hl).symm

open Classical in

theorem justified_onClaimant_iff (hall : ∀ l ∈ C.feasible, l = B.onClaimant ∨ l = B.onDefendant) :
    C.Justified B.onClaimant ↔ ¬ C.Superior B.onDefendant B.onClaimant :=
  General.justified_iff_of_pair B.feasC B.feasD hall

open Classical in

theorem both_justified_iff (hV : 0 < B.PV) (hN : 0 < B.PN)
    (hall : ∀ l ∈ C.feasible, l = B.onClaimant ∨ l = B.onDefendant) :
    (C.Justified B.onDefendant ∧ C.Justified B.onClaimant) ↔
      (B.kD < B.kC ∧ B.kC * B.PV < B.kD * B.PN) ∨ (B.kC < B.kD ∧ B.kD * B.PN < B.kC * B.PV) ∨
        (B.kD = B.kC ∧ B.PN = B.PV) := by
  rw [(justified_onDefendant_iff B) hall, (justified_onClaimant_iff B) hall, and_comm]
  exact (neither_superior_iff B) hV hN

open Classical in

theorem rare_claim_instance (hV : 0 < B.PV) (hN : B.PN = 9 * B.PV) (hkC : B.kC = 100) (hkD : B.kD = 1) :
    C.Superior B.onDefendant B.onClaimant ∧ ¬ C.Justified B.onClaimant := by
  have hs : C.Superior B.onDefendant B.onClaimant :=
    ((superior_onDefendant_iff B) hV (by rw [hN]; linarith)).2
      ⟨by rw [hkC, hkD]; norm_num, by rw [hkC, hkD, hN]; nlinarith, Or.inl (by rw [hkC, hkD]; norm_num)⟩
  exact ⟨hs, Contract.not_justified_of_superior B.feasD hs⟩

end BK

end Burden

section Fund

variable {W : World}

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

theorem prevented_pos_iff {C : Contract W} {c harm : ℝ} (hc : 0 < c) (hharm : 0 < harm) {A A' : C.State → Prop}
    (hdet : ∀ s, A' s → A s) :
    0 < c * ∑ s ∈ C.states, C.prob s * ((if A s then harm else 0) - if A' s then harm else 0) ↔
      ∃ s, A s ∧ ¬ A' s := by
  have hterm : ∀ s, 0 ≤ C.prob s * ((if A s then harm else 0) - if A' s then harm else 0) := by
    intro s
    refine mul_nonneg (C.prob_pos s).le ?_
    by_cases h1 : A' s
    · simp [h1, hdet s h1]
    · by_cases h2 : A s <;> simp [h1, h2, hharm.le]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have : ∑ s ∈ C.states, C.prob s * ((if A s then harm else 0) - if A' s then harm else 0) = 0 := by
      refine sum_eq_zero fun s _ => ?_
      by_cases h1 : A s
      · simp [h1, hn s h1]
      · have : ¬ A' s := fun h' => h1 (hdet s h')
        simp [h1, this]
    rw [this, mul_zero] at h
    exact lt_irrefl _ h
  · rintro ⟨s₀, h1, h2⟩
    refine mul_pos hc (sum_pos' (fun s _ => hterm s) ⟨s₀, C.mem_states s₀, ?_⟩)
    simp only [h1, h2, ite_true, ite_false, sub_zero]
    exact mul_pos (C.prob_pos s₀) hharm

open Classical in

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

noncomputable def off (F : ℝ) (s : C.State) : ℝ := P.wO - if P.convicted F s then F else 0

open Classical in

noncomputable def pay (F : ℝ) (s : C.State) : ℝ :=
  P.wP - (if P.commits F s then P.harm else 0) + if P.convicted F s then F else 0

open Classical in

theorem outside {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) : ∀ s b,
    b ∉ ({P.offender, P.payer} : Finset W.Being) → C.welfare (P.law F') s b = C.welfare (P.law F) s b := by
  intro s b hb
  simp only [mem_insert, mem_singleton, not_or] at hb
  by_cases hv : b = P.victim
  · rw [hv, P.wel_vic _ hF', P.wel_vic _ hF]
  · exact P.wel_other _ hF' _ hF s b hb.1 hv hb.2

open Classical in

theorem delta_eq {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) (φ : ℝ → ℝ) :
    Contract.delta C {P.offender, P.payer} φ (P.law F') (P.law F) = C.chance P.offender *
      ∑ s ∈ C.states, C.prob s * ((φ (P.off F' s) + φ (P.pay F' s)) - (φ (P.off F s) + φ (P.pay F s))) := by
  unfold Contract.delta
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_pair P.ne_op, P.wel_off _ hF', P.wel_off _ hF, P.wel_pay _ hF', P.wel_pay _ hF, ← P.chance_eq]
  simp only [off, pay]
  ring

def Dom (F' F : ℝ) (s : C.State) : Prop :=
  min (P.off F s) (P.pay F s) ≤ min (P.off F' s) (P.pay F' s) ∧ P.off F s + P.pay F s ≤ P.off F' s + P.pay F' s

theorem pair_le {φ : ℝ → ℝ} (hφ : Chooser φ) {a b a' b' : ℝ} (hm : min a b ≤ min a' b')
    (hs : a + b ≤ a' + b') : φ a + φ b ≤ φ a' + φ b' :=
  General.Thresholds.pair_le hφ hm hs

open Classical in

theorem prefers_of_dom {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) (hd : ∀ s, P.Dom F' F s) :
    C.Prefers (P.law F') (P.law F) := by
  rw [prefers_iff_delta _ (P.outside hF hF')]
  intro φ hφ
  rw [P.delta_eq hF hF']
  refine mul_nonneg (C.chance_pos _).le (sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le ?_)
  exact sub_nonneg.2 (pair_le hφ (hd s).1 (hd s).2)

open Classical in

theorem delta_id {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) :
    Contract.delta C {P.offender, P.payer} id (P.law F') (P.law F) = C.chance P.offender *
      ∑ s ∈ C.states, C.prob s * ((if P.commits F s then P.harm else 0) - if P.commits F' s then P.harm else 0) := by
  rw [P.delta_eq hF hF']
  congr 1
  refine sum_congr rfl fun s _ => ?_
  simp only [id, off, pay]
  ring

open Classical in

theorem util_raise_pos_iff {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines)
    (hdet : ∀ s, P.commits F' s → P.commits F s) :
    0 < Contract.delta C {P.offender, P.payer} id (P.law F') (P.law F) ↔
      ∃ s, P.commits F s ∧ ¬ P.commits F' s := by
  rw [P.delta_id hF hF']
  exact prevented_pos_iff (C.chance_pos _) P.harm_pos hdet

open Classical in

theorem lower_not_superior_of_deters {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines)
    (hdet : ∀ s, P.commits F' s → P.commits F s) (hs : ∃ s, P.commits F s ∧ ¬ P.commits F' s) :
    ¬ C.Superior (P.law F) (P.law F') :=
  Contract.not_superior_of_delta _ (P.outside hF hF') chooser_id ((P.util_raise_pos_iff hF hF' hdet).2 hs)

open Classical in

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

open Classical in

noncomputable def base (F : ℝ) (s : C.State) : ℝ := P.wP - if P.commits F s then P.harm else 0

open Classical in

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

section Models

variable (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal)

open Classical in

noncomputable def burW (l : Bool) (s : Fin 2 × Bool) (b : Fin 2) : ℝ :=
  if l then 0 - (if b = 0 ∧ s.2 = true then 100 else 0) else 0 - (if b = 1 ∧ s.2 = false then 1 else 0)

noncomputable abbrev burC : Contract (Worlds.pers 2 kd hna) :=
  Criminal.mk2T Bool Bool (fun x => if x then 1 else 9) (fun x => by split_ifs <;> norm_num) burW
    (fun _ _ => True)

open Classical in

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

variable (kd3 : Fin 3 → Kind) (hna3 : ∀ b, kd3 b ≠ .animal)

def fundFine (l : Bool) : ℝ := if l then 50 else 10

open Classical in

noncomputable def fundW (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 0 then 100 - fundFine l else if b = 1 then 100 else 1000 - 100 + fundFine l

noncomputable abbrev fundC : Contract (Worlds.pers 3 kd3 hna3) :=
  Worlds.mk3 (kd := kd3) (hna := hna3) Unit Bool Unit fundW (fun _ _ _ => ()) (fun _ _ => True)

open Classical in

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
