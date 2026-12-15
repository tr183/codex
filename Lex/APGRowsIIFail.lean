import Lex.APGRowsII
import Lex.RankedRules
import Lex.VeilAnimals
import Lex.BurdensFunds
import Lex.CriminalGaps
import Lex.RetreatRegion
import Lex.RegulationMenu
import Lex.Defences
import Lex.Concentration
import Lex.ConflictOfLaws
import Lex.ChecksOrder
import Lex.JointSociety

open Finset Filter

namespace Lex
namespace APGRowsIIFail

open HybridRisk APBridge APBridgeII APCommonFactor APGRows APGRowsII

section Tools

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

def COFor (C : Contract W) (cap : W.Being → Prop) (l l' : C.Law) : Prop :=
  ∀ b, cap b → ConductOnly C (C.welfare l) b ∨ ∀ s, C.welfare l s b = C.welfare l' s b

theorem coFor_of_co {l l' : C.Law} (h : CO C cap l) : COFor C cap l l' := fun b hb => Or.inl (h b hb)

theorem coFor_of_sep (hs : Sep C) (l l' : C.Law) : COFor C cap l l' := coFor_of_co (co_of_sep hs cap l)

theorem posF_sub_le_of_coFor {φ : ℝ → ℝ} (hφ : Chooser φ) {l l' : C.Law} (h : COFor C cap l l') (b : W.Being) :
    posF C cap (kG C) φ (C.welfare l) b - posF C cap (kG C) φ (C.welfare l') b ≤
      ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) - ∑ s ∈ C.states, C.prob s * φ (C.welfare l' s b) := by
  by_cases hb : cap b
  · rcases h b hb with hc | he
    · have e : posF C cap (kG C) φ (C.welfare l) b = ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) :=
        posF_of_onFactor fun _ => onFactorG_of_conduct hc
      have := post_le_posF (cap := cap) (κ := kG C) hφ (C.welfare l') b
      linarith
    · have hc : ∀ s, cmean C (kG C) (C.welfare l) s b = cmean C (kG C) (C.welfare l') s b :=
        fun s => cmean_col he s
      have e1 : posF C cap (kG C) φ (C.welfare l) b = posF C cap (kG C) φ (C.welfare l') b := by
        unfold posF; simp only [hb, ↓reduceIte, hc]
      have e2 : ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) =
          ∑ s ∈ C.states, C.prob s * φ (C.welfare l' s b) := by
        simp only [he]
      linarith
  · have e1 : posF C cap (kG C) φ (C.welfare l) b = ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) := by
      unfold posF; simp only [hb, ↓reduceIte]
    have e2 : posF C cap (kG C) φ (C.welfare l') b = ∑ s ∈ C.states, C.prob s * φ (C.welfare l' s b) := by
      unfold posF; simp only [hb, ↓reduceIte]
    linarith

theorem valueG_sub_le_of_coFor {φ : ℝ → ℝ} (hφ : Chooser φ) {l l' : C.Law} (h : COFor C cap l l') (T : ℕ) :
    valueF C cap (kG C) T φ (C.welfare l) - valueF C cap (kG C) T φ (C.welfare l') ≤
      C.value T φ l - C.value T φ l' := by
  have e1 : C.value T φ l = Contract.valueP C T φ (C.welfare l) := rfl
  have e2 : C.value T φ l' = Contract.valueP C T φ (C.welfare l') := rfl
  rw [e1, e2, VeilRobust.valueP_eq_beings, VeilRobust.valueP_eq_beings]
  unfold valueF
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (posF_sub_le_of_coFor hφ h b) (C.chance_pos b).le

theorem prefers_of_prefersG_for {l l' : C.Law} (h : COFor C cap l l') (hp : PrefersFL C cap (kG C) l l') :
    C.Prefers l l' :=
  hp.mono fun T hT φ hφ => by
    have h1 := hT φ hφ
    have h2 := valueG_sub_le_of_coFor hφ h T
    show C.value T φ l' ≤ C.value T φ l
    linarith

theorem superior_of_superiorG_for {l l' : C.Law} (h : COFor C cap l l') (hs : SuperiorFL C cap (kG C) l l') :
    C.Superior l l' := by
  obtain ⟨h1, φ, hφ, h2⟩ := hs
  refine ⟨prefers_of_prefersG_for h h1, φ, hφ, h2.mono fun T hT => ?_⟩
  have := valueG_sub_le_of_coFor hφ h T
  show C.value T φ l' < C.value T φ l
  linarith

theorem prefersG_of_for {l l' : C.Law} (h : COFor C cap l' l) (hp : C.Prefers l l') :
    PrefersFL C cap (kG C) l l' :=
  hp.mono fun T hT φ hφ => by
    have h1 := hT φ hφ
    have h2 := valueG_sub_le_of_coFor hφ h T
    have h3 : C.value T φ l ≤ valueF C cap (kG C) T φ (C.welfare l) := value_le_valueG (cap := cap) hφ T l
    show valueF C cap (kG C) T φ (C.welfare l') ≤ valueF C cap (kG C) T φ (C.welfare l)
    linarith

theorem superiorG_of_for {l l' : C.Law} (h : COFor C cap l' l) (hs : C.Superior l l') :
    SuperiorFL C cap (kG C) l l' := by
  obtain ⟨h1, φ, hφ, h2⟩ := hs
  refine ⟨prefersG_of_for h h1, φ, hφ, h2.mono fun T hT => ?_⟩
  have h3 := valueG_sub_le_of_coFor hφ h T
  have h4 : C.value T φ l ≤ valueF C cap (kG C) T φ (C.welfare l) := value_le_valueG (cap := cap) hφ T l
  show valueF C cap (kG C) T φ (C.welfare l') < valueF C cap (kG C) T φ (C.welfare l)
  linarith

theorem not_superiorG_of_for {l l' : C.Law} (h : COFor C cap l l') (hn : ¬ C.Superior l l') :
    ¬ SuperiorFL C cap (kG C) l l' :=
  fun hs => hn (superior_of_superiorG_for h hs)

theorem not_prefersG_of_for {l l' : C.Law} (h : COFor C cap l l') (hn : ¬ C.Prefers l l') :
    ¬ PrefersFL C cap (kG C) l l' :=
  fun hs => hn (prefers_of_prefersG_for h hs)

theorem superiorG_iff_for {l l' : C.Law} (h : COFor C cap l l') (h' : COFor C cap l' l) :
    SuperiorFL C cap (kG C) l l' ↔ C.Superior l l' :=
  ⟨superior_of_superiorG_for h, superiorG_of_for h'⟩

theorem prefersG_iff_for {l l' : C.Law} (h : COFor C cap l l') (h' : COFor C cap l' l) :
    PrefersFL C cap (kG C) l l' ↔ C.Prefers l l' :=
  ⟨prefers_of_prefersG_for h, prefersG_of_for h'⟩

theorem justifiedF_iff_of_pair {l l' : C.Law} (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (hall : ∀ m ∈ C.feasible, m = l ∨ m = l') :
    JustifiedF C cap (kG C) l ↔ ¬ SuperiorFL C cap (kG C) l' l :=
  ⟨fun h => h.2 l' hl', justifiedF_of_two hl hall⟩

end Tools

namespace RankedRules

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem rule_idle_G {S : Set C.Law}
    (h : ∀ l ∈ C.feasible, l ∉ S → ∃ l' ∈ C.feasible, l' ∈ S ∧ SuperiorFL C cap (kG C) l' l) {l : C.Law} :
    JustifiedWithinG C cap S l ↔ JustifiedF C cap (kG C) l ∧ l ∈ S :=
  justifiedWithinG_iff_of_dominated h

theorem rule_idle_G_co {S : Set C.Law}
    (h : ∀ l ∈ C.feasible, l ∉ S → ∃ l' ∈ C.feasible, l' ∈ S ∧ Lex.RankedRules.Verdict C l' l)
    (hco : ∀ l ∈ C.feasible, l ∉ S → ∀ l', COFor C cap l l') {l : C.Law} :
    JustifiedWithinG C cap S l ↔ JustifiedF C cap (kG C) l ∧ l ∈ S :=
  justifiedWithinG_iff_of_dominated fun l hl hS => by
    obtain ⟨l', hl', hS', hV⟩ := h l hl hS
    exact ⟨l', hl', hS', superiorG_of_for (hco l hl hS l') hV.superior⟩

theorem torture_rule_idle_G {permits : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, permits l → ∃ l' ∈ C.feasible, ¬ permits l' ∧
      ∃ M : Lex.RankedRules.Torture C l l', M.Unreliable)
    {l : C.Law} : JustifiedWithinG C cap (Contract.TortureRule C permits) l ↔
      JustifiedF C cap (kG C) l ∧ ¬ permits l :=
  justifiedWithinG_iff_of_dominated fun l hl hS => by
    obtain ⟨l', hl', hn, M, hU⟩ := h l hl (not_not.1 hS)
    refine ⟨l', hl', hn, superiorG_of_le_lt cap (fun s b => ?_) ?_⟩
    · rw [M.welfare_T, M.welfare_B]
      linarith [M.avert_mono s b (hU s), M.pain_nonneg s b]
    · obtain ⟨s, b, hp⟩ := M.pain_some
      refine ⟨s, b, ?_⟩
      rw [M.welfare_T, M.welfare_B]
      linarith [M.avert_mono s b (hU s)]

theorem sacrifice_rule_idle_G {kills : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, kills l → ∃ l' ∈ C.feasible, ¬ kills l' ∧ Nonempty (Lex.RankedRules.DeathToll C l' l))
    (hco : ∀ l ∈ C.feasible, kills l → ∀ l', COFor C cap l l')
    {l : C.Law} : JustifiedWithinG C cap (Contract.SacrificeRule C kills) l ↔
      JustifiedF C cap (kG C) l ∧ ¬ kills l :=
  justifiedWithinG_iff_of_dominated fun l hl hS => by
    obtain ⟨l', hl', hn, ⟨M⟩⟩ := h l hl (not_not.1 hS)
    exact ⟨l', hl', hn, superiorG_of_for (hco l hl (not_not.1 hS) l') M.ban_verdict.superior⟩

end RankedRules

namespace VeilAnimals

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem limit_b_idle_G {totalBan : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, totalBan l → ∃ l' ∈ C.feasible, ¬ totalBan l' ∧
      ∃ cost concern : C.State → W.Being → ℝ, _root_.VeilAnimals.AWL C l l' cost concern)
    (hco : ∀ l ∈ C.feasible, totalBan l → ∀ l', COFor C cap l l') {l : C.Law} :
    JustifiedWithinG C cap {l | ¬ totalBan l} l ↔ JustifiedF C cap (kG C) l ∧ ¬ totalBan l :=
  justifiedWithinG_iff_of_dominated fun l hl hS => by
    obtain ⟨l', hl', hn, cost, concern, hA⟩ := h l hl (not_not.1 hS)
    exact ⟨l', hl', hn, superiorG_of_for (hco l hl (not_not.1 hS) l')
      (_root_.VeilAnimals.total_ban_rejected hA).superior⟩

end VeilAnimals

namespace BurdensFunds.BK

open StandardsBurdens

variable {W : World} {C : Contract W} {cap : W.Being → Prop} (B : BurdenK C)

theorem coFor_onDefendant (hclaim : ∀ s s', (∀ a, C.bad s a ↔ C.bad s' a) → (B.claim s ↔ B.claim s')) :
    COFor C cap B.onDefendant B.onClaimant := by
  intro b _
  by_cases h1 : b = B.claimant
  · subst h1
    left
    intro s s' _
    rw [B.welD_cl, B.welD_cl]
  by_cases h2 : b = B.defendant
  · subst h2
    left
    intro s s' hs
    rw [B.welD_df, B.welD_df]
    by_cases hc : B.claim s
    · simp only [hc, (hclaim s s' hs).1 hc, ↓reduceIte]
    · have hc' : ¬ B.claim s' := fun h => hc ((hclaim s s' hs).2 h)
      simp only [hc, hc', ↓reduceIte]
  · right
    intro s
    exact (B.other s b h1 h2).symm

theorem coFor_onClaimant (hclaim : ∀ s s', (∀ a, C.bad s a ↔ C.bad s' a) → (B.claim s ↔ B.claim s')) :
    COFor C cap B.onClaimant B.onDefendant := by
  intro b _
  by_cases h1 : b = B.claimant
  · subst h1
    left
    intro s s' hs
    rw [B.welC_cl, B.welC_cl]
    by_cases hc : B.claim s
    · simp only [hc, (hclaim s s' hs).1 hc, ↓reduceIte]
    · have hc' : ¬ B.claim s' := fun h => hc ((hclaim s s' hs).2 h)
      simp only [hc, hc', ↓reduceIte]
  by_cases h2 : b = B.defendant
  · subst h2
    left
    intro s s' _
    rw [B.welC_df, B.welC_df]
  · right
    intro s
    exact B.other s b h1 h2

theorem neither_superior_iff_G (hV : 0 < B.PV) (hN : 0 < B.PN)
    (hD : COFor C cap B.onDefendant B.onClaimant) (hC : COFor C cap B.onClaimant B.onDefendant) :
    (¬ SuperiorFL C cap (kG C) B.onDefendant B.onClaimant ∧ ¬ SuperiorFL C cap (kG C) B.onClaimant B.onDefendant) ↔
      (B.kD < B.kC ∧ B.kC * B.PV < B.kD * B.PN) ∨ (B.kC < B.kD ∧ B.kD * B.PN < B.kC * B.PV) ∨
        (B.kD = B.kC ∧ B.PN = B.PV) := by
  rw [superiorG_iff_for hD hC, superiorG_iff_for hC hD]
  exact Lex.BurdensFunds.BK.neither_superior_iff B hV hN

theorem both_justified_iff_G (hV : 0 < B.PV) (hN : 0 < B.PN)
    (hall : ∀ l ∈ C.feasible, l = B.onClaimant ∨ l = B.onDefendant)
    (hD : COFor C cap B.onDefendant B.onClaimant) (hC : COFor C cap B.onClaimant B.onDefendant) :
    (JustifiedF C cap (kG C) B.onDefendant ∧ JustifiedF C cap (kG C) B.onClaimant) ↔
      (B.kD < B.kC ∧ B.kC * B.PV < B.kD * B.PN) ∨ (B.kC < B.kD ∧ B.kD * B.PN < B.kC * B.PV) ∨
        (B.kD = B.kC ∧ B.PN = B.PV) := by
  rw [justifiedF_iff_of_pair B.feasD B.feasC (fun l hl => (hall l hl).symm),
    justifiedF_iff_of_pair B.feasC B.feasD hall, and_comm]
  exact neither_superior_iff_G B hV hN hD hC

theorem not_superiorFL_onDefendant_of_id (h : B.kC * B.PV < B.kD * B.PN) :
    ¬ SuperiorFL C cap (kG C) B.onDefendant B.onClaimant := by
  classical
  refine not_superiorFL_of_id ((Contract.eventually_value_sub _ (Lex.BurdensFunds.BK.outside' B) id).mono
    fun T hT => ?_)
  rw [Lex.BurdensFunds.BK.delta_loss, Lex.BurdensFunds.loss_id, Lex.BurdensFunds.loss_id] at hT
  have : C.chance B.claimant * (B.kC * B.PV - B.kD * B.PN) < 0 :=
    mul_neg_of_pos_of_neg (C.chance_pos _) (by linarith)
  linarith

theorem not_superiorFL_onClaimant_of_id (h : B.kD * B.PN < B.kC * B.PV) :
    ¬ SuperiorFL C cap (kG C) B.onClaimant B.onDefendant := by
  classical
  refine not_superiorFL_of_id ((Contract.eventually_value_sub _ (Lex.BurdensFunds.BK.outside' B) id).mono
    fun T hT => ?_)
  rw [Lex.BurdensFunds.BK.delta_loss, Lex.BurdensFunds.loss_id, Lex.BurdensFunds.loss_id] at hT
  have : 0 < C.chance B.claimant * (B.kC * B.PV - B.kD * B.PN) :=
    mul_pos (C.chance_pos _) (by linarith)
  linarith

end BurdensFunds.BK

namespace CriminalGaps

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem standard_not_rejected_of_lt_G {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon)
    (hlt : Contract.pBad C o * A < Contract.honestTotal C o hon) : ¬ SuperiorFL C cap (kG C) lR lS :=
  not_superiorFL_of_id (hE.netGain_eq.mono fun T hT => by
    have := Contract.value_id_sub (C := C) lS lR T
    linarith)

theorem standard_not_rejected_iff_G {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi) (hd : Lex.CriminalGaps.DeepLoss C lS lR lo) (hA : 0 < A)
    (hco : COFor C cap lS lR) :
    ¬ SuperiorFL C cap (kG C) lR lS ↔ Contract.pBad C o * A < Contract.honestTotal C o hon :=
  ⟨fun h => (Lex.CriminalGaps.standard_not_rejected_iff hE hB hlh hd hA).1 fun hs => h (superiorG_of_for hco hs),
    standard_not_rejected_of_lt_G hE⟩

end CriminalGaps

namespace RetreatRegion

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem retreat_split_iff_G {lS lR : C.Law} {att vic : C.State → W.Being} {c f w : ℝ}
    (h : Lex.RetreatRegion.RetreatAt C lS lR att vic c f w w) (hc : 0 ≤ c) (hf : 0 ≤ f)
    (hS : COFor C cap lS lR) (hR : COFor C cap lR lS) :
    (¬ PrefersFL C cap (kG C) lR lS ∧ ¬ PrefersFL C cap (kG C) lS lR) ↔
      f * Lex.RetreatRegion.foughtMass C lS lR att vic c f w w <
          c * Lex.RetreatRegion.attackMass C lS lR att vic c f w w ∧ c < f ∧
        0 < Lex.RetreatRegion.foughtMass C lS lR att vic c f w w := by
  rw [prefersG_iff_for hR hS, prefersG_iff_for hS hR]
  exact Lex.RetreatRegion.retreat_split_iff h hc hf

theorem retreat_split_util_G {lS lR : C.Law} {att vic : C.State → W.Being} {c f w : ℝ}
    (h : Lex.RetreatRegion.RetreatAt C lS lR att vic c f w w) (hc : 0 ≤ c)
    (h1 : f * Lex.RetreatRegion.foughtMass C lS lR att vic c f w w <
      c * Lex.RetreatRegion.attackMass C lS lR att vic c f w w) (h2 : c < f)
    (h3 : 0 < Lex.RetreatRegion.foughtMass C lS lR att vic c f w w) :
    ¬ PrefersFL C cap (kG C) lR lS ∧ ¬ SuperiorFL C cap (kG C) lR lS :=
  ⟨not_prefersFL_of_id (Lex.RetreatRegion.retreat_split h hc h1 h2 h3).1,
    not_superiorFL_of_id (Lex.RetreatRegion.retreat_split h hc h1 h2 h3).1⟩

end RetreatRegion

namespace RegulationMenu

variable {W : World} {C : Contract W} {cap : W.Being → Prop}
variable {G : Finset W.Being} {lf lr : C.Law} {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ}

theorem Regulation.coFor_of_y (hR : C.Regulation G lf lr base m y)
    (hy : ∀ s s', (∀ a, C.bad s a ↔ C.bad s' a) → y s = y s') : COFor C cap lr lf := fun b _ => by
  by_cases hb : b ∈ G
  · left
    intro s s' hs
    rw [hR.regulated s b hb, hR.regulated s' b hb, hy s s' hs]
  · right
    intro s
    exact hR.outside s b hb

theorem Regulation.justified_iff_G (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s) {s1 : C.State} (hs1 : y s1 < m)
    (hf : lf ∈ C.feasible) (hr : lr ∈ C.feasible) (hco : COFor C cap lr lf) :
    (JustifiedF C cap (kG C) lf ↔ ∀ l ∈ C.feasible, l ≠ lf → l ≠ lr → ¬ SuperiorFL C cap (kG C) l lf) ∧
      (JustifiedF C cap (kG C) lr ↔ ∀ l ∈ C.feasible, l ≠ lf → l ≠ lr → ¬ SuperiorFL C cap (kG C) l lr) := by
  have h1 : ¬ SuperiorFL C cap (kG C) lr lf :=
    not_superiorG_of_for hco (Lex.RegulationMenu.Regulation.incomparable hR hG hgt hs1).2
  have h2 : ¬ SuperiorFL C cap (kG C) lf lr := not_superiorFL_of_id (hR.utilitarian hG hgt)
  refine ⟨⟨fun h l hl _ _ => h.2 l hl, fun h => ⟨hf, fun l hl => ?_⟩⟩,
    ⟨fun h l hl _ _ => h.2 l hl, fun h => ⟨hr, fun l hl => ?_⟩⟩⟩
  · by_cases e1 : l = lf
    · rw [e1]; exact superiorFL_irrefl lf
    by_cases e2 : l = lr
    · rw [e2]; exact h1
    exact h l hl e1 e2
  · by_cases e1 : l = lf
    · rw [e1]; exact h2
    by_cases e2 : l = lr
    · rw [e2]; exact superiorFL_irrefl lr
    exact h l hl e1 e2

theorem Regulation.justified_iff_G_y (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s) {s1 : C.State} (hs1 : y s1 < m)
    (hf : lf ∈ C.feasible) (hr : lr ∈ C.feasible) (hy : ∀ s s', (∀ a, C.bad s a ↔ C.bad s' a) → y s = y s') :
    (JustifiedF C cap (kG C) lf ↔ ∀ l ∈ C.feasible, l ≠ lf → l ≠ lr → ¬ SuperiorFL C cap (kG C) l lf) ∧
      (JustifiedF C cap (kG C) lr ↔ ∀ l ∈ C.feasible, l ≠ lf → l ≠ lr → ¬ SuperiorFL C cap (kG C) l lr) :=
  Regulation.justified_iff_G hR hG hgt hs1 hf hr (Regulation.coFor_of_y hR hy)

end RegulationMenu

namespace Defences.Models

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

theorem sep_mk3_unit {L A : Type} (w : L → Fin 3 × Unit → Fin 3 → ℝ) (act : L → Fin 3 × Unit → Fin 3 → A)
    (fr : L → Fin 3 → Prop) : Sep (Worlds.mk3 (kd := kd) (hna := hna) Unit L A w act fr) := by
  intro s s' h
  have h0 : (Worlds.mk3 (kd := kd) (hna := hna) Unit L A w act fr).bad s s.1 := show s.1 = s.1 from rfl
  have h1 : s.1 = s'.1 := (h s.1).1 h0
  exact Prod.ext h1 (Subsingleton.elim _ _)

theorem split_outside_model_G :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lP lK : C.Law),
      BadMinority C ∧ Sep C ∧
      (∀ cap : (Worlds.pers 3 kd hna).Being → Prop,
        JustifiedF C cap (kG C) lP ∧ JustifiedF C cap (kG C) lK ∧
        Contract.stepSuffering C {l | JustifiedF C cap (kG C) l} = {lP, lK}) ∧
      (∀ T, C.value T id lP < C.value T id lK) ∧ (∀ T, C.value T (fun x => min x (-2)) lK <
        C.value T (fun x => min x (-2)) lP) := by
  let C := Worlds.mk3 (kd := kd) (hna := hna) Unit Bool Unit Lex.Defences.Models.wSO (fun _ _ _ => ())
    Lex.Defences.Models.frK
  have hU : ∀ T, C.value T id false < C.value T id true := fun T => by
    rw [Worlds.mk3_value, Worlds.mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [Lex.Defences.Models.wSO]
  have hM : ∀ T, C.value T (fun x => min x (-2)) true < C.value T (fun x => min x (-2)) false := fun T => by
    rw [Worlds.mk3_value, Worlds.mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [Lex.Defences.Models.wSO]
  have hJK : C.Justified true :=
    (Worlds.mk3_justified_iff _ _ _ true).2
      (Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall hU))
  have hJP : C.Justified false :=
    (Worlds.mk3_justified_iff _ _ _ false).2
      (Contract.not_superior_of_lt (chooser_min (-2)) (Filter.Eventually.of_forall hM))
  have hs : Sep C := sep_mk3_unit _ _ _
  have hneg : ∀ (l : Bool) s b, C.welfare l s b = - C.suffering l s b := by
    intro l s b
    cases l <;> fin_cases b <;> simp [C, Lex.Defences.Models.wSO]
  refine ⟨C, false, true, Worlds.mk3_badMinority _ _ _, hs, fun cap => ?_, hU, hM⟩
  have hJPG := justifiedG_of_sep cap hs hJP
  have hJKG := justifiedG_of_sep cap hs hJK
  have hJ : {l | JustifiedF C cap (kG C) l} = ({false, true} : Set Bool) := by
    ext l; cases l <;> simp [hJPG, hJKG]
  refine ⟨hJPG, hJKG, ?_⟩
  rw [hJ]
  ext l
  refine ⟨fun h => Contract.filterOr_subset _ _ h, fun h => Contract.mem_filterOr h ?_⟩
  cases l
  · exact Contract.veiledProtects_of_justified_of_neg hneg hJP
  · exact Contract.veiledProtects_of_justified_of_neg hneg hJK

theorem split_pool_model_G :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lP lK : C.Law),
      BadMinority C ∧ Sep C ∧
      (∀ cap : (Worlds.pers 3 kd hna).Being → Prop,
        JustifiedF C cap (kG C) lP ∧ JustifiedF C cap (kG C) lK ∧
        Contract.stepSuffering C {l | JustifiedF C cap (kG C) l} = {lP, lK}) ∧
      (∀ T, C.value T id lP < C.value T id lK) ∧ (∀ T, C.value T (fun x => min x (-2)) lK <
        C.value T (fun x => min x (-2)) lP) := by
  let C := Worlds.mk3 (kd := kd) (hna := hna) Unit Bool Unit Lex.Defences.Models.wSI (fun _ _ _ => ())
    (fun _ _ => True)
  have hU : ∀ T, C.value T id false < C.value T id true := fun T => by
    rw [Worlds.mk3_value, Worlds.mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [Lex.Defences.Models.wSI]
  have hM : ∀ T, C.value T (fun x => min x (-2)) true < C.value T (fun x => min x (-2)) false := fun T => by
    rw [Worlds.mk3_value, Worlds.mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [Lex.Defences.Models.wSI]
  have hJK : C.Justified true :=
    (Worlds.mk3_justified_iff _ _ _ true).2
      (Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall hU))
  have hJP : C.Justified false :=
    (Worlds.mk3_justified_iff _ _ _ false).2
      (Contract.not_superior_of_lt (chooser_min (-2)) (Filter.Eventually.of_forall hM))
  have hs : Sep C := sep_mk3_unit _ _ _
  have hneg : ∀ (l : Bool) s b, C.welfare l s b = - C.suffering l s b := by
    intro l s b
    obtain ⟨j, u⟩ := s
    cases l <;> fin_cases b <;> fin_cases j <;> simp [C, Lex.Defences.Models.wSI]
  refine ⟨C, false, true, Worlds.mk3_badMinority _ _ _, hs, fun cap => ?_, hU, hM⟩
  have hJPG := justifiedG_of_sep cap hs hJP
  have hJKG := justifiedG_of_sep cap hs hJK
  have hJ : {l | JustifiedF C cap (kG C) l} = ({false, true} : Set Bool) := by
    ext l; cases l <;> simp [hJPG, hJKG]
  refine ⟨hJPG, hJKG, ?_⟩
  rw [hJ]
  ext l
  refine ⟨fun h => Contract.filterOr_subset _ _ h, fun h => Contract.mem_filterOr h ?_⟩
  cases l
  · exact Contract.veiledProtects_of_justified_of_neg hneg hJP
  · exact Contract.veiledProtects_of_justified_of_neg hneg hJK

end Defences.Models

namespace Concentration.CapLaws

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem isGreatest_justified_G {E : Lex.Concentration.Exposure C} (K : Lex.Concentration.CapLaws E)
    (hP : Lex.Concentration.ScaleAndHarm K) (hp : 0 < E.p) (hp1 : E.p < 1)
    (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x)
    (huniq : Lex.Concentration.lowCap (Lex.Concentration.capValue id E.p K.gain K.harm) K.grid K.grid_nonempty =
      K.utilCap)
    (hX : ∀ b, cap b → ∀ s s', (∀ a, C.bad s a ↔ C.bad s' a) → (E.exposed s b ↔ E.exposed s' b)) :
    IsGreatest {x | x ∈ K.grid ∧ JustifiedF C cap (kG C) (K.law x)} K.utilCap := by
  classical
  have hco : ∀ x ∈ K.grid, CO C cap (K.law x) := fun x hx b hb s s' hs => by
    rw [K.gives x hx s b, K.gives x hx s' b]
    by_cases he : E.exposed s b
    · simp only [he, (hX b hb s s' hs).1 he, ↓reduceIte]
    · have he' : ¬ E.exposed s' b := fun h => he ((hX b hb s s' hs).2 h)
      simp only [he, he', ↓reduceIte]
  have hall : COAll C cap := fun l hl => by
    obtain ⟨x, hx, rfl⟩ := only l hl
    exact hco x hx
  have e : {x | x ∈ K.grid ∧ JustifiedF C cap (kG C) (K.law x)} = {x | x ∈ K.grid ∧ C.Justified (K.law x)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨hx, hj⟩ => ⟨hx, justified_of_justifiedG (hco x hx) hj⟩,
      fun ⟨hx, hj⟩ => ⟨hx, justifiedG_of_co cap hj hall⟩⟩
  rw [e]
  exact Lex.Concentration.CapLaws.isGreatest_justified K hP hp hp1 only huniq

end Concentration.CapLaws

namespace ConflictOfLaws

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem through_another_G {lX lD : C.Law} (hD : lD ∈ C.feasible) (heq : ∀ s b, C.welfare lX s b = C.welfare lD s b)
    (hn : ¬ JustifiedF C cap (kG C) lD) : ¬ JustifiedF C cap (kG C) lX :=
  fun hX => hn ((justifiedG_congr cap hX.1 hD fun s b => (heq s b).symm).1 hX)

end ConflictOfLaws

namespace ChecksOrder

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem ladder_cascadeSuffering_eq_G (Lad : Lex.Courts.Ladder C)
    (hs : ∀ n m, n ≤ Lad.K → m ≤ Lad.K → C.suffering (Lad.lay n) = C.suffering (Lad.lay m)) :
    Contract.stepSuffering C {l | JustifiedF C cap (kG C) l} = {l | JustifiedF C cap (kG C) l} := by
  unfold Contract.stepSuffering
  refine Lex.ChecksOrder.filterOr_eq_of_const fun l _ l' hl' _ => ?_
  obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'.1
  exact Lex.ChecksOrder.ladder_veiled_of_eq Lad hs hm

end ChecksOrder

namespace JointSociety

open Lex.JointSociety

theorem sep_contractOf (F : Frame) : Sep (contractOf F) := by
  intro s s' h
  have hb : (contractOf F).bad s (F.ind s.val) :=
    show F.W.actor (F.ind s.val) ∧ (F.key (F.ind s.val)).1 % 3 = s.val from
      ⟨F.ind_actor _, by rw [F.ind_key]; exact Nat.mod_eq_of_lt s.isLt⟩
  obtain ⟨-, h2⟩ := (show F.W.actor (F.ind s.val) ∧ (F.key (F.ind s.val)).1 % 3 = s'.val from (h _).1 hb)
  rw [F.ind_key, Nat.mod_eq_of_lt s.isLt] at h2
  exact Fin.ext h2

theorem jointSociety_consistent_G (cap : socWorld.Being → Prop) (cap₂ : recWorld.Being → Prop) :
    Sep C₁ ∧ Sep C₂ ∧
      (∀ l' : C₁.Law, JustifiedF C₂ cap₂ (kG C₂) (recountS.law l') ↔ JustifiedF C₁ cap (kG C₁) l') ∧
      JustifiedF C₁ cap (kG C₁) lStar ∧ ¬ JustifiedF C₁ cap (kG C₁) lNoRight ∧
      SuperiorFL C₁ cap (kG C₁) lStar lNoLiberty ∧
      SuperiorFL C₁ cap (kG C₁) lStar lDeplete ∧ ¬ JustifiedF C₁ cap (kG C₁) lDeplete ∧
      SuperiorFL C₁ cap (kG C₁) lStar lNoProt ∧ ¬ JustifiedF C₁ cap (kG C₁) lNoProt ∧
      ¬ JustifiedF C₁ cap (kG C₁) lNoExit ∧ ¬ JustifiedF C₁ cap (kG C₁) lNoWarn ∧
      ¬ JustifiedF C₁ cap (kG C₁) lNoOwn ∧ ¬ JustifiedF C₁ cap (kG C₁) lBurden ∧
      ¬ JustifiedF C₁ cap (kG C₁) lNoGuard := by
  have h1 : Sep C₁ := sep_contractOf _
  have h2 : Sep C₂ := sep_contractOf _
  exact ⟨h1, h2, fun l' => (justifiedG_iff_of_sep cap₂ h2 (recountS.justified_iff l')).trans
      (justifiedG_iff_of_sep cap h1 Iff.rfl).symm,
    justifiedG_of_sep cap h1 justified_star, not_justifiedG_of_sep cap h1 noRight_not_justified,
    superiorG_of_sep cap h1 superior_noLiberty,
    superiorG_of_sep cap h1 nc_rejectsS.1, not_justifiedG_of_sep cap h1 nc_rejectsS.2,
    superiorG_of_sep cap h1 aw_superior, not_justifiedG_of_sep cap h1 aw_rejects,
    not_justifiedG_of_sep cap h1 exit_rejected, not_justifiedG_of_sep cap h1 futureHarm_rejected,
    not_justifiedG_of_sep cap h1 ownerLiability_rejected,
    not_justifiedG_of_sep cap h1 (burdens.not_justified star_feasible),
    not_justifiedG_of_sep cap h1 guardian_rejected⟩

end JointSociety

end APGRowsIIFail
end Lex
