import Lex.International
import Lex.IntlGaps
import Lex.Peace
import Lex.ArsenalCap
import Lex.Step1DefaultsB
import Lex.RetreatRegion
import Lex.Defence
import Lex.AIGovernance

open Finset Filter

namespace Lex
namespace Clauses
namespace Intl

section I5

variable {W : World}

def I5_1 (C : Contract W) : Prop :=
  ∀ (lW lP : C.Law) (d : C.State → W.Being → ℝ), International.War C lW lP d → lP ∈ C.feasible → ¬ C.Justified lW

theorem I5_1_iff (C : Contract W) : I5_1 C ↔ True :=
  iff_true_intro fun _ _ _ h hP => h.not_justified hP

def I5_2 : Prop := ∀ p cA cB : ℝ, 0 < cA + cB → ∃ x, p - cA < x ∧ (1 - p) - cB < 1 - x

theorem I5_2_iff : I5_2 ↔ True :=
  iff_true_intro fun _ _ _ h => by
    obtain ⟨x, h1, h2⟩ := International.bargaining_range_nonempty h
    exact ⟨x, International.bargaining_range h1 h2⟩

def I5_2c (p cA cB kA kB : ℝ) : Prop := ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ p - cA < q - kA ∧ (1 - p) - cB < (1 - q) - kB

theorem I5_2c_iff (p cA cB kA kB : ℝ) :
    I5_2c p cA cB kA kB ↔ (p - cA + kA < p + cB - kB ∧ p - cA + kA < 1 ∧ 0 < p + cB - kB) :=
  IntlGaps.court_band_iff

def I5_3 (π M k : ℝ) : Prop := M / (M + k) ≤ π

theorem I5_3_iff {π M k : ℝ} (hMk : 0 < M + k) : I5_3 π M k ↔ International.attackGain π M k ≤ 0 :=
  (International.deterred_iff_threshold hMk).symm

def I5_3a : Prop :=
  ∀ (ι σ : Type) (g : ι → σ → ℝ) (M π k : ℝ), (∀ i s, g i s ≤ M) → π ≤ 1 →
    International.attackGain π M k ≤ 0 → ∀ i s, International.attackGain π (g i s) k ≤ 0

theorem I5_3a_iff : I5_3a ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hM hπ hd i s => International.deters_all hM hπ hd i s

def I5_4 (C : Contract W) : Prop :=
  ∀ (lN lS : C.Law) (w V c : W.Being → ℝ), International.Security C lN lS w V c → C.Prefers lS lN

theorem I5_4_iff (C : Contract W) : I5_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h => h.prefers

def I5_5 (C : Contract W) : Prop :=
  ∀ (κ : Domain → ℝ) (l : C.Law), C.Deconcentrated κ l → ∀ (s : C.State) (e : W.Entity),
    C.power l s .force (.inr e) ≤ κ .force

theorem I5_5_iff (C : Contract W) : I5_5 C ↔ True :=
  iff_true_intro fun _ _ h s e => International.force_cap_governments h s e

noncomputable def I5_6cap (η₁ η₂ k g a : ℝ) : ℝ := if 0 < ArsenalCap.net η₁ η₂ k g a a then a else 0

def I5_6 (η₁ η₂ k g a : ℝ) : Prop :=
  ∀ X : ℝ, 0 ≤ X → ArsenalCap.net η₁ η₂ k g a X ≤ ArsenalCap.net η₁ η₂ k g a (I5_6cap η₁ η₂ k g a)

theorem I5_6_harm_mono {η₁ η₂ k X Y : ℝ} (h1 : 0 ≤ η₁) (h2 : 0 ≤ η₂) (hXY : X ≤ Y) :
    ArsenalCap.harm η₁ η₂ k X ≤ ArsenalCap.harm η₁ η₂ k Y := by
  unfold ArsenalCap.harm
  have a1 := mul_le_mul_of_nonneg_left (min_le_min_right k hXY) h1
  have a2 := mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right hXY k) (le_refl (0 : ℝ))) h2
  linarith

theorem I5_6_iff {η₁ η₂ k g a : ℝ} (h2 : 0 ≤ η₂) (h21 : η₂ ≤ η₁) (hk : 0 ≤ k) (ha : 0 ≤ a) (hg0 : 0 ≤ g) :
    I5_6 η₁ η₂ k g a ↔ True := by
  refine iff_true_intro fun X hX => ?_
  have h1 : 0 ≤ η₁ := h2.trans h21
  have hcap : ArsenalCap.net η₁ η₂ k g a (I5_6cap η₁ η₂ k g a) = max (ArsenalCap.net η₁ η₂ k g a a) 0 := by
    unfold I5_6cap
    split_ifs with hp
    · exact (max_eq_left hp.le).symm
    · rw [ArsenalCap.net_zero hk ha, max_eq_right (not_lt.mp hp)]
  rw [hcap]
  rcases lt_or_ge η₁ g with hg | hg
  · exact (ArsenalCap.cap_at_deterrence h2 h21 hg).trans (le_max_left _ _)
  rcases le_or_gt g η₂ with hg2 | hg2
  · exact (ArsenalCap.disarm_of_low_gain h2 h21 hg0 hg2 hX hk).trans (le_max_right _ _)
  rcases le_or_gt a k with hak | hka
  · exact (ArsenalCap.disarm_of_low_gain' h2 hg0 hg hak hX ha).trans (le_max_right _ _)
  rcases eq_or_lt_of_le hX with h0 | hX0
  · rw [← h0, ArsenalCap.net_zero hk ha]; exact le_max_right _ _
  rcases lt_or_ge X a with hXa | haX
  · have := ArsenalCap.all_or_nothing hk hka hg2 hg hX0 hXa
    rw [ArsenalCap.net_zero hk ha, max_comm] at this
    exact this.le
  · refine le_trans ?_ (le_max_left _ _)
    unfold ArsenalCap.net ArsenalCap.gain
    rw [min_eq_right haX, min_self]
    linarith [I5_6_harm_mono (k := k) h1 h2 haX]

end I5

section I16

variable {W : World}

def I16_1 : Prop := ∀ q aR H : ℝ, 0 ≤ q → q ≤ 1 → aR ≤ 0 → 0 ≤ H → Peace.ivalue q aR H ≤ 0

theorem I16_1_iff : I16_1 ↔ True :=
  iff_true_intro fun _ _ _ h0 h1 hR hH => Peace.nonintervention_default h0 h1 hR hH

def I16_2 : Prop :=
  ∀ p aR H : ℝ, 0 < p → p < 1 / 2 → 0 < aR + H → Peace.ivalue p aR H < Peace.ivalue (Majority.maj3 p) aR H

theorem I16_2_iff : I16_2 ↔ True :=
  iff_true_intro fun _ _ _ h0 h1 h => Peace.body_beats_unilateral h0 h1 h

def I16_2c (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l'),
    holder R.checking = holder R.acting → ¬ C.Superior l' l

theorem I16_2c_iff (C : Contract W) : I16_2c C ↔ True :=
  iff_true_intro fun _ _ _ R h => Peace.same_control_adds_nothing R h

def I16_3 (q a R H : ℝ) : Prop := q * H / ((1 - q) * a) < R

theorem I16_3_iff {q a R H : ℝ} (hq1 : q < 1) (ha : 0 < a) : I16_3 q a R H ↔ 0 < Peace.ivalue q (a * R) H :=
  (Peace.rescue_threshold hq1 ha).symm

def I16_4 (q D H : ℝ) : Prop := D / (D + H) < q

theorem I16_4_iff {C : Contract W} {act noAct : C.Law} {a v : W.Being} {q D H : ℝ}
    (P : Step1DefaultsB.PosteriorCase C act noAct a v q D H) (hJ : {l | C.Justified l} = {act, noAct})
    (hne : q ≠ D / (D + H)) : I16_4 q D H ↔ SettledFamilies.stepP5 C = {act} := by
  have ht := Step1DefaultsB.I16_4_exception P hJ
  have hfn : act ≠ noAct := fun h => by
    have := P.goodA; rw [h] at this; exact lt_irrefl _ this
  constructor
  · exact ht.1
  · intro h
    by_contra hc
    have hlt : q < D / (D + H) := lt_of_le_of_ne (not_lt.1 hc) hne
    have h2 := ht.2 hlt
    rw [h] at h2
    exact hfn (Set.singleton_eq_singleton_iff.1 h2)

def I16_4b (C : Contract W) : Prop :=
  ∀ (i t : W.Being) (lU lB : C.Law), Contract.Harms C i t lU lB → W.actor i → lB ∈ C.feasible →
    C.Superior lB lU ∧ ¬ C.Justified lU

theorem I16_4b_iff (C : Contract W) : I16_4b C ↔ True :=
  iff_true_intro fun _ _ _ _ h hi hB => Peace.unilateral_not_justified h hi hB

end I16

section I17

variable {W : World}

def I17_1 (C : Contract W) : Prop :=
  (∀ (lN lD : C.Law) (att vic : C.State → W.Being), Contract.PairShift C lN lD att vic → lD ∈ C.feasible →
      C.Superior lD lN ∧ ¬ C.Justified lN) ∧
    ∀ (k t : W.Being) (lX lD : C.Law), Contract.Harms C k t lX lD → W.actor k → lD ∈ C.feasible →
      C.Superior lD lX ∧ ¬ C.Justified lX

theorem I17_1_iff (C : Contract W) : I17_1 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ h hD => Peace.polity_defence_superior h hD,
    fun _ _ _ _ h hk hD => Peace.excess_force_not_justified h hk hD⟩

def I17_3 (C : Contract W) : Prop :=
  (∀ (lW lP : C.Law) (d : C.State → W.Being → ℝ), International.War C lW lP d → lP ∈ C.feasible →
      ¬ C.Justified lW) ∧
    ∀ δ p0 cB : ℝ, δ ≤ 1 → 0 ≤ p0 → 0 ≤ cB → ¬ (1 - δ * p0 < 1 - p0 - cB)

theorem I17_3_iff (C : Contract W) : I17_3 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ h hP => Peace.preventive_war_not_justified h hP,
    fun _ _ _ h1 h2 h3 => Peace.guarantee_no_war h1 h2 h3⟩

def I17_5 (C : Contract W) : Prop :=
  ∀ (lS lR : C.Law) (A D : C.State → Finset W.Being) (n m : ℕ) (κ : C.State → ℝ) (a d w : ℝ),
    RetreatRegion.RetreatGroup C lS lR A D n m κ a d w w → 0 ≤ a → 0 ≤ d →
    ((m : ℝ) * d) * RetreatRegion.groupAttackMass C lS lR A D κ a d w w ≤
      ((n : ℝ) * a) * RetreatRegion.groupFoughtMass C lS lR A D κ a d w w → d ≤ a →
    ¬ (((m : ℝ) * d) * RetreatRegion.groupAttackMass C lS lR A D κ a d w w =
      ((n : ℝ) * a) * RetreatRegion.groupFoughtMass C lS lR A D κ a d w w ∧ d = a) → C.Prefers lR lS

theorem I17_5_iff (C : Contract W) : I17_5 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ h ha hd hle hda _ =>
    (RetreatRegion.group_retreat_prefers_iff h ha hd).2 ⟨hle, Or.inr hda⟩

def I17_6h (C : Contract W) : Prop :=
  ∀ (lF lH : C.Law), lH ∈ C.feasible → (∀ s b, C.welfare lF s b ≤ C.welfare lH s b) →
    (∃ s b, C.welfare lF s b < C.welfare lH s b) → ¬ C.Justified lF

theorem I17_6h_iff (C : Contract W) : I17_6h C ↔ True :=
  iff_true_intro fun _ _ hf hle hlt => IntlGaps.host_action_preferred hf hle hlt

end I17

section I18

variable {W : World}

def I18_1 : Prop :=
  ∀ r κ vS vW : ℝ, (((1 - r) * (1 - vW) + r * (1 - vS)) - ((1 - r) * (1 - vW) + r * (1 - vS - κ)) = r * κ) ∧
    (r ≤ 1 → vW ≤ vS → 1 - vS ≤ (1 - r) * (1 - vW) + r * (1 - vS))

theorem I18_1_iff : I18_1 ↔ True :=
  iff_true_intro fun r κ vS vW => ⟨Peace.verification_gain r κ vS vW, fun hr h => Peace.verified_ge_safe hr h⟩

def I18_2 : Prop := ∀ δ p0 p1 cB : ℝ, δ ≤ 1 → 0 ≤ p1 → p1 - p0 ≤ cB → ¬ (1 - δ * p1 < 1 - p0 - cB)

theorem I18_2_iff : I18_2 ↔ True :=
  iff_true_intro fun _ _ _ _ h1 h2 h3 => Peace.slow_shift_no_war h1 h2 h3

end I18

section I19

variable {W : World}

def I19_1 (p M k : ℝ) : Prop := M / (M + k) ≤ 1 - Majority.maj3 p

theorem I19_1_iff {p M k : ℝ} (hMk : 0 < M + k) :
    I19_1 p M k ↔ International.attackGain (1 - Majority.maj3 p) M k ≤ 0 :=
  (Peace.pooled_deters_iff hMk).symm

def I19_1v : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S : Finset ι) (π : ι → ℝ), (∀ i ∈ S, 0 ≤ π i) → (∀ i ∈ S, π i ≤ 1) →
    ∀ j ∈ S, ∏ i ∈ S, π i ≤ π j

theorem I19_1v_iff : I19_1v ↔ True :=
  iff_true_intro fun _ _ _ _ h0 h1 _ hj => Peace.volunteers_less_credible h0 h1 hj

def I19_2 (C : Contract W) : Prop :=
  ∀ (κ : Domain → ℝ) (l : C.Law), C.Deconcentrated κ l →
    (∀ F : ℝ, κ .force < F → ∀ (s : C.State) (x : W.Being ⊕ W.Entity), C.power l s .force x < F) ∧
    ∀ (s : C.State) (S : Finset (W.Being ⊕ W.Entity)) (F : ℝ), F ≤ ∑ x ∈ S, C.power l s .force x →
      F ≤ S.card * κ .force

theorem I19_2_iff (C : Contract W) : I19_2 C ↔ True :=
  iff_true_intro fun _ _ h => ⟨fun _ hF s x => Peace.single_cannot h hF s x, fun s S _ hF => Peace.pool_needs h s S hF⟩

def I19_3 : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S : Finset ι) (π : ι → ℝ), (∀ i ∈ S, 0 ≤ π i) → (∀ i ∈ S, π i ≤ 1) →
    (∀ j ∈ S, ∀ k g k' : ℝ, k ≤ 1 → 0 < g + k' → π j < g / (g + k') →
      0 < International.attackGain (k * ∏ i ∈ S, π i) g k') ∧
    ∀ p : ℝ, 0 < p → p < 1 / 2 → (1 - Majority.maj3 p) * ∏ i ∈ S, π i ≤ 1 - Majority.maj3 p

theorem I19_3_iff : I19_3 ↔ True :=
  iff_true_intro fun _ _ _ _ h0 h1 => ⟨fun _ hj _ _ _ hk1 hgk hw => Defence.national_vetoes_undeter h0 h1 hj hk1 hgk hw,
    fun _ hp0 hp1 => Defence.accession_more_credible h0 h1 hp0 hp1⟩

end I19

section I20

variable {W : World}

def I20_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (H R : Finset W.Being) (lP lT : C.Law) (σ : ℝ),
    (∀ s, ∀ b ∈ H, b ∉ R → C.welfare lP s b = C.welfare lT s b - σ) →
    (∀ s b, (b ∉ H ∨ b ∈ R) → C.welfare lP s b = C.welfare lT s b) → 0 < σ → (∃ b ∈ H, b ∉ R) →
    lT ∈ C.feasible → C.Superior lT lP ∧ ¬ C.Justified lP

theorem I20_1_iff (C : Contract W) [Nonempty C.State] : I20_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hP hsame hσ hne hlT => Peace.targeted_sanctions_superior hP hsame hσ hne hlT

def I20_3 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l'), R.Progressive → R.Worth →
    C.Superior l' l

theorem I20_3_iff (C : Contract W) : I20_3 C ↔ True :=
  iff_true_intro fun _ _ _ R hp hw => Peace.listing_review_superior R hp hw

end I20

section I21

variable {W : World}

def I21_2 (π g k : ℝ) : Prop := g / (g + k) ≤ π

theorem I21_2_iff {π g k : ℝ} (hgk : 0 < g + k) : I21_2 π g k ↔ International.attackGain π g k ≤ 0 :=
  (AIGovernance.treaty_enforced_iff hgk).symm

open Classical in

def I21_3 (C : Contract W) : Prop :=
  ∀ (x y : W.Being), W.actor x → W.actor y → ∀ (lx ly : C.Law) (g H : ℝ),
    (∀ s b, C.welfare lx s b = if C.bad s x then g - H else g) →
    (∀ s b, C.welfare ly s b = if C.bad s y then g - H else g) → ¬ C.Superior lx ly ∧ ¬ C.Superior ly lx

theorem I21_3_iff (C : Contract W) (hE : C.EqualBadChance) : I21_3 C ↔ True :=
  iff_true_intro fun _ _ hx hy _ _ _ _ hlx hly => AIGovernance.ai_control_alike hE hx hy hlx hly

end I21

section I22

variable {W : World}

def I22 (C : Contract W) (Z : Catastrophe.Hazard C) : Prop :=
  ∀ (lV lP : C.Law) (g w z : ℝ) (ε : ℕ → ℝ), LongRun.IndependentLeaks Z ε → Contract.Continues C →
    LongRun.Leaky Z lV g w → LongRun.Sure C lP z → w < z → w ≤ g → lP ∈ C.feasible → lV ∈ C.feasible →
    (∀ l ∈ C.feasible, l = lP ∨ l = lV) →
    (¬ Summable ε → C.Superior lP lV ∧ ¬ C.Justified lV) ∧
      (Summable ε → (∑' k, ε k) * (g - w) < g - z → C.Justified lV)

theorem I22_iff (C : Contract W) (Z : Catastrophe.Hazard C) : I22 C Z ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hI hF hV hP hwz hwg hPf hVf only =>
    AIGovernance.stated_regime Z hI hF hV hP hwz hwg hPf hVf only

end I22

end Intl
end Clauses
end Lex
