import Lex.Clauses.Civil_1
import Lex.Succession
import Lex.CivilItems
import Lex.CulturalProperty
import Lex.BandsFractions
import Lex.MarketFailures

open Finset Set Filter

namespace Lex
namespace Clauses
namespace Civil

section V15

variable {W : World} {C : Contract W}

def V15_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ) (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being)
    (t : C.State → ℝ) (e : C.State → W.Being → ℝ), Space.Race C G lr base V c win t e → ∀ la ∈ C.feasible,
    (∀ s b, b ∈ G → base b < C.welfare la s b) → (∀ s b, b ∉ G → C.welfare lr s b ≤ C.welfare la s b) →
    ¬ C.Justified lr

theorem V15_1_iff (C : Contract W) [Nonempty C.State] : V15_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hR _ hla hgain hout =>
    PropertyII.firstPossession_not_justified hR hla hgain hout

def V15_3 (p k R : ℝ) : Prop := R = k / p

theorem V15_3_iff {p : ℝ} (hp : 0 < p) (k R : ℝ) :
    V15_3 p k R ↔ IsLeast {R' | 0 ≤ PropertyII.searchPay p R' k} R := by
  have hset : {R' | 0 ≤ PropertyII.searchPay p R' k} = Ici (k / p) := by
    ext R'; simp only [mem_setOf_eq, Set.mem_Ici]; exact PropertyII.searches_iff hp
  rw [hset]
  unfold V15_3
  constructor
  · rintro rfl; exact isLeast_Ici
  · intro h; exact h.unique isLeast_Ici

def V15_3t (C : Contract W) [Nonempty C.State] [DecidableEq W.Being] : Prop :=
  ∀ (G : Finset W.Being) (f : W.Being), f ∈ G → 2 ≤ G.card → ∀ (lR lT : C.Law) (w0 x g : ℝ), 0 < g →
    (∀ b ∈ G, C.chance b = w0) → (∀ s, C.welfare lR s f = x + g) →
    (∀ s b, b ∈ G → b ≠ f → C.welfare lR s b = x) → (∀ s b, b ∈ G → C.welfare lT s b = x + g / G.card) →
    (∀ s b, b ∉ G → C.welfare lR s b = C.welfare lT s b) → C.Superior lT lR

theorem V15_3t_iff (C : Contract W) [Nonempty C.State] [DecidableEq W.Being] : V15_3t C ↔ True :=
  iff_true_intro fun _ _ hf h2 _ _ _ _ _ hg hch hRf hRo hT hout =>
    PropertyII.leastReward_superior hf h2 hg hch hRf hRo hT hout

end V15

section V16

variable {W : World} {C : Contract W}

def V16_2 (c r : ℝ) : Prop := r = c

theorem V16_2_iff (c r : ℝ) : V16_2 c r ↔ IsLeast {r' | 0 ≤ r' - c} r := by
  have hset : {r' | 0 ≤ r' - c} = Ici c := by
    ext r'; simp only [mem_setOf_eq, Set.mem_Ici]; exact PropertyII.returns_iff
  rw [hset]
  unfold V16_2
  constructor
  · rintro rfl; exact isLeast_Ici
  · intro h; exact h.unique isLeast_Ici

def V16_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lN lR : C.Law), lR ∈ C.feasible → ∀ (o fi : W.Being) (xo xf v c : ℝ), c < v →
    (∀ s, C.welfare lN s o = xo - v) → (∀ s, C.welfare lR s o = xo - c) → (∀ s, C.welfare lN s fi = xf) →
    (∀ s, C.welfare lR s fi = xf) → (∀ s b, b ≠ o → b ≠ fi → C.welfare lN s b ≤ C.welfare lR s b) →
    ¬ C.Justified lN

theorem V16_1_iff (C : Contract W) [Nonempty C.State] : V16_1 C ↔ True :=
  iff_true_intro fun _ _ hR _ _ _ _ _ _ hcv hNo hRo hNf hRf hout =>
    PropertyII.reward_not_justified hR hcv hNo hRo hNf hRf hout

end V16

section V17

open PropertyII

def V17_3 (aO kB : ℝ) : Prop := aO < kB

theorem V17_3_iff {aO kB L : ℝ} (hne : aO ≠ kB) (hL : min aO kB < L) :
    V17_3 aO kB ↔ borne aO L < borne kB L := by
  unfold V17_3
  constructor
  · intro h; exact cheaper_avoider_lt h (by rwa [min_eq_left h.le] at hL)
  · intro h
    by_contra hn
    have hba : kB < aO := lt_of_le_of_ne (not_lt.1 hn) (Ne.symm hne)
    have := cheaper_avoider_lt hba (by rwa [min_eq_right hba.le] at hL)
    linarith

def V17_2 : Prop := ∀ aO kB L : ℝ, aO < kB → aO < L → borne aO L < borne kB L

theorem V17_2_iff : V17_2 ↔ True :=
  iff_true_intro fun _ _ _ h hL => CivilGapsII.money_exception_gain h hL

end V17

section V18

variable {W : World} {C : Contract W}

def V18_2 : Prop := ∀ m k L : ℝ, m < k → m < L → PropertyII.borne m L < PropertyII.borne k L

theorem V18_2_iff : V18_2 ↔ True := iff_true_intro fun _ _ _ hmk hmL => PropertyII.register_conclusive hmk hmL

def V18_3 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being), G.Nonempty → ∀ c : ℝ, (∀ b ∈ G, C.chance b = c) → ∀ lS lW : C.Law,
    (∀ s, ∀ b ∈ G, C.welfare lS s b = (∑ b' ∈ G, C.welfare lW s b') / G.card) →
    (∀ s b, b ∉ G → C.welfare lS s b = C.welfare lW s b) → C.Prefers lS lW

theorem V18_3_iff (C : Contract W) : V18_3 C ↔ True :=
  iff_true_intro fun G hG _ hc _ _ hmean hout => SettledFamilies.equalize_prefers G hG hc hmean hout

end V18

section V19

def V19_1 : Prop :=
  ∀ (a : ℝ → ℝ), StrictAnti a → ∀ c g0 : ℝ, 0 < c → ∀ T, c * a (T + 1) + g0 < c * a T + g0

theorem V19_1_iff : V19_1 ↔ True :=
  iff_true_intro fun _ ha _ _ hc T => PropertyII.registered_no_best ha hc T

def V19_2 : Prop :=
  ∀ (a g : ℝ → ℝ) (D : Set ℝ), StrictAntiOn a D → ∀ c c' T T' : ℝ, c' < c → T ∈ D → T' ∈ D →
    (∀ S ∈ D, c * a T + g T ≤ c * a S + g S) → (∀ S ∈ D, c' * a T' + g T' ≤ c' * a S + g S) → T' ≤ T

theorem V19_2_iff : V19_2 ↔ True :=
  iff_true_intro fun _ _ _ ha _ _ _ _ hcc hTD hT'D hT hT' => PropertyII.period_mono ha hcc hTD hT'D hT hT'

end V19

section V20

variable {W : World} {C : Contract W}

def V20_1 : Prop :=
  ∀ S d τ0 τ1 : ℝ, d < S - τ0 → τ0 < τ1 → Property.reached S d τ1 < Property.reached S d τ0

theorem V20_1_iff : V20_1 ↔ True :=
  iff_true_intro fun _ _ _ _ hd hτ => PropertyII.servitude_at_creation hd hτ

def V20_2 (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (lP lM : C.Law) (h : W.Being), lM ∈ C.feasible → D.Only lP lM h →
    (∀ s, C.welfare lP s h ≤ C.welfare lM s h) → (∃ s, C.welfare lP s h < C.welfare lM s h) → ¬ C.Justified lP

theorem V20_2_iff (C : Contract W) : V20_2 C ↔ True :=
  iff_true_intro fun D _ _ _ hM hO hle hlt => PropertyII.perpetual_not_justified D hM hO hle hlt

def V20_5 (f : ℕ → ℝ) : Prop := ∀ t, 0 ≤ f t

theorem V20_5_iff (f : ℕ → ℝ) :
    V20_5 f ↔ ∀ K N, K ≤ N → ∑ t ∈ range K, f t ≤ ∑ t ∈ range N, f t :=
  (CivilItems.entrenched_best_iff f).symm

end V20

section V21

variable {W : World} {C : Contract W}

def V21_1 : Prop :=
  ∀ (v c : ℕ → ℝ) (c₀ : ℝ), 0 < c₀ → (∀ t, c₀ ≤ c t) → Tendsto v atTop (nhds 0) →
    ∃ T0 : ℕ, ∀ N, T0 < N → ∑ t ∈ range N, (v t - c t) < ∑ t ∈ range (min T0 N), (v t - c t)

theorem V21_1_iff : V21_1 ↔ True :=
  iff_true_intro fun _ _ _ hc₀ hc hv => Succession.fading_interest_bound hc₀ hc hv

def V21_3 : Prop := (∀ p : ℕ, (⊤ : WithTop ℕ) + (p : WithTop ℕ) = ⊤) ∧ ∀ t₀ P : ℕ, ((t₀ + P : ℕ) : WithTop ℕ) < ⊤

theorem V21_3_iff : V21_3 ↔ True :=
  iff_true_intro ⟨Succession.lives_in_being_unbounded, Succession.fixed_period_bounded⟩

def V21_4 (f : ℕ → ℝ) : Prop := ∃ t, 0 < f t

def V21_4_fix (f : ℕ → ℝ) : Prop := ∀ t, 0 ≤ f t

theorem V21_4_fix_iff (f : ℕ → ℝ) :
    V21_4_fix f ↔ ∀ K N, K ≤ N → ∑ t ∈ range K, f t ≤ ∑ t ∈ range N, f t :=
  (CivilItems.entrenched_best_iff f).symm

theorem V21_4_gap :
    ∃ f : ℕ → ℝ, V21_4 f ∧ ¬ ∀ K N, K ≤ N → ∑ t ∈ range K, f t ≤ ∑ t ∈ range N, f t := by
  refine ⟨fun t => if t = 0 then 1 else if t = 1 then -2 else 0, ⟨0, by norm_num⟩, fun h => ?_⟩
  have := h 1 2 (by norm_num)
  simp [Finset.sum_range_succ] at this
  linarith

end V21

section V22

variable {W : World} {C : Contract W}

def V22_2 : Prop := ∀ (S : ℝ → ℝ) (qs : ℝ), (∀ q, S q ≤ S qs) → (∃ q, S 0 < S q) → S 0 < S qs

theorem V22_2_iff : V22_2 ↔ True := iff_true_intro fun _ _ hs hval => MarketFailures.pigou_beats_ban hs hval

def V22_3 (C : Contract W) [Nonempty C.State] [DecidableEq W.Being] : Prop :=
  ∀ (I M : Finset W.Being) (lo lz : C.Law) (g d : W.Being → ℝ) (mid : ℝ), CivilGapsII.ExclusionG C I M lo lz g d mid →
    lo ∈ C.feasible → ∀ b₀ ∈ M, 0 < d b₀ → ∑ b ∈ I, C.chance b * g b ≤ ∑ b ∈ M, C.chance b * d b →
    ¬ C.Justified lz

theorem V22_3_iff (C : Contract W) [Nonempty C.State] [DecidableEq W.Being] : V22_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hE hlo _ hb₀ hd₀ hnet => hE.not_justified hlo hb₀ hd₀ hnet

end V22

section V23

variable {W : World} {C : Contract W}

def V23_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lc lm : C.Law), Contract.SharesGain C G lc lm → ∀ (κ : C.State → ℝ) (dw : ℝ), 0 < dw →
    (∀ s b, b ∉ G → C.welfare lc s b ≤ C.welfare lm s b) → (∀ s, Contract.total C G lc s = κ s - dw) →
    (∀ s, Contract.total C G lm s = κ s) → ¬ C.Justified lc

theorem V23_1_iff (C : Contract W) [Nonempty C.State] : V23_1 C ↔ True :=
  iff_true_intro fun _ _ _ hS _ _ hdw hout hc hmk => PropertyII.rentControl_not_justified_of_sharesGain hS hdw hout hc hmk

def V23_2 : Prop := ∀ k z : ℝ, 0 ≤ PropertyII.keeps false z - k ↔ k ≤ z

theorem V23_2_iff : V23_2 ↔ True := iff_true_intro fun _ _ => PropertyII.indexed_invests_iff

def V23_4 (q K : ℝ) : Prop := K = q

theorem V23_4_iff (q K : ℝ) : V23_4 q K ↔ ∀ f K', PropertyII.evictGain f q K' ≤ PropertyII.evictGain f q K := by
  unfold V23_4
  constructor
  · intro e f K'; rw [e]; exact PropertyII.compensated_eviction_best f q K'
  · intro hb
    by_contra hne
    unfold PropertyII.evictGain at hb
    rcases lt_or_gt_of_ne hne with hlt | hgt
    ·
      have := hb ((K + q) / 2) q
      rw [if_neg (by linarith), if_pos (by linarith)] at this
      linarith
    ·
      have := hb ((K + q) / 2) q
      rw [if_pos (by linarith), if_neg (by linarith)] at this
      linarith

def V23_4n (m n : ℝ) : Prop := m ≤ n

theorem V23_4n_iff {D μ m : ℝ} (hμD : μ < D) (n : ℝ) : V23_4n m n ↔ Cyberspace.endLoss D μ m n = μ :=
  (Cyberspace.least_notice hμD n).symm

end V23

section V24

variable {W : World} {C : Contract W}

def V24_1 (C : Contract W) [Nonempty C.State] [DecidableEq W.Being] : Prop :=
  ∀ (o bu : W.Being) (lKeep lReturn : C.Law), Contract.SharesGain C {o, bu} lKeep lReturn → ∀ (κ : C.State → ℝ)
    (k a L : ℝ), k < a → k < L →
    (∀ s c, c ∉ ({o, bu} : Finset W.Being) → C.welfare lKeep s c ≤ C.welfare lReturn s c) →
    (∀ s, Contract.total C {o, bu} lKeep s = κ s - PropertyII.borne a L) →
    (∀ s, Contract.total C {o, bu} lReturn s = κ s - PropertyII.borne k L) → ¬ C.Justified lKeep

theorem V24_1_iff (C : Contract W) [Nonempty C.State] [DecidableEq W.Being] : V24_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ hS _ _ _ _ hka hkL hout hK hRt =>
    CulturalProperty.stolenWork_owner_wins_of_sharesGain hS hka hkL hout hK hRt

open BandsFractions

theorem spread_le {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ univ φ) {a b c d : ℝ} (hab : a ≤ b) (hbd : b ≤ d)
    (hs : a + d = b + c) : φ a + φ d ≤ φ b + φ c := by
  rcases eq_or_lt_of_le (hab.trans hbd) with had | had
  · have hb : b = a := le_antisymm (had ▸ hbd) hab
    have hc : c = a := by linarith
    rw [hb, hc, ← had]
  · have hda : 0 < d - a := by linarith
    set l := (d - b) / (d - a) with hl
    set m := (b - a) / (d - a) with hm
    have hl0 : 0 ≤ l := div_nonneg (by linarith) hda.le
    have hm0 : 0 ≤ m := div_nonneg (by linarith) hda.le
    have hlm : l + m = 1 := by rw [hl, hm, ← add_div]; field_simp; ring
    have hb : l * a + m * d = b := by rw [hl, hm]; field_simp; ring
    have hc : m * a + l * d = c := by rw [hl, hm, show c = a + d - b by linarith]; field_simp; ring
    have h1 := hφ.2 (mem_univ a) (mem_univ d) hl0 hm0 hlm
    have h2 := hφ.2 (mem_univ a) (mem_univ d) hm0 hl0 (by linarith)
    simp only [smul_eq_mul] at h1 h2
    rw [hb] at h1; rw [hc] at h2
    have e : (l * φ a + m * φ d) + (m * φ a + l * φ d) = φ a + φ d := by
      linear_combination (φ a + φ d) * hlm
    linarith

noncomputable def clipPay (P x y : ℝ) : ℝ := max 0 (min P ((x - y) / 2))

def V24_3 (P x y t : ℝ) : Prop := t = clipPay P x y

def V24_3_derived (P x y t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ P ∧ ∀ φ : ℝ → ℝ, ConcaveOn ℝ univ φ → ∀ t', 0 ≤ t' → t' ≤ P → pairVal φ x y t' ≤ pairVal φ x y t

theorem clipPay_best {P x y : ℝ} (hP : 0 ≤ P) {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ univ φ) {t' : ℝ} (h0 : 0 ≤ t')
    (hP' : t' ≤ P) : pairVal φ x y t' ≤ pairVal φ x y (clipPay P x y) := by
  unfold clipPay pairVal
  rcases lt_or_ge ((x - y) / 2) 0 with hc | hc
  · rw [min_eq_right (by linarith), max_eq_left hc.le]
    simp only [sub_zero, add_zero]
    have := spread_le hφ (a := x - t') (b := x) (c := y) (d := y + t') (by linarith) (by linarith) (by ring)
    linarith
  · rcases le_or_gt ((x - y) / 2) P with hcP | hcP
    · rw [min_eq_right hcP, max_eq_right hc]
      exact equal_split_best hφ x y t'
    · rw [min_eq_left hcP.le, max_eq_right hP]
      have := spread_le hφ (a := y + t') (b := y + P) (c := x - P) (d := x - t') (by linarith) (by linarith)
        (by ring)
      linarith

theorem V24_3_iff {P : ℝ} (hP : 0 ≤ P) (x y t : ℝ) : V24_3 P x y t ↔ V24_3_derived P x y t := by
  have hcl0 : 0 ≤ clipPay P x y := le_max_left _ _
  have hclP : clipPay P x y ≤ P := max_le hP (min_le_left _ _)
  constructor
  · rintro rfl
    exact ⟨hcl0, hclP, fun φ hφ t' h0 h1 => clipPay_best hP hφ h0 h1⟩
  · rintro ⟨ht0, htP, hb⟩
    have hc : ConcaveOn ℝ univ (-(fun u : ℝ => u ^ 2)) := (Even.convexOn_pow (n := 2) even_two).neg
    have h := hb _ hc (clipPay P x y) hcl0 hclP
    simp only [pairVal, Pi.neg_apply] at h
    unfold V24_3
    unfold clipPay at h hcl0 hclP ⊢
    rcases lt_or_ge ((x - y) / 2) 0 with hc' | hc'
    · rw [min_eq_right (by linarith), max_eq_left hc'.le] at h ⊢
      nlinarith
    · rcases le_or_gt ((x - y) / 2) P with hcP | hcP
      · rw [min_eq_right hcP, max_eq_right hc'] at h ⊢
        nlinarith [sq_nonneg (t - (x - y) / 2)]
      · rw [min_eq_left hcP.le, max_eq_right hP] at h ⊢
        nlinarith

def V24_3h (P t : ℝ) : Prop := t = P / 2

theorem V24_3h_iff {P : ℝ} (hP : 0 ≤ P) (w t : ℝ) : V24_3h P t ↔ V24_3_derived P (w + P) w t := by
  rw [← V24_3_iff hP, V24_3, V24_3h, clipPay]
  rw [show (w + P - w) / 2 = P / 2 by ring, min_eq_right (by linarith), max_eq_right (by linarith)]

end V24

section V25

def V25_2 : Prop :=
  ∀ (a : ℝ → ℝ), StrictAnti a → ∀ c g0 : ℝ, 0 < c → ∀ T, c * a (T + 1) + g0 < c * a T + g0

theorem V25_2_iff : V25_2 ↔ True :=
  iff_true_intro fun _ ha _ _ hc T => CulturalProperty.registeredStolen_no_best ha hc T

def V25_3 : Prop :=
  (∀ q r : ℝ, 0 < r → CulturalProperty.diligencePay q 0 r < 0) ∧
  ∀ q0 q1 L r : ℝ, 0 ≤ q0 → 0 ≤ L → 0 ≤ CulturalProperty.diligencePay (q1 - q0) L r →
    0 ≤ CulturalProperty.diligencePay q1 L r

theorem V25_3_iff : V25_3 ↔ True :=
  iff_true_intro ⟨fun _ _ hr => CulturalProperty.theftPeriod_no_diligence hr,
    fun _ _ _ _ hq0 hL h => CulturalProperty.diligenceRule_wider hq0 hL h⟩

def V25_4 : Prop := ∀ a b L : ℝ, a < b → a < L → PropertyII.borne a L < PropertyII.borne b L

theorem V25_4_iff : V25_4 ↔ True := iff_true_intro fun _ _ _ hab haL => PropertyII.cheaper_avoider_lt hab haL

end V25

section V26

variable {W : World} {C : Contract W}

def V26_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lB lE : C.Law), lE ∈ C.feasible → ∀ o : W.Being, (∀ s, C.welfare lB s o < C.welfare lE s o) →
    (∀ s b, b ≠ o → C.welfare lB s b ≤ C.welfare lE s b) → ¬ C.Justified lB

theorem V26_1_iff (C : Contract W) [Nonempty C.State] : V26_1 C ↔ True :=
  iff_true_intro fun _ _ hE _ hown hothers => CulturalProperty.banNoAccess_not_justified hE hown hothers

open CulturalProperty

def V26_2 (vf vd g : ℝ) : Prop := vf ≤ vd + g

theorem V26_2_iff (vf vd g : ℝ) : V26_2 vf vd g ↔ optionSurplus vf vd g = vd + g :=
  option_retains_iff.symm

def V26_3 (vf vd g : ℝ) : Prop := vd + g < vf

theorem V26_3_iff (vf vd g : ℝ) : V26_3 vf vd g ↔ optionSurplus vf vd g = vf ∧ vd + g ≠ vf := by
  unfold V26_3 optionSurplus
  constructor
  · intro h; exact ⟨max_eq_left h.le, h.ne⟩
  · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne (max_eq_left_iff.1 h1) h2

end V26

end Civil
end Clauses
end Lex
