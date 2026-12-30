import Lex.International
import Lex.Polities
import Lex.GlobalGoods
import Lex.Elections
import Lex.Rectification
import Lex.ChoicesSettled

open Finset Filter

namespace Lex
namespace Clauses

section I1

variable {W : World}

def I1_1 (C : Contract W) : Prop :=
  ∀ x y : W.Being, W.kind x = .human → W.kind y = .human → W.Single x → W.Single y → C.chance x = C.chance y

theorem I1_1_iff (C : Contract W) : I1_1 C ↔ True :=
  iff_true_intro fun _ _ hx hy hsx hsy => Contract.chance_eq_of_human (C := C) hx hy hsx hsy

def I1_1p (C : Contract W) : Prop :=
  ∀ b b' : W.Being, W.kind b ≠ .animal → W.kind b' ≠ .animal → copies b = copies b' → C.chance b = C.chance b'

theorem I1_1p_iff (C : Contract W) : I1_1p C ↔ True :=
  iff_true_intro fun _ _ hb hb' h => International.chance_eq_of_copies (C := C) hb hb' h

def I1_2 (C : Contract W) : Prop :=
  ∀ l l' : C.Law, l ∈ C.feasible → l' ∈ C.feasible → (∀ s b, C.welfare l' s b = C.welfare l s b) →
    (C.Justified l ↔ C.Justified l')

theorem I1_2_iff (C : Contract W) : I1_2 C ↔ True :=
  iff_true_intro fun _ _ hl hl' h => International.justified_iff_of_welfare hl hl' h

def I1_3 (C : Contract W) (ι : Type) [DecidableEq ι] : Prop :=
  ∀ (pol : W.Being → ι) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law),
    C.value T φ l = ∑ p ∈ (W.upto T).image pol,
      ∑ b ∈ (W.upto T).filter (fun b => pol b = p), C.chance b * Contract.expect C φ l b

theorem I1_3_iff (C : Contract W) (ι : Type) [DecidableEq ι] : I1_3 C ι ↔ True :=
  iff_true_intro fun pol T φ l => International.value_by_polity pol T φ l

def I1_4 (C : Contract W) (ι : Type) [DecidableEq ι] : Prop :=
  ∀ (pol pol' : W.Being → ι) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law),
    ∑ p ∈ (W.upto T).image pol, ∑ b ∈ (W.upto T).filter (fun b => pol b = p), C.chance b * Contract.expect C φ l b =
      ∑ p ∈ (W.upto T).image pol', ∑ b ∈ (W.upto T).filter (fun b => pol' b = p),
        C.chance b * Contract.expect C φ l b

theorem I1_4_iff (C : Contract W) (ι : Type) [DecidableEq ι] : I1_4 C ι ↔ True :=
  iff_true_intro fun pol pol' T φ l =>
    (International.value_by_polity pol T φ l).symm.trans (International.value_by_polity pol' T φ l)

def I1_6 (C : Contract W) : Prop :=
  ∀ (b b' : W.Being) (l l' : C.Law), b ≠ b' → C.chance b = C.chance b' →
    (∀ s, C.welfare l' s b = (C.welfare l s b + C.welfare l s b') / 2) →
    (∀ s, C.welfare l' s b' = (C.welfare l s b + C.welfare l s b') / 2) →
    (∀ s c, c ≠ b → c ≠ b' → C.welfare l' s c = C.welfare l s c) → C.Prefers l' l

theorem I1_6_iff (C : Contract W) : I1_6 C ↔ True :=
  iff_true_intro fun _ _ _ _ hne hch hb hb' hr => International.prefers_equalize hne hch hb hb' hr

def I1_7 {K : Type*} (Q : Elections.Council K) : Prop := ∀ k k', Q.power k = Q.power k'

theorem I1_7_iff {K : Type*} [Nonempty K] (Q : Elections.Council K) :
    I1_7 Q ↔ ∃ c, 0 < c ∧ ∀ k, Q.beta k = c / Elections.psi (Q.m k) :=
  Q.equal_power_iff

def I1_8 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lu le : C.Law),
    (∀ s b, b ∈ G → C.welfare le s b = MarketFailures.mean C G lu s) →
    (∀ s b, b ∉ G → C.welfare le s b = C.welfare lu s b) →
    (∃ s, ∃ b ∈ G, C.welfare lu s b ≠ MarketFailures.mean C G lu s) → C.Superior le lu

theorem I1_8_iff (C : Contract W) : I1_8 C ↔ True :=
  iff_true_intro fun _ _ _ hin hout hne => GlobalGoods.global_equalize_superior hin hout hne

def I1_9 (L k : ℝ) : Prop := k ≤ L

theorem I1_9_iff (gv L k : ℝ) : I1_9 L k ↔ gv - L ≤ gv - k := by
  unfold I1_9; constructor <;> intro h <;> linarith

def I1_10 (B n N k : ℝ) : Prop := k < B / n - B / N

theorem I1_10_iff (B n N k : ℝ) : I1_10 B n N k ↔ B / N < B / n - k :=
  (GlobalGoods.screen_iff B n N k).symm

end I1

section I79

open Classical

variable {W : World}

def I79_1 (C : Contract W) : Prop :=
  ∀ l l' : C.Law, l ∈ C.feasible → l' ∈ C.feasible → (∀ s b, C.welfare l' s b = C.welfare l s b) →
    (C.Justified l ↔ C.Justified l')

theorem I79_1_iff (C : Contract W) : I79_1 C ↔ True :=
  iff_true_intro fun _ _ hl hl' h => Polities.recognition_no_weight hl hl' h

def I79_1a (C : Contract W) : Prop :=
  ∀ (j : C.Level) (t : C.Task) (b : W.Being), b ∈ C.affected t → b ∉ C.scope j → ¬ C.able j t

theorem I79_1a_iff (C : Contract W) : I79_1a C ↔ True :=
  iff_true_intro fun _ _ _ hb hj => Polities.not_able_of_unreached hb hj

def I79_2p (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (S R : Finset W.Being) (lU lX : C.Law), S.Nonempty → Contract.SharesGain C (S ∪ R) lX lU →
    (∀ b ∈ S, C.expWelfare lU b < C.expWelfare lX b) →
    (∀ s b, b ∉ S ∪ R → C.welfare lX s b ≤ C.welfare lU s b) →
    (∀ s, Contract.total C (S ∪ R) lX s < Contract.total C (S ∪ R) lU s) → ¬ C.Justified lX

theorem I79_2p_iff (C : Contract W) [Nonempty C.State] : I79_2p C ↔ True :=
  iff_true_intro fun _ _ _ _ hS hSG hg ho hl => (Polities.secession_by_part_rejected_of_sharesGain hS hSG hg ho hl).2

def I79_2r (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (S R : Finset W.Being) (lU lX : C.Law), R.Nonempty → Contract.SharesGain C (S ∪ R) lU lX →
    (∀ b ∈ R, C.expWelfare lX b < C.expWelfare lU b) →
    (∀ s b, b ∉ S ∪ R → C.welfare lU s b ≤ C.welfare lX s b) →
    (∀ s, Contract.total C (S ∪ R) lU s < Contract.total C (S ∪ R) lX s) → ¬ C.Justified lU

theorem I79_2r_iff (C : Contract W) [Nonempty C.State] : I79_2r C ↔ True :=
  iff_true_intro fun _ _ _ _ hR hS hk ho hg => (Polities.veto_by_remainder_rejected_of_sharesGain hR hS hk ho hg).2

end I79

section I80

variable {W : World}

def I80_1 (C : Contract W) (terr : C.Level → Set Place) : Prop :=
  ∀ (t : C.Task) (j : C.Level) (E : Finset W.Being) (b : W.Being),
    b ∈ Contract.electorate C t j E ↔ b ∈ E ∧ b ∈ C.affected t ∧ W.place b ∈ terr j ∧ W.party b

theorem I80_1_iff (C : Contract W) (terr : C.Level → Set Place) (hT : International.Territorial C terr) :
    I80_1 C terr ↔ True :=
  iff_true_intro fun t j E b => Polities.electorate_territorial hT t j E b

def I80_2 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (w0 : ℝ) (l lE : C.Law) (m : C.State → ℝ), (∀ b ∈ G, C.chance b = w0) → lE ∈ C.feasible →
    (∀ s, ∀ b ∈ G, C.welfare lE s b = m s) → (∀ s, ∑ b ∈ G, C.welfare l s b ≤ G.card * m s) →
    (∀ s b, b ∉ G → C.welfare l s b = C.welfare lE s b) → (∃ s, ∃ b ∈ G, C.welfare l s b < m s) →
    C.Superior lE l ∧ ¬ C.Justified l

theorem I80_2_iff (C : Contract W) : I80_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hch hE heq hm ho hg => Polities.equal_shares_superior hch hE heq hm ho hg

def I80_3 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (b : W.Being), l' ∈ C.feasible → Contract.Unharmed C l l' b →
    (∀ s, C.welfare l s b ≤ C.welfare l' s b) → (∃ s, C.welfare l s b < C.welfare l' s b) → ¬ C.Justified l

theorem I80_3_iff (C : Contract W) : I80_3 C ↔ True :=
  iff_true_intro fun _ _ _ hl' hu hs hg => Polities.stateless_not_justified hl' hu hs hg

end I80

section I82

variable {W : World}

def I82_2 (C : Contract W) : Prop :=
  ∀ (j : C.Level) (t : C.Task) (b : W.Being), b ∈ C.affected t → b ∉ C.scope j → ¬ C.able j t

theorem I82_2_iff (C : Contract W) : I82_2 C ↔ True :=
  iff_true_intro fun _ _ _ hb hn => Rectification.membership_level_unable hb hn

def I82_4 : Prop :=
  (∀ q q' R k : ℝ, q' ≤ q → 0 ≤ R → Rectification.Invests q R k → Rectification.Invests q' R k) ∧
    ∀ q R : ℝ, 0 < q → 0 < R → ∃ k, k ≤ R ∧ ¬ Rectification.Invests q R k

theorem I82_4_iff : I82_4 ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ hq hR h => Rectification.secure_invests_more hq hR h,
    fun _ _ hq hR => Rectification.insecure_chills hq hR⟩

def I82_5p (V s : ℝ) : Prop := Rectification.takingSurplus s V s = max (V - s) 0

theorem I82_5p_iff (V s : ℝ) : I82_5p V s ↔ True :=
  iff_true_intro (Rectification.taking_exact_efficient V s).1

def I82_5_fix (q H c : ℝ) : Prop := c / H ≤ q

theorem I82_5_fix_iff {w q H c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hH : 0 < H) :
    I82_5_fix q H c ↔ ∀ φ : ℝ → ℝ, Chooser φ → VeilRanked.valFines φ w q H ≤ VeilRanked.valConf φ w c :=
  (ChoicesSettled.threshold_iff hq0 hq1 hH).symm

def I82_5 (q H c : ℝ) : Prop := I82_5_fix q H c

theorem I82_5_iff {w q H c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hH : 0 < H) :
    I82_5 q H c ↔ ∀ φ : ℝ → ℝ, Chooser φ → VeilRanked.valFines φ w q H ≤ VeilRanked.valConf φ w c :=
  I82_5_fix_iff hq0 hq1 hH

theorem I82_5_gap {H c : ℝ} (hH : 0 < H) :
    (∀ q, 0 ≤ q → q ≤ 1 → I82_5_fix q H c) ↔ c ≤ 0 := by
  unfold I82_5_fix
  constructor
  · intro h
    have := h 0 le_rfl zero_le_one
    rwa [div_le_iff₀ hH, zero_mul] at this
  · intro hc q hq0 _
    exact (div_nonpos_of_nonpos_of_nonneg hc hH.le).trans hq0

end I82

end Clauses
end Lex
