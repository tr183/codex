import Lex.FoundationAxioms
import Lex.ResidueRules
import Lex.Simplicity
import Lex.ChoicesSettled
import Lex.RulesPresumptions
import Lex.FoundationsThree
import Lex.Mergers
import Lex.Lineages
import Lex.ConstFamiliesII
import Lex.PremiseFacts
import Lex.EqualRights
import Lex.TraitThreshold
import Lex.FoundationsGaps
import Lex.Freedom

open Finset Filter

set_option linter.unusedSectionVars false

namespace Lex
namespace Clauses
namespace Const

section A1

variable {W : World} (C : Contract W)

def C1_2 (l' l : C.Law) : Prop :=
  (∃ N : ℕ, ∀ T, N ≤ T → ∀ φ, Chooser φ → C.value T φ l ≤ C.value T φ l') ∧
    ∃ φ, Chooser φ ∧ ∃ N : ℕ, ∀ T, N ≤ T → C.value T φ l < C.value T φ l'

theorem C1_2_iff (l' l : C.Law) : C1_2 C l' l ↔ C.Superior l' l := by
  unfold C1_2 Contract.Superior Contract.Prefers
  simp only [Filter.eventually_atTop]

def C1_2_ch (φ : ℝ → ℝ) : Prop := FoundationAxioms.ShiftMonotone φ ∧ FoundationAxioms.SpreadAverse φ

theorem C1_2_ch_iff (φ : ℝ → ℝ) : C1_2_ch φ ↔ Chooser φ := (FoundationAxioms.chooser_iff_axioms φ).symm

def C1_5 : Prop := ∃ l, C.Justified l

theorem C1_5_iff (hfin : C.feasible.Finite) : C1_5 C ↔ C.feasible.Nonempty :=
  ⟨fun ⟨l, hl⟩ => ⟨l, hl.1⟩, fun hne => C.exists_justified hfin hne⟩

def C1_6c (lA lF : C.Law) : Prop := ∀ T φ, Chooser φ → C.value T φ lF ≤ C.value T φ lA

theorem C1_6c_iff {lA lF : C.Law} (h : ResidueRules.AppealOption C lA lF) : C1_6c C lA lF ↔ C.Prefers lA lF :=
  ⟨fun hv => Contract.Prefers.of_forall hv, fun _ T _ hφ =>
    Contract.value_le_of_le (fun s b => by rw [h.welfare_eq]; linarith [h.gain_nonneg s b]) hφ T⟩

end A1

section A2

variable {W : World} (C : Contract W)

def C2_1 : Prop := ∀ l, C.Justified l → ¬ ∃ l' ∈ C.feasible, C.ParetoBetter l' l

theorem C2_1_iff : C2_1 C ↔ ∀ l, C.Justified l → C.Efficient l :=
  ⟨fun h l hl => h l hl, fun _ _ hl => hl.efficient⟩

theorem C2_1_holds : C2_1 C := fun _ hl => hl.efficient

end A2

section A3

variable {W : World} {C : Contract W} {l l' : C.Law}

def C3_2a (D : Simplicity.Detail C l l') : Prop := D.burden ≤ D.accuracy

theorem C3_2a_iff (D : Simplicity.Detail C l l') {m : ℝ} (hR : Contract.Regressive C l l' m)
    (hg : ∃ s b, C.welfare l s b < C.welfare l' s b) : C3_2a D ↔ C.Superior l' l :=
  (D.superior_iff hR hg).symm

def C3_2b_nr (D : Simplicity.Detail C l l') : Prop := D.accuracy < D.burden

theorem C3_2b_nr_iff (D : Simplicity.Detail C l l') {m : ℝ} (hR : Contract.Regressive C l l' m)
    (hg : ∃ s b, C.welfare l s b < C.welfare l' s b) : C3_2b_nr D ↔ ¬ C.Superior l' l := by
  rw [D.superior_iff hR hg, not_le]; rfl

theorem C3_2b_nr_sound (D : Simplicity.Detail C l l') (h : C3_2b_nr D) : ¬ C.Superior l' l :=
  D.not_superior_detailed h

def C3_2b_before (D : Simplicity.Detail C l l') : Prop := D.accuracy < D.burden

def C3_2b (D : Simplicity.Detail C l l') : Prop := D.accuracy ≤ D.burden

theorem C3_2b_iff (D : Simplicity.Detail C l l') {m : ℝ} (hR : Contract.Regressive C l' l m)
    (hc : ∃ s b, C.welfare l' s b < C.welfare l s b) : C3_2b D ↔ C.Superior l l' :=
  (D.simpler_superior_iff hR hc).symm

theorem C3_2b_before_gap (D : Simplicity.Detail C l l') {m : ℝ} (hR : Contract.Regressive C l' l m)
    (hc : ∃ s b, C.welfare l' s b < C.welfare l s b) :
    (C3_2b_before D ↔ C.Superior l l') ↔ D.accuracy ≠ D.burden := by
  rw [← C3_2b_iff D hR hc]
  unfold C3_2b_before C3_2b
  constructor
  · intro h heq; exact (ne_of_lt (h.2 heq.le)) heq
  · intro hne; exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩

end A3

section A5

def C5_2 {W : World} (C : Contract W) (b h : W.Being) : Prop := C.chance b = C.chance h / copies b

theorem C5_2_iff {W : World} (C : Contract W) {b h : W.Being} (hb : W.kind b ≠ .animal) (hh : W.kind h = .human)
    (hs : W.Single h) : C5_2 C b h ↔ True :=
  ⟨fun _ => trivial, fun _ => C.copy_chance hb hh hs⟩

def C5_2_found (N : ℝ) (k : ℕ) : Prop := (k : ℝ) * (1 / N / k) = 1 / N

theorem C5_2_found_iff (N : ℝ) {k : ℕ} (hk : 0 < k) : C5_2_found N k ↔ True :=
  ⟨fun _ => trivial, fun _ => FoundationsThree.founding_lineage_weight N hk⟩

open VeilRanked in

def C5_12 (c H q : ℝ) : Prop := c / H ≤ q

open VeilRanked in

theorem C5_12_iff {w q H c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hH : 0 < H) :
    C5_12 c H q ↔ ∀ φ : ℝ → ℝ, Chooser φ → valFines φ w q H ≤ valConf φ w c :=
  (ChoicesSettled.threshold_iff hq0 hq1 hH).symm

open VeilRanked in

def C5_12_bare (c H : ℝ) : Prop := ¬ C5_12 c H 0

open VeilRanked in

theorem C5_12_bare_iff {w H c : ℝ} (hH : 0 < H) :
    C5_12_bare c H ↔ ¬ ∀ φ : ℝ → ℝ, Chooser φ → valFines φ w 0 H ≤ valConf φ w c := by
  unfold C5_12_bare
  rw [C5_12_iff (w := w) le_rfl zero_le_one hH]

open RulesPresumptions in

def C5_13_fix (c q q' H : ℝ) : Prop := q * (H - c) ≤ q' * H

open RulesPresumptions in

theorem C5_13_fix_iff {w c q q' H : ℝ} (hc : 0 ≤ c) (hcH : c ≤ H) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hq' : 0 ≤ q')
    (hq'1 : q' ≤ 1) : C5_13_fix c q q' H ↔ ∀ φ, Chooser φ → inq φ w c q' H ≤ lot φ w q H :=
  (rule_unanimous_iff hc hcH hq hq1 hq' hq'1).symm

open RulesPresumptions in

def C5_13 (c q q' H : ℝ) : Prop := C5_13_fix c q q' H

open RulesPresumptions in

theorem C5_13_iff {w c q q' H : ℝ} (hc : 0 ≤ c) (hcH : c ≤ H) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hq' : 0 ≤ q')
    (hq'1 : q' ≤ 1) : C5_13 c q q' H ↔ ∀ φ, Chooser φ → inq φ w c q' H ≤ lot φ w q H :=
  C5_13_fix_iff hc hcH hq hq1 hq' hq'1

open RulesPresumptions in

theorem C5_13_gap {w c q q' H : ℝ} (hc : 0 ≤ c) (hcH : c ≤ H) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hq' : 0 ≤ q')
    (hq'1 : q' ≤ 1) :
    ¬ (∀ φ, Chooser φ → inq φ w c q' H ≤ lot φ w q H) ↔ q' * H < q * (H - c) := by
  rw [← C5_13_fix_iff hc hcH hq hq1 hq' hq'1]
  exact not_le

end A5

section A6

variable {W W' : World} {C : Contract W} {C' : Contract W'}

def C6_3 (E : LifeEvent C C') (m : W'.Being) : Prop := C'.chance m = C.chance E.h / copies m

theorem C6_3_iff (E : LifeEvent C C') {m : W'.Being} (hm : W'.kind m ≠ .animal) : C6_3 E m ↔ True :=
  ⟨fun _ => trivial, fun _ => Mergers.merged_share E hm⟩

def C6_3_cont (m : W'.Being) (A' B' : W'.Lineage) : Prop := W'.lineage m = A' ∨ W'.lineage m = B'

theorem C6_3_cont_iff [DecidableEq W.Lineage] [DecidableEq W'.Lineage] (E : LifeEvent C C')
    {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal) (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    {A B : W.Lineage} (hAB : A ≠ B) (himg : V.image W.lineage = {A, B})
    {V' : Finset W'.Being} (hV' : ∀ b ∈ V', W'.kind b ≠ .animal)
    (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V')
    {A' B' : W'.Lineage} (hAB' : A' ≠ B') {m : W'.Being}
    (himg' : V'.image W'.lineage = insert (W'.lineage m) {A', B'}) :
    C6_3_cont m A' B' ↔ ∑ b ∈ V', C'.chance b = ∑ b ∈ V, C.chance b :=
  (Mergers.merger_two_lineages E hV hcl hAB himg hV' hcl' hAB' himg').symm

def C6_3_one (σ : ℝ) (parts : List ℝ) : Prop := Lineages.mergedStanding σ parts ≤ σ

theorem C6_3_one_iff (σ : ℝ) (parts : List ℝ) : C6_3_one σ parts ↔ True :=
  ⟨fun _ => trivial, fun _ => Lineages.mergedStanding_le σ parts⟩

def C6_5 (C : Contract W) (b h : W.Being) (lK lD : C.Law) : Prop :=
  ∀ φ : ℝ → ℝ, ∀ᶠ T in atTop, C.value T φ lK - C.value T φ lD =
    C.chance h / copies b * ∑ s ∈ C.states, C.prob s * (φ (C.welfare lK s b) - φ (C.welfare lD s b))

theorem C6_5_iff (C : Contract W) {b h : W.Being} (hb : W.kind b ≠ .animal) (hh : W.kind h = .human) (hs : W.Single h)
    {lK lD : C.Law}
    (hout : ∀ s c, c ≠ b → C.welfare lK s c = C.welfare lD s c) : C6_5 C b h lK lD ↔ True :=
  ⟨fun _ => trivial, fun _ φ => Lineages.deletion_cost hb hh hs hout φ⟩

def C6_5_last (C : Contract W) (b h : W.Being) : Prop := copies b = 1 → C.chance b = C.chance h

theorem C6_5_last_iff (C : Contract W) {b h : W.Being} (hb : W.kind b ≠ .animal) (hh : W.kind h = .human)
    (hs : W.Single h) : C6_5_last C b h ↔ True :=
  ⟨fun _ => trivial, fun _ h1 => Lineages.deletion_last hb hh hs h1⟩

def C6_6 (C : Contract W) (susp : ℝ → C.Law) : Prop := ∀ d d' : ℝ, d ≤ d' → C.Prefers (susp d) (susp d')

theorem C6_6_iff (C : Contract W) {b : W.Being} {susp : ℝ → C.Law} {u v : C.State → ℝ} (hv : ∀ s, 0 ≤ v s)
    (hw : ∀ d s, C.welfare (susp d) s b = u s - d * v s)
    (hout : ∀ d d' s c, c ≠ b → C.welfare (susp d) s c = C.welfare (susp d') s c) : C6_6 C susp ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ hdd => Lineages.suspension_weighs_duration hv hw hout hdd⟩

open ConstFamiliesII in

def C6_7 (w S x h : ℝ) : Prop := ∀ φ : ℝ → ℝ, Chooser φ → vCons φ w S x h ≤ vHyb φ w S x h ∧ vTake φ w S ≤ vHyb φ w S x h

open ConstFamiliesII in

theorem C6_7_iff {w S x h : ℝ} (hx : 0 ≤ x) (hxS : 2 * x ≤ S) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) : C6_7 w S x h ↔ True :=
  ⟨fun _ => trivial, fun _ _ hφ => ⟨hyb_ge_cons hφ (by linarith) hh0, hyb_ge_take hφ hx hxS hh0 hh1⟩⟩

end A6

section A7

def C7_1d (p : ℝ) : Prop := p < 1 / 2

theorem C7_1d_iff {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : C7_1d p ↔ 3 * p ^ 2 - 2 * p ^ 3 < p :=
  (PremiseFacts.panel_safer_iff h0 h1).symm

end A7

section A8

variable {W : World} {C : Contract W}

def C8_1 (C : Contract W) (l : C.Law) (r : W.Right) : Prop := ∀ b, W.capable b r → C.holds l b r

theorem C8_1_iff {l : C.Law} (h : C.Justified l) {r : W.Right} (hr : EqualRights.NonRival C r) : C8_1 C l r ↔ True :=
  ⟨fun _ => trivial, fun _ _ hb => EqualRights.holds_of_nonRival h hr hb⟩

open TraitThreshold in

def C8_3 (K : Case) : Prop := (1 - K.p) * K.c ≤ K.p * K.d * K.H ∧ K.c ≤ K.H

open TraitThreshold in

theorem C8_3_iff (P : Population) (hp : P.T.p < 1) :
    C8_3 P.T ↔ ∀ φ : ℝ → ℝ, Chooser φ → P.blindNone φ ≤ P.targeting φ := by
  rw [P.every_prefers_targeting_iff]
  unfold C8_3
  constructor
  · rintro ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩
  · rintro (h | ⟨h2, h1⟩)
    · exact absurd h (by linarith)
    · exact ⟨h1, h2⟩

def C8_4_dominated (X Y k : ℝ) : Prop :=
  (∀ φ : ℝ → ℝ, Chooser φ → 2 * φ ((X + Y) / 2 - k) ≤ φ X + φ Y) ∧ 2 * ((X + Y) / 2 - k) < X + Y

def C8_4_fix (X Y k : ℝ) : Prop := k < (X - Y) / 2

theorem C8_4_fix_iff {X Y k : ℝ} (hXY : Y < X) : C8_4_fix X Y k ↔ ¬ C8_4_dominated X Y k := by
  unfold C8_4_fix C8_4_dominated
  constructor
  · rintro hk ⟨hall, hstrict⟩
    rcases le_or_gt k 0 with h0 | h0
    · linarith
    · obtain ⟨-, hc⟩ := FoundationsGaps.rotation_split h0 hk
      have := hall (fun x => min x ((X + Y) / 2 - k)) (chooser_min _)
      simp only [min_self] at hc this
      linarith
  · intro h
    by_contra hk
    push_neg at hk
    apply h
    have hr : (X + Y) / 2 - k ≤ Y := by linarith
    refine ⟨fun φ hφ => ?_, by linarith⟩
    have h1 := hφ.1 hr
    have h2 := hφ.1 (hr.trans hXY.le)
    linarith

def C8_4 (X Y k : ℝ) : Prop := C8_4_fix X Y k

theorem C8_4_iff {X Y k : ℝ} (hXY : Y < X) : C8_4 X Y k ↔ ¬ C8_4_dominated X Y k := C8_4_fix_iff hXY

theorem C8_4_gap {X Y k : ℝ} (hXY : Y < X) : C8_4_dominated X Y k ↔ (X - Y) / 2 ≤ k :=
  not_iff_not.1 ((C8_4_fix_iff hXY).symm.trans not_le.symm)

end A8

section A10

open RulesPresumptions in

def C10_2 (q₁ H₁ q₂ H₂ : ℝ) : Prop := H₁ ≤ H₂ ∧ q₁ * H₁ ≤ q₂ * H₂

open RulesPresumptions in

theorem C10_2_iff {w q₁ q₂ H₁ H₂ : ℝ} (hq₁ : 0 < q₁) (hq₁' : q₁ ≤ 1) (hq₂ : 0 ≤ q₂) (hq₂' : q₂ ≤ 1)
    (hH₁ : 0 < H₁) (hH₂ : 0 ≤ H₂) :
    C10_2 q₁ H₁ q₂ H₂ ↔ ∀ φ, Chooser φ → lot φ w q₂ H₂ ≤ lot φ w q₁ H₁ := by
  rw [two_lotteries_iff hq₁.le hq₁' hq₂ hq₂' hH₁.le hH₂]
  unfold C10_2
  constructor
  · exact fun h => Or.inr h
  · rintro (h | h)
    · rcases h with h | h
      · exact absurd h hq₁.ne'
      · exact absurd h hH₁.ne'
    · exact h

end A10

section A12

variable {W : World} {C : Contract W}

def C12_2 (C : Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (l : C.Law) : Prop := Contract.ExAnteFreedom C compt lift l

theorem C12_2_iff {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    (hS : Freedom.Sovereign C compt lift) {l : C.Law} (h : C.Justified l) : C12_2 C compt lift l ↔ True :=
  ⟨fun _ => trivial, fun _ => Freedom.exAnteFreedom_of_justified hS h⟩

end A12

section A18

open VeilRanked

def C18_3_fix (_a c u z : ℝ) : Prop := u < z + c

theorem C18_3_fix_iff {a c u z : ℝ} (hc : 0 ≤ c) (hz : z ≤ a - c) :
    C18_3_fix a c u z ↔ ¬ ∀ φ : ℝ → ℝ, Chooser φ → 0 ≤ mandateGap φ a c u z := by
  rw [mandate_iff hc hz, not_le]; rfl

def C18_3 (a c u z : ℝ) : Prop := C18_3_fix a c u z

theorem C18_3_iff {a c u z : ℝ} (hc : 0 ≤ c) (hz : z ≤ a - c) :
    C18_3 a c u z ↔ ¬ ∀ φ : ℝ → ℝ, Chooser φ → 0 ≤ mandateGap φ a c u z := C18_3_fix_iff hc hz

theorem C18_3_gap {a c u z : ℝ} (hc : 0 ≤ c) (hz : z ≤ a - c) :
    (∀ φ : ℝ → ℝ, Chooser φ → 0 ≤ mandateGap φ a c u z) ↔ z + c ≤ u :=
  mandate_iff hc hz

end A18

end Const
end Clauses
end Lex
