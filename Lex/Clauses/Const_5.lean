import Lex.Clauses.Const_4
import Lex.Concentration
import Lex.Catastrophe
import Lex.DerivedConstCourts
import Lex.Regulation
import Lex.Transitions
import Lex.ChoicesSettled
import Lex.PureMathII
import Lex.CoreExtElections
import Lex.Elections
import Lex.ExportRenewal

open Finset

set_option linter.unusedSectionVars false

namespace Lex
namespace Clauses
namespace Const

section A72

variable {W : World} {C : Contract W}

def C72_4 {Z : Catastrophe.Hazard C} (K : Catastrophe.CatLaws Z) (x : ℝ) : Prop :=
  x = K.grid.min' K.grid_nonempty

theorem C72_4_iff {Z : Catastrophe.Hazard C} (K : Catastrophe.CatLaws Z) {p : ℝ}
    (hA : Catastrophe.Accumulates Z p) (hC : Contract.Continues C) (hT : Catastrophe.Worse K)
    (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x) {x : ℝ} (hx : x ∈ K.grid) :
    C72_4 K x ↔ C.Justified (K.law x) :=
  (K.justified_iff hA hC hT only hx).symm

def C72_5 (p D Ds κ : ℝ) : Prop := κ ≤ p * (D - Ds)

theorem C72_5_iff (E : Concentration.Exposure C) {lC lS : C.Law} {G D Ds κ : ℝ}
    (hC : E.Gives lC G (G - D)) (hS : E.Gives lS (G - κ) (G - κ - Ds)) (hDs : 0 ≤ Ds) (hDsD : Ds ≤ D)
    (hκ0 : 0 ≤ κ) : C72_5 E.p D Ds κ ↔ C.Prefers lS lC := by
  rw [E.prefers_iff hS hC]
  constructor
  · intro h φ hφ
    exact Concentration.split_every_chooser E.p_mem.1 E.p_mem.2 hDs hDsD hκ0 h hφ
  · intro h
    have := h id chooser_id
    simp only [Concentration.lv, id] at this
    unfold C72_5
    nlinarith

def C72_6_keep (B₁ r Bₘ D₁ Dₘ : ℝ) : Prop := D₁ - Dₘ ≤ B₁ - r - Bₘ

theorem C72_6_keep_iff (E : Concentration.Exposure C) {lM lN : C.Law} {B₁ r Bₘ D₁ Dₘ : ℝ}
    (hM : E.Gives lM (B₁ - r) (B₁ - r - D₁)) (hN : E.Gives lN Bₘ (Bₘ - Dₘ)) (hp : 0 < E.p) (hDm : 0 ≤ Dₘ)
    (hDD : Dₘ ≤ D₁) : C72_6_keep B₁ r Bₘ D₁ Dₘ ↔ C.Prefers lM lN := by
  unfold C72_6_keep
  rw [E.prefers_iff hM hN, Concentration.monopoly_unanimous_iff hp E.p_mem.2 hDm hDD]

def C72_6_split (p B₁ r Bₘ D₁ Dₘ : ℝ) : Prop := B₁ - r - Bₘ ≤ p * (D₁ - Dₘ)

theorem C72_6_split_iff (E : Concentration.Exposure C) {lM lN : C.Law} {B₁ r Bₘ D₁ Dₘ : ℝ}
    (hM : E.Gives lM (B₁ - r) (B₁ - r - D₁)) (hN : E.Gives lN Bₘ (Bₘ - Dₘ)) (hDm : 0 ≤ Dₘ) (hDD : Dₘ ≤ D₁)
    (hΔ : 0 ≤ B₁ - r - Bₘ) : C72_6_split E.p B₁ r Bₘ D₁ Dₘ ↔ C.Prefers lN lM := by
  rw [E.prefers_iff hN hM]
  constructor
  · intro h
    exact Concentration.many_every_chooser E.p_mem.1 E.p_mem.2 hDm hDD hΔ h
  · intro h
    have := h id chooser_id
    simp only [Concentration.lv, id] at this
    unfold C72_6_split
    nlinarith

end A72

section A75

variable {W : World} {C : Contract W}

def C75_2 (C : Contract W) (o : W.Being) (hon : C.State → ℝ) (A : ℝ) : Prop :=
  Contract.pBad C o * A < Contract.honestTotal C o hon

theorem C75_2_iff {lC lP : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lC lP o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lC lP lo hi) (hlh : lo < hi)
    (hd : CriminalGaps.DeepLoss C lC lP lo) (hA : 0 < A) : C75_2 C o hon A ↔ ¬ C.Superior lP lC := by
  unfold C75_2
  rw [DerivedConstCourts.publicity_superior_iff hE hB hlh hd hA, not_le]

theorem C75_2_menu {lC lP : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lC lP o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lC lP lo hi) (hlh : lo < hi)
    (hd : CriminalGaps.DeepLoss C lC lP lo) (hA : 0 < A) (hmenu : C.feasible = {lC, lP}) :
    C75_2 C o hon A ↔ C.Justified lC :=
  (DerivedConstCourts.publicity_two_law_menu hE hB hlh hd hA hmenu).2.symm

end A75

section A80

variable {W : World} {C : Contract W} {holder : C.Office → W.Being} {l l' : C.Law}

def C80_3 (R : Checks.Chamber C holder l l') : Prop := C77_2 R

theorem C80_3_iff (hE : C.EqualBadChance) (R : Checks.Chamber C holder l l') (ha : W.actor (holder R.acting))
    (hc : W.actor (holder R.checking)) : C80_3 R ↔ R.Worth :=
  C77_2_iff hE R ha hc

theorem C80_3_equal_stakes (hE : C.EqualBadChance) (R : Checks.Chamber C holder l l') (ha : W.actor (holder R.acting))
    (hc : W.actor (holder R.checking)) (hHL : R.harmMass = R.lostMass) (hD : 0 < R.delayMass) :
    ¬ C80_3 R ∧ ¬ C.Superior l' l := by
  refine ⟨?_, (R.equal_stakes_not_superior hE ha hc hHL hD).1⟩
  unfold C80_3 C77_2
  rw [hHL, sub_self, mul_zero]
  exact not_lt.2 hD.le

end A80

section A85

def C85_4_fix (π G a : ℝ) : Prop := a ≤ π * G ∧ 0 < π * G

theorem C85_4_fix_iff (π G a : ℝ) :
    C85_4_fix π G a ↔ (0 < π * G - a ∧ 0 < π * G) ∨ (a = π * G ∧ 0 < π * G) := by
  unfold C85_4_fix
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1.lt_or_eq with h | h
    · exact Or.inl ⟨by linarith, h2⟩
    · exact Or.inr ⟨h, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by linarith, h2⟩
    · exact ⟨h1.le, h2⟩

def C85_4 (π G a : ℝ) : Prop := C85_4_fix π G a

theorem C85_4_iff (π G a : ℝ) : C85_4 π G a ↔ (0 < π * G - a ∧ 0 < π * G) ∨ (a = π * G ∧ 0 < π * G) :=
  C85_4_fix_iff π G a

theorem C85_4_fix_of_worth {π G a : ℝ} (ha : 0 ≤ a) (h : 0 < π * G - a) : C85_4_fix π G a := by
  have h' := (Regulation.petition_worth_iff π G a).1 h
  exact ⟨h'.le, lt_of_le_of_lt ha h'⟩

theorem C85_4_fix_eq {π G a : ℝ} (he : a = π * G) (hp : 0 < π * G) :
    C85_4_fix π G a ∧ ¬ 0 < π * G - a :=
  ⟨⟨he.le, hp⟩, by rw [he, sub_self]; exact lt_irrefl 0⟩

theorem C85_4_gap (π G a : ℝ) : ¬ C85_4_fix π G a ↔ (π * G < a ∨ π * G ≤ 0) := by
  unfold C85_4_fix
  rw [not_and_or, not_le, not_lt]

end A85

section A86

def C86_3 (R qb F : ℝ) : Prop := qb * F < R

theorem C86_3_iff (R qb F : ℝ) : C86_3 R qb F ↔ 0 < R - qb * F :=
  (Transitions.oneOff_better_iff R qb F).symm

theorem C86_3_before_gap (R qb F : ℝ) : ¬ 0 < R - qb * F ↔ R ≤ qb * F := by
  rw [not_lt, sub_nonpos]

end A86

section A88

def C88_3_before (q H c : ℝ) : Prop := q * H ≤ c

def C88_3 (q H c : ℝ) : Prop := q * H < c

theorem C88_3_iff {w q H c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hH : 0 < H) :
    C88_3 q H c ↔
      ¬ ∀ φ : ℝ → ℝ, Chooser φ → VeilRanked.valFines φ w q H ≤ VeilRanked.valConf φ w c := by
  unfold C88_3
  rw [ChoicesSettled.threshold_iff hq0 hq1 hH, div_le_iff₀ hH, not_le]

theorem C88_3_before_gap {w q H c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hH : 0 < H) :
    (C88_3_before q H c ∧ ∀ φ : ℝ → ℝ, Chooser φ → VeilRanked.valFines φ w q H ≤ VeilRanked.valConf φ w c) ↔
      q * H = c := by
  unfold C88_3_before
  rw [ChoicesSettled.threshold_iff hq0 hq1 hH, div_le_iff₀ hH]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; exact ⟨h.le, by linarith⟩

def C88_4_before (D : ℝ) : Prop := 0 < D

def C88_4 (θ g D : ℝ) : Prop := (1 - θ) * g < D

theorem C88_4_iff (θ g D : ℝ) : C88_4 θ g D ↔ Regulation.interimLoss θ g < D := Iff.rfl

theorem C88_4_before_gap (θ g D : ℝ) :
    (C88_4_before D ∧ ¬ Regulation.interimLoss θ g < D) ↔ 0 < D ∧ D ≤ (1 - θ) * g := by
  unfold C88_4_before Regulation.interimLoss
  rw [not_lt]

def C88_6 (K cr er cs es H n : ℝ) : Prop := K ≤ n * ((cs + es * H) - (cr + er * H))

theorem C88_6_iff (K cr er cs es H n : ℝ) :
    C88_6 K cr er cs es H n ↔ Regulation.ruleCost K cr er H n ≤ Regulation.standardCost cs es H n := by
  unfold C88_6 Regulation.ruleCost Regulation.standardCost
  constructor <;> intro h <;> nlinarith

end A88

section A89

def C89_1_before (c e r E : ℝ) : Prop := c / (e * r) < E

def C89_1 (c e r E : ℝ) : Prop := c / (e * r) ≤ E

theorem C89_1_iff {w c e r E : ℝ} (her : 0 < e * r) (her1 : e * r ≤ 1) (hE : 0 < E) :
    C89_1 c e r E ↔
      ∀ φ : ℝ → ℝ, Chooser φ → VeilRanked.valFines φ w (e * r) E ≤ VeilRanked.valConf φ w c := by
  unfold C89_1
  rw [ChoicesSettled.threshold_iff her.le her1 hE, div_le_iff₀ hE, div_le_iff₀ her]
  constructor <;> intro h <;> linarith

theorem C89_1_before_gap {w c e r E : ℝ} (her : 0 < e * r) (her1 : e * r ≤ 1) (hE : 0 < E) :
    (¬ C89_1_before c e r E ∧
      ∀ φ : ℝ → ℝ, Chooser φ → VeilRanked.valFines φ w (e * r) E ≤ VeilRanked.valConf φ w c) ↔
      E = c / (e * r) := by
  rw [← C89_1_iff her her1 hE]
  unfold C89_1_before C89_1
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm (not_lt.1 h1) h2
  · intro h; exact ⟨not_lt.2 h.le, h.ge⟩

end A89

section A93

def C93_2 (δ : ℝ) : Prop := δ = 1 / 2

theorem C93_2_iff {D δ : ℝ} (hD : 0 < D) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    C93_2 δ ↔ ∀ v v' : ℝ, 0 < v → 0 < v' →
      PureMathII.expSeats D v δ / v = PureMathII.expSeats D v' δ / v' :=
  (PureMathII.perVote_equal_iff hD h0 h1).symm

end A93

section A94

variable {W : World} {C : Contract W}

def C94_2 (C : Contract W) (ind inc : W.Being) : Prop :=
  ∀ (l l' : C.Law) (D : Elections.Drawing C l l'), D.E = (fun s => C.bad s ind) →
    D.E' = (fun s => C.selfish s inc) → (∃ b, 0 < D.harm b) → C.Superior l l'

theorem C94_2_iff {l l' : C.Law} (D : Elections.Drawing C l l') {ind inc : W.Being}
    (hE : D.E = fun s => C.bad s ind) (hE' : D.E' = fun s => C.selfish s inc) {b₀ : W.Being} (hb₀ : 0 < D.harm b₀) :
    C94_2 C ind inc ↔ Contract.pBad C ind < Contract.chanceOf C (fun s => C.selfish s inc) :=
  ⟨fun h => (CoreExtElections.independent_superior_iff D hE hE' hb₀).1 (h l l' D hE hE' ⟨b₀, hb₀⟩),
    fun h _ _ D' h1 h2 ⟨_, hb⟩ => (CoreExtElections.independent_superior_iff D' h1 h2 hb).2 h⟩

theorem C94_2_holds {ind inc : W.Being} (hG3 : BadMinority C) (hind : W.actor ind) (hinc : W.actor inc) :
    C94_2 C ind inc := by
  rintro l l' D hE hE' ⟨b, hb⟩
  rw [CoreExtElections.independent_superior_iff D hE hE' hb]
  have h1 := hG3.lt_half ind hind
  have h2 := Contract.selfish_gt_half (C := C) hinc
  have hm : Contract.mass C = ∑ s ∈ C.states, C.prob s := rfl
  linarith

example : C94_2 Elections.Models.drC (1 : Fin 3) (0 : Fin 3) :=
  C94_2_holds (Worlds.Free.mk_badMinority (by norm_num) le_rfl) trivial trivial

end A94

section A96

variable {W : World} {C : Contract W}

def C96_1 (pR pA g w κ : ℝ) : Prop := κ ≤ (pA - pR) * (g - w)

theorem C96_1_iff {pR pA g w κ : ℝ} :
    C96_1 pR pA g w κ ↔ Concentration.lv id pA g w ≤ Concentration.lv id pR (g - κ) (w - κ) := by
  unfold C96_1
  simp only [Concentration.lv, id]
  constructor <;> intro h <;> nlinarith

theorem C96_1_free {lR lA : C.Law} (E E' : Concentration.Exposure C) {g w : ℝ}
    (hR : E.Gives lR g w) (hA : E'.Gives lA g w) {q c β : ℝ} {m : ℕ} (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1)
    (hc0 : 0 ≤ c) (hc : c ≤ 1) (hβ : 1 / 2 < β) (hE : E.p = 1 - Majority.jury q m)
    (hE' : E'.p = 1 - (1 - β) * c) (hwg : w < g) : C96_1 E.p E'.p g w 0 ∧ C.Superior lR lA := by
  refine ⟨?_, Elections.referendum_on_own_stake E E' hR hA hq hq1 hc0 hc hβ hE hE' hwg⟩
  have hj := Majority.jury_ge hq hq1 m
  have h1 : (1 - β) * c ≤ 1 / 2 := by nlinarith
  unfold C96_1
  rw [hE, hE']
  exact mul_nonneg (by linarith) (by linarith)

example : C96_1 (1 / 4) (1 / 2) 10 2 2 ∧ ¬ C96_1 (1 / 4) (1 / 2) 10 2 (5 / 2) := by
  unfold C96_1; norm_num

end A96

section A102

variable {W : World} {C : Contract W}

open ExportRenewal

def C102_4 (R : RenewalCost C) (κ : ℝ) : Prop :=
  ((∀ s, C.bad s R.exec → ¬ C.bad s R.leg) ∧
      κ ≤ R.q / RenewalCost.totalW C * (1 - R.θ) * (R.H - R.G)) ∨
    ((∃ s, C.bad s R.exec ∧ C.bad s R.leg) ∧ κ = 0 ∧ R.G ≤ R.H)

theorem C102_4_iff (hE : C.EqualBadChance) (R : RenewalCost C) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ b ∈ R.S, R.cost b = κ * R.scale b) :
    C102_4 R κ ↔ C.Superior R.concur R.solo := by
  have hP := R.totalW_pos
  by_cases hnj : ∀ s, C.bad s R.exec → ¬ C.bad s R.leg
  · rw [R.superior_iff_of_no_joint hE hnj hκ]
    have hj : ¬ ∃ s, C.bad s R.exec ∧ C.bad s R.leg := fun ⟨s, h1, h2⟩ => hnj s h1 h2
    have e : R.q / RenewalCost.totalW C * (1 - R.θ) * (R.H - R.G) =
        R.q * (1 - R.θ) * (R.H - R.G) / RenewalCost.totalW C := by ring
    unfold C102_4
    rw [e, le_div_iff₀ hP]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · linarith
      · exact absurd h hj
    · intro h
      exact Or.inl ⟨hnj, by linarith⟩
  · have hj : ∃ s, C.bad s R.exec ∧ C.bad s R.leg := by
      push_neg at hnj
      exact hnj
    rw [R.superior_iff_of_joint hE hj hκ0 hκ]
    unfold C102_4
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h hnj
      · exact h
    · intro h
      exact Or.inr ⟨hj, h⟩

end A102

end Const
end Clauses
end Lex
