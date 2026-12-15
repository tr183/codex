import Lex.Derived
import Lex.Markets
import Lex.MarketFailures
import Lex.QuickWins
import Lex.RegulationMenu
import Lex.MarketGaps
import Lex.CoreInstances
import Lex.Bottlenecks
import Lex.Checks
import Lex.ChecksOrder
import Lex.Organs
import Lex.SettledFamilies
import Lex.CostBenefit
import Lex.CostlyTransfers
import Lex.MarketGapsII

open Finset Filter

namespace Lex
namespace Clauses
namespace Market

section M1

variable {W : World} [Fintype W.Being] {G : Type} [Fintype G] {C : Contract W}
  {E : C.State → Markets.Economy W.Being G} {alloc : C.Law → C.State → W.Being → G → ℝ}

def M1_trade (C : Contract W) (E : C.State → Markets.Economy W.Being G) (alloc : C.Law → C.State → W.Being → G → ℝ)
    (l : C.Law) (s : C.State) (S : Finset W.Being) : Prop :=
  ∃ y : W.Being → G → ℝ, (∀ b ∈ S, 0 ≤ y b) ∧ (∀ g, ∑ b ∈ S, y b g ≤ ∑ b ∈ S, alloc l s b g) ∧
    (∀ b ∈ S, C.welfare l s b ≤ (E s).u b (y b)) ∧ ∃ b ∈ S, C.welfare l s b < (E s).u b (y b)

def M1_1 (C : Contract W) (E : C.State → Markets.Economy W.Being G)
    (alloc : C.Law → C.State → W.Being → G → ℝ) : Prop :=
  ∀ l, C.Justified l → ∀ s S, ¬ M1_trade C E alloc l s S

theorem M1_1_iff (h1 : Markets.OwnBundle C E alloc) (h2 : Markets.Scarce C E alloc) (h4 : Markets.Rich C E alloc) :
    M1_1 C E alloc ↔ True :=
  iff_true_intro fun _ hl s S => Markets.Justified.no_retrade hl h1 h2 h4 s S

def M1_2 (C : Contract W) (Gr : Finset W.Being) (lu le : C.Law) : Prop :=
  (∀ s b, b ∈ Gr → C.welfare le s b = MarketFailures.mean C Gr lu s) →
    (∀ s b, b ∉ Gr → C.welfare le s b = C.welfare lu s b) →
    (∃ s, ∃ b ∈ Gr, C.welfare lu s b ≠ MarketFailures.mean C Gr lu s) → C.Superior le lu

theorem M1_2_iff (Gr : Finset W.Being) (lu le : C.Law) : M1_2 C Gr lu le ↔ True :=
  iff_true_intro fun hin hout hne => MarketFailures.equalize_superior hin hout hne

def M1_3 (C : Contract W) (E : C.State → Markets.Economy W.Being G)
    (alloc : C.Law → C.State → W.Being → G → ℝ) (l : C.Law) (m Sstar : ℝ) (lr : C.Law) : Prop :=
  C.Justified l → C.Justified lr → Markets.MarketAfterRedistribution C E alloc l ∧ m < Sstar

theorem M1_3_iff [Nonempty W.Being] {l : C.Law} (h1 : Markets.OwnBundle C E alloc) (h2 : Markets.Scarce C E alloc)
    (h3 : Markets.Nonsatiated C E) (h4 : Markets.Rich C E alloc) (hc : ∀ s b, Markets.ConvexPrefs ((E s).u b))
    (hcont : ∀ s b, ContinuousOn ((E s).u b) {y | 0 ≤ y}) (hint : ∀ s b g, 0 < alloc l s b g)
    {Gr : Finset W.Being} {lf lr : C.Law} {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ}
    (hR : Contract.Regulation C Gr lf lr base m y) (hlf : lf ∈ C.feasible) (hG : Gr.Nonempty) {r : W.Being}
    (hr : W.actor r) {Sstar : ℝ} (hle : ∀ s, y s ≤ Sstar) (hcap : ∀ s, C.bad s r → y s < Sstar) :
    M1_3 C E alloc l m Sstar lr ↔ True :=
  iff_true_intro fun hl hJ => Derived.regulation_limited_to_market_failures hl h1 h2 h3 h4 hc hcont hint hR hJ hlf
    hG hr hle hcap

end M1

section M2

variable {W : World} {C : Contract W} {Gr : Finset W.Being} {lf lr : C.Law} {base : W.Being → ℝ} {m : ℝ}
  {y : C.State → ℝ}

def M2_1 (p Rbad Rgood Sstar m : ℝ) : Prop := p * Rbad + (1 - p) * Rgood ≤ Sstar - m

open Classical in

theorem M2_1_iff {r : W.Being} {Sstar Rgood Rbad : ℝ}
    (hgood : ∀ s, ¬ C.bad s r → y s = Sstar - Rgood) (hbadr : ∀ s, C.bad s r → y s = Sstar - Rbad)
    (hP : 0 < ∑ s ∈ C.states, C.prob s) :
    M2_1 ((∑ s ∈ C.states.filter (C.bad · r), C.prob s) / ∑ s ∈ C.states, C.prob s) Rbad Rgood Sstar m ↔
      (∑ s ∈ C.states, C.prob s) * m ≤ ∑ s ∈ C.states, C.prob s * y s := by
  set P := ∑ s ∈ C.states, C.prob s
  set Pb := ∑ s ∈ C.states.filter (C.bad · r), C.prob s
  set Pg := ∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s
  have hsplit := Finset.sum_filter_add_sum_filter_not C.states (C.bad · r) (fun s => C.prob s * y s)
  have hb : ∑ s ∈ C.states.filter (C.bad · r), C.prob s * y s = Pb * (Sstar - Rbad) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs => by rw [hbadr s (Finset.mem_filter.1 hs).2]
  have hg : ∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s * y s = Pg * (Sstar - Rgood) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs => by rw [hgood s (Finset.mem_filter.1 hs).2]
  have hPP : Pb + Pg = P := Finset.sum_filter_add_sum_filter_not C.states (C.bad · r) C.prob
  have hy : ∑ s ∈ C.states, C.prob s * y s = Pb * (Sstar - Rbad) + Pg * (Sstar - Rgood) := by
    rw [← hsplit, hb, hg]
  have hPg : Pg = P - Pb := by linarith
  rw [hy, hPg]
  unfold M2_1
  have e : (Pb / P) * Rbad + (1 - Pb / P) * Rgood = (Pb * Rbad + (P - Pb) * Rgood) / P := by
    field_simp
  rw [e, div_le_iff₀ hP]
  constructor <;> intro h <;> nlinarith

open Classical in

theorem M2_1_of_justified (hR : Contract.Regulation C Gr lf lr base m y) (h : C.Justified lr)
    (hlf : lf ∈ C.feasible) (hG : Gr.Nonempty) {r : W.Being} {Sstar Rgood Rbad : ℝ}
    (hgood : ∀ s, ¬ C.bad s r → y s = Sstar - Rgood) (hbadr : ∀ s, C.bad s r → y s = Sstar - Rbad)
    (hP : 0 < ∑ s ∈ C.states, C.prob s) :
    M2_1 ((∑ s ∈ C.states.filter (C.bad · r), C.prob s) / ∑ s ∈ C.states, C.prob s) Rbad Rgood Sstar m :=
  (M2_1_iff (m := m) (y := y) hgood hbadr hP).2 (hR.test h hlf hG)

def M2_2 (C : Contract W) (lr : C.Law) (m Sstar : ℝ) : Prop := Sstar ≤ m → ¬ C.Justified lr

theorem M2_2_iff (Sstar : ℝ) : M2_2 C lr m Sstar ↔ (C.Justified lr → m < Sstar) := by
  unfold M2_2
  constructor
  · intro h hJ; by_contra hc; exact h (not_lt.1 hc) hJ
  · intro h hle hJ; exact absurd (h hJ) (not_lt.2 hle)

theorem M2_2_holds (hR : Contract.Regulation C Gr lf lr base m y) (hlf : lf ∈ C.feasible) (hG : Gr.Nonempty)
    {r : W.Being} (hr : W.actor r) {Sstar : ℝ} (hle : ∀ s, y s ≤ Sstar) (hcap : ∀ s, C.bad s r → y s < Sstar) :
    M2_2 C lr m Sstar :=
  (M2_2_iff Sstar).2 fun hJ => hR.needs_failure hJ hlf hG hr hle hcap

def M2_3 (m : ℝ) (y : C.State → ℝ) : Prop := (∀ s, m ≤ y s) ∧ ∃ s, m < y s

theorem M2_3_iff (hR : Contract.Regulation C Gr lf lr base m y) (hG : Gr.Nonempty) :
    M2_3 m y ↔ C.ParetoBetter lr lf := by
  constructor
  · rintro ⟨hge, hgt⟩; exact hR.paretoBetter hG hge hgt
  · rintro ⟨hle, s, b, hlt⟩
    obtain ⟨b0, hb0⟩ := hG
    refine ⟨fun s => ?_, s, ?_⟩
    · have := hle s b0
      rw [hR.market s b0 hb0, hR.regulated s b0 hb0] at this
      linarith
    · by_cases hb : b ∈ Gr
      · rw [hR.market s b hb, hR.regulated s b hb] at hlt
        linarith
      · rw [hR.outside s b hb] at hlt
        exact absurd hlt (lt_irrefl _)

def M2_4 (C : Contract W) (m : ℝ) (y : C.State → ℝ) : Prop :=
  (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s

theorem M2_4_iff (hR : Contract.Regulation C Gr lf lr base m y) (hG : Gr.Nonempty) :
    M2_4 C m y ↔ ∀ᶠ T in atTop, C.value T id lf < C.value T id lr :=
  (RegulationMenu.Regulation.utilitarian_iff hR hG).symm

theorem M2_4_not_defeated (hR : Contract.Regulation C Gr lf lr base m y) (hG : Gr.Nonempty) (h : M2_4 C m y) :
    ¬ C.Superior lf lr :=
  QuickWins.correction_not_defeated ((M2_4_iff hR hG).1 h)

end M2

section M3

variable {W : World} {C : Contract W} {Gr : Finset W.Being} {lf lr : C.Law} {base : W.Being → ℝ} {m : ℝ}
  {y : C.State → ℝ}

def M3_1 (C : Contract W) (lf lr : C.Law) : Prop := ¬ C.Superior lf lr ∧ ¬ C.Superior lr lf

theorem M3_1_iff (hR : Contract.Regulation C Gr lf lr base m y) (hG : Gr.Nonempty) (hgt : M2_4 C m y) :
    M3_1 C lf lr ↔ ∃ s, y s < m := by
  constructor
  · rintro ⟨-, h2⟩
    by_contra hn
    push Not at hn
    exact h2 ((RegulationMenu.Regulation.superior_iff hR hG hgt).2 hn)
  · rintro ⟨s1, hs1⟩
    exact RegulationMenu.Regulation.incomparable hR hG hgt hs1

def M3_1b (m : ℝ) (y : C.State → ℝ) : Prop := ∀ s, m ≤ y s

theorem M3_1b_iff (hR : Contract.Regulation C Gr lf lr base m y) (hG : Gr.Nonempty) (hgt : M2_4 C m y) :
    M3_1b m y ↔ C.Superior lr lf :=
  (RegulationMenu.Regulation.superior_iff hR hG hgt).symm

def M3_2 (C : Contract W) (lf lr x : C.Law) : Prop :=
  ∀ l ∈ C.feasible, l ≠ lf → l ≠ lr → ¬ C.Superior l x

theorem M3_2_iff (hR : Contract.Regulation C Gr lf lr base m y) (hG : Gr.Nonempty) (hgt : M2_4 C m y)
    {s1 : C.State} (hs1 : y s1 < m) (hf : lf ∈ C.feasible) (hr : lr ∈ C.feasible) :
    (M3_2 C lf lr lf ↔ C.Justified lf) ∧ (M3_2 C lf lr lr ↔ C.Justified lr) :=
  let h := RegulationMenu.Regulation.justified_iff hR hG hgt hs1 hf hr
  ⟨h.1.symm, h.2.symm⟩

def M3_2_mix (C : Contract W) (lf lr : C.Law) : Prop :=
  (∀ l ∈ C.feasible, ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ RegulationMenu.MixBounded C lf lr t (C.welfare l)) →
    C.Justified lf ∧ C.Justified lr

theorem M3_2_mix_iff (hR : Contract.Regulation C Gr lf lr base m y) (hG : Gr.Nonempty) (hgt : M2_4 C m y)
    {s1 : C.State} (hs1 : y s1 < m) (hf : lf ∈ C.feasible) (hr : lr ∈ C.feasible) : M3_2_mix C lf lr ↔ True :=
  iff_true_intro fun hmix => RegulationMenu.Regulation.both_justified_of_mixtures hR hG hgt hs1 hf hr hmix

def M3_3 (C : Contract W) (I : Institutions C) (Gr : Finset W.Being) (lf lr : C.Law) : Prop :=
  lf ∈ C.cascadeSuffering → lr ∈ C.cascadeSuffering → (∀ b x, C.free lf b x) →
    (∀ b x, ¬ C.free lr b x → I.lift lr b x ∈ C.feasible →
      b ∉ Gr ∧ ∀ s c, C.welfare (I.lift lr b x) s c ≤ C.welfare lf s c) →
    lf ∈ C.cascadeFreedom I ∧ lr ∈ C.cascadeFreedom I

theorem M3_3_iff (hR : Contract.Regulation C Gr lf lr base m y) (hG : Gr.Nonempty) (hgt : M2_4 C m y)
    (I : Institutions C) : M3_3 C I Gr lf lr ↔ True :=
  iff_true_intro fun hsf hsr hfree hlift =>
    RegulationMenu.Regulation.freedom_step_keeps_both hR hG hgt hsf hsr hfree hlift

def M3_4 (C : Contract W) (lift : C.Law → W.Being → W.Liberty → C.Law) (Gr : Finset W.Being) (lr : C.Law)
    (L D : ℝ) : Prop :=
  ∀ b x, ¬ C.free lr b x → lift lr b x ∈ C.feasible → C.chance b * (L + D) < D * ∑ c ∈ Gr, C.chance c

theorem M3_4_iff {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    (hR : Contract.Regulation C Gr lf lr base m y)
    (hlift : ∀ b x, ¬ C.free lr b x → lift lr b x ∈ C.feasible →
      ∀ s c, C.welfare (lift lr b x) s c = C.welfare lf s c)
    (hin : ∀ b x, ¬ C.free lr b x → lift lr b x ∈ C.feasible → b ∈ Gr ∧ ∀ s, compt s b) :
    M3_4 C lift Gr lr (MarketGaps.lossL C m y) (MarketGaps.gainD C m y) ↔ Contract.WeighedFreedomStrict C compt lift lr :=
  (MarketGaps.Regulation.weighedFreedomStrict_iff_protected hR hlift hin).symm

def M3_4s (C : Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (lr : C.Law) (b : W.Being) (x : W.Liberty) : Prop :=
  ¬ C.free lr b x → lift lr b x ∈ C.feasible → ¬ Contract.WeighedFreedomStrict C compt lift lr

theorem M3_4s_iff {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {b : W.Being}
    (x : W.Liberty) (hR : Contract.Regulation C {b} lf lr base m y)
    (hlift : ∀ b x, ¬ C.free lr b x → lift lr b x ∈ C.feasible →
      ∀ s c, C.welfare (lift lr b x) s c = C.welfare lf s c)
    (hcompt : ∀ s, compt s b) : M3_4s C compt lift lr b x ↔ True :=
  iff_true_intro fun hx hf => MarketGaps.Regulation.fails_weighing_of_sole hR hlift hcompt hx hf

def M3_5 (C : Contract W) (m : ℝ) (y : C.State → ℝ) : Prop := M2_4 C m y

theorem M3_5_iff (hR : Contract.Regulation C Gr lf lr base m y) (hG : Gr.Nonempty) :
    M3_5 C m y ↔ ∀ᶠ T in atTop, C.value T id lf < C.value T id lr :=
  M2_4_iff hR hG

def M3_6 (C : Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (lf lr : C.Law) (m : ℝ) (y : C.State → ℝ) : Prop :=
  (∑ s ∈ C.states, C.prob s) * m = ∑ s ∈ C.states, C.prob s * y s → (∀ b x, C.free lf b x) →
    Contract.WeighedFreedomStrict C compt lift lf ∧ ¬ Contract.WeighedFreedomStrict C compt lift lr

theorem M3_6_iff {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    (hR : Contract.Regulation C Gr lf lr base m y)
    (hlift : ∀ b x, ¬ C.free lr b x → lift lr b x ∈ C.feasible →
      ∀ s c, C.welfare (lift lr b x) s c = C.welfare lf s c)
    {b : W.Being} {x : W.Liberty} (hx : ¬ C.free lr b x) (hf : lift lr b x ∈ C.feasible) :
    M3_6 C compt lift lf lr m y ↔ True :=
  iff_true_intro fun heq hfree => ⟨Contract.weighedFreedomStrict_of_free hfree,
    CoreInstances.Regulation.tie_fails_weighing hR hlift heq.ge hx hf⟩

end M3

section M4

variable {W : World} {C : Contract W}

def M4_2 (C : Contract W) (Gr : Finset W.Being) (lb lp : C.Law) (π H : ℝ → ℝ) (κ qs : ℝ) : Prop :=
  lp ∈ C.feasible → (∀ s, Contract.total C Gr lb s = π 0 - H 0 + κ) →
    (∀ s, Contract.total C Gr lp s = π qs - H qs + κ) →
    (∀ s c, c ∉ Gr → C.welfare lb s c ≤ C.welfare lp s c) →
    (∀ q, π q - H q ≤ π qs - H qs) → (∃ q, π 0 - H 0 < π q - H q) → ¬ C.Justified lb

theorem M4_2_iff [Nonempty C.State] {Gr : Finset W.Being} (hTU : Contract.TU C Gr) (lb lp : C.Law)
    (π H : ℝ → ℝ) (κ qs : ℝ) : M4_2 C Gr lb lp π H κ qs ↔ True :=
  iff_true_intro fun hlp hban hpig hout hs hval => MarketFailures.ban_not_justified hTU hlp hban hpig hout hs hval

def M4_3 (C : Contract W) (l : C.Law) : Prop := C.Justified l → C.ProportionateV l

theorem M4_3_iff (hp : Proportionality.MeasuresMatter C) (l : C.Law) : M4_3 C l ↔ True :=
  iff_true_intro fun h => Derived.p2_proportionality h hp

def M4_4 (C : Contract W) (l l' : C.Law) : Prop :=
  (∃ b y, C.free l b y ∧ ¬ C.free l' b y) ∧ ∃ b y, C.free l' b y ∧ ¬ C.free l b y

theorem M4_4_iff (l l' : C.Law) :
    M4_4 C l l' ↔ ¬ QuickWins.NoMoreRestrictive C l l' ∧ ¬ QuickWins.NoMoreRestrictive C l' l := by
  constructor
  · rintro ⟨⟨b, y, h1, h1'⟩, b', y', h2, h2'⟩
    exact QuickWins.incomparable_of_cross h1 h1' h2 h2'
  · rintro ⟨h1, h2⟩
    unfold QuickWins.NoMoreRestrictive at h1 h2
    push Not at h1 h2
    obtain ⟨b, y, hf, hn⟩ := h1
    obtain ⟨b', y', hf', hn'⟩ := h2
    exact ⟨⟨b', y', hf', hn'⟩, b, y, hf, hn⟩

end M4

section M5

variable {W : World} {C : Contract W}

def M5_1 (C : Contract W) (holder : C.Office → W.Being) (K : Control C) (l : C.Law) : Prop :=
  C.Justified l → C.CheckedC holder K l

theorem M5_1_iff {holder : C.Office → W.Being} {K : Control C} (P : Checks.CheckPremiseC C holder K)
    (l : C.Law) : M5_1 C holder K l ↔ True :=
  iff_true_intro fun h => Checks.justified_checkedC h P

def M5_1L (C : Contract W) (I : Institutions C) (t : ℝ) (lC lU : C.Law) : Prop :=
  Contract.stepFreedom C I {l | C.Justified l} = {lC, lU} → Contract.CheckedC C I.holder I.toControl lC →
    ¬ Contract.CheckedC C I.holder I.toControl lU → C.Cascade I t = {lC}

theorem M5_1L_iff (I : Institutions C) (t : ℝ) (lC lU : C.Law) : M5_1L C I t lC lU ↔ True :=
  iff_true_intro fun h2 hC hU => SettledFamilies.checks_settles h2 hC hU

def M5_4 (C : Contract W) (B : Bodies C) (K : Control C) (l : C.Law) : Prop :=
  C.Justified l → B.CheckedBodies K l

theorem M5_4_iff {B : Bodies C} {K : Control C} (P : ChecksOrder.CheckPremiseBodies C B K) (l : C.Law) :
    M5_4 C B K l ↔ True :=
  iff_true_intro fun h => ChecksOrder.justified_checkedBodies h P

open Classical in

def M5_4r (B : Bodies C) (o : C.Office) (b : W.Being) (hq : B.quota o ≤ ((B.members o).erase b).card) : Prop :=
  ∀ o', (B.recuse o b hq).errChance o' ≤ B.errChance o'

open Classical in

theorem M5_4r_iff (B : Bodies C) (o : C.Office) (b : W.Being) (hq : B.quota o ≤ ((B.members o).erase b).card) :
    M5_4r B o b hq ↔ True :=
  iff_true_intro fun o' => Bodies.errChance_recuse_le B hq o'

def M5_5 (C : Contract W) (lB lD : C.Law) : Prop := C.Superior lB lD ∧ (lB ∈ C.feasible → ¬ C.Justified lD)

theorem M5_5_iff {lS lB lD : C.Law} (R : Organs.Delegation C lS lB lD) (hx : 0 < R.extra)
    (hs : ∃ s b, C.bad s R.agent ∧ 0 < R.k b) : M5_5 C lB lD ↔ True :=
  iff_true_intro ⟨R.bounded_superior hx hs, fun hB => R.open_not_justified hB hx hs⟩

end M5

section M45

variable {W : World} {C : Contract W}

def M45_2 (C : Contract W) (l l' : C.Law) : Prop := ∀ᶠ T in atTop, 0 ≤ Contract.netGain C l l' T

theorem M45_2_iff {t : ℝ} {l l' : C.Law} (hsep : ∀ b, Courts.Separated C t l' l b) :
    M45_2 C l l' ↔ C.Prefers l l' :=
  (CostBenefit.cba_iff_of_separated hsep).symm

def M45_2r (C : Contract W) (l l' : C.Law) : Prop :=
  (∀ᶠ T in atTop, 0 < Contract.netGain C l l' T) → C.Superior l l'

theorem M45_2r_iff {t : ℝ} {l l' : C.Law} (hsep : ∀ b, Courts.Separated C t l' l b) : M45_2r C l l' ↔ True :=
  iff_true_intro fun h => CostBenefit.cba_superior_of_separated hsep h

def M45_3 (C : Contract W) (Gr : Finset W.Being) (lam : ℝ) (l l' : C.Law) : Prop :=
  l' ∈ C.feasible → (∀ s b, b ∉ Gr → C.welfare l s b ≤ C.welfare l' s b) →
    (∀ s, lam * Contract.lossOf C Gr l l' s < Contract.gainOf C Gr l l' s) → ¬ C.Justified l

theorem M45_3_iff [Nonempty C.State] {Gr : Finset W.Being} {lam : ℝ} (hT : Contract.CostlyTransfers C Gr lam)
    (hlam : 1 ≤ lam) (l l' : C.Law) : M45_3 C Gr lam l l' ↔ True := by
  refine iff_true_intro fun hl' hout hgt => ?_
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  exact Contract.not_justified_of_costly hT (by linarith) hl' hout (fun s => (hgt s).le) ⟨s0, hgt s0⟩

def M45_4 (C : Contract W) (l l' : C.Law) (m : ℝ) : Prop :=
  Contract.Regressive C l l' m → (∃ s b, C.welfare l s b < C.welfare l' s b) → ¬ C.Superior l l'

theorem M45_4_iff (l l' : C.Law) (m : ℝ) : M45_4 C l l' m ↔ True :=
  iff_true_intro fun hR hloss => Contract.not_superior_of_regressive hR hloss

def M45_5 (C : Contract W) (l l' : C.Law) : Prop :=
  ∀ φ (hφ : Chooser φ),
    (∀ T, 0 ≤ CostBenefit.weightedNet C hφ l l l' T → C.value T φ l' ≤ C.value T φ l) ∧
      ((∀ᶠ T in atTop, CostBenefit.weightedNet C hφ l' l l' T < 0) → ¬ C.Superior l l')

theorem M45_5_iff (l l' : C.Law) : M45_5 C l l' ↔ True :=
  iff_true_intro fun φ hφ => ⟨fun T hT => by linarith [(CostBenefit.weighted_bracket hφ l l' T).1],
    fun h => CostBenefit.not_superior_of_weighted hφ h⟩

end M45

section M46

variable {W : World} {C : Contract W}

def M46_1 (C : Contract W) (x y : W.Being) : Prop :=
  ∀ l₁ l₁' l₂ l₂' : C.Law, (∀ s, C.welfare l₁ s x = C.welfare l₂ s y) →
    (∀ s, C.welfare l₁' s x = C.welfare l₂' s y) →
    ∀ φ : ℝ → ℝ, Contract.delta C {x} φ l₁ l₁' = Contract.delta C {y} φ l₂ l₂'

theorem M46_1_iff {x y : W.Being} (hx : W.kind x ≠ .animal) (hy : W.kind y ≠ .animal) (hcx : copies x = 1)
    (hcy : copies y = 1) : M46_1 C x y ↔ True :=
  iff_true_intro fun _ _ _ _ h h' φ => CostBenefit.delta_kind_blind hx hy hcx hcy h h' φ

def M46_1k (C : Contract W) (b : W.Being) (k : ℕ) : Prop :=
  copies b = k → C.chance b = C.standing (W.lineage b) / k

theorem M46_1k_iff (b : W.Being) {k : ℕ} (hk : 1 ≤ k) : M46_1k C b k ↔ True := by
  refine iff_true_intro fun hc => ?_
  have h := Contract.copies_mul_chance (C := C) b
  rw [hc] at h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← h]
  field_simp

end M46

section M47

def M47_2 (a c b B : ℝ) : Prop :=
  b ≤ a - c → b + B ≤ a → ∀ φ, Chooser φ → (φ a - φ (a - c)) * B ≤ (φ (b + B) - φ b) * c

theorem M47_2_iff {a c b B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B) : M47_2 a c b B ↔ True :=
  iff_true_intro fun h1 h2 _ hφ => CostBenefit.poorer_future_premium hφ hc hB h1 h2

def M47_3 (a c b B : ℝ) : Prop :=
  a - c ≤ b → a ≤ b + B → ∀ φ, Chooser φ → (φ (b + B) - φ b) * c ≤ (φ a - φ (a - c)) * B

theorem M47_3_iff {a c b B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B) : M47_3 a c b B ↔ True :=
  iff_true_intro fun h1 h2 _ hφ => CostBenefit.growth_discount hφ hc hB h1 h2

def M47_4 : Prop := ∃ φ, Chooser φ ∧ ¬ QuickWins.Prudent φ

theorem M47_4_iff : M47_4 ↔ ¬ ∀ φ, Chooser φ → QuickWins.Prudent φ := by
  unfold M47_4
  push Not
  rfl

theorem M47_4_holds : M47_4 := QuickWins.choosers_split_on_prudence.2

end M47

section M48

variable {σ : Type*} {S : Finset σ} {π : σ → ℝ}

def M48_1 (S : Finset σ) (π X : σ → ℝ) (d κ : ℝ) : Prop := d < ∑ s ∈ S, π s * max (X s) d - κ

theorem M48_1_iff (hm : ∑ s ∈ S, π s = 1) (X : σ → ℝ) (d κ : ℝ) :
    M48_1 S π X d κ ↔ κ < ∑ s ∈ S, π s * max (X s - d) 0 :=
  option_value_iff hm X d κ

def M48_1s (S : Finset σ) (π : σ → ℝ) (p₁ d₂ : ℝ) (v D : σ → ℝ) : Prop :=
  ∀ φ, Chooser φ → (Contract.lot S π φ D ≤ Contract.lot S π φ (fun s => p₁ + v s) ∨ Contract.lot S π φ D ≤ Contract.lot S π φ (fun _ => p₁ + d₂)) →
    Contract.lot S π φ D ≤ Contract.lot S π φ (fun s => p₁ + max d₂ (v s))

theorem M48_1s_iff (hπ : ∀ s ∈ S, 0 ≤ π s) (p₁ d₂ : ℝ) (v D : σ → ℝ) : M48_1s S π p₁ d₂ v D ↔ True :=
  iff_true_intro fun _ hφ h => henry_bias hφ hπ p₁ d₂ v D h

end M48

section M49

open CostBenefit

def M49_2 (c Δb q A h p₀ p₁ k r : ℝ) : Prop :=
  (¬ Deters c Δb q A h ∧ c ≤ (p₀ - p₁) * h ∧ c + r < (p₀ - p₁) * h + p₀ * k) ∨ (Deters c Δb q A h ∧ r < p₁ * k)

def M49_2_fix (c Δb q A h p₀ p₁ k r : ℝ) : Prop :=
  (¬ Deters c Δb q A h ∧ c + r < (p₀ - p₁) * h + p₀ * k) ∨ (Deters c Δb q A h ∧ r < p₁ * k)

theorem M49_2_fix_iff (c Δb q A h p₀ p₁ k r : ℝ) :
    M49_2_fix c Δb q A h p₀ p₁ k r ↔ costReg c p₁ h r < costLiab c p₀ p₁ h k (liabCare c Δb q A h) :=
  shavell.symm

theorem M49_2_gap (c Δb q A h p₀ p₁ k r : ℝ) :
    (M49_2 c Δb q A h p₀ p₁ k r ↔ M49_2_fix c Δb q A h p₀ p₁ k r) ↔
      ¬ (¬ Deters c Δb q A h ∧ (p₀ - p₁) * h < c ∧ c + r < (p₀ - p₁) * h + p₀ * k) := by
  unfold M49_2 M49_2_fix
  by_cases hD : Deters c Δb q A h
  · simp only [hD, not_true_eq_false, false_and, false_or, true_and, not_false_eq_true, iff_true]
  · simp only [hD, not_false_eq_true, true_and, false_and, or_false]
    constructor
    · rintro h ⟨h1, h2⟩
      exact absurd ((h.2 h2).1) (not_le.2 h1)
    · intro h
      constructor
      · exact fun h' => h'.2
      · intro h2
        refine ⟨?_, h2⟩
        by_contra h1
        exact h ⟨not_le.1 h1, h2⟩

def M49_2b (p₁ k r : ℝ) : Prop := r < p₁ * k

theorem M49_2b_iff (c p₀ p₁ h k r : ℝ) : M49_2b p₁ k r ↔ costReg c p₁ h r < costLiab c p₀ p₁ h k true := by
  unfold M49_2b
  rw [← not_le, ← not_le, liab_le_iff_of_deters]

end M49

end Market
end Clauses
end Lex
