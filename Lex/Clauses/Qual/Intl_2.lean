import Lex.International
import Lex.GlobalGoods
import Lex.Step1DefaultsB
import Lex.SettledFamilies
import Lex.Transport
import Lex.Animals
import Lex.PublicDebt
import Lex.BenchmarkGapsII
import Lex.AIGovernance
import Lex.Health
import Lex.IntlGaps

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Intl

section I8

variable {W : World}

def I8_1 (C : Contract W) : Prop :=
  ∀ (t e₀ : ℝ) (l : C.Law) (p : Place) (h : ℝ → ℝ) (P : W.Being → Prop), Contract.Floor C t l →
    Contract.Dependent C l p h P → (∀ e, e < e₀ → h e < t) → ∀ (s : C.State) (n : ℕ), e₀ ≤ C.env l s p n

theorem I8_1_iff (C : Contract W) : I8_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hF hD hlow s n => Contract.floor_protects_habitat hF hD hlow s n

open Suffering in

def I8_3 : Prop :=
  ∀ M : Step1DefaultsB.AWData, M.e < M.h → (contract M.spec).Justified true → (contract M.spec).Justified false →
    SettledFamilies.stepP5 (contract M.spec) = {false}

theorem I8_3_iff : I8_3 ↔ True :=
  iff_true_intro fun M heh hT hF => Step1DefaultsB.I8_3_take M heh hT hF

def I8_4 (C : Contract W) : Prop :=
  ∀ (l : C.Law) (t : C.Task) (G : Set W.Being), C.Subsidiary l → G ⊆ C.affected t → G ⊆ C.scope (C.assigned l t)

theorem I8_4_iff (C : Contract W) : I8_4 C ↔ True :=
  iff_true_intro fun _ _ _ hP4 ht => International.planetary_of_global hP4 ht

end I8

section I8clean

def I8_5 : Prop :=
  ∀ (π H : ℝ → ℝ) (x y : ℝ), (∀ q, H q = 0) → π y < π x → π y - H y < π x - H x

theorem I8_5_iff : I8_5 ↔ True :=
  iff_true_intro fun _ _ _ _ hH hy => GlobalGoods.nonrival_charge_waste hH hy

def I8_6 : Prop :=
  (∀ (p c E E' : ℝ) (Y : ℝ → ℝ), p * Y E = c * E → 0 < p * Y E' - c * E' →
      p * Y E - c * E = 0 ∧ p * Y E - c * E < p * Y E' - c * E') ∧
    (∀ (p c Es : ℝ) (Y : ℝ → ℝ), 0 < Es →
      p * Y Es = (c + (p * Y Es - c * Es) / Es) * Es ∧ (p * Y Es - c * Es) / Es * Es = p * Y Es - c * Es) ∧
    ∀ (p c τ E Es : ℝ) (Y : ℝ → ℝ), StrictAntiOn (fun E => p * Y E / E) (Set.Ioi 0) → 0 < E → 0 < Es →
      p * Y E / E = c + τ → p * Y Es / Es = c + τ → E = Es

theorem I8_6_iff : I8_6 ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ _ hoa hpos => GlobalGoods.open_access_dissipates hoa hpos,
    fun _ _ _ _ hE => GlobalGoods.charge_restores hE,
    fun _ _ _ _ _ _ hdec hE hEs h hs => GlobalGoods.charge_unique hdec hE hEs h hs⟩

end I8clean

section I8trust

variable {W : World}

def I8_7 (C : Contract W) [Nonempty C.State] [DecidableEq W.Being] : Prop :=
  ∀ (K O : Finset W.Being) (lc lt : C.Law) (w0 x R : ℝ), Disjoint K O → K.Nonempty → O.Nonempty → 0 < R →
    (∀ b ∈ K ∪ O, C.chance b = w0) → (∀ s b, b ∈ K → C.welfare lc s b = x + R / K.card) →
    (∀ s b, b ∈ O → C.welfare lc s b = x) → (∀ s b, b ∈ K ∪ O → C.welfare lt s b = x + R / (K ∪ O).card) →
    (∀ s b, b ∉ K ∪ O → C.welfare lc s b = C.welfare lt s b) → lt ∈ C.feasible → ¬ C.Justified lc

theorem I8_7_iff (C : Contract W) [Nonempty C.State] [DecidableEq W.Being] : I8_7 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hdisj hK hO hR hch hk ho ht hout hlt =>
    GlobalGoods.coastal_not_justified hdisj hK hO hR hch hk ho ht hout hlt

end I8trust

section I90

variable {W : World}

def I90_1 (C : Contract W) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (home : W.Being → J) (σ : ℝ) (p : J → ℝ) (lown lmin : C.Law),
    σ ≠ 0 → 2 ≤ Fintype.card J → Subsidiarity.LocalEquilibrium σ p →
    (∀ s b, C.welfare lown s b = Subsidiarity.spill σ p (home b)) →
    (∀ s b, C.welfare lmin s b = Subsidiarity.spill σ (fun _ => Subsidiarity.joint (J := J) σ) (home b)) →
    lmin ∈ C.feasible → C.State → W.Being → ¬ C.Justified lown

theorem I90_1_iff (C : Contract W) : I90_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hσ hJ hp hown hmin hf s₀ b₀ =>
    Transport.flagRace_rejected hσ hJ hp hown hmin hf s₀ b₀

end I90

section I9

variable {W : World}

def I9_2 (C : Contract W) : Prop :=
  (∀ (j₁ j₂ : C.Level) (t : C.Task) (b₁ b₂ : W.Being), b₁ ∈ C.affected t → b₂ ∈ C.affected t →
      b₁ ∉ C.scope j₂ → b₂ ∉ C.scope j₁ → ¬ C.able j₁ t ∧ ¬ C.able j₂ t) ∧
    ∀ (l : C.Law) (t : C.Task), C.Subsidiary l → C.affected t ⊆ C.scope (C.assigned l t)

theorem I9_2_iff (C : Contract W) : I9_2 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ _ h1 h2 h1' h2' => Animals.migratory_neither h1 h2 h1' h2',
    fun _ t hS => Animals.subsidiary_reaches_range hS t⟩

end I9

section I10

variable {W : World}

def I10_1c (C : Contract W) : Prop :=
  ∀ (Cr H : Finset W.Being) (lN lC : C.Law) (d α x : ℝ) (distress : C.State → Prop),
    PublicDebt.Restructure C Cr H lN lC d α x distress → ∀ s₀, distress s₀ →
    ((d < α ∧ Cr.Nonempty) ∨ (0 < x ∧ H.Nonempty)) → lC ∈ C.feasible → C.Superior lC lN ∧ ¬ C.Justified lN

theorem I10_1c_iff (C : Contract W) : I10_1c C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ h s₀ hs₀ hloss hlC => PublicDebt.cac_superior h s₀ hs₀ hloss hlC

def I10_2 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lR lS : C.Law) (m : C.State → ℝ) (w0 : ℝ), Insolvency.Race C G lR lS m w0 →
    (∃ s, ∃ b ∈ G, C.welfare lR s b < m s) → lS ∈ C.feasible → ¬ C.Justified lR

theorem I10_2_iff (C : Contract W) : I10_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hrace hf => PublicDebt.sovereign_stay h hrace hf

end I10

section I11

variable {W : World}

open Classical in

def I11_1 (C : Contract W) : Prop :=
  ∀ (R : Finset W.Being) (lC lT : C.Law) (base : C.State → W.Being → ℝ) (v : W.Being → ℝ → ℝ)
    (dflt : C.State → Prop) (bC : W.Being → ℝ), (∀ b, 0 ≤ bC b) →
    (∀ s b, C.welfare lC s b = base s b + v b (∑ r ∈ R, bC r) - if dflt s then bC b else 0) →
    (∀ s b, C.welfare lT s b = base s b + v b (∑ r ∈ R, bC r) - if dflt s ∧ b ∈ R then bC b else 0) →
    (∃ s b, dflt s ∧ b ∉ R ∧ 0 < bC b) → lT ∈ C.feasible → C.Superior lT lC ∧ ¬ C.Justified lC

theorem I11_1_iff (C : Contract W) : I11_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hb hC hT hinn hlT => BenchmarkGapsII.targeted_superior_of_reach hb hC hT hinn hlT

end I11

section I11b

open Suffering in

def I11_2s : Prop :=
  ∀ (M : Step1DefaultsB.SMData) (I : Institutions (contract M.spec)) (t : ℝ),
    (M.c < M.d → (contract M.spec).Cascade I t = {true}) ∧
      ((contract M.spec).Justified true → (contract M.spec).Justified false →
        (contract M.spec).Cascade I t = {true})

theorem I11_2s_iff : I11_2s ↔ True :=
  iff_true_intro fun M I t => Step1DefaultsB.I11_2_I20_2_survival M I t

end I11b

section I12

variable {W : World}

def I12_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (L F : Finset W.Being) (lR lE : C.Law) (μ h m : ℝ), Contract.Shift C L F lR lE μ h → lR ∈ C.feasible →
    (∀ s, ∀ b ∈ L, m ≤ C.welfare lR s b) → (∀ s, ∀ b ∈ F, C.welfare lR s b ≤ m) → PublicDebt.Repays C L F μ h →
    0 < h → F.Nonempty → C.Superior lR lE ∧ ¬ C.Justified lE

theorem I12_1_iff (C : Contract W) [Nonempty C.State] : I12_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hS hlR hL hF hcost hh hFne =>
    PublicDebt.odious_debt_not_enforced hS hlR hL hF hcost hh hFne

end I12

section I14

variable {W : World}

open Classical in

def I14_1 (C : Contract W) : Prop :=
  ∀ (x : W.Being) (lK lCap : C.Law) (g H c : ℝ), W.actor x →
    (∀ s b, C.welfare lK s b = if C.bad s x then g - H else g) → (∀ s b, C.welfare lCap s b = g - c) →
    c * Contract.mass C < Contract.pBad C x * H → lCap ∈ C.feasible → ¬ C.Justified lK

theorem I14_1_iff (C : Contract W) : I14_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hx hK hCap hc hf => AIGovernance.export_rule_not_justified hx hK hCap hc hf

def I14_2 (C : Contract W) : Prop :=
  ∀ (lFree lX : C.Law) (v : ℝ), (∀ s b, C.welfare lFree s b = v) → (∀ s b, C.welfare lX s b ≤ v) →
    (∃ s b, C.welfare lX s b < v) → lFree ∈ C.feasible → ¬ C.Justified lX

theorem I14_2_iff (C : Contract W) : I14_2 C ↔ True :=
  iff_true_intro fun _ _ _ hFree hX hc hf => AIGovernance.export_ordinary_rejected hFree hX hc hf

end I14

section I15

def I15_1 (ι : Type) [Fintype ι] [Nonempty ι] : Prop :=
  ∀ (x : ι → ℝ) (i : ι), (∀ j, 0 ≤ x j) → x i = 0 → Aggregate.weakest x = 0

theorem I15_1_iff (ι : Type) [Fintype ι] [Nonempty ι] : I15_1 ι ↔ True :=
  iff_true_intro fun _ _ hx hi => Health.one_defector hx hi

def I15_2 (ι : Type) [Fintype ι] [Nonempty ι] : Prop :=
  ∀ v L : ι → ℝ, 0 ≤ ∑ i, (v i - L i) → ∃ t : ι → ℝ, ∑ i, t i = 0 ∧ ∀ i, 0 ≤ v i - L i + t i

theorem I15_2_iff (ι : Type) [Fintype ι] [Nonempty ι] : I15_2 ι ↔ True :=
  iff_true_intro fun v L h => Health.reporting_compensable v L h

def I15_4 (ι : Type) [Fintype ι] [Nonempty ι] : Prop :=
  ∀ (x : ι → ℝ) (i : ι), (∀ j, x j ≤ x i) → Aggregate.bestShot x = x i

theorem I15_4_iff (ι : Type) [Fintype ι] [Nonempty ι] : I15_4 ι ↔ True :=
  iff_true_intro fun _ _ hx => Health.bestShot_one_suffices hx

variable {W : World}

def I15_5 (C : Contract W) : Prop :=
  (∀ (ι : Type) (U S : Finset ι), S ⊆ U → ∀ f : ι → ℝ, ∑ i ∈ S, f i ≤ ∑ i ∈ U.filter (fun i => 0 ≤ f i), f i) ∧
    ∀ (l l' : C.Law) (lo hi : ℝ), lo < hi → (∀ s b, C.welfare l s b = lo ∨ C.welfare l s b = hi) →
      (∀ s b, C.welfare l' s b = lo ∨ C.welfare l' s b = hi) →
      (∀ᶠ T in atTop, C.value T id l ≤ C.value T id l') → C.Prefers l' l

theorem I15_5_iff (C : Contract W) : I15_5 C ↔ True :=
  iff_true_intro ⟨fun _ U S hS f => threshold_optimal U S hS f,
    fun _ _ _ _ hne hl hl' hu => SettledFamilies.two_point_prefers hne hl hl' hu⟩

end I15

section I69

def I69_1 (κ : Type) [Fintype κ] : Prop :=
  ∀ E : International.Economy κ, ((∃ i, E.n i * E.β i < E.B) → E.S E.aN < E.S E.aE) ∧
    ∀ (i : κ) (R x : ℝ), E.charged i R x ≤ E.charged i R (E.aE i)

theorem I69_1_iff (κ : Type) [Fintype κ] : I69_1 κ ↔ True :=
  iff_true_intro fun E => ⟨fun h => GlobalGoods.summation_underprovided E h,
    fun i R x => GlobalGoods.summation_treaty E i R x⟩

def I69_2 (ι : Type) [Fintype ι] [Nonempty ι] : Prop :=
  (∀ (cap : ι → ℝ → ℝ) (m ch x : ι → ℝ), (∀ i, Monotone (cap i)) → (∀ i, 0 ≤ ch i) →
      (∀ i, x i ≤ cap i (m i - ch i)) → Aggregate.weakest x ≤ GlobalGoods.attainable cap m) ∧
    ∀ (cap : ι → ℝ → ℝ) (m t : ι → ℝ) (i₀ : ι), GlobalGoods.attainable cap m = cap i₀ (m i₀) →
      StrictMono (cap i₀) → 0 < t i₀ → (∀ j, j ≠ i₀ → cap i₀ (m i₀) < cap j (m j + t j)) →
      GlobalGoods.attainable cap m < GlobalGoods.attainable cap (m + t)

theorem I69_2_iff (ι : Type) [Fintype ι] [Nonempty ι] : I69_2 ι ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ hcap hch hx => GlobalGoods.charges_cannot_raise hcap hch hx,
    fun _ _ _ _ hmin hstrict ht hothers => GlobalGoods.transfer_raises hmin hstrict ht hothers⟩

def I69_3p (ι : Type) [Fintype ι] [Nonempty ι] : Prop :=
  ∀ (a f : ι → ℝ) (i₀ : ι) (B : ℝ), (∀ i, 0 ≤ a i) → (∀ i, a i ≤ a i₀) → (∀ i, 0 ≤ f i) → ∑ i, f i = B →
    Aggregate.bestShot (fun i => a i * f i) ≤ a i₀ * B

theorem I69_3p_iff (ι : Type) [Fintype ι] [Nonempty ι] : I69_3p ι ↔ True :=
  iff_true_intro fun _ _ _ _ ha hbest hf hsum => GlobalGoods.pooled_best ha hbest hf hsum

def I69_4 {ι : Type} [Fintype ι] (v : ι → ℝ) (c : ℝ) : Prop := ∃ t : ι → ℝ, ∑ i, t i = c ∧ ∀ i, t i ≤ v i

theorem I69_4_iff {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℝ) (c : ℝ) : I69_4 v c ↔ c ≤ ∑ i, v i :=
  GlobalGoods.shares_exist_iff v c

end I69

section I70

def I70_2 : Prop := ∀ h t : ℝ, 0 < t → GlobalGoods.adjustment h 0 < t

theorem I70_2_iff : I70_2 ↔ True :=
  iff_true_intro fun _ _ ht => GlobalGoods.club_tariff_on_clean ht

def I70_3 : Prop :=
  (∀ (b cD cX : ℝ) (k k' : ℕ), 0 < b → 0 ≤ cX → (k : ℝ) * b < cD → cD + cX ≤ ((k' : ℝ) + 1) * b → k ≤ k') ∧
    ∀ (b cD : ℝ) (k : ℕ), b < cD →
      (cD ≤ ((k + 1 : ℕ) : ℝ) * b ∧ GlobalGoods.outsiderPay b cD k ≤ GlobalGoods.memberPay b cD (k + 1)) →
      (((k + 1 : ℕ) : ℝ)) * b - cD < b

theorem I70_3_iff : I70_3 ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ _ hb hcX hk hk' => IntlGaps.ba_not_larger hb hcX hk hk',
    fun _ _ _ hbc hst => IntlGaps.ba_large_gain_small hbc hst⟩

end I70

section I71

variable {W : World}

def I71_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lC lO : C.Law) (K : Finset W.Being) (v : ℝ), GlobalGoods.NonRival C lC lO K v → (∃ b, b ∉ K) →
    lO ∈ C.feasible → ¬ C.Justified lC

theorem I71_1_iff (C : Contract W) [Nonempty C.State] : I71_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hb hO => GlobalGoods.NonRival.not_justified h hb hO

end I71

section I72

variable {W : World}

def I72_2 (C : Contract W) : Prop :=
  (∀ p : ℝ, 0 < p → p < 1 → p * p < p) ∧
    (∀ q D c M p : ℝ, 0 < M → 0 < p → p < 1 → q * D - c - p * M < q * D - c - p * p * M) ∧
    ∀ (I : Institutions C) (t : ℝ) (lC lU : C.Law) (a : C.Act),
      Contract.stepFreedom C I {l | C.Justified l} = {lC, lU} → Contract.CheckedC C I.holder I.toControl lC →
      C.coercive a →
      (∀ o o', o ∈ C.needs lU a → o' ∈ C.needs lU a → I.toControl.Same (I.holder o) (I.holder o')) →
      C.Cascade I t = {lC}

theorem I72_2_iff (C : Contract W) : I72_2 C ↔ True :=
  iff_true_intro ⟨fun _ h0 h1 => GlobalGoods.concurrence_lowers_misuse h0 h1,
    fun _ _ _ _ _ hM h0 h1 => GlobalGoods.checked_defence_better hM h0 h1,
    fun _ _ _ _ _ h2 hC ha hU => SettledFamilies.checks_settle_unilateral h2 hC ha hU⟩

end I72

end Intl
end Qual
end Clauses
end Lex
