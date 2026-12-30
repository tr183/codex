import Lex.CulturalProperty
import Lex.GlobalGoods
import Lex.Transport
import Lex.Animals
import Lex.IntlGaps
import Lex.PublicDebt
import Lex.BenchmarkGapsII
import Lex.AIGovernance
import Lex.Health

open Finset Filter

namespace Lex
namespace Clauses
namespace Intl

section I89

variable {W : World}

def I89_1 (C : Contract W) [Nonempty C.State] [DecidableEq W.Being] : Prop :=
  ∀ (o bu : W.Being) (lKeep lReturn : C.Law), Contract.SharesGain C {o, bu} lKeep lReturn →
    ∀ (κ : C.State → ℝ) (k a L : ℝ), k < a → k < L →
    (∀ s c, c ∉ ({o, bu} : Finset W.Being) → C.welfare lKeep s c ≤ C.welfare lReturn s c) →
    (∀ s, Contract.total C {o, bu} lKeep s = κ s - PropertyII.borne a L) →
    (∀ s, Contract.total C {o, bu} lReturn s = κ s - PropertyII.borne k L) → ¬ C.Justified lKeep

theorem I89_1_iff (C : Contract W) [Nonempty C.State] [DecidableEq W.Being] : I89_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ hS _ _ _ _ hka hkL hout hK hR =>
    CulturalProperty.stolenWork_owner_wins_of_sharesGain hS hka hkL hout hK hR

def I89_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lB lE : C.Law), lE ∈ C.feasible → ∀ o : W.Being, (∀ s, C.welfare lB s o < C.welfare lE s o) →
    (∀ s b, b ≠ o → C.welfare lB s b ≤ C.welfare lE s b) → ¬ C.Justified lB

theorem I89_2_iff (C : Contract W) [Nonempty C.State] : I89_2 C ↔ True :=
  iff_true_intro fun _ _ hE _ hown hoth => CulturalProperty.banNoAccess_not_justified hE hown hoth

def I89_2o (vf vd g : ℝ) : Prop := vf ≤ CulturalProperty.optionSurplus vf vd g ∧ vd + g ≤ CulturalProperty.optionSurplus vf vd g

theorem I89_2o_iff (vf vd g : ℝ) : I89_2o vf vd g ↔ True :=
  iff_true_intro ⟨CulturalProperty.option_ge_export vf vd g, CulturalProperty.option_ge_ban vf vd g⟩

end I89

section I8

variable {W : World}

def I8_1 (C : Contract W) : Prop :=
  ∀ (t e₀ : ℝ) (l : C.Law), Contract.Floor C t l → ∀ (p : Place) (h : ℝ → ℝ) (P : W.Being → Prop),
    Contract.Dependent C l p h P → (∀ e, e < e₀ → h e < t) → ∀ (s : C.State) (n : ℕ), e₀ ≤ C.env l s p n

theorem I8_1_iff (C : Contract W) : I8_1 C ↔ True :=
  iff_true_intro fun _ _ _ hF _ _ _ hD hlow s n => Contract.floor_protects_habitat hF hD hlow s n

def I8_5 : Prop :=
  ∀ (π H : ℝ → ℝ), (∀ q, H q = 0) → ∀ x y : ℝ, π y < π x → π y - H y < π x - H x

theorem I8_5_iff : I8_5 ↔ True :=
  iff_true_intro fun _ _ hH _ _ hy => GlobalGoods.nonrival_charge_waste hH hy

def I8_6 : Prop :=
  ∀ (p c Es : ℝ) (Y : ℝ → ℝ), 0 < Es →
    (p * Y Es = (c + (p * Y Es - c * Es) / Es) * Es ∧ (p * Y Es - c * Es) / Es * Es = p * Y Es - c * Es) ∧
    (StrictAntiOn (fun E => p * Y E / E) (Set.Ioi 0) →
      ∀ E, 0 < E → p * Y E / E = c + (p * Y Es - c * Es) / Es → E = Es)

theorem I8_6_iff : I8_6 ↔ True := by
  refine iff_true_intro fun p c Es Y hEs => ⟨GlobalGoods.charge_restores hEs, fun hdec E hE h => ?_⟩
  refine GlobalGoods.charge_unique hdec hE hEs h ?_
  have hne : Es ≠ 0 := hEs.ne'
  field_simp
  ring

def I8_6a : Prop :=
  ∀ (p c E E' : ℝ) (Y : ℝ → ℝ), p * Y E = c * E → 0 < p * Y E' - c * E' →
    p * Y E - c * E = 0 ∧ p * Y E - c * E < p * Y E' - c * E'

theorem I8_6a_iff : I8_6a ↔ True :=
  iff_true_intro fun _ _ _ _ _ hoa hpos => GlobalGoods.open_access_dissipates hoa hpos

def I8_7 (C : Contract W) [Nonempty C.State] [DecidableEq W.Being] : Prop :=
  ∀ (K O : Finset W.Being), Disjoint K O → K.Nonempty → O.Nonempty → ∀ (lc lt : C.Law) (w0 x R : ℝ), 0 < R →
    (∀ b ∈ K ∪ O, C.chance b = w0) → (∀ s b, b ∈ K → C.welfare lc s b = x + R / K.card) →
    (∀ s b, b ∈ O → C.welfare lc s b = x) → (∀ s b, b ∈ K ∪ O → C.welfare lt s b = x + R / (K ∪ O).card) →
    (∀ s b, b ∉ K ∪ O → C.welfare lc s b = C.welfare lt s b) → lt ∈ C.feasible →
    C.Superior lt lc ∧ ¬ C.Justified lc

theorem I8_7_iff (C : Contract W) [Nonempty C.State] [DecidableEq W.Being] : I8_7 C ↔ True :=
  iff_true_intro fun _ _ hd hK hO _ _ _ _ _ hR hch hk ho ht hout hlt =>
    ⟨GlobalGoods.coastal_rent_in_trust hd hK hO hR hch hk ho ht hout,
      GlobalGoods.coastal_not_justified hd hK hO hR hch hk ho ht hout hlt⟩

end I8

section I90

variable {W : World}

def I90 (C : Contract W) (J : Type*) [Fintype J] [DecidableEq J] : Prop :=
  ∀ (home : W.Being → J) (σ : ℝ), σ ≠ 0 → 2 ≤ Fintype.card J → ∀ p : J → ℝ, Subsidiarity.LocalEquilibrium σ p →
    ∀ lown lmin : C.Law, (∀ s b, C.welfare lown s b = Subsidiarity.spill σ p (home b)) →
    (∀ s b, C.welfare lmin s b = Subsidiarity.spill σ (fun _ => Subsidiarity.joint (J := J) σ) (home b)) →
    lmin ∈ C.feasible → C.State → W.Being → ¬ C.Justified lown

theorem I90_iff (C : Contract W) (J : Type*) [Fintype J] [DecidableEq J] : I90 C J ↔ True :=
  iff_true_intro fun _ _ hσ hJ _ hp _ _ hown hmin hf s₀ b₀ =>
    Transport.flagRace_rejected hσ hJ hp hown hmin hf s₀ b₀

end I90

section I9

variable {W : World}

def I9_2 (C : Contract W) : Prop :=
  (∀ (j₁ j₂ : C.Level) (t : C.Task) (b₁ b₂ : W.Being), b₁ ∈ C.affected t → b₂ ∈ C.affected t →
      b₁ ∉ C.scope j₂ → b₂ ∉ C.scope j₁ → ¬ C.able j₁ t ∧ ¬ C.able j₂ t) ∧
    ∀ l : C.Law, C.Subsidiary l → ∀ t : C.Task, C.affected t ⊆ C.scope (C.assigned l t)

theorem I9_2_iff (C : Contract W) : I9_2 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ _ h1 h2 h1' h2' => Animals.migratory_neither h1 h2 h1' h2',
    fun _ hS t => Animals.subsidiary_reaches_range hS t⟩

end I9

section I11

variable {W : World}

open Classical in

def I11_1 (C : Contract W) : Prop :=
  ∀ (R : Finset W.Being) (lC lT : C.Law) (base : C.State → W.Being → ℝ) (v : W.Being → ℝ → ℝ)
    (dflt : C.State → Prop) (bC : W.Being → ℝ), (∀ b, 0 ≤ bC b) →
    (∀ s b, C.welfare lC s b = base s b + v b (∑ r ∈ R, bC r) - if dflt s then bC b else 0) →
    (∀ s b, C.welfare lT s b = base s b + v b (∑ r ∈ R, bC r) - if dflt s ∧ b ∈ R then bC b else 0) →
    (∃ s b, dflt s ∧ b ∉ R ∧ 0 < bC b) → lT ∈ C.feasible → C.Superior lT lC ∧ ¬ C.Justified lC

open Classical in

theorem I11_1_iff (C : Contract W) : I11_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hb hC hT hinn hlT =>
    BenchmarkGapsII.targeted_superior_of_reach hb hC hT hinn hlT

def I11_2 (α S M : ℝ) : Prop := ¬ ∀ D, D ≤ α * S → D ≤ M

theorem I11_2_iff (α S M : ℝ) : I11_2 α S M ↔ M < α * S := by
  rw [I11_2, BenchmarkGapsII.targeted_lends_ge_iff, not_le]

end I11

section I12

variable {W : World}

def I12_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (L F : Finset W.Being) (lR lE : C.Law) (μ h : ℝ), Contract.Shift C L F lR lE μ h → lR ∈ C.feasible →
    ∀ m : ℝ, (∀ s, ∀ b ∈ L, m ≤ C.welfare lR s b) → (∀ s, ∀ b ∈ F, C.welfare lR s b ≤ m) →
    PublicDebt.Repays C L F μ h → 0 < h → F.Nonempty → C.Superior lR lE ∧ ¬ C.Justified lE

theorem I12_1_iff (C : Contract W) [Nonempty C.State] : I12_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hS hlR _ hL hF hcost hh hFne =>
    PublicDebt.odious_debt_not_enforced hS hlR hL hF hcost hh hFne

end I12

section I14

variable {W : World}

open Classical in

def I14 (C : Contract W) : Prop :=
  ∀ (x : W.Being), W.actor x → ∀ (lK lCap : C.Law) (g H c : ℝ),
    (∀ s b, C.welfare lK s b = if C.bad s x then g - H else g) → (∀ s b, C.welfare lCap s b = g - c) →
    c * Contract.mass C < Contract.pBad C x * H → lCap ∈ C.feasible → C.Superior lCap lK ∧ ¬ C.Justified lK

open Classical in

theorem I14_iff (C : Contract W) : I14 C ↔ True :=
  iff_true_intro fun _ hx _ _ _ _ _ hK hCap hc hf =>
    ⟨AIGovernance.export_capability_superior hx hK hCap hc, AIGovernance.export_rule_not_justified hx hK hCap hc hf⟩

def I14_2 (C : Contract W) : Prop :=
  ∀ (lFree lX : C.Law) (v : ℝ), (∀ s b, C.welfare lFree s b = v) → (∀ s b, C.welfare lX s b ≤ v) →
    (∃ s b, C.welfare lX s b < v) → lFree ∈ C.feasible → ¬ C.Justified lX

theorem I14_2_iff (C : Contract W) : I14_2 C ↔ True :=
  iff_true_intro fun _ _ _ hF hX hc hf => AIGovernance.export_ordinary_rejected hF hX hc hf

end I14

section I15

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def I15_1 (ι : Type*) [Fintype ι] [Nonempty ι] : Prop :=
  ∀ (x : ι → ℝ) (i : ι), (∀ j, 0 ≤ x j) → x i = 0 → Aggregate.weakest x = 0

theorem I15_1_iff : I15_1 ι ↔ True :=
  iff_true_intro fun _ _ hx hi => Health.one_defector hx hi

def I15_2_fix (v L : ι → ℝ) : Prop := ∃ t : ι → ℝ, ∑ i, t i = 0 ∧ ∀ i, 0 ≤ v i - L i + t i

theorem I15_2_fix_iff (v L : ι → ℝ) : I15_2_fix v L ↔ 0 ≤ ∑ i, (v i - L i) :=
  ⟨fun ⟨t, ht, h⟩ => Health.compensable_needs_surplus v L t ht h, Health.reporting_compensable v L⟩

def I15_2 (lam : ℝ) (v L : ι → ℝ) : Prop := lam * ∑ i, max (L i - v i) 0 ≤ ∑ i, max (v i - L i) 0

omit [Nonempty ι] in

theorem I15_2_iff {lam : ℝ} (hlam : 1 ≤ lam) (v L : ι → ℝ) :
    I15_2 lam v L ↔ ∃ a r : ι → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ r i) ∧ lam * ∑ i, r i ≤ ∑ i, a i ∧
      ∀ i, 0 ≤ v i - L i + r i - a i := by
  constructor
  · intro h
    refine ⟨fun i => max (v i - L i) 0, fun i => max (L i - v i) 0, fun _ => le_max_right _ _,
      fun _ => le_max_right _ _, h, fun i => ?_⟩
    dsimp only
    rcases le_total (v i) (L i) with h' | h'
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ L i - v i), max_eq_right (by linarith : v i - L i ≤ 0)]; linarith
    · rw [max_eq_right (by linarith : L i - v i ≤ 0), max_eq_left (by linarith : (0 : ℝ) ≤ v i - L i)]; linarith
  · rintro ⟨a, r, ha, hr, hf, hp⟩
    have key : ∀ i, lam * max (L i - v i) 0 - max (v i - L i) 0 ≤ lam * r i - a i := by
      intro i
      have h1 := hp i
      rcases le_total (v i) (L i) with h' | h'
      · rw [max_eq_left (by linarith : (0 : ℝ) ≤ L i - v i), max_eq_right (by linarith : v i - L i ≤ 0)]
        nlinarith [ha i, mul_nonneg (sub_nonneg.2 hlam) (ha i),
          mul_le_mul_of_nonneg_left (by linarith : L i - v i + a i ≤ r i) (by linarith : (0 : ℝ) ≤ lam)]
      · rw [max_eq_right (by linarith : L i - v i ≤ 0), max_eq_left (by linarith : (0 : ℝ) ≤ v i - L i)]
        nlinarith [mul_nonneg (sub_nonneg.2 hlam) (hr i)]
    have := sum_le_sum fun i (_ : i ∈ univ) => key i
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at this
    unfold I15_2
    linarith

omit [Nonempty ι] in

theorem I15_2_one (v L : ι → ℝ) : I15_2 1 v L ↔ 0 ≤ ∑ i, (v i - L i) := by
  have e : ∑ i, max (v i - L i) 0 - ∑ i, max (L i - v i) 0 = ∑ i, (v i - L i) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total (v i) (L i) with h' | h'
    · rw [max_eq_right (by linarith : v i - L i ≤ 0), max_eq_left (by linarith : (0 : ℝ) ≤ L i - v i)]; ring
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ v i - L i), max_eq_right (by linarith : L i - v i ≤ 0)]; ring
  unfold I15_2
  constructor <;> intro h <;> linarith

theorem I15_2_example : I15_2 2 ![(8 : ℝ), 4] ![(10 : ℝ), 0] ∧ ¬ I15_2 3 ![(8 : ℝ), 4] ![(10 : ℝ), 0] := by
  unfold I15_2
  constructor <;> norm_num [Fin.sum_univ_two]

theorem I15_2_gap : ¬ ∀ v L : ι → ℝ, I15_2_fix v L := by
  intro h
  have := (I15_2_fix_iff (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))).1 (h _ _)
  have hpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  simp only [zero_sub, sum_neg_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at this
  linarith

def I15_4 (ι : Type*) [Fintype ι] [Nonempty ι] : Prop :=
  ∀ (x : ι → ℝ) (i : ι), (∀ j, x j ≤ x i) → Aggregate.bestShot x = x i

theorem I15_4_iff : I15_4 ι ↔ True :=
  iff_true_intro fun _ _ hx => Health.bestShot_one_suffices hx

def I15_5 {κ : Type*} (U : Finset κ) (f : κ → ℝ) : Prop :=
  ∀ S ⊆ U, ∑ i ∈ S, f i ≤ ∑ i ∈ U.filter (fun i => 0 ≤ f i), f i

theorem I15_5_iff {κ : Type*} (U : Finset κ) (f : κ → ℝ) : I15_5 U f ↔ True :=
  iff_true_intro fun S hS => threshold_optimal U S hS f

end I15

section I70

def I70_2 : Prop := ∀ h t : ℝ, 0 < t → GlobalGoods.adjustment h 0 = 0 ∧ GlobalGoods.adjustment h 0 < t

theorem I70_2_iff : I70_2 ↔ True :=
  iff_true_intro fun h _ ht => ⟨GlobalGoods.adjustment_clean h, GlobalGoods.club_tariff_on_clean ht⟩

def I70_3 (b cD : ℝ) (k : ℕ) : Prop :=
  cD ≤ ((k + 1 : ℕ) : ℝ) * b ∧ GlobalGoods.outsiderPay b cD k ≤ GlobalGoods.memberPay b cD (k + 1)

theorem I70_3_iff {b cD : ℝ} (hbc : b < cD) (k : ℕ) :
    I70_3 b cD k ↔ ((k : ℝ) * b < cD ∧ cD ≤ ((k : ℝ) + 1) * b) :=
  IntlGaps.ba_stable_iff hbc k

def I70_3n : Prop :=
  ∀ (b cD cX : ℝ), 0 < b → 0 ≤ cX → ∀ k k' : ℕ, (k : ℝ) * b < cD → cD + cX ≤ ((k' : ℝ) + 1) * b → k ≤ k'

theorem I70_3n_iff : I70_3n ↔ True :=
  iff_true_intro fun _ _ _ hb hcX _ _ hk hk' => IntlGaps.ba_not_larger hb hcX hk hk'

end I70

section I72

def I72_2 : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → p * p < p ∧ ∀ q D c M : ℝ, 0 < M → q * D - c - p * M < q * D - c - p * p * M

theorem I72_2_iff : I72_2 ↔ True :=
  iff_true_intro fun _ h0 h1 => ⟨GlobalGoods.concurrence_lowers_misuse h0 h1,
    fun _ _ _ _ hM => GlobalGoods.checked_defence_better hM h0 h1⟩

end I72

end Intl
end Clauses
end Lex
