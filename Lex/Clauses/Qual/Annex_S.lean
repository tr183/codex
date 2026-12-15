import Lex.Axioms
import Lex.BasicIncome
import Lex.Checks
import Lex.Clauses.Qual.FeaturesAnnex
import Lex.CorporationsIII
import Lex.CostBenefit
import Lex.Courts
import Lex.Defence
import Lex.DoubleDistortion
import Lex.Education
import Lex.Elections
import Lex.Employment
import Lex.EqualityII
import Lex.Family
import Lex.GlobalGoods
import Lex.Health
import Lex.HumaneLots
import Lex.International
import Lex.Litigation
import Lex.Migrate.EqualityIIW
import Lex.Organs
import Lex.Peace
import Lex.Polities
import Lex.Population
import Lex.PropertyII
import Lex.Rectification
import Lex.Regulation
import Lex.Sanctions
import Lex.SocialInsurance
import Lex.TaxAdmin
import Lex.TaxBases
import Lex.TradeII
import Lex.Transitions

set_option linter.unusedVariables false

universe u_1 u_2 u_3 u_4 u_5 u_6

namespace Lex.Clauses.Qual.Annex

def S02_1_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lT lN : C.Law) (Th : Lex.Elections.Threshold C lT lN), (∀ (b : W.Being), Th.f b = 0) → ∀ (b₀ : W.Being), 0 < Th.r b₀ → lN ∈ C.feasible → ∀ (_inst : Nonempty C.State), ¬C.Justified lT

def S02_1_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lT lN : C.Law) (Th : Lex.Elections.Threshold C lT lN) (b : W.Being), C.expect id lT b - C.expect id lN b = C.chanceOf Th.Frag * Th.f b - C.mass * Th.r b

def S02_1_c3 : Prop :=
  Lex.Elections.Models.thC.Justified Bool.true ∧ Lex.Elections.Models.thC.Justified Bool.false

def S02_1 : Prop :=
  S02_1_c1 ∧ S02_1_c2 ∧ S02_1_c3

theorem S02_1_holds : S02_1 := by
  unfold S02_1
  exact ⟨(by unfold S02_1_c1; exact @Lex.Elections.Threshold.not_justified_of_no_fragmentation), (by unfold S02_1_c2; exact @Lex.Elections.Threshold.expect_id_sub), (by unfold S02_1_c3; exact @Lex.Elections.Models.threshold_open)⟩

def S02_2_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lV lF : C.Law) (R : Lex.Organs.Shielded C lV lF) (s : C.State), C.act lV s R.member = R.abstain

def S02_2_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lV lF : C.Law) (R : Lex.Organs.Shielded C lV lF) (s : C.State) (b : W.Being), C.welfare lF s b ≤ C.welfare lV s b

def S02_2_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lV lF : C.Law) (R : Lex.Organs.Shielded C lV lF), (∃ s, C.payoffIf lF s R.member R.abstain < C.payoffIf lF s R.member R.crime ∧ (C.act lF s R.member = R.crime ∨ C.act lF s R.member = R.abstain)) → (∃ b, 0 < R.harm b) → C.Superior lV lF

def S02_2_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lN lI lF : C.Law) (R : Lex.Organs.Threatened C lN lI) (S : Lex.Organs.Shielded C lI lF), (∃ s b, C.bad s R.exec ∧ ¬C.bad s R.member ∧ 0 < R.harm b) → (∃ s, C.payoffIf lF s S.member S.abstain < C.payoffIf lF s S.member S.crime ∧ (C.act lF s S.member = S.crime ∨ C.act lF s S.member = S.abstain)) → (∃ b, 0 < S.harm b) → lI ∈ C.feasible → C.Superior lI lN ∧ C.Superior lI lF ∧ ¬C.Justified lN ∧ ¬C.Justified lF

def S02_2_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Chamber C holder l l'), C.EqualBadChance → W.actor (holder R.acting) → W.actor (holder R.checking) → (R.Worth ↔ R.delayMass < (Lex.Checks.badChance C (holder R.acting) - Lex.Checks.jointBad C (holder R.acting) (holder R.checking)) * (R.harmMass - R.lostMass))

def S02_2_fix : Prop :=
  S02_2_c1 ∧ S02_2_c2 ∧ S02_2_c3 ∧ S02_2_c4 ∧ S02_2_c5

theorem S02_2_fix_holds : S02_2_fix := by
  unfold S02_2_fix
  exact ⟨(by unfold S02_2_c1; exact @Lex.Organs.Shielded.abstains), (by unfold S02_2_c2; exact @Lex.Organs.Shielded.le), (by unfold S02_2_c3; exact @Lex.Organs.Shielded.superior), (by unfold S02_2_c4; exact @Lex.Organs.votes_only), (by unfold S02_2_c5; exact @Lex.Checks.Chamber.worth_iff)⟩

def S02_2 : Prop :=
  S02_2_fix ∧ NotDerived "so the contract does not decide: a chooser who weighs the threat to the check more heavily keeps the consent, one who weighs the sheltered crimes more heavily does not"

def S02_2_gap : Prop := NotDerived "so the contract does not decide: a chooser who weighs the threat to the check more heavily keeps the consent, one who weighs the sheltered crimes more heavily does not"

def S02_3_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (K : Type) (inst : DecidableEq K) (l : C.Law) (π : ℝ → ℝ), Monotone π → ∀ (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity)) (given : C.State → K → ℝ), (∀ (s : C.State) (k : K), C.ctrlPower ctrl H l s Lex.Domain.political k ≤ π (given s k)) → ∀ (c κ : ℝ), (∀ (s : C.State) (k : K), given s k ≤ c) → π c ≤ κ → ∀ (s : C.State), ∀ h ∈ H, C.power l s Lex.Domain.political h ≤ κ

def S02_3_c2 : Prop := type_of% @Lex.Elections.least_restrictive_cap

def S02_3 : Prop :=
  S02_3_c1 ∧ S02_3_c2

theorem S02_3_holds : S02_3 := by
  unfold S02_3
  exact ⟨(by unfold S02_3_c1; exact @Lex.Elections.contribution_cap_ctrl), (by unfold S02_3_c2; exact @Lex.Elections.least_restrictive_cap)⟩

def S02_4_c1 : Prop :=
  ∀ (X w q : ℝ), 0 < q → 0 < w → (w ≤ q → ∀ (p : (Lex.BasicIncome.autoC X w q).Law), (Lex.BasicIncome.autoC X w q).Justified p ↔ p = w) ∧ (q < w → w < 2 * q → ∀ (p : (Lex.BasicIncome.autoC X w q).Law), (Lex.BasicIncome.autoC X w q).Justified p ↔ p = w - q ∨ p = w) ∧ (2 * q ≤ w → ∀ (p : (Lex.BasicIncome.autoC X w q).Law), (Lex.BasicIncome.autoC X w q).Justified p ↔ p = w - q)

def S02_4_c2 : Prop :=
  ∀ (X w q : ℝ), 0 < q → q < w → w < 2 * q → LT.lt (α := ℝ) (∑ b : Lex.Worlds.Gen3.B3, id (Lex.BasicIncome.welA X w q w b)) (∑ b : Lex.Worlds.Gen3.B3, id (Lex.BasicIncome.welA X w q (w - q) b)) ∧ LT.lt (α := ℝ) (∑ b : Lex.Worlds.Gen3.B3, Min.min (Lex.BasicIncome.welA X w q (w - q) b) ((X + w) / 3)) (∑ b : Lex.Worlds.Gen3.B3, Min.min (Lex.BasicIncome.welA X w q w b) ((X + w) / 3))

def S02_4_c3 : Prop :=
  ∀ (g t e : ℝ), Lex.BasicIncome.ubiNet g t e = Lex.BasicIncome.nitNet g t e

def S02_4 : Prop :=
  S02_4_c1 ∧ S02_4_c2 ∧ S02_4_c3

theorem S02_4_holds : S02_4 := by
  unfold S02_4
  exact ⟨(by unfold S02_4_c1; exact @Lex.BasicIncome.automation_verdict), (by unfold S02_4_c2; exact @Lex.BasicIncome.split_mid), (by unfold S02_4_c3; exact @Lex.BasicIncome.ubi_eq_nit)⟩

def S02_5_c1 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (n : ℕ) (w g c k : ℝ), 0 ≤ k → c ≤ (↑n + 1) * k → c ≤ g → ↑n * φ (w - k) + φ (w + g - k) ≤ ↑n * φ w + φ (w + g - c)

def S02_5_c2 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (n : ℕ) (w g m kr k' : ℝ), 0 ≤ k' → m ≤ (↑n + 1) * k' → m ≤ g → ↑n * φ (w - (kr + k')) + φ (w + g - (kr + k')) ≤ ↑n * φ (w - kr) + φ (w + g - m - kr)

def S02_5_c3 : Prop :=
  ∀ (n : ℕ) (w c k : ℝ), k < c → c < (↑n + 1) * k → w - c < w - k ∧ 0 < ↑n * w + (w + 0 - c) - (↑n * (w - k) + (w + 0 - k))

def S02_5 : Prop :=
  S02_5_c1 ∧ S02_5_c2 ∧ S02_5_c3

theorem S02_5_holds : S02_5 := by
  unfold S02_5
  exact ⟨(by unfold S02_5_c1; exact @Lex.Transitions.legacy_liability), (by unfold S02_5_c2; exact @Lex.Transitions.legacy_capped), (by unfold S02_5_c3; exact @Lex.Transitions.legacy_no_gain_split)⟩

def S02_6_c1 : Prop :=
  ∀ (v p L r : ℝ), 0 < p → 0 < L → 0 < r → Lex.Transitions.socX v p L < Lex.Transitions.privX v p L r

def S02_6_c2 : Prop :=
  ∀ (v p L r y : ℝ), Lex.Transitions.surplus v p L r y ≤ Lex.Transitions.surplus v p L 0 y

def S02_6_c3 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Transitions.Models.wU fun x x_1 => 2).Justified Bool.true ∧ (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Transitions.Models.wU fun x x_1 => 2).Justified Bool.false

def S02_6 : Prop :=
  S02_6_c1 ∧ S02_6_c2 ∧ S02_6_c3

theorem S02_6_holds : S02_6 := by
  unfold S02_6
  exact ⟨(by unfold S02_6_c1; exact @Lex.Transitions.band_nonempty), (by unfold S02_6_c2; exact @Lex.Transitions.surplus_le), (by unfold S02_6_c3; exact @Lex.Transitions.Models.uninsurable_split)⟩

def S02_7_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (D : Lex.Elections.Drawing C l l'), Lex.BadMinority C → ∀ (ind inc : W.Being), W.actor ind → W.actor inc → (D.E = fun s => C.bad s ind) → (D.E' = fun s => C.selfish s inc) → ∀ (b₀ : W.Being), 0 < D.harm b₀ → C.Superior l l'

def S02_7_c2 : Prop :=
  Lex.Elections.Models.drC.Superior 1 0 ∧ Lex.Elections.Models.drC.Superior 2 1 ∧ Lex.Elections.Models.drC.Justified 2

def S02_7_c3 : Prop :=
  Lex.Elections.Models.adC.Justified Bool.true ∧ Lex.Elections.Models.adC.Justified Bool.false

def S02_7 : Prop :=
  S02_7_c1 ∧ S02_7_c2 ∧ S02_7_c3

theorem S02_7_holds : S02_7 := by
  unfold S02_7
  exact ⟨(by unfold S02_7_c1; exact @Lex.Elections.Drawing.independent_superior), (by unfold S02_7_c2; exact @Lex.Elections.Models.drawing_model), (by unfold S02_7_c3; exact @Lex.Elections.Models.adapt_open)⟩

def S02_9_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lB lD : C.Law) (R : Lex.Organs.Delegation C lS lB lD), 0 < R.extra → (∃ s b, C.bad s R.agent ∧ 0 < R.k b) → C.Superior lB lD

def S02_9 : Prop :=
  S02_9_c1

theorem S02_9_holds : S02_9 := by
  unfold S02_9
  exact (by unfold S02_9_c1; exact @Lex.Organs.Delegation.bounded_superior)

def S02_10_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lP lM : C.Law) (x0 Sp Sgood K lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lM ∈ C.feasible → C.Surplus G k0 lP (x0 + Sp) → C.Surplus G k0 lM (x0 + Sgood - K) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lM s b) → (∀ (s : C.State), C.lossOf G lP lM s ≤ M) → Max.max (lam - 1) 0 * M < Sgood - K - Sp → ¬C.Justified lP

def S02_10_c2 : Prop := type_of% @Lex.EqualityII.temporary_moves

def S02_10_fix : Prop :=
  S02_10_c1 ∧ S02_10_c2

theorem S02_10_fix_holds : S02_10_fix := by
  unfold S02_10_fix
  exact ⟨(by unfold S02_10_c1; exact @Lex.Migrate.EqualityIIW.permanentPreference_not_justified_W), (by unfold S02_10_c2; exact @Lex.EqualityII.temporary_moves)⟩

def S02_10 : Prop :=
  S02_10_fix ∧ NotDerived "Without such transfers the choosers split."

def S02_10_gap : Prop := NotDerived "Without such transfers the choosers split."

def S02_11_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lN lR : C.Law) (captured : C.State → Prop) (u v : C.State → W.Being), Lex.Defence.LastResort C lN lR captured u v → lR ∈ C.feasible → C.Superior lR lN ∧ ¬C.Justified lN

def S02_11_c2 : Prop :=
  ∀ (μ R q P : ℝ), 0 < μ * R → 0 < Lex.Defence.rvalue μ R q 0 P

def S02_11_c3 : Prop :=
  (Lex.Worlds.Tab3.mk3 Bool Lex.Defence.Models.wR' Lex.Defence.Models.wR'_le).Justified Bool.false

def S02_11_fix : Prop :=
  S02_11_c1 ∧ S02_11_c2 ∧ S02_11_c3

theorem S02_11_fix_holds : S02_11_fix := by
  unfold S02_11_fix
  exact ⟨(by unfold S02_11_c1; exact @Lex.Defence.resistance_superior), (by unfold S02_11_c2; exact @Lex.Defence.reviewed_pays), (by unfold S02_11_c3; exact @Lex.Defence.Models.review_needed)⟩

def S02_11 : Prop :=
  S02_11_fix ∧ NotDerived "Where no court will ever review a resistance, pretexts are not deterred, and the choosers split."

def S02_11_gap : Prop := NotDerived "Where no court will ever review a resistance, pretexts are not deterred, and the choosers split."

def S02_12_c1 : Prop := type_of% @Lex.Population.abortion_split

def S02_12_c2 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (a b c d : ℝ), 0 ≤ c → c ≤ d → b - d ≤ a - c → φ a + φ (b - d) ≤ φ (a - c) + φ b

def S02_12_c3 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (a b c d : ℝ), 0 ≤ d → d ≤ c → a - c ≤ b - d → φ (a - c) + φ b ≤ φ a + φ (b - d)

def S02_12 : Prop :=
  S02_12_c1 ∧ S02_12_c2 ∧ S02_12_c3

theorem S02_12_holds : S02_12 := by
  unfold S02_12
  exact ⟨(by unfold S02_12_c1; exact @Lex.Population.abortion_split), (by unfold S02_12_c2; exact @Lex.Population.protect_after_onset), (by unfold S02_12_c3; exact @Lex.Population.permit_when_burden_exceeds)⟩

def S03_1_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l') (case : W.Being → ℝ) (e₀ e₁ : ℝ), (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = e₀ * case b ∧ Lex.Courts.mass C R.wrong' b = e₁ * case b) → (e₀ - e₁) * R.stake case < R.burden → ¬C.Superior l' l

def S03_1_c2 : Prop :=
  ∀ (e₀ e₁ L h : ℝ), Lex.Courts.mathewsLoss e₁ L h < Lex.Courts.mathewsLoss e₀ L 0 ↔ h < (e₀ - e₁) * L

def S03_1_c3 : Prop :=
  ∀ (e₀ e₁ L h q D ℓ : ℝ), e₀ * ℓ < q * D → Lex.Courts.postLoss e₀ e₁ L h ℓ < Lex.Courts.preLoss e₁ L h q D

def S03_1_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), C.feasible = {l, l'} → R.Progressive → 0 < R.gain → R.gain < R.burden → C.Justified l ∧ C.Justified l'

def S03_1_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → 0 < R.gain → ∀ᶠ (T : ℕ) in Filter.atTop, C.value T (fun x => Min.min x R.t) l < C.value T (fun x => Min.min x R.t) l'

def S03_1_fix : Prop :=
  S03_1_c1 ∧ S03_1_c2 ∧ S03_1_c3 ∧ S03_1_c4 ∧ S03_1_c5

theorem S03_1_fix_holds : S03_1_fix := by
  unfold S03_1_fix
  exact ⟨(by unfold S03_1_c1; exact @Lex.Regulation.hearing_not_superior), (by unfold S03_1_c2; exact @Lex.Courts.mathews_iff), (by unfold S03_1_c3; exact @Lex.Courts.post_of_emergency), (by unfold S03_1_c4; exact @Lex.Courts.Reform.band_both_justified), (by unfold S03_1_c5; exact @Lex.Regulation.hearing_cautious)⟩

def S03_1 : Prop :=
  S03_1_fix ∧ NotDerived "A hearing is owed for every chooser where the wrong deprivations it prevents, times what is at stake, exceed its cost"

def S03_1_gap : Prop := NotDerived "A hearing is owed for every chooser where the wrong deprivations it prevents, times what is at stake, exceed its cost"

def S03_2_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lK lE : C.Law) (t : ℝ), (∀ (s : C.State), ∀ b ∉ G, C.welfare lE s b = C.welfare lK s b) → (∀ (s : C.State), ∀ b ∈ G, t ≤ C.welfare lK s b) → (∃ s, ∃ b ∈ G, C.welfare lE s b < t) → ¬C.Superior lE lK

def S03_2_c2 : Prop :=
  ∀ (cp cd K : ℝ), -cp - K ≤ -cp - Min.min cd K

def S03_2_c3 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (q x cp cd : ℝ), 0 ≤ q → q ≤ 1 → 0 ≤ x → 0 ≤ cp → 0 ≤ cd → q * cp ≤ (1 - q) * cd → q * φ x + (1 - q) * φ (-(cp + cd)) ≤ q * φ (x - cp) + (1 - q) * φ (-cp)

def S03_2_c4 : Prop :=
  ∀ (q x c : ℝ), 1 / 2 < q → q < 1 → 0 ≤ x → 0 < c → q * (x - c) + (1 - q) * -c < q * x + (1 - q) * -(c + c) ∧ q * Min.min x (-c) + (1 - q) * Min.min (-(c + c)) (-c) < q * Min.min (x - c) (-c) + (1 - q) * Min.min (-c) (-c)

def S03_2_c5 : Prop :=
  ∀ (q x c : ℝ), 0 < c → (Lex.Litigation.americanValue q x c < Lex.Litigation.englishValue q x c c ↔ 1 / 2 < q)

def S03_2 : Prop :=
  S03_2_c1 ∧ S03_2_c2 ∧ S03_2_c3 ∧ S03_2_c4 ∧ S03_2_c5

theorem S03_2_holds : S03_2 := by
  unfold S03_2
  exact ⟨(by unfold S03_2_c1; exact @Lex.Litigation.cap_not_beaten), (by unfold S03_2_c2; exact @Lex.Litigation.capped_floor), (by unfold S03_2_c3; exact @Lex.Litigation.english_riskier), (by unfold S03_2_c4; exact @Lex.Litigation.strong_split), (by unfold S03_2_c5; exact @Lex.Litigation.english_favours_strong)⟩

def S04_1_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (x y : W.Being) (v p : ℝ) (cost : C.State → ℝ) (z : W.Liberty) (lS lD : C.Law), Lex.Contracts.Surrender C x y v p cost z lS lD → (∀ (b : W.Being) (w : W.Liberty), bySurrender lD b w → ¬irreversible lD b w) → bySurrender lS y z → irreversible lS y z → C.Justified lD → C.NoSurrenderEnforced bySurrender irreversible lD ∧ ¬C.NoSurrenderEnforced bySurrender irreversible lS ∧ Lex.Contract.JustifiedWithin {l | C.NoSurrenderEnforced bySurrender irreversible l} lD

def S04_1_c2 : Prop :=
  ∀ (V r : ℝ), (0 ≤ V - r ↔ r ≤ V) ∧ (0 ≤ V → V < r → 0 ≤ V - 0 ∧ V < r)

def S04_1 : Prop :=
  S04_1_c1 ∧ S04_1_c2

theorem S04_1_holds : S04_1 := by
  unfold S04_1
  exact ⟨(by unfold S04_1_c1; exact @Lex.Employment.noncompete_buyout_ok), (by unfold S04_1_c2; exact @Lex.Employment.restraint_enforced)⟩

def S04_2_c1 : Prop :=
  ∀ (k L m : ℝ), 0 < m → 0 ≤ k → m * L < k → k < L → -k < -(m * L) ∧ m * Min.min (-L) (-k) + (1 - m) * Min.min 0 (-k) < Min.min (-k) (-k)

def S04_2_c2 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (k L m : ℝ), 0 ≤ m → m ≤ 1 → k ≤ m * L → m * φ (-L) + (1 - m) * φ 0 ≤ φ (-k)

def S04_2_c3 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (k L m : ℝ), m ≤ 1 → 0 ≤ L → L ≤ k → φ (-k) ≤ m * φ (-L) + (1 - m) * φ 0

def S04_2 : Prop :=
  S04_2_c1 ∧ S04_2_c2 ∧ S04_2_c3

theorem S04_2_holds : S04_2 := by
  unfold S04_2
  exact ⟨(by unfold S04_2_c1; exact @Lex.Family.test_proxy_split), (by unfold S04_2_c2; exact @Lex.Family.test_preferred), (by unfold S04_2_c3; exact @Lex.Family.proxy_preferred)⟩

def S04_3_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (inst : DecidableEq W.Being) (I M : Finset W.Being) (lo lz : C.Law) (g d mid : ℝ) (_inst : Nonempty C.State), Lex.PropertyII.Exclusion C I M lo lz g d mid → ∀ (w0 : ℝ), (∀ b ∈ I ∪ M, C.chance b = w0) → lo ∈ C.feasible → 0 < d → M.Nonempty → ↑I.card * g ≤ ↑M.card * d → ¬C.Justified lz

def S04_3_c2 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ (Lex.PropertyII.Models.wZon 3 1) fun x x_1 => 2).Justified Bool.true ∧ (Lex.Worlds.Space4.spaceC Bool Set.univ (Lex.PropertyII.Models.wZon 3 1) fun x x_1 => 2).Justified Bool.false

def S04_3 : Prop :=
  S04_3_c1 ∧ S04_3_c2

theorem S04_3_holds : S04_3 := by
  unfold S04_3
  exact ⟨(by unfold S04_3_c1; exact @Lex.PropertyII.Exclusion.not_justified), (by unfold S04_3_c2; exact @Lex.PropertyII.Models.exclusion_band)⟩

def S04_4_c1 : Prop :=
  ∀ (θ V V' P : ℝ), (1 - θ) * V ≤ P → θ * V < V' - P → V < V'

def S04_4_c2 : Prop := type_of% @Lex.CorporationsIII.unfair_price_waste

def S04_4_c3 : Prop :=
  Lex.CorporationsIII.Models.cFO0.Regressive Bool.false Bool.true 5 ∧ Lex.CorporationsIII.Models.cFO0.Justified Bool.false ∧ Lex.CorporationsIII.Models.cFO0.Justified Bool.true ∧ Lex.BadMinority Lex.CorporationsIII.Models.cFO0

def S04_4_fix : Prop :=
  S04_4_c1 ∧ S04_4_c2 ∧ S04_4_c3

theorem S04_4_fix_holds : S04_4_fix := by
  unfold S04_4_fix
  exact ⟨(by unfold S04_4_c1; exact @Lex.CorporationsIII.fairPrice_only_efficient), (by unfold S04_4_c2; exact @Lex.CorporationsIII.unfair_price_waste), (by unfold S04_4_c3; exact @Lex.CorporationsIII.Models.tunnel_needed)⟩

def S04_4 : Prop :=
  S04_4_fix ∧ NotDerived "below that price, a freeze-out that destroys value can still pay the controller, the minority paying for it, and every chooser rejects that"

def S04_4_gap : Prop := NotDerived "below that price, a freeze-out that destroys value can still pay the controller, the minority paying for it, and every chooser rejects that"

def S04_5_c1 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (n : ℕ), 0 < n → ∀ (w c : ℝ), 0 ≤ c → ↑n * φ w + φ (w - c) ≤ (↑n + 1) * φ (w - c / (↑n + 1))

def S04_5_c2 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wD fun x x_1 => 2).Justified Bool.true ∧ (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wD fun x x_1 => 2).Justified Bool.false

def S04_5 : Prop :=
  S04_5_c1 ∧ S04_5_c2

theorem S04_5_holds : S04_5 := by
  unfold S04_5
  exact ⟨(by unfold S04_5_c1; exact @Lex.Rectification.spread_beats_heir), (by unfold S04_5_c2; exact @Lex.Rectification.Models.heir_split)⟩

def S05_1_c1 : Prop :=
  ∀ (uH : ℝ), Antitone (β := ℝ) fun (uC : ℝ) => uH - uC

def S05_1_c2 : Prop :=
  ∀ (uH uC : ℝ), uH - (uH - uC) = uC

def S05_1_c3 : Prop :=
  ∀ (uH eBar uC uC' : ℝ), Eq (α := ℝ) ((fun (x : ℝ) => uH - eBar) uC) ((fun (x : ℝ) => uH - eBar) uC')

def S05_1_c4 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wS fun x x_1 => 2).Justified Bool.true ∧ (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wS fun x x_1 => 2).Justified Bool.false

def S05_1_c5 : Prop :=
  ∀ (θ ρ t f : ℝ), 0 < θ → 0 < t → Lex.Transitions.evadeCost 1 θ ρ t f < t

def S05_1 : Prop :=
  S05_1_c1 ∧ S05_1_c2 ∧ S05_1_c3 ∧ S05_1_c4 ∧ S05_1_c5

theorem S05_1_holds : S05_1 := by
  unfold S05_1
  exact ⟨(by unfold S05_1_c1; exact @Lex.Rectification.discretion_rewards_entrenchment), (by unfold S05_1_c2; exact @Lex.Rectification.discretion_handover_value), (by unfold S05_1_c3; exact @Lex.Rectification.bar_handover_value), (by unfold S05_1_c4; exact @Lex.Rectification.Models.deal_bar_split), (by unfold S05_1_c5; exact @Lex.Transitions.discretion_unravels)⟩

def S05_2_c1 : Prop :=
  (Lex.Worlds.Space4.spaceC Lex.Rectification.Models.TJ Set.univ Lex.Rectification.Models.wT fun x x_1 => 2).Superior Lex.Rectification.Models.TJ.deal Lex.Rectification.Models.TJ.bar ∧ (Lex.Worlds.Space4.spaceC Lex.Rectification.Models.TJ Set.univ Lex.Rectification.Models.wT fun x x_1 => 2).Superior Lex.Rectification.Models.TJ.deal Lex.Rectification.Models.TJ.blanket ∧ (Lex.Worlds.Space4.spaceC Lex.Rectification.Models.TJ Set.univ Lex.Rectification.Models.wT fun x x_1 => 2).Justified Lex.Rectification.Models.TJ.deal ∧ ¬(Lex.Worlds.Space4.spaceC Lex.Rectification.Models.TJ Set.univ Lex.Rectification.Models.wT fun x x_1 => 2).Justified Lex.Rectification.Models.TJ.bar ∧ ¬(Lex.Worlds.Space4.spaceC Lex.Rectification.Models.TJ Set.univ Lex.Rectification.Models.wT fun x x_1 => 2).Justified Lex.Rectification.Models.TJ.blanket ∧ Lex.BadMinority (Lex.Worlds.Space4.spaceC Lex.Rectification.Models.TJ Set.univ Lex.Rectification.Models.wT fun x x_1 => 2)

def S05_2_c2 : Prop :=
  ∀ (uH uC e : ℝ), Lex.Rectification.HandsOver uH uC e ↔ e ≤ uH - uC

def S05_2_c3 : Prop :=
  ∀ (D : ℝ → ℝ), Monotone D → ∀ (uH uC S e : ℝ), e ≤ S → Lex.Rectification.HandsOver uH uC e → Lex.Rectification.HandsOver uH uC (Min.min S (uH - uC)) ∧ D e ≤ D (Min.min S (uH - uC))

def S05_2_c4 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wA fun x x_1 => 2).Superior Bool.true Bool.false ∧ ¬(Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wA fun x x_1 => 2).Justified Bool.false

def S05_2_c5 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wS fun x x_1 => 2).Justified Bool.true ∧ (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wS fun x x_1 => 2).Justified Bool.false

def S05_2_fix : Prop :=
  S05_2_c1 ∧ S05_2_c2 ∧ S05_2_c3 ∧ S05_2_c4 ∧ S05_2_c5

theorem S05_2_fix_holds : S05_2_fix := by
  unfold S05_2_fix
  exact ⟨(by unfold S05_2_c1; exact @Lex.Rectification.Models.deal_consistent), (by unfold S05_2_c2; exact @Lex.Rectification.handsOver_iff), (by unfold S05_2_c3; exact @Lex.Rectification.best_sanction), (by unfold S05_2_c4; exact @Lex.Rectification.Models.bar_wins_with_anticipation), (by unfold S05_2_c5; exact @Lex.Rectification.Models.deal_bar_split)⟩

def S05_2 : Prop :=
  S05_2_fix ∧ NotDerived "so every chooser rejects the bar; it is also better than blanket amnesty, which buys the same handover and deters less"

def S05_2_gap : Prop := NotDerived "so every chooser rejects the bar; it is also better than blanket amnesty, which buys the same handover and deters less"

def S05_3_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lM lH : C.Law), (∀ (k : C.Law), k = lM ∨ k = lH) → lM ∈ C.feasible → C.Justified lM → ∀ (A : Finset W.Being), (∀ (s : C.State), ∀ b ∉ A, C.suffering lH s b = C.suffering lM s b) → (∀ (s : C.State) (b : W.Being), C.suffering lM s b ≤ C.suffering lH s b) → ∀ (s₀ : C.State) (x : W.Being), C.suffering lM s₀ x < C.suffering lH s₀ x → ∀ (I : Lex.Institutions C) (t : ℝ), ¬Lex.Step1Veiled.VeiledProtects C lH ∧ Lex.Step1Veiled.VeiledProtects C lM ∧ Lex.Step1Veiled.CascadeV C I t = {lM}

def S05_3_c2 : Prop := type_of% @Lex.HumaneLots.hc_victims_graver

def S05_3_c3 : Prop := type_of% @Lex.HumaneLots.hc_detainees_graver

def S05_3_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lM lH : C.Law), C.act lM = C.act lH → (∀ (s : C.State) (b : W.Being), L.receipt lM s b = L.receipt lH s b) → ∀ (h v : ℝ), 0 < v → v < h → ∀ (tH tM : W.Being → ℝ), (∀ (b : W.Being), v * tM b = h * tH b) → ∀ (rel : C.State → W.Being → ℝ), (∀ (s : C.State) (b : W.Being), 0 ≤ rel s b) → (∀ (s : C.State) (b : W.Being), L.burden lM s b = v * Min.min (rel s b) (tM b)) → (∀ (s : C.State) (b : W.Being), L.burden lH s b = h * Min.min (rel s b) (tH b)) → (∃ s b, 0 < rel s b ∧ rel s b < tM b) → C.Superior lM lH

def S05_3_fix : Prop :=
  S05_3_c1 ∧ S05_3_c2 ∧ S05_3_c3 ∧ S05_3_c4

theorem S05_3_fix_holds : S05_3_fix := by
  unfold S05_3_fix
  exact ⟨(by unfold S05_3_c1; exact @Lex.HumaneLots.humane_kept), (by unfold S05_3_c2; exact @Lex.HumaneLots.hc_victims_graver), (by unfold S05_3_c3; exact @Lex.HumaneLots.hc_detainees_graver), (by unfold S05_3_c4; exact @Lex.Sanctions.humane_superior)⟩

def S05_3 : Prop :=
  S05_3_fix ∧ NotDerived "the veil admits both: the utilitarian takes the cheaper harsh regime, a maximin chooser (min(·, −1) in the model) the humane one"

def S05_3_gap : Prop := NotDerived "the veil admits both: the utilitarian takes the cheaper harsh regime, a maximin chooser (min(·, −1) in the model) the humane one"

def S06_1_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x y : W.Being), W.kind x ≠ Lex.Kind.animal → W.kind y ≠ Lex.Kind.animal → Lex.copies x = 1 → Lex.copies y = 1 → ∀ (l₁ l₁' l₂ l₂' : C.Law), (∀ (s : C.State), C.welfare l₁ s x = C.welfare l₂ s y) → (∀ (s : C.State), C.welfare l₁' s x = C.welfare l₂' s y) → ∀ (φ : ℝ → ℝ), C.delta {x} φ l₁ l₁' = C.delta {y} φ l₂ l₂'

def S06_1_c2 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (d yP yR : ℝ), d ≤ yP → yP ≤ yR → (φ yR - φ d) * (yP - d) ≤ (φ yP - φ d) * (yR - d)

def S06_1 : Prop :=
  S06_1_c1 ∧ S06_1_c2

theorem S06_1_holds : S06_1 := by
  unfold S06_1
  exact ⟨(by unfold S06_1_c1; exact @Lex.CostBenefit.delta_kind_blind), (by unfold S06_1_c2; exact @Lex.CostBenefit.life_value_ratio)⟩

def S06_2_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G0 : Finset W.Being) (l l' : C.Law) (δ m : ℝ), 0 < δ → l' ∈ C.feasible → C.Regressive l l' m → (∀ (s : C.State), ∀ b ∉ G0, C.welfare l s b ≤ C.welfare l' s b) → ∀ (g : ℕ → W.Being), Function.Injective g → (∀ (n : ℕ), g n ∉ G0) → (∀ (n : ℕ), W.gen (g n) ≤ n + 1) → (∀ (n : ℕ), δ ≤ ∑ s ∈ C.states, C.prob s * C.chance (g n) * (C.welfare l' s (g n) - C.welfare l s (g n))) → ¬C.Justified l

def S06_2_fix : Prop :=
  S06_2_c1

theorem S06_2_fix_holds : S06_2_fix := by
  unfold S06_2_fix
  exact (by unfold S06_2_c1; exact @Lex.SocialInsurance.payg_not_justified)

def S06_2 : Prop :=
  S06_2_fix ∧ NotDerived "The veil admits both honouring accrued pay-as-you-go rights and abolishing them without compensation."

def S06_2_gap : Prop := NotDerived "The veil admits both honouring accrued pay-as-you-go rights and abolishing them without compensation."

def S06_3_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lC lS : C.Law) (m : ℝ), C.Regressive lC lS m → (∃ s b, C.welfare lC s b < C.welfare lS s b) → (C.Superior lS lC ↔ ∀ᶠ (T : ℕ) in Filter.atTop, C.netGain lC lS T ≤ 0) ∧ ¬C.Superior lC lS

def S06_3_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (N R : Finset W.Being) (lC lS : C.Law) (v c m : ℝ), (∀ (s : C.State), ∀ b ∈ N, C.welfare lS s b = C.welfare lC s b + (v - c)) → (∀ (s : C.State), ∀ b ∈ R, b ∉ N → C.welfare lS s b = C.welfare lC s b - c) → (∀ (s : C.State), ∀ b ∉ N, b ∉ R → C.welfare lS s b = C.welfare lC s b) → c ≤ v → 0 ≤ c → (∀ (s : C.State), ∀ b ∈ N, C.welfare lS s b ≤ m) → (∀ (s : C.State), ∀ b ∈ R, b ∉ N → m ≤ C.welfare lS s b) → C.Regressive lC lS m

def S06_3_c3 : Prop :=
  ∀ (m c : ℝ), 0 ≤ c → ∀ (U : ℝ × ℝ → ℝ) (qC : ℝ × ℝ), (∀ q ∈ Lex.SocialInsurance.cashSet m c, U q ≤ U qC) → ∀ (q : ℝ × ℝ), q ∈ Lex.SocialInsurance.kindSet m c → U q ≤ U qC

def S06_3 : Prop :=
  S06_3_c1 ∧ S06_3_c2 ∧ S06_3_c3

theorem S06_3_holds : S06_3 := by
  unfold S06_3
  exact ⟨(by unfold S06_3_c1; exact @Lex.Contract.screen_verdict), (by unfold S06_3_c2; exact @Lex.SocialInsurance.screen_regressive), (by unfold S06_3_c3; exact @Lex.SocialInsurance.cash_ge_kind)⟩

def S06_4_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (lA lB : C.Law) (x y : W.Being) (β : C.State → ℝ) (gA gB : ℝ), x ≠ y → C.chance x = C.chance y → 0 ≤ gB → gB < gA → (∀ (s : C.State), C.welfare lA s x = β s + gA) → (∀ (s : C.State), C.welfare lA s y = β s) → (∀ (s : C.State), C.welfare lB s x = β s) → (∀ (s : C.State), C.welfare lB s y = β s + gB) → (∀ (s : C.State) (b : W.Being), b ≠ x → b ≠ y → C.welfare lB s b ≤ C.welfare lA s b) → C.Superior lA lB

def S06_4_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (lA lB : C.Law) (x y : W.Being) (β : C.State → ℝ) (gA gB : ℝ), x ≠ y → C.chance x = C.chance y → 0 ≤ gB → gB < gA → (∀ (s : C.State), C.welfare lA s x = β s + gA) → (∀ (s : C.State), C.welfare lA s y = β s) → (∀ (s : C.State), C.welfare lB s x = β s) → (∀ (s : C.State), C.welfare lB s y = β s + gB) → (∀ (s : C.State) (b : W.Being), b ≠ x → b ≠ y → C.welfare lB s b ≤ C.welfare lA s b) → lA ∈ C.feasible → ¬C.Justified lB

def S06_4_c3 : Prop :=
  Lex.Health.Models.cBU.Justified Lex.Health.Models.LB.toA ∧ Lex.Health.Models.cBU.Justified Lex.Health.Models.LB.toB ∧ Lex.BadMinority Lex.Health.Models.cBU

def S06_4 : Prop :=
  S06_4_c1 ∧ S06_4_c2 ∧ S06_4_c3

theorem S06_4_holds : S06_4 := by
  unfold S06_4
  exact ⟨(by unfold S06_4_c1; exact @Lex.Health.byBenefit_superior), (by unfold S06_4_c2; exact @Lex.Health.byBenefit_not_justified), (by unfold S06_4_c3; exact @Lex.Health.Models.urgency_split)⟩

def S06_5_c1 : Prop :=
  ∀ (p m H q g : ℝ), p * (m * -H) + (1 - p) * (q * g) < 0 ↔ (1 - p) * (q * g) < p * (m * H)

def S06_5_c2 : Prop :=
  ∀ (p q g H : ℝ), p < 1 → 0 < q → 0 < g → 0 < p * (0 * -H) + (1 - p) * (q * g)

def S06_5_c3 : Prop :=
  Lex.Education.SchoolModels.cS1.Justified Lex.Education.SchoolModels.LS.exam ∧ ¬Lex.Education.SchoolModels.cS1.Justified Lex.Education.SchoolModels.LS.free ∧ ¬Lex.Education.SchoolModels.cS1.Justified Lex.Education.SchoolModels.LS.school ∧ Lex.BadMinority Lex.Education.SchoolModels.cS1

def S06_5_c4 : Prop :=
  Lex.Education.SchoolModels.cS2.Justified Lex.Education.SchoolModels.LS.exam ∧ Lex.Education.SchoolModels.cS2.Justified Lex.Education.SchoolModels.LS.school ∧ ¬Lex.Education.SchoolModels.cS2.Justified Lex.Education.SchoolModels.LS.free ∧ Lex.BadMinority Lex.Education.SchoolModels.cS2

def S06_5_fix : Prop :=
  S06_5_c1 ∧ S06_5_c2 ∧ S06_5_c3 ∧ S06_5_c4

theorem S06_5_fix_holds : S06_5_fix := by
  unfold S06_5_fix
  exact ⟨(by unfold S06_5_c1; exact @Lex.Education.ban_iff), (by unfold S06_5_c2; exact @Lex.Education.exam_better_of_perfect), (by unfold S06_5_c3; exact @Lex.Education.SchoolModels.s1_results), (by unfold S06_5_c4; exact @Lex.Education.SchoolModels.s2_results)⟩

def S06_5 : Prop :=
  S06_5_fix ∧ NotDerived "Where the examination misses no neglect, the ban only costs good families and is rejected for every chooser."

def S06_5_gap : Prop := NotDerived "Where the examination misses no neglect, the ban only costs good families and is rejected for every chooser."

def S06_6_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lI : C.Law) (b₀ : W.Being), lI ∈ C.feasible → (∀ (s : C.State) (b : W.Being), C.welfare lS s b ≤ C.welfare lI s b) → ∀ (s₀ : C.State), C.welfare lS s₀ b₀ < C.welfare lI s₀ b₀ → ¬C.Justified lS

def S06_6_c2 : Prop :=
  Lex.EqualityII.Models.cS.Justified Lex.EqualityII.Models.LS.surplus ∧ Lex.EqualityII.Models.cS.Justified Lex.EqualityII.Models.LS.equal ∧ Lex.BadMinority Lex.EqualityII.Models.cS

def S06_6 : Prop :=
  S06_6_c1 ∧ S06_6_c2

theorem S06_6_holds : S06_6 := by
  unfold S06_6
  exact ⟨(by unfold S06_6_c1; exact @Lex.EqualityII.separation_not_justified), (by unfold S06_6_c2; exact @Lex.EqualityII.Models.split_results)⟩

def S07_2_c1 : Prop := type_of% @Lex.TaxAdmin.publication_split_model

def S07_2_c2 : Prop :=
  ∀ (G X : ℝ), 0 < G - X ↔ X < G

def S07_2 : Prop :=
  S07_2_c1 ∧ S07_2_c2

theorem S07_2_holds : S07_2 := by
  unfold S07_2
  exact ⟨(by unfold S07_2_c1; exact @Lex.TaxAdmin.publication_split_model), (by unfold S07_2_c2; exact @Lex.TaxAdmin.publication_test_iff)⟩

def S07_3_c1 : Prop := type_of% @Lex.DoubleDistortion.Models.exception_split

def S07_3 : Prop :=
  S07_3_c1

theorem S07_3_holds : S07_3 := by
  unfold S07_3
  exact (by unfold S07_3_c1; exact @Lex.DoubleDistortion.Models.exception_split)

def S07_4_c1 : Prop :=
  ∀ (w q : ℝ), Antitone (Lex.TaxBases.partOwn w q)

def S07_4_c2 : Prop :=
  ¬Lex.TaxBases.Models.pC.Justified (1 / 2) ∧ Lex.BadMinority Lex.TaxBases.Models.pC

def S07_4_c3 : Prop :=
  (Lex.Worlds.Gen3.econS Bool Set.univ Lex.TaxBases.Models.wSz).Justified Bool.true ∧ (Lex.Worlds.Gen3.econS Bool Set.univ Lex.TaxBases.Models.wSz).Justified Bool.false ∧ Lex.BadMinority (Lex.Worlds.Gen3.econS Bool Set.univ Lex.TaxBases.Models.wSz)

def S07_4_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (law : ℝ → C.Law) (own : W.Being → ℝ → ℝ) (rev : ℝ → ℝ) (sh : W.Being → ℝ), C.RateLaws G law own rev sh → ∀ (τ τ' : ℝ), law τ' ∈ C.feasible → rev τ ≤ rev τ' → (∀ b ∈ G, own b τ ≤ own b τ') → (∃ b ∈ G, own b τ < own b τ') → ¬C.Justified (law τ)

def S07_4 : Prop :=
  S07_4_c1 ∧ S07_4_c2 ∧ S07_4_c3 ∧ S07_4_c4

theorem S07_4_holds : S07_4 := by
  unfold S07_4
  exact ⟨(by unfold S07_4_c1; exact @Lex.TaxBases.partOwn_anti), (by unfold S07_4_c2; exact @Lex.TaxBases.Models.nit_not_justified), (by unfold S07_4_c3; exact @Lex.TaxBases.Models.saez_split), (by unfold S07_4_c4; exact @Lex.Contract.Justified.not_past_peak)⟩

def S07_5_c1 : Prop :=
  ∀ (θ : ℝ), 1 * 1 - 1 ^ 2 / 2 - (1 - θ - (1 - θ) ^ 2 / 2) = θ ^ 2 / 2

def S07_5_c2 : Prop :=
  ∀ (abar a θ : ℝ), θ < 1 → 0 < a - abar + (1 + θ) / 2 → Lex.Polities.regionW abar a 1 < Lex.Polities.regionW abar a θ

def S07_5_fix : Prop :=
  S07_5_c1 ∧ S07_5_c2

theorem S07_5_fix_holds : S07_5_fix := by
  unfold S07_5_fix
  exact ⟨(by unfold S07_5_c1; exact @Lex.Polities.revenue_loss), (by unfold S07_5_c2; exact @Lex.Polities.full_revenue_dominated)⟩

def S07_5 : Prop :=
  S07_5_fix ∧ NotDerived "Between zero and full, the choosers split: the utilitarian wants no revenue equalization, since it dulls effort; a maximin chooser wants a positive rate, which lifts the poorest region."

def S07_5_gap : Prop := NotDerived "Between zero and full, the choosers split: the utilitarian wants no revenue equalization, since it dulls effort; a maximin chooser wants a positive rate, which lifts the poorest region."

def S08_1_c1 : Prop :=
  Lex.Contract.Justified (W := Lex.Worlds.pers 3 Lex.Worlds.Trans3.kdH Lex.Worlds.Trans3.hnaH) (Lex.Worlds.mk3 Unit Bool Unit Lex.TradeII.Models.wNT (fun x x_1 x_2 => ()) fun x x_1 => True) Bool.true ∧ ∀ (T : ℕ), Lex.Contract.value (W := Lex.Worlds.pers 3 Lex.Worlds.Trans3.kdH Lex.Worlds.Trans3.hnaH) (Lex.Worlds.mk3 Unit Bool Unit Lex.TradeII.Models.wNT (fun x x_1 x_2 => ()) fun x x_1 => True) T id Bool.true < Lex.Contract.value (W := Lex.Worlds.pers 3 Lex.Worlds.Trans3.kdH Lex.Worlds.Trans3.hnaH) (Lex.Worlds.mk3 Unit Bool Unit Lex.TradeII.Models.wNT (fun x x_1 x_2 => ()) fun x x_1 => True) T id Bool.false

def S08_1_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lR lF : C.Law) (t : ℝ), (∀ (s : C.State) (b : W.Being), t ≤ C.welfare lR s b) → (∃ s b, C.welfare lF s b < t) → ¬C.Superior lF lR

def S08_1_c3 : Prop :=
  Lex.International.Models.tradeUC.Justified Bool.false ∧ Lex.International.Models.tradeUC.Justified Bool.true

def S08_1 : Prop :=
  S08_1_c1 ∧ S08_1_c2 ∧ S08_1_c3

theorem S08_1_holds : S08_1 := by
  unfold S08_1
  exact ⟨(by unfold S08_1_c1; exact @Lex.TradeII.Models.tariff_needs_transfers), (by unfold S08_1_c2; exact @Lex.International.uncompensated_not_superior), (by unfold S08_1_c3; exact @Lex.International.Models.trade_needs_compensation)⟩

def S08_2_c1 : Prop :=
  (Lex.TradeII.Models.mkU ![2, 2, -1]).Justified Bool.true ∧ (Lex.TradeII.Models.mkU ![2, 2, -1]).Justified Bool.false

def S08_2_c2 : Prop :=
  ∀ (T μ e₁ e₂ : ℝ), 0 ≤ Lex.TradeII.unionNet T μ e₁ e₂ ↔ (1 - μ) * ((e₁ - e₂) ^ 2 / 2) ≤ T

def S08_2 : Prop :=
  S08_2_c1 ∧ S08_2_c2

theorem S08_2_holds : S08_2 := by
  unfold S08_2
  exact ⟨(by unfold S08_2_c1; exact @Lex.TradeII.Models.union_choosers_split), (by unfold S08_2_c2; exact @Lex.TradeII.union_pays_iff)⟩

def S08_3_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (i t : W.Being) (lU lB : C.Law), C.Harms i t lU lB → W.actor i → lB ∈ C.feasible → C.Superior lB lU ∧ ¬C.Justified lU

def S08_3_c2 : Prop :=
  (Lex.Worlds.Tab3.mk3 (Fin 3) Lex.Peace.Models.wI Lex.Peace.Models.wI_le).Harms 0 2 1 2 ∧ (Lex.Worlds.Tab3.mk3 (Fin 3) Lex.Peace.Models.wI Lex.Peace.Models.wI_le).Harms 1 2 0 2 ∧ (Lex.Worlds.Tab3.mk3 (Fin 3) Lex.Peace.Models.wI Lex.Peace.Models.wI_le).Justified 2 ∧ ¬(Lex.Worlds.Tab3.mk3 (Fin 3) Lex.Peace.Models.wI Lex.Peace.Models.wI_le).Justified 1 ∧ ¬(Lex.Worlds.Tab3.mk3 (Fin 3) Lex.Peace.Models.wI Lex.Peace.Models.wI_le).Justified 0

def S08_3_fix : Prop :=
  S08_3_c1 ∧ S08_3_c2

theorem S08_3_fix_holds : S08_3_fix := by
  unfold S08_3_fix
  exact ⟨(by unfold S08_3_c1; exact @Lex.Peace.unilateral_not_justified), (by unfold S08_3_c2; exact @Lex.Peace.Models.intervention_model)⟩

def S08_3 : Prop :=
  S08_3_fix ∧ NotDerived "Where the body is paralysed, the choice is between unilateral intervention and none, and the choosers split."

def S08_3_gap : Prop := NotDerived "Where the body is paralysed, the choice is between unilateral intervention and none, and the choosers split."

def S08_4_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (e : W.Being) (lD lG : C.Law) (d gv cv : W.Being → ℝ), C.Captured e lD lG d gv cv → W.actor e → (∀ (b : W.Being), gv b ≤ d b) → (∀ (b : W.Being), cv b ≤ d b) → (∃ b, cv b < d b) → C.ParetoBetter lD lG

def S08_4_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (e : W.Being) (lD lG : C.Law) (d gv cv : W.Being → ℝ), C.Captured e lD lG d gv cv → (∀ (b : W.Being), ∑ s ∈ C.states, C.prob s * C.welfare lG s b ≤ C.mass * d b) → (∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lG s b < C.mass * d b) → C.Superior lD lG

def S08_4_fix : Prop :=
  S08_4_c1 ∧ S08_4_c2

theorem S08_4_fix_holds : S08_4_fix := by
  unfold S08_4_fix
  exact ⟨(by unfold S08_4_c1; exact @Lex.GlobalGoods.direct_paretoBetter), (by unfold S08_4_c2; exact @Lex.GlobalGoods.direct_superior)⟩

def S08_4 : Prop :=
  S08_4_fix ∧ NotDerived "Where direct payment costs more, the choosers split between the saving the government route offers and the risk of capture"

def S08_4_gap : Prop := NotDerived "Where direct payment costs more, the choosers split between the saving the government route offers and the risk of capture"

end Lex.Clauses.Qual.Annex
