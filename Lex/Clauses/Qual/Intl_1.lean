import Lex.International
import Lex.Polities
import Lex.VotingMath
import Lex.Rectification
import Lex.Treaties
import Lex.TradeII
import Lex.SettledFamilies
import Lex.Step1DefaultsB
import Lex.IPII
import Lex.BenchmarkGapsII
import Lex.CulturalProperty
import Lex.Securities

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Intl

section I1

def I1_5 (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ v : ι → Bool, 2 ≤ (univ.filter fun i => v i = false).card → VotingMath.BeingsPass v →
    VotingMath.politiesFor (VotingMath.yesBloc v) v < VotingMath.politiesAgainst (VotingMath.yesBloc v) v ∧
      VotingMath.PolityPasses VotingMath.singletons v ∧
      VotingMath.Splits VotingMath.singletons (VotingMath.yesBloc v) ∧ VotingMath.BeingsPass v

theorem I1_5_iff (ι : Type) [Fintype ι] [DecidableEq ι] : I1_5 ι ↔ True :=
  iff_true_intro fun v hN hY => VotingMath.polity_split_flips v hN hY

end I1

section I80

variable {W : World}

def I80_4 (C : Contract W) : Prop :=
  ∀ (L : Liberties C) (l : C.Law) (b : W.Being) (x : W.Liberty), ¬ C.free l b x → L.lift l b x ∈ C.feasible →
    Contract.Unharmed C l (L.lift l b x) b →
    (∀ s, ¬ L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b) →
    (∃ s, C.welfare l s b < C.welfare (L.lift l b x) s b) → ¬ C.ExAnteFreedom L.competent L.lift l

theorem I80_4_iff (C : Contract W) : I80_4 C ↔ True :=
  iff_true_intro fun L _ _ _ hx hf hu hself hgain => Polities.dual_ban_rejected L hx hf hu hself hgain

end I80

section I82

variable {W : World}

def I82_1 (C : Contract W) : Prop :=
  ∀ (j : C.Level) (t : C.Task), C.able j t → C.affected t ⊆ C.scope j

theorem I82_1_iff (C : Contract W) : I82_1 C ↔ True :=
  iff_true_intro fun j t h => fun _ hb => C.able_scope j t h hb

def I82_3d (C : Contract W) : Prop :=
  ∀ (perp victim : W.Being) (lE lV : C.Law) (m : ℝ), Treaties.Defect C perp victim lE lV m → W.actor perp →
    lV ∈ C.feasible → ¬ C.Justified lE

theorem I82_3d_iff (C : Contract W) : I82_3d C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hp hlV => Treaties.Defect.not_justified h hp hlV

def I82_3b (C : Contract W) : Prop :=
  ∀ (P : Finset W.Being) (lS lB : C.Law) (c v : C.State → ℝ), Treaties.Breach C P lS lB c v → P.Nonempty →
    (∃ s, v s < c s) → lB ∈ C.feasible → ¬ C.Justified lS

theorem I82_3b_iff (C : Contract W) : I82_3b C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hP hc hlB => Treaties.Breach.not_justified h hP hc hlB

def I82_3p (C : Contract W) : Prop :=
  ∀ (F : Finset W.Being) (lP lW : C.Law) (c v : C.State → ℝ), Treaties.Breach C F lP lW c v → F.Nonempty →
    (∃ s, v s < c s) → lW ∈ C.feasible → C.Superior lW lP ∧ ¬ C.Justified lP

theorem I82_3p_iff (C : Contract W) : I82_3p C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hF hc hlW => Treaties.perpetual_not_justified h hF hc hlW

end I82

section I2

variable {W : World}

open Classical in

def I2_5 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lf lr : C.Law) (base : W.Being → ℝ) (m : ℝ) (y : C.State → ℝ) (r : W.Being)
    (Sstar Rgood Rbad : ℝ), Contract.Regulation C G lf lr base m y → C.Justified lr → lf ∈ C.feasible →
    G.Nonempty → (∀ s, ¬ C.bad s r → y s = Sstar - Rgood) → (∀ s, C.bad s r → y s = Sstar - Rbad) →
    (∑ s ∈ C.states.filter (C.bad · r), C.prob s) * Rbad +
      (∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s) * Rgood ≤ (∑ s ∈ C.states, C.prob s) * (Sstar - m)

theorem I2_5_iff (C : Contract W) : I2_5 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ hR h hlf hG hg hb => Contract.Regulation.capture_test hR h hlf hG hg hb

end I2

section I63

variable {W : World}

def I63_4 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lS lC : C.Law) (κ : C.State → ℝ) (α pw t : ℝ), Contract.SharesGain C G lS lC →
    (∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lC s b) →
    (∀ s, Contract.total C G lS s = κ s + International.tariffSurplus α pw t) →
    (∀ s, Contract.total C G lC s = κ s + International.tariffSurplus α pw 0) → t ≠ 0 → ¬ C.Justified lS

theorem I63_4_iff (C : Contract W) [Nonempty C.State] : I63_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hS hout hlS hlC ht =>
    TradeII.safeguard_not_justified_of_sharesGain hS hout hlS hlC ht

def I63_4e (C : Contract W) : Prop :=
  ∀ (lR lE : C.Law) (high : C.State → Prop) (n : W.Being → ℝ), Treaties.Escape C lR lE high n →
    (∃ s, high s ∧ ∃ b, n b < C.welfare lE s b) → lE ∈ C.feasible → ¬ C.Justified lR

theorem I63_4e_iff (C : Contract W) : I63_4e C ↔ True :=
  iff_true_intro fun _ _ _ _ h hg hlE => TradeII.escape_clause_not_justified h hg hlE

end I63

section I64

variable {W : World}

def I64_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lD lU lN : C.Law) (base : C.State → W.Being → ℝ) (use : W.Being → ℝ) (h c qd qf : ℝ),
    TradeII.Standards C lD lU lN base use h c qd qf → (∃ b, 0 < use b) → 0 < qd → 0 < qf → h ≠ c →
    lU ∈ C.feasible → lN ∈ C.feasible → ¬ C.Justified lD

theorem I64_1_iff (C : Contract W) [Nonempty C.State] : I64_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ H hu hd hf hhc hlU hlN => TradeII.Standards.not_justified H hu hd hf hhc hlU hlN

def I64_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lX lR : C.Law) (use : W.Being → ℝ) (c₂ : ℝ), TradeII.DoubleCompliance C lX lR use c₂ → 0 < c₂ →
    (∃ b, 0 < use b) → lR ∈ C.feasible → ¬ C.Justified lX

theorem I64_2_iff (C : Contract W) [Nonempty C.State] : I64_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ H hc hu hlR => TradeII.mutual_recognition H hc hu hlR

def I64_3 (C : Contract W) : Prop :=
  ∀ (l : C.Law) (t : C.Task) (G : Set W.Being), C.Subsidiary l → G ⊆ C.affected t → G ⊆ C.scope (C.assigned l t)

theorem I64_3_iff (C : Contract W) : I64_3 C ↔ True :=
  iff_true_intro fun _ _ _ hP4 ht => TradeII.harmonize_where_harm_crosses hP4 ht

def I64_4 : Prop :=
  ∀ h c qd qf : ℝ, 0 ≤ qd → 0 ≤ qf → (h - c) * qf ≤ max ((h - c) * (qd + qf)) 0

theorem I64_4_iff : I64_4 ↔ True :=
  iff_true_intro fun _ _ _ _ hd hf => TradeII.national_treatment hd hf

end I64

section I65

variable {W : World}

def I65_1 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lk lu : C.Law) (official : W.Being) (target : C.State → W.Being) (V : C.State → ℝ) (v : ℝ)
    (w : W.Being → ℝ) (w0 : ℝ), Property.Takings C G lk lu official target V v w → (∀ b ∈ G, w b = w0) →
    lk ∈ C.feasible → ¬ C.Justified lu

theorem I65_1_iff (C : Contract W) : I65_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hT hw hk => TradeII.takings_across_borders hT hw hk

def I65_2f (C : Contract W) : Prop :=
  (∀ (holder : C.Office → W.Being) (K : Control C) (l : C.Law) (a : C.Act), C.coercive a →
      (∀ o o', o ∈ C.needs l a → o' ∈ C.needs l a → K.Same (holder o) (holder o')) → ¬ Contract.CheckedC C holder K l) ∧
    (∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l'), R.Progressive → R.Worth →
      C.Superior l' l) ∧
    (∀ (I : Institutions C) (t : ℝ) (lE lU : C.Law), Contract.stepChecks C I {l | C.Justified l} = {lE, lU} →
      Contract.EqualRightsAmong C (Contract.Alike C lE) lE → ¬ Contract.EqualRightsAmong C (Contract.Alike C lU) lU → C.Cascade I t = {lE})

theorem I65_2f_iff (C : Contract W) : I65_2f C ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ ha hU => SettledFamilies.not_checkedC_of_common_control ha hU,
    fun _ _ _ R hp hw => TradeII.standing_tribunal_superior R hp hw,
    fun _ _ _ _ h3 hE hU => SettledFamilies.rights_settles h3 hE hU⟩

def I65_3 (C : Contract W) : Prop :=
  ∀ (F : Finset W.Being) (lP lW : C.Law) (c v : C.State → ℝ), Treaties.Breach C F lP lW c v → F.Nonempty →
    (∃ s, v s < c s) → lW ∈ C.feasible → C.Superior lW lP ∧ ¬ C.Justified lP

theorem I65_3_iff (C : Contract W) : I65_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hF hc hlW => TradeII.stabilization_not_justified h hF hc hlW

end I65

section I66

open Suffering in

def I66_2 : Prop :=
  ∀ (M : Step1DefaultsB.SMData) (I : Institutions (contract M.spec)) (t : ℝ),
    (M.c < M.d → (contract M.spec).Cascade I t = {true}) ∧
      ((contract M.spec).Justified true → (contract M.spec).Justified false →
        (contract M.spec).Cascade I t = {true})

theorem I66_2_iff : I66_2 ↔ True :=
  iff_true_intro fun M I t => Step1DefaultsB.I66_2_insurance M I t

variable {W : World}

def I66_3r (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (imp : C.State → W.Being → Prop) (run : C.State → Prop) (lu lg : C.Law) (u : ℝ → ℝ)
    (c₁ c₂ : ℝ), Finance.RunRisk C G imp run lu lg u c₁ c₂ → StrictMono u → 1 < c₁ → c₁ ≤ c₂ → (∃ s, run s) →
    G.Nonempty → lg ∈ C.feasible → ¬ C.Justified lu

theorem I66_3r_iff (C : Contract W) : I66_3r C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ h hu h1 h12 hrun hG hlg => TradeII.polity_run_not_justified h hu h1 h12 hrun hG hlg

def I66_3t : Prop :=
  (∀ L r hc V : ℝ, L * (1 + r) ≤ (1 - hc) * V → min (L * (1 + r)) ((1 - hc) * V) = L * (1 + r)) ∧
    ∀ L rm rp : ℝ, 0 < L → rm < rp → L * (1 + rm) < L * (1 + rp)

theorem I66_3t_iff : I66_3t ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ h => TradeII.bagehot_repaid h, fun _ _ _ hL h => TradeII.penalty_screens hL h⟩

def I66_3i : Prop :=
  ∀ L r hc V : ℝ, (1 - hc) * V < L * (1 + r) → 0 < L * (1 + r) - min (L * (1 + r)) ((1 - hc) * V)

theorem I66_3i_iff : I66_3i ↔ True :=
  iff_true_intro fun _ _ _ _ h => TradeII.insolvent_loss h

def I66_4 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lM lF : C.Law) (κ : C.State → ℝ) (a b t : ℝ), Contract.SharesGain C G lM lF →
    (∀ s x, x ∉ G → C.welfare lM s x ≤ C.welfare lF s x) →
    (∀ s, Contract.total C G lM s = κ s + (TradeII.worldSurplus a t + TradeII.exportWorld b t)) →
    (∀ s, Contract.total C G lF s = κ s + (TradeII.worldSurplus a 0 + TradeII.exportWorld b 0)) → t ≠ 0 →
    ¬ C.Justified lM

theorem I66_4_iff (C : Contract W) [Nonempty C.State] : I66_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hS hout hlM hlF ht =>
    TradeII.manipulation_not_justified_of_sharesGain hS hout hlM hlF ht

end I66

section I67

variable {W : World}

def I67_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lX lH : C.Law) (κ : C.State → ℝ) (a c X : ℝ), Contract.SharesGain C G lX lH →
    (∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lH s b) →
    (∀ s, Contract.total C G lX s = κ s + IPII.worldWelfare a c X) →
    (∀ s, Contract.total C G lH s = κ s + IPII.worldWelfare a c (a - c)) → X ≠ a - c → ¬ C.Justified lX

theorem I67_1_iff (C : Contract W) [Nonempty C.State] : I67_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hS hout hlX hlH hne => IPII.term_not_justified_of_sharesGain hS hout hlX hlH hne

def I67_1u (J : Type) [Fintype J] : Prop :=
  ∀ (a e0 : ℝ) (m e : J → ℝ), ∑ j, m j = 1 → (∀ j, e j = e0) → 1 + e0 ≠ 0 →
    BenchmarkGapsII.Opt a m e (fun _ => a / (1 + e0))

theorem I67_1u_iff (J : Type) [Fintype J] : I67_1u J ↔ True :=
  iff_true_intro fun _ _ _ _ hm he h1 => BenchmarkGapsII.equal_costs_uniform hm he h1

def I67_2 : Prop :=
  ∀ (ι O : Type) [Fintype ι] (wk : ι → IP.Work) (_ : ∀ i, (wk i).UniqueOpt) (o : ι → O) (κ : O → ℝ),
    (∀ p, 0 ≤ κ p) → ∀ i j : ι, o i = o j → (wk i).least ≠ (wk j).least →
      IP.Work.ruleTotal wk (fun i => κ (o i)) < IP.Work.ruleTotal wk fun i => (wk i).least

theorem I67_2_iff : I67_2 ↔ True :=
  iff_true_intro fun _ _ _ wk h o κ hκ _ _ ho hne => IPII.origin_rule_beaten wk h o κ hκ ho hne

end I67

section I89

variable {W : World}

def I89_1 (C : Contract W) [Nonempty C.State] [DecidableEq W.Being] : Prop :=
  ∀ (o bu : W.Being) (lKeep lReturn : C.Law) (κ : C.State → ℝ) (k a L : ℝ),
    Contract.SharesGain C {o, bu} lKeep lReturn → k < a → k < L →
    (∀ s c, c ∉ ({o, bu} : Finset W.Being) → C.welfare lKeep s c ≤ C.welfare lReturn s c) →
    (∀ s, Contract.total C {o, bu} lKeep s = κ s - PropertyII.borne a L) →
    (∀ s, Contract.total C {o, bu} lReturn s = κ s - PropertyII.borne k L) → ¬ C.Justified lKeep

theorem I89_1_iff (C : Contract W) [Nonempty C.State] [DecidableEq W.Being] : I89_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hS hka hkL hout hK hR =>
    CulturalProperty.stolenWork_owner_wins_of_sharesGain hS hka hkL hout hK hR

def I89_2n (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lB lE : C.Law) (o : W.Being), lE ∈ C.feasible → (∀ s, C.welfare lB s o < C.welfare lE s o) →
    (∀ s b, b ≠ o → C.welfare lB s b ≤ C.welfare lE s b) → ¬ C.Justified lB

theorem I89_2n_iff (C : Contract W) [Nonempty C.State] : I89_2n C ↔ True :=
  iff_true_intro fun _ _ _ hE hown hothers => CulturalProperty.banNoAccess_not_justified hE hown hothers

def I89_2o : Prop :=
  ∀ vf vd g : ℝ, vf ≤ CulturalProperty.optionSurplus vf vd g ∧ vd + g ≤ CulturalProperty.optionSurplus vf vd g

theorem I89_2o_iff : I89_2o ↔ True :=
  iff_true_intro fun vf vd g => ⟨CulturalProperty.option_ge_export vf vd g, CulturalProperty.option_ge_ban vf vd g⟩

end I89

section I68

variable {W : World}

def I68_1l (C : Contract W) : Prop :=
  ∀ (j : C.Level) (t : C.Task) (b : W.Being), b ∈ C.affected t → b ∉ C.scope j → ¬ C.able j t

theorem I68_1l_iff (C : Contract W) : I68_1l C ↔ True :=
  iff_true_intro fun _ _ _ hb hn => Securities.national_not_able hb hn

def I68_1 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (ι : Type) (I : Finset ι) (base : C.State → ℝ) (lT lS : C.Law) (v : C.State → ι → ℝ),
    Contract.Alloc C G lT I base v (fun _ _ => False) → Contract.Alloc C G lS I base v (fun s i => 0 < v s i) →
    (∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lS s b) → (∃ s, ∃ i ∈ I, 0 < v s i) →
    Contract.SharesGain C G lT lS → ¬ C.Justified lT

theorem I68_1_iff (C : Contract W) : I68_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hTr hS hout hgain hSG =>
    Securities.single_procedure_not_justified_of_sharesGain hTr hS hout hgain hSG

def I68_3 : Prop := ∀ π aF x : ℝ, 0 < π → x < aF → (1 - π) * aF + π * x < aF

theorem I68_3_iff : I68_3 ↔ True :=
  iff_true_intro fun _ _ _ hπ hx => Securities.ringfence_under_G hπ hx

end I68

end Intl
end Qual
end Clauses
end Lex
