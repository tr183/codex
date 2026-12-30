import Lex.AIGovernance
import Lex.Axioms
import Lex.Clauses.Qual.FeaturesAnnex
import Lex.Criminal
import Lex.CriminalGeneral
import Lex.Cyberspace
import Lex.Defences
import Lex.DueProcess
import Lex.Evidence
import Lex.ForceDefence
import Lex.Freedom
import Lex.HumaneLots
import Lex.HumansOnly
import Lex.KillingRegime
import Lex.LiabilityPayer
import Lex.Lineages
import Lex.OneOffKilling
import Lex.PersonalRights
import Lex.Policing
import Lex.Proportionality
import Lex.RankedRules
import Lex.Rectification
import Lex.Sanctions
import Lex.SpecialPart
import Lex.Speech
import Lex.StandardsBurdens
import Lex.ThreeActors
import Lex.TortureSanction
import Lex.Unverifiable

set_option linter.unusedVariables false

universe u_1 u_2 u_3 u_4 u_5 u_6

namespace Lex.Clauses.Qual.Annex

def E05_1_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (x : W.Liberty), (∀ (s : C.State), C.welfare l s b ≤ C.welfare (lift l b x) s b) → lift l b x ∈ C.feasible → Lex.Criminal.SelfRegarding C lift l b x → Lex.Criminal.OfUse C lift l b x → C.Superior (lift l b x) l ∧ ¬C.Justified l

def E05_1_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (x : W.Liberty), (∀ (s : C.State), compt s b) → ¬C.free l b x → lift l b x ∈ C.feasible → Lex.Criminal.SelfRegarding C lift l b x → Lex.Criminal.OfUse C lift l b x → ¬C.ExAnteFreedom compt lift l

def E05_1_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (x : W.Liberty), (∀ (s : C.State), compt s b) → ¬C.free l b x → lift l b x ∈ C.feasible → (∀ (s : C.State) (c : W.Being), c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c) → (∃ s, C.welfare l s b < C.welfare (lift l b x) s b) → ¬C.ExAnteFreedom compt lift l

def E05_1_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (I : Lex.Institutions C) (t : ℝ), (∃ l' ∈ C.cascadeSuffering, C.WeighedFreedomStrict I.competent I.lift l') → ∀ (l : C.Law) (b : W.Being) (x : W.Liberty), (∀ (s : C.State), I.competent s b) → ¬C.free l b x → I.lift l b x ∈ C.feasible → Lex.Criminal.SelfRegarding C I.lift l b x → Lex.Criminal.OfUse C I.lift l b x → l ∉ C.Cascade I t

def E05_1_c5 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal), Lex.Criminal.SelfRegarding (Lex.ThreeActors.Crim3.HP3.hpC kd hna fun s b => if b = 0 then if s.1 = 0 then 1 else -3 else 0) Lex.ThreeActors.Crim3.HP3.liftB Bool.false 0 () ∧ Lex.Criminal.OfUse (Lex.ThreeActors.Crim3.HP3.hpC kd hna fun s b => if b = 0 then if s.1 = 0 then 1 else -3 else 0) Lex.ThreeActors.Crim3.HP3.liftB Bool.false 0 () ∧ (Lex.ThreeActors.Crim3.HP3.hpC kd hna fun s b => if b = 0 then if s.1 = 0 then 1 else -3 else 0).Justified Bool.false ∧ ¬(Lex.ThreeActors.Crim3.HP3.hpC kd hna fun s b => if b = 0 then if s.1 = 0 then 1 else -3 else 0).ExAnteFreedom Lex.ThreeActors.Crim3.HP3.capAll Lex.ThreeActors.Crim3.HP3.liftB Bool.false

def E05_1_c6 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal), Lex.Criminal.OfUse (Lex.ThreeActors.Crim3.HP3.hpC kd hna fun x b => if b = 0 then 1 else if b = 1 then -3 else 0) Lex.ThreeActors.Crim3.HP3.liftB Bool.false 0 () ∧ ¬Lex.Criminal.SelfRegarding (Lex.ThreeActors.Crim3.HP3.hpC kd hna fun x b => if b = 0 then 1 else if b = 1 then -3 else 0) Lex.ThreeActors.Crim3.HP3.liftB Bool.false 0 () ∧ (Lex.ThreeActors.Crim3.HP3.hpC kd hna fun x b => if b = 0 then 1 else if b = 1 then -3 else 0).Justified Bool.false ∧ (Lex.ThreeActors.Crim3.HP3.hpC kd hna fun x b => if b = 0 then 1 else if b = 1 then -3 else 0).ExAnteFreedom Lex.ThreeActors.Crim3.HP3.capAll Lex.ThreeActors.Crim3.HP3.liftB Bool.false ∧ (Lex.ThreeActors.Crim3.HP3.hpC kd hna fun x b => if b = 0 then 1 else if b = 1 then -3 else 0).WeighedFreedom Lex.ThreeActors.Crim3.HP3.capAll Lex.ThreeActors.Crim3.HP3.liftB Bool.false

def E05_1 : Prop :=
  E05_1_c1 ∧ E05_1_c2 ∧ E05_1_c3 ∧ E05_1_c4 ∧ E05_1_c5 ∧ E05_1_c6

theorem E05_1_holds : E05_1 := by
  unfold E05_1
  exact ⟨(by unfold E05_1_c1; exact @Lex.Criminal.criminalizing_not_justified), (by unfold E05_1_c2; exact @Lex.Criminal.criminalizing_not_exAnteFreedom), (by unfold E05_1_c3; exact @Lex.Freedom.not_exAnteFreedom_of_selfRegarding), (by unfold E05_1_c4; exact @Lex.Criminal.criminalizing_not_in_cascade), (by unfold E05_1_c5; exact @Lex.ThreeActors.Crim3.HP3.sovereignty_needed), (by unfold E05_1_c6; exact @Lex.ThreeActors.Crim3.HP3.selfRegarding_needed)⟩

def E05_2_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (D : Lex.Disapproval C) (l : C.Law) (b : W.Being) (x : W.Liberty), (∀ (s : C.State), compt s b) → ¬C.free l b x → lift l b x ∈ C.feasible → D.Only l (lift l b x) b → Lex.Criminal.OfUse C lift l b x → ¬C.WeighedFreedomStrict compt lift l

def E05_2_c2 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal),
    ∃ (C : Lex.Contract (Lex.Worlds.pers 3 kd hna)) (D : Lex.Disapproval C) (lO : C.Law) (lN : C.Law),
      Lex.BadMinority C ∧
        D.Only lO lN 0 ∧
          ¬C.WeighedFreedomStrict (fun (x : C.State) (x_1 : (Lex.Worlds.pers 3 kd hna).Being) => True)
                (fun (x : C.Law) (x_1 : (Lex.Worlds.pers 3 kd hna).Being)
                    (x_2 : (Lex.Worlds.pers 3 kd hna).Liberty) =>
                  lN)
                lO ∧
            C.Justified lN ∧ ¬C.Justified lO

def E05_2_c3 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal),
    ∃ (C : Lex.Contract (Lex.Worlds.pers 3 kd hna)) (lO : C.Law) (lN : C.Law),
      Lex.BadMinority C ∧ (∀ (T : ℕ), C.value T id lN < C.value T id lO) ∧ C.Justified lO

def E05_2_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (P : Finset W.Being) (l l' : C.Law), C.Harmless D P l l' → l' ∈ C.feasible → ¬C.Justified l

def E05_2 : Prop :=
  E05_2_c1 ∧ E05_2_c2 ∧ E05_2_c3 ∧ E05_2_c4

theorem E05_2_holds : E05_2 := by
  unfold E05_2
  exact ⟨(by unfold E05_2_c1; exact @Lex.SpecialPart.consensual_not_offence), (by unfold E05_2_c2; exact @Lex.SpecialPart.consensual_model), (by unfold E05_2_c3; exact @Lex.SpecialPart.disapproval_needed), (by unfold E05_2_c4; exact @Lex.Contract.Harmless.not_justified)⟩

def E05_3_c1 : Prop :=
  ∀ (a : Lex.CriminalGeneral.Act), a.p = 1 → a.h ≤ a.A → (a.TortSuffices ↔ a.g ≤ a.π * a.h)

def E05_3_c2 : Prop :=
  ∀ (a : Lex.CriminalGeneral.Act) (malice : Prop), a.Listed malice → a.p = 1 → a.h ≤ a.A → malice ∧ a.π * a.h < a.g

def E05_3_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lT lP : C.Law), lT ∈ C.feasible → C.act lT = C.act lP → (∀ (s : C.State) (b : W.Being), L.burden lT s b ≤ L.burden lP s b) → (∀ (s : C.State) (b : W.Being), L.receipt lP s b ≤ L.receipt lT s b) → (∃ s b, L.burden lT s b < L.burden lP s b) → ¬C.Justified lP

def E05_3_c4 : Prop :=
  ∀ (a : Lex.CriminalGeneral.Act), ¬a.TortSuffices ↔ a.p * a.π * a.h < a.g ∨ a.p * a.π * a.A < a.g

def E05_3_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lT lP : C.Law), lT ∈ C.feasible → C.act lT = C.act lP → (∀ (s : C.State) (b : W.Being), L.burden lT s b ≤ L.burden lP s b) → (∀ (s : C.State) (b : W.Being), L.receipt lP s b ≤ L.receipt lT s b) → (∃ s b, L.burden lT s b < L.burden lP s b) → ¬C.Justified lP

def E05_3 : Prop :=
  E05_3_c1 ∧ E05_3_c2 ∧ E05_3_c3 ∧ E05_3_c4 ∧ E05_3_c5

theorem E05_3_holds : E05_3 := by
  unfold E05_3
  exact ⟨(by unfold E05_3_c1; exact @Lex.CriminalGeneral.Act.tort_exact), (by unfold E05_3_c2; exact @Lex.CriminalGeneral.Act.listed_solvent), (by unfold E05_3_c3; exact @Lex.CriminalGeneral.nonmonetary_not_justified), (by unfold E05_3_c4; exact @Lex.CriminalGeneral.Act.not_tortSuffices_iff), (by unfold E05_3_c5; exact @Lex.SpecialPart.civil_first)⟩

def E05_5_c1 : Prop :=
  ∀ (c p S : ℝ), 0 < p → (Lex.CriminalGeneral.Rescues c p S ↔ c / p ≤ S)

def E05_5_c2 : Prop :=
  ∀ (c c' p : ℝ), 0 < p → c ≤ c' → c / p ≤ c' / p

def E05_5_c3 : Prop :=
  ∀ (σ ρ c H : ℝ), 0 < σ * (H - c) - ρ * c ↔ (σ + ρ) * c < σ * H

def E05_5_c4 : Prop :=
  ∀ (P : Lex.Criminal.Becker) (kd : Fin (3 : ℕ) → Lex.Kind) (hna : ∀ (b : Fin (3 : ℕ)), kd b ≠ Lex.Kind.animal),
    P.rep = (0 : ℝ) →
      ∀ (L : P.San),
        (Lex.ThreeActors.Crim3.Becker3.contract P kd hna).Justified L →
          (0 : ℝ) < (↑L : ℝ × ℝ).2 →
            (↑L : ℝ × ℝ).1 = P.wealth ∧ (↑L : ℝ × ℝ).1 + (↑L : ℝ × ℝ).2 = P.gain ∧ P.wealth < P.gain

def E05_5_c5 : Prop :=
  ∀ (n : ℕ) (P : Lex.Proportionality.Setting n) (L : Lex.Proportionality.Sched n), P.Deters ↑L → L ≠ P.least → ¬P.contract3.Justified L

def E05_5 : Prop :=
  E05_5_c1 ∧ E05_5_c2 ∧ E05_5_c3 ∧ E05_5_c4 ∧ E05_5_c5

theorem E05_5_holds : E05_5 := by
  unfold E05_5
  exact ⟨(by unfold E05_5_c1; exact @Lex.CriminalGeneral.rescues_iff), (by unfold E05_5_c2; exact @Lex.CriminalGeneral.least_rescue_mono), (by unfold E05_5_c3; exact @Lex.CriminalGeneral.duty_pays_iff), (by unfold E05_5_c4; exact @Lex.ThreeActors.Crim3.Becker3.prison_only_judgmentProof), (by unfold E05_5_c5; exact @Lex.Proportionality.Setting.not_justified_of_excess3)⟩

def E05_6_c1 : Prop :=
  ∀ (v π h p : ℝ), 0 < p → (0 ≤ v - p * π * (h / p) ↔ π * h ≤ v)

def E05_6_c2 : Prop :=
  ∀ (v e : ℝ), Lex.CriminalGeneral.chill v 1 e = Min.min v e ∧ (Lex.CriminalGeneral.lawfulValue v 1 e = 0 ↔ v ≤ e)

def E05_6_c3 : Prop :=
  ∀ (X : Type) (u : X → ℝ) (e : ℝ) (x : X), (∀ (y : X), u y - e ≤ u x - e) ↔ ∀ (y : X), u y ≤ u x

def E05_6_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (l l' : C.Law),
    C.act l = C.act l' →
      (∀ (s : C.State) (b : W.Being), L.burden l s b = L.burden l' s b) →
        (∀ (s : C.State) (b : W.Being), L.receipt l' s b ≤ L.receipt l s b) →
          (∃ s b, L.receipt l' s b < L.receipt l s b) → C.Superior l l'

def E05_6 : Prop :=
  E05_6_c1 ∧ E05_6_c2 ∧ E05_6_c3 ∧ E05_6_c4

theorem E05_6_holds : E05_6 := by
  unfold E05_6
  exact ⟨(by unfold E05_6_c1; exact @Lex.CriminalGeneral.strict_fine_efficient), (by unfold E05_6_c2; exact @Lex.CriminalGeneral.strict_chill), (by unfold E05_6_c3; exact @Lex.CriminalGeneral.best_unchanged), (by unfold E05_6_c4; exact @Lex.Contract.Ledger.transfer_superior)⟩

def E05_7_c1 : Prop :=
  ∀ (S Sa : ℝ), (StrictMono (β := ℝ) fun (ψ : ℝ) => Lex.CriminalGeneral.expSanction ψ S Sa) ↔ Sa < S

def E05_7_c2 : Prop :=
  ∀ (S Sa : ℝ),
    (∃ g,
        g Bool.false < g Bool.true ∧
          Lex.Proportionality.net g (fun c => if c = Bool.true then S else Sa) Bool.true <
            Lex.Proportionality.net g (fun c => if c = Bool.true then S else Sa) Bool.false) ↔
      Sa < S

def E05_7_c3 : Prop :=
  ∀ (A : Type) (h L : A → ℝ), Lex.Proportionality.MarginalDeterrence h L ↔ Lex.Proportionality.IncreasingInHarm h L

def E05_7 : Prop :=
  E05_7_c1 ∧ E05_7_c2 ∧ E05_7_c3

theorem E05_7_holds : E05_7 := by
  unfold E05_7
  exact ⟨(by unfold E05_7_c1; exact @Lex.CriminalGeneral.attempt_marginal_iff), (by unfold E05_7_c2; exact @Lex.CriminalGeneral.stop_margin_iff), (by unfold E05_7_c3; exact @Lex.Proportionality.marginalDeterrence_iff)⟩

def E05_8_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lN lD : C.Law) (att : C.State → W.Being), Lex.CriminalGeneral.SameStarts L lN lD att → C.Superior lD lN

def E05_8_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lN lD : C.Law) (att : C.State → W.Being), Lex.CriminalGeneral.SameStarts L lN lD att → lD ∈ C.feasible → ¬C.Justified lN

def E05_8_c3 : Prop :=
  ∀ (p S Sa : ℝ), 0 < p * Sa → ∃ g', -(p * Sa) ≤ g' - p * S ∧ g' - p * S < 0

def E05_8_c4 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal),
    ∃ (C : Lex.Contract (Lex.Worlds.pers 3 kd hna)) (L : C.Ledger) (lN : C.Law) (lD : C.Law) (att :
      C.State → Fin 3),
      Lex.BadMinority C ∧
        (∀ (s : C.State), L.out s (C.act lD s) (att s) = L.out s (C.act lN s) (att s)) ∧
          (∀ (s : C.State), L.receipt lN s (att s) ≤ L.receipt lD s (att s)) ∧
            (∃ (s : C.State) (b : Fin 3), b ≠ att s ∧ C.welfare lD s b < C.welfare lN s b) ∧
              C.Justified lN ∧ ¬C.Justified lD

def E05_8_c5 : Prop :=
  ∀ (x pSa : ℝ), 0 ≤ pSa → Max.max x (-pSa) ≤ Max.max x 0

def E05_8 : Prop :=
  E05_8_c1 ∧ E05_8_c2 ∧ E05_8_c3 ∧ E05_8_c4 ∧ E05_8_c5

theorem E05_8_holds : E05_8 := by
  unfold E05_8
  exact ⟨(by unfold E05_8_c1; exact @Lex.CriminalGeneral.SameStarts.superior), (by unfold E05_8_c2; exact @Lex.CriminalGeneral.SameStarts.noDefence_not_justified), (by unfold E05_8_c3; exact @Lex.CriminalGeneral.defence_some_desist), (by unfold E05_8_c4; exact @Lex.CriminalGeneral.sameStarts_needed), (by unfold E05_8_c5; exact @Lex.CriminalGeneral.defence_raises_start)⟩

def E05_9_c1 : Prop :=
  ∀ (u u' S : ℝ), 0 ≤ S → u' ≤ u → u < 1 → u' * S / (1 - u') ≤ u * S / (1 - u)

def E05_9_c2 : Prop :=
  ∀ (u h S : ℝ), u < 1 → (0 < (1 - u) * h - u * S ↔ u * S / (1 - u) < h)

def E05_9_c3 : Prop :=
  ∀ (u u' S : ℝ), 0 ≤ S → u ≤ u' → u' < 1 → u * S / (1 - u) ≤ u' * S / (1 - u')

def E05_9 : Prop :=
  E05_9_c1 ∧ E05_9_c2 ∧ E05_9_c3

theorem E05_9_holds : E05_9 := by
  unfold E05_9
  exact ⟨(by unfold E05_9_c1; exact @Lex.CriminalGeneral.conspiracy_threshold_le), (by unfold E05_9_c2; exact @Lex.CriminalGeneral.preparation_pays_iff), (by unfold E05_9_c3; exact @Lex.CriminalGeneral.preparation_threshold_mono)⟩

def E05_10_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lS lA : C.Law), lS ∈ C.feasible → C.act lS = C.act lA → (∀ (s : C.State) (b : W.Being), L.burden lS s b ≤ L.burden lA s b) → (∀ (s : C.State) (b : W.Being), L.receipt lA s b ≤ L.receipt lS s b) → (∃ s b, L.burden lS s b < L.burden lA s b) → ¬C.Justified lA

def E05_10_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (member : W.Being → Prop) (b : W.Being), W.actor b → member b → ∃ s, member b ∧ ¬C.bad s b

def E05_10_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lS lA : C.Law), lS ∈ C.feasible → C.act lS = C.act lA → (∀ (s : C.State) (b : W.Being), L.burden lS s b ≤ L.burden lA s b) → (∀ (s : C.State) (b : W.Being), L.receipt lA s b ≤ L.receipt lS s b) → (∃ s b, L.burden lS s b < L.burden lA s b) → ¬C.Justified lA

def E05_10 : Prop :=
  E05_10_c1 ∧ E05_10_c2 ∧ E05_10_c3

theorem E05_10_holds : E05_10 := by
  unfold E05_10
  exact ⟨(by unfold E05_10_c1; exact @Lex.CriminalGeneral.association_not_justified), (by unfold E05_10_c2; exact @Lex.CriminalGeneral.member_good_somewhere), (by unfold E05_10_c3; exact @Lex.SpecialPart.membership_not_offence)⟩

def E05_11_c1 : Prop :=
  ∀ (eh L : Lex.CriminalGeneral.Role → ℝ), eh Lex.CriminalGeneral.Role.none < eh Lex.CriminalGeneral.Role.aider → eh Lex.CriminalGeneral.Role.aider < eh Lex.CriminalGeneral.Role.principal → (Lex.Proportionality.MarginalDeterrence eh L ↔ L Lex.CriminalGeneral.Role.none < L Lex.CriminalGeneral.Role.aider ∧ L Lex.CriminalGeneral.Role.aider < L Lex.CriminalGeneral.Role.principal)

def E05_11_c2 : Prop :=
  ∀ (ι : Type) (I : Finset ι) (g θ : ι → ℝ) (p S : ℝ),
    ∑ i ∈ I, θ i = 1 → (∀ i ∈ I, g i ≤ p * (θ i * S)) → ∑ i ∈ I, g i ≤ p * S

def E05_11_c3 : Prop :=
  ∀ (ι : Type) (g : ι → ℝ) (p : ℝ), 0 < p → ∀ (i : ι), g i ≤ p * (g i / p)

def E05_11 : Prop :=
  E05_11_c1 ∧ E05_11_c2 ∧ E05_11_c3

theorem E05_11_holds : E05_11 := by
  unfold E05_11
  exact ⟨(by unfold E05_11_c1; exact @Lex.CriminalGeneral.aider_grading_iff), (by unfold E05_11_c2; exact @Lex.CriminalGeneral.shared_needs_total), (by unfold E05_11_c3; exact @Lex.CriminalGeneral.own_sanction_deters)⟩

def E05_12_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lL lM : C.Law), lM ∈ C.feasible → ∀ (lo hi : ℝ), C.Banded lL lM lo hi → lo < hi → (∀ᶠ (T : ℕ) in Filter.atTop, C.netGain lL lM T < 0) → ¬C.Justified lL

def E05_12_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (l lX : C.Law), l ∈ C.feasible → C.act l = C.act lX → (∀ (s : C.State) (b : W.Being), L.burden l s b ≤ L.burden lX s b) → (∀ (s : C.State) (b : W.Being), L.receipt lX s b ≤ L.receipt l s b) → (∃ s b, L.burden l s b < L.burden lX s b) → ¬C.Justified lX

def E05_12_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lL lM : C.Law), lM ∈ C.feasible → ∀ (lo hi : ℝ), C.Banded lL lM lo hi → lo < hi → (∀ᶠ (T : ℕ) in Filter.atTop, C.netGain lL lM T < 0) → ¬C.Justified lL

def E05_12_c4 : Prop :=
  ∀ (δ v u D : ℝ), δ ≤ 1 → 0 ≤ v → 0 ≤ u * D → δ * v - u * D ≤ v

def E05_12_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lL lM : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ), C.Exception lL lM o G A hon → ∀ (lo hi : ℝ), C.Banded lL lM lo hi → lo < hi → ∀ (v : ℝ), (∀ (s : C.State), ¬C.bad s o → hon s ≤ v) → 0 ≤ v → 0 < A → v / (v + A) < C.pBad o / C.mass → C.Superior lM lL

def E05_12_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lL lM : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ), C.Exception lL lM o G A hon → lM ∈ C.feasible → ∀ (lo hi : ℝ), C.Banded lL lM lo hi → lo < hi → ∀ (v : ℝ), (∀ (s : C.State), ¬C.bad s o → hon s ≤ v) → 0 ≤ v → 0 < A → v / (v + A) < C.pBad o / C.mass → ¬C.Justified lL

def E05_12_c7 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal),
    ∃ (C : Lex.Contract (Lex.Worlds.pers 3 kd hna)) (lL : C.Law) (lM : C.Law),
      Lex.BadMinority C ∧ C.Superior lL lM ∧ ¬C.Justified lM ∧ C.Justified lL

def E05_12 : Prop :=
  E05_12_c1 ∧ E05_12_c2 ∧ E05_12_c3 ∧ E05_12_c4 ∧ E05_12_c5 ∧ E05_12_c6 ∧ E05_12_c7

theorem E05_12_holds : E05_12 := by
  unfold E05_12
  exact ⟨(by unfold E05_12_c1; exact @Lex.Defences.lethal_for_property_rejected), (by unfold E05_12_c2; exact @Lex.Defences.idle_burden_not_justified), (by unfold E05_12_c3; exact @Lex.Policing.robot_lethal_self_protection_rejected), (by unfold E05_12_c4; exact @Lex.ForceDefence.honest_le_goods), (by unfold E05_12_c5; exact @Lex.ForceDefence.lethal_property_rule_superior), (by unfold E05_12_c6; exact @Lex.ForceDefence.lethal_property_not_justified), (by unfold E05_12_c7; exact @Lex.ForceDefence.Models.deterred_lethal_model)⟩

def E05_13_c1 : Prop :=
  ∀ (d h μ : ℝ), 0 ≤ d → 0 < h → 0 ≤ μ → μ < Lex.Defences.handBelief d h → Lex.Defences.Defends 0 μ h ∧ μ * h < (1 - μ) * d

def E05_13_c2 : Prop :=
  ∀ (d h μ : ℝ), 0 ≤ d → 0 < h → 0 ≤ μ → (Lex.Defences.Defends (Lex.Defences.reasonableLiab d h μ) μ h ↔ Lex.Defences.handBelief d h ≤ μ)

def E05_13_c3 : Prop :=
  ∀ (d h g : ℝ), 0 ≤ d → 0 < h → 0 < g → Lex.Defences.reasonableLiab d h 1 = 0 ∧ 0 < g - Lex.Defences.reasonableLiab d h 1

def E05_13_c4 : Prop :=
  ∀ (d h μ : ℝ), 0 ≤ d → 0 < h → ((1 - μ) * d ≤ μ * h ↔ Lex.Defences.handBelief d h ≤ μ)

def E05_13 : Prop :=
  E05_13_c1 ∧ E05_13_c2 ∧ E05_13_c3 ∧ E05_13_c4

theorem E05_13_holds : E05_13 := by
  unfold E05_13
  exact ⟨(by unfold E05_13_c1; exact @Lex.Defences.honest_overdefends), (by unfold E05_13_c2; exact @Lex.Defences.reasonable_defends_iff), (by unfold E05_13_c3; exact @Lex.Defences.subjective_claim_undeters), (by unfold E05_13_c4; exact @Lex.Defences.warranted_iff)⟩

def E05_14_c1 : Prop :=
  ∀ (n P Q A D d L : ℝ), 0 < d → 0 < L → L + d < D → 0 ≤ Q → P ≤ n → ((∀ (φ : ℝ → ℝ), Lex.Chooser φ → Lex.KillingRegime.rv n Q A D d L φ ≤ Lex.KillingRegime.bv n P D φ) ↔ (P - Q) * D ≤ P * d + A * L ∧ (P - Q) * (D - L) ≤ P * d)

def E05_14_c2 : Prop :=
  ∀ (M : Lex.KillingRegime.KR), 0 < M.d → M.BanRegion → ∀ (I : Lex.Institutions (Lex.Suffering.contract M.spec)) (t : ℝ), Eq (α := Set (Lex.Suffering.contract M.spec).Law) {l | (Lex.Suffering.contract M.spec).Justified l} {Bool.false} ∧ (Lex.Suffering.contract M.spec).Cascade I t = {Bool.false} ∧ Lex.Step1Veiled.CascadeV (Lex.Suffering.contract M.spec) (Lex.StepOrder.instOf M.spec) t = {Bool.false}

def E05_14_c3 : Prop :=
  ∀ (M : Lex.KillingRegime.KR), 0 < M.d → ¬(Lex.Suffering.contract M.spec).Superior Bool.true Bool.false

def E05_14_c4 : Prop :=
  ∀ (M : Lex.KillingRegime.KR), 0 < M.d → ¬M.BanRegion → ∀ (t : ℝ), t ≤ 0 → t ≤ M.g - (M.D + M.d) → ↑M.S < HAdd.hAdd (α := ℝ) ↑M.U ↑M.X + ↑M.A + ↑M.R → (∀ (l : (Lex.Suffering.contract M.spec).Law), (Lex.Suffering.contract M.spec).Justified l) ∧ (∀ (l : (Lex.Suffering.contract M.spec).Law), Lex.Step1Veiled.VeiledProtects (Lex.Suffering.contract M.spec) l) ∧ Lex.Step1Veiled.step6 (Lex.Suffering.contract M.spec) Finset.univ (Lex.Step1Veiled.CascadeV (Lex.Suffering.contract M.spec) (Lex.StepOrder.instOf M.spec) t) = {Bool.false}

def E05_14_c5 : Prop :=
  ∀ (M : Lex.KillingRegime.KR), 0 < M.d → ∀ (t : ℝ), t ≤ 0 → t ≤ M.g - (M.D + M.d) → ↑M.S < HAdd.hAdd (α := ℝ) ↑M.U ↑M.X + ↑M.A + ↑M.R → ¬(Lex.Suffering.contract M.spec).Superior Bool.true Bool.false ∧ Lex.Step1Veiled.step6 (Lex.Suffering.contract M.spec) Finset.univ (Lex.Step1Veiled.CascadeV (Lex.Suffering.contract M.spec) (Lex.StepOrder.instOf M.spec) t) = {Bool.false}

def E05_14_c6 : Prop :=
  ∀ (M : Lex.KillingRegime.KR) (Xv Xa : ℕ), M.X = Xv + Xa → ∀ (𝓛 : Set Lex.Unverifiable.Licence), Lex.Unverifiable.PremiseSEC 𝓛 → Lex.Unverifiable.slLicence M ↑Xv ↑Xa ∈ 𝓛 → 0 < M.d → M.BanRegion

def E05_14_c7 : Prop :=
  ∀ (M : Lex.KillingRegime.KR), 0 < M.d → M.S ≤ M.X → M.BanRegion

def E05_14_c8 : Prop :=
  ∀ (n P Q A D d L : ℝ), 0 ≤ d → 0 ≤ L → L + d < D → 0 ≤ A → Q + A ≤ n → P ≤ Q → ∀ (φ : ℝ → ℝ), Lex.Chooser φ → Lex.KillingRegime.rvS n Q A D d L φ ≤ Lex.KillingRegime.bv n P D φ

def E05_14_c9 : Prop :=
  ∀ (W : Lex.OneOffKilling.Pop) (p : Lex.OneOffKilling.Perm), p.yield ≤ 0 → W.Fits p → ∀ (φ : ℝ → ℝ), Lex.Chooser φ → Lex.OneOffKilling.lv W.n (W.Q p) W.D (W.d p) φ ≤ Lex.OneOffKilling.lv W.n (W.P p) W.D 0 φ

def E05_14_c10 : Prop :=
  ∀ (M : Lex.KillingRegime.KR), 0 < M.d → M.S ≤ M.X → ∀ (I : Lex.Institutions (Lex.Suffering.contract M.spec)) (t : ℝ), Eq (α := Set (Lex.Suffering.contract M.spec).Law) {l | (Lex.Suffering.contract M.spec).Justified l} {Bool.false} ∧ (Lex.Suffering.contract M.spec).Cascade I t = {Bool.false} ∧ Lex.Step1Veiled.CascadeV (Lex.Suffering.contract M.spec) (Lex.StepOrder.instOf M.spec) t = {Bool.false}

def E05_14_c11 : Prop :=
  ∀ (n P Q D d : ℝ), 0 < d → 0 < Q → d ≤ D → ¬Lex.OneOffKilling.LSup (Lex.OneOffKilling.lv n Q D d) (Lex.OneOffKilling.lv n P D 0)

def E05_14_c12 : Prop :=
  ∀ (W : Lex.OneOffKilling.Pop) (p : Lex.OneOffKilling.Perm), W.a = 0 → (Lex.OneOffKilling.lv W.n (W.P p) W.D 0 id < Lex.OneOffKilling.lv W.n (W.Q p) W.D (W.d p) id ↔ (1 + p.b) * (W.D + W.δ) / (p.k * W.D + W.δ) < p.t * p.s)

def E05_14_c13 : Prop :=
  ∀ (e : Lex.OneOffKilling.Exc) (n N δ D : ℝ), 0 < N → 0 < n → 0 ≤ δ → 0 ≤ D → e.t * e.rT * (e.s * e.k - 1) ≤ (1 - e.t + e.b) * e.rF → N * e.permD ≤ n → ∀ (φ : ℝ → ℝ), Lex.Chooser φ → Lex.OneOffKilling.lv n (N * e.permD) D (δ * (N * e.wrongful / n)) φ ≤ Lex.OneOffKilling.lv n (N * e.excD) D (δ * (N * e.wE / n)) φ

def E05_14_c14 : Prop :=
  ∀ (W : Lex.OneOffKilling.Pop) (p : Lex.OneOffKilling.Perm), 0 < W.δ → W.Fits p → (Lex.OneOffKilling.LSup (Lex.OneOffKilling.lv W.n (W.Q p) W.D (W.d p)) (Lex.OneOffKilling.lv W.n (W.P p) W.D 0) ↔ (p.t * p.s = 1 ∧ p.b = 0) ∧ W.a < W.N * p.yield)

def E05_14_c15 : Prop :=
  ∀ (D g : ℝ) (hD : 1 < D) (hg : 0 ≤ g) (I : Lex.Institutions (W := Lex.Suffering.world (B := Fin (Lex.KillingRegime.trolleyKR D g hD hg).U ⊕ Fin (Lex.KillingRegime.trolleyKR D g hD hg).S ⊕ Fin (Lex.KillingRegime.trolleyKR D g hD hg).X ⊕ Fin (Lex.KillingRegime.trolleyKR D g hD hg).A ⊕ Fin (Lex.KillingRegime.trolleyKR D g hD hg).R) (Lex.Suffering.Spec.kind (Lex.KillingRegime.trolleyKR D g hD hg).spec)) (Lex.Suffering.contract (Lex.KillingRegime.trolleyKR D g hD hg).spec)) (t : ℝ), Lex.Contract.Superior (W := Lex.Suffering.world (B := Fin (Lex.KillingRegime.trolleyKR D g hD hg).U ⊕ Fin (Lex.KillingRegime.trolleyKR D g hD hg).S ⊕ Fin (Lex.KillingRegime.trolleyKR D g hD hg).X ⊕ Fin (Lex.KillingRegime.trolleyKR D g hD hg).A ⊕ Fin (Lex.KillingRegime.trolleyKR D g hD hg).R) (Lex.Suffering.Spec.kind (Lex.KillingRegime.trolleyKR D g hD hg).spec)) (Lex.Suffering.contract (Lex.KillingRegime.trolleyKR D g hD hg).spec) Bool.true Bool.false ∧ Eq (α := Set (Lex.Contract.Law (W := Lex.Suffering.world (B := Fin (Lex.KillingRegime.trolleyKR D g hD hg).U ⊕ Fin (Lex.KillingRegime.trolleyKR D g hD hg).S ⊕ Fin (Lex.KillingRegime.trolleyKR D g hD hg).X ⊕ Fin (Lex.KillingRegime.trolleyKR D g hD hg).A ⊕ Fin (Lex.KillingRegime.trolleyKR D g hD hg).R) (Lex.Suffering.Spec.kind (Lex.KillingRegime.trolleyKR D g hD hg).spec)) (Lex.Suffering.contract (Lex.KillingRegime.trolleyKR D g hD hg).spec))) {l | Lex.Contract.Justified (Lex.Suffering.contract (Lex.KillingRegime.trolleyKR D g hD hg).spec) l} {Bool.true} ∧ Lex.Contract.Cascade (Lex.Suffering.contract (Lex.KillingRegime.trolleyKR D g hD hg).spec) I t = {Bool.true} ∧ Eq (α := Set (Lex.Contract.Law (W := Lex.Suffering.world (B := Fin (Lex.KillingRegime.trolleyKR D g hD hg).U ⊕ Fin (Lex.KillingRegime.trolleyKR D g hD hg).S ⊕ Fin (Lex.KillingRegime.trolleyKR D g hD hg).X ⊕ Fin (Lex.KillingRegime.trolleyKR D g hD hg).A ⊕ Fin (Lex.KillingRegime.trolleyKR D g hD hg).R) (Lex.Suffering.Spec.kind (Lex.KillingRegime.trolleyKR D g hD hg).spec)) (Lex.Suffering.contract (Lex.KillingRegime.trolleyKR D g hD hg).spec))) (Lex.Step1Veiled.CascadeV (Lex.Suffering.contract (Lex.KillingRegime.trolleyKR D g hD hg).spec) (Lex.StepOrder.instOf (Lex.KillingRegime.trolleyKR D g hD hg).spec) t) {Bool.true}

def E05_14_c16 : Prop :=
  ∀ (e : Lex.OneOffKilling.Exc) (n N δ D : ℝ), 0 < N → 0 < D → e.t = 1 → e.s = 1 → e.b = 0 → N * e.excD ≤ n → (∀ (φ : ℝ → ℝ), Lex.Chooser φ → Lex.OneOffKilling.lv n (N * e.excD) D (δ * (N * e.wE / n)) φ ≤ Lex.OneOffKilling.lv n (N * e.permD) D (δ * (N * e.wrongful / n)) φ) ∧ (0 < e.rT → Lex.OneOffKilling.lv n (N * e.excD) D (δ * (N * e.wE / n)) id < Lex.OneOffKilling.lv n (N * e.permD) D (δ * (N * e.wrongful / n)) id)

def E05_14_c17 : Prop :=
  ∀ (Ω : Type) (X : Type) (inst : Fintype Ω) (𝒦 : Set (Lex.Unverifiable.Class Ω X)), Lex.Unverifiable.PremiseNV 𝒦 → ∀ (K : Lex.Unverifiable.Class Ω X), K ∈ 𝒦 → K.Grave → K.T.InScope → ∀ (C : X → Prop), 0 < K.T.wt C → 0 < K.k → 0 < K.D → 0 ≤ K.b → ∀ (n N d : ℝ), 0 < N → 0 ≤ d → N * (1 + K.b) + N * (K.T.eff C * (1 - 1) * K.k) ≤ n → ∀ (φ : ℝ → ℝ), Lex.Chooser φ → Lex.Unverifiable.glv n (N * (1 + K.b)) (N * (K.T.eff C * (1 - 1) * K.k)) K.h K.D d φ ≤ Lex.KillingRegime.bv n (N * (K.T.eff C * K.k)) K.D φ

def E05_14_c18 : Prop :=
  ∀ (p : Lex.OneOffKilling.Perm) (D : ℝ), 0 < D → p.t * p.s ≤ (1 + p.b) * D / (p.k * D) → p.t * p.s ≤ (1 + p.b) / p.k ∧ p.yield ≤ 0

def E05_14_c19 : Prop :=
  ∀ (W : Lex.OneOffKilling.Pop) (p : Lex.OneOffKilling.Perm) (D : ℝ), 0 < D → p.t * p.s ≤ (1 + p.b) * D / (p.k * D) → W.Fits p → ∀ (φ : ℝ → ℝ), Lex.Chooser φ → Lex.OneOffKilling.lv W.n (W.Q p) W.D (W.d p) φ ≤ Lex.OneOffKilling.lv W.n (W.P p) W.D 0 φ

def E05_14_c20 : Prop :=
  ∀ (Ω : Type) (X : Type) (inst : Fintype Ω) (K : Lex.Unverifiable.Class Ω X), K.T.Verifiable → K.breakEven < 1 → ¬K.NV

def E05_14_c21 : Prop :=
  ∀ (n V U P h D : ℝ), 0 ≤ h → h < D → U < P → P * D < V * h + U * D → Lex.KillingRegime.bv n P D id > Lex.Unverifiable.glv n V U h D 0 id ∧ (Lex.KillingRegime.bv n P D fun z => Min.min z (-h)) < Lex.Unverifiable.glv n V U h D 0 fun z => Min.min z (-h)

def E05_14_c22 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ), C.Exception lS lR o G A hon → ∀ (lo hi : ℝ), C.Banded lS lR lo hi → lo < hi → ∀ (q e k S D : ℝ), C.honestTotal o hon ≤ (C.mass - C.pBad o) * Lex.PersonalRights.useGain q e (k * S) D → 0 ≤ Lex.PersonalRights.useGain q e (k * S) D → 0 < A → Lex.PersonalRights.tortureBound q e (k * S) D A < C.pBad o / C.mass → C.Superior lR lS

def E05_14_c23 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ), C.Exception lS lR o G A hon → ∀ (lo hi : ℝ), C.Banded lS lR lo hi → lo < hi → ∀ (q e k S D : ℝ), C.honestTotal o hon ≤ (C.mass - C.pBad o) * Lex.PersonalRights.useGain q e (k * S) D → 0 ≤ q → (1 - e) * (k * S) ≤ D → 0 < A → C.Superior lR lS

def E05_14_c24 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lB lP : C.Law) (M : Lex.RankedRules.DeathToll C lB lP), Lex.RankedRules.Verdict C lB lP

def E05_14_c25 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lP lK : C.Law), lK ∈ C.feasible → (∀ (s : C.State) (b : W.Being), C.welfare lP s b ≤ C.welfare lK s b) → (∃ s b, C.welfare lP s b < C.welfare lK s b) → C.Superior lK lP ∧ ¬C.Justified lP

def E05_14_c26 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lP lK : C.Law) (inn sav : C.State → W.Being),
    C.PairShift lP lK inn sav → lK ∈ C.feasible → C.Superior lK lP ∧ ¬C.Justified lP

def E05_14 : Prop :=
  E05_14_c1 ∧ E05_14_c2 ∧ E05_14_c3 ∧ E05_14_c4 ∧ E05_14_c5 ∧ E05_14_c6 ∧ E05_14_c7 ∧ E05_14_c8 ∧ E05_14_c9 ∧ E05_14_c10 ∧ E05_14_c11 ∧ E05_14_c12 ∧ E05_14_c13 ∧ E05_14_c14 ∧ E05_14_c15 ∧ E05_14_c16 ∧ E05_14_c17 ∧ E05_14_c18 ∧ E05_14_c19 ∧ E05_14_c20 ∧ E05_14_c21 ∧ E05_14_c22 ∧ E05_14_c23 ∧ E05_14_c24 ∧ E05_14_c25 ∧ E05_14_c26

theorem E05_14_holds : E05_14 := by
  unfold E05_14
  exact ⟨(by unfold E05_14_c1; exact @Lex.KillingRegime.ban_all_iff), (by unfold E05_14_c2; exact @Lex.KillingRegime.KR.ban_region), (by unfold E05_14_c3; exact @Lex.KillingRegime.KR.regime_not_superior), (by unfold E05_14_c4; exact @Lex.KillingRegime.KR.split_region), (by unfold E05_14_c5; exact @Lex.KillingRegime.regime_verdict), (by unfold E05_14_c6; exact @Lex.Unverifiable.sl_ban_of_sec), (by unfold E05_14_c7; exact @Lex.KillingRegime.KR.ban_of_no_net_saving), (by unfold E05_14_c8; exact @Lex.KillingRegime.ban_of_net_nonpos_survivors), (by unfold E05_14_c9; exact @Lex.OneOffKilling.Pop.ban_of_yield_nonpos), (by unfold E05_14_c10; exact @Lex.OneOffKilling.nosaving_contract), (by unfold E05_14_c11; exact @Lex.OneOffKilling.not_sup_of_dread), (by unfold E05_14_c12; exact @Lex.OneOffKilling.Pop.step6_iff), (by unfold E05_14_c13; exact @Lex.OneOffKilling.Exc.excuse_weak), (by unfold E05_14_c14; exact @Lex.OneOffKilling.Pop.perm_superior_iff), (by unfold E05_14_c15; exact @Lex.OneOffKilling.certain_contract), (by unfold E05_14_c16; exact @Lex.OneOffKilling.Exc.perm_over_excuse_certain), (by unfold E05_14_c17; exact @Lex.Unverifiable.class_ban), (by unfold E05_14_c18; exact @Lex.Unverifiable.fb_of_nv), (by unfold E05_14_c19; exact @Lex.Unverifiable.footbridge_ban_of_nv), (by unfold E05_14_c20; exact @Lex.Unverifiable.Class.nv_fails_of_verifiable), (by unfold E05_14_c21; exact @Lex.Unverifiable.nongrave_split), (by unfold E05_14_c22; exact @Lex.Defences.sacrifice_rule_superior), (by unfold E05_14_c23; exact @Lex.Defences.sacrifice_rule_superior_unreliable), (by unfold E05_14_c24; exact @Lex.RankedRules.DeathToll.ban_verdict), (by unfold E05_14_c25; exact @Lex.Defences.doomed_anyway), (by unfold E05_14_c26; exact @Lex.Defences.lives_for_lives)⟩

def E05_15_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (z : W.Liberty), ¬C.free l b z → lift l b z ∈ C.feasible → Lex.Lineages.ProtectsNoOne C compt l (lift l b z) b → ¬C.WeighedFreedomStrict compt lift l ∧ ¬C.ExAnteFreedomStrict compt lift l

def E05_15_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (I : Lex.Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (l : C.Law) (b : W.Being) (z : W.Liberty),
    ¬C.free l b z →
      I.lift l b z ∈ C.feasible →
        Lex.Lineages.ProtectsNoOne C I.competent l (I.lift l b z) b →
          (C.PaternalismRules I.toLiberties bySurrender irreversible ∩ C.feasible).Nonempty →
            l ∉ C.Order I t bySurrender irreversible

def E05_15_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (I : Lex.Institutions C) (t : ℝ) (permits : C.Law → Prop) (l : C.Law) (b : W.Being) (z : W.Liberty), ¬C.free l b z → I.lift l b z ∈ C.feasible → Lex.Lineages.ProtectsNoOne C I.competent l (I.lift l b z) b → (∃ l' ∈ C.stepSuffering {l | C.JustifiedRules (C.TRules permits) l}, C.WeighedFreedomStrict I.competent I.lift l') → l ∉ C.OrderL I t (C.TRules permits)

def E05_15_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (I : Lex.Institutions C) (t : ℝ), (∃ l' ∈ C.cascadeSuffering, C.WeighedFreedomStrict I.competent I.lift l') → ∀ (l : C.Law) (b : W.Being) (x : W.Liberty), ¬C.free l b x → I.lift l b x ∈ C.feasible → Lex.Lineages.ProtectsNoOne C I.competent l (I.lift l b x) b → l ∉ C.Cascade I t

def E05_15_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) (s : C.State), ¬compt s b → C.judged compt l l' b s b = C.welfare l' s b

def E05_15_c6 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal),
    ∃ (C : Lex.Contract (Lex.Worlds.pers 3 kd hna)) (L : Lex.Liberties C) (lB : C.Law) (b : Fin 3) (x : Unit),
      Lex.BadMinority C ∧
        ¬C.free lB b x ∧
          ¬Lex.Lineages.ProtectsNoOne C L.competent lB (L.lift lB b x) b ∧
            lB ∈
              C.PaternalismRules L
                (fun (x : C.Law) (x_1 : (Lex.Worlds.pers 3 kd hna).Being)
                    (x_2 : (Lex.Worlds.pers 3 kd hna).Liberty) =>
                  False)
                fun (x : C.Law) (x_1 : (Lex.Worlds.pers 3 kd hna).Being)
                  (x_2 : (Lex.Worlds.pers 3 kd hna).Liberty) =>
                False

def E05_15 : Prop :=
  E05_15_c1 ∧ E05_15_c2 ∧ E05_15_c3 ∧ E05_15_c4 ∧ E05_15_c5 ∧ E05_15_c6

theorem E05_15_holds : E05_15 := by
  unfold E05_15
  exact ⟨(by unfold E05_15_c1; exact @Lex.Lineages.ban_fails), (by unfold E05_15_c2; exact @Lex.Lineages.ban_not_in_order), (by unfold E05_15_c3; exact @Lex.Lineages.ban_not_in_orderL), (by unfold E05_15_c4; exact @Lex.Defences.consent_ban_not_in_cascade), (by unfold E05_15_c5; exact @Lex.Defences.judged_self_of_not_competent), (by unfold E05_15_c6; exact @Lex.Defences.Models.no_soft_measures)⟩

def E05_16_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (x : W.Liberty), ¬C.free l b x → lift l b x ∈ C.feasible → Lex.Lineages.ProtectsNoOne C compt l (lift l b x) b → ¬C.WeighedFreedomStrict compt lift l ∧ ¬C.ExAnteFreedomStrict compt lift l

def E05_16_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lB lR : C.Law), lR ∈ C.feasible → ∀ (s : C.State) (b : W.Being), C.suffering lR s b < C.suffering lB s b → ¬C.consents lB s b → C.expWelfare lB b < C.expWelfare lR b → (∀ (b' : W.Being), C.expSuffering lR b' < C.expSuffering lB b) → ¬C.ProtectsExAnte lB

def E05_16_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (I : Lex.Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (l : C.Law) (b : W.Being) (z : W.Liberty),
    ¬C.free l b z →
      I.lift l b z ∈ C.feasible →
        Lex.Lineages.ProtectsNoOne C I.competent l (I.lift l b z) b →
          (C.PaternalismRules I.toLiberties bySurrender irreversible ∩ C.feasible).Nonempty →
            l ∉ C.Order I t bySurrender irreversible

def E05_16_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (I : Lex.Institutions C) (t : ℝ) (permits : C.Law → Prop) (l : C.Law) (b : W.Being) (z : W.Liberty), ¬C.free l b z → I.lift l b z ∈ C.feasible → Lex.Lineages.ProtectsNoOne C I.competent l (I.lift l b z) b → (∃ l' ∈ C.stepSuffering {l | C.JustifiedRules (C.TRules permits) l}, C.WeighedFreedomStrict I.competent I.lift l') → l ∉ C.OrderL I t (C.TRules permits)

def E05_16_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (D : Lex.Disapproval C) (l : C.Law) (b : W.Being) (x : W.Liberty), (∀ (s : C.State), compt s b) → ¬C.free l b x → lift l b x ∈ C.feasible → D.Only l (lift l b x) b → Lex.Criminal.OfUse C lift l b x → ¬C.WeighedFreedomStrict compt lift l

def E05_16_c6 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal),
    ∃ (C : Lex.Contract (Lex.Worlds.pers 3 kd hna)) (I : Lex.Institutions C) (lB : C.Law) (lR : C.Law) (b : Fin 3)
      (x : Unit),
      Lex.BadMinority C ∧
        ¬C.free lB b x ∧
          I.lift lB b x = lR ∧
            C.Justified lB ∧
              ¬C.Justified lR ∧
                Lex.Lineages.ProtectsNoOne C I.competent lB lR b ∧
                  (lB ∉
                      C.PaternalismRules I.toLiberties
                        (fun (x : C.Law) (x_1 : (Lex.Worlds.pers 3 kd hna).Being)
                            (x_2 : (Lex.Worlds.pers 3 kd hna).Liberty) =>
                          False)
                        fun (x : C.Law) (x_1 : (Lex.Worlds.pers 3 kd hna).Being)
                          (x_2 : (Lex.Worlds.pers 3 kd hna).Liberty) =>
                        False) ∧
                    ∀ (t : ℝ),
                      (C.Order I t
                          (fun (x : C.Law) (x_1 : (Lex.Worlds.pers 3 kd hna).Being)
                              (x_2 : (Lex.Worlds.pers 3 kd hna).Liberty) =>
                            False)
                          fun (x : C.Law) (x_1 : (Lex.Worlds.pers 3 kd hna).Being)
                            (x_2 : (Lex.Worlds.pers 3 kd hna).Liberty) =>
                          False) =
                        {lR}

def E05_16_c7 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal),
    ∃ (C : Lex.Contract (Lex.Worlds.pers 3 kd hna)) (L : Lex.Liberties C) (lB : C.Law) (b : Fin 3) (x : Unit),
      Lex.BadMinority C ∧
        ¬C.free lB b x ∧
          ¬Lex.Lineages.ProtectsNoOne C L.competent lB (L.lift lB b x) b ∧
            lB ∈
              C.PaternalismRules L
                (fun (x : C.Law) (x_1 : (Lex.Worlds.pers 3 kd hna).Being)
                    (x_2 : (Lex.Worlds.pers 3 kd hna).Liberty) =>
                  False)
                fun (x : C.Law) (x_1 : (Lex.Worlds.pers 3 kd hna).Being)
                  (x_2 : (Lex.Worlds.pers 3 kd hna).Liberty) =>
                False

def E05_16 : Prop :=
  E05_16_c1 ∧ E05_16_c2 ∧ E05_16_c3 ∧ E05_16_c4 ∧ E05_16_c5 ∧ E05_16_c6 ∧ E05_16_c7

theorem E05_16_holds : E05_16 := by
  unfold E05_16
  exact ⟨(by unfold E05_16_c1; exact @Lex.Defences.request_ban_fails), (by unfold E05_16_c2; exact @Lex.Defences.request_ban_fails_P5), (by unfold E05_16_c3; exact @Lex.Lineages.ban_not_in_order), (by unfold E05_16_c4; exact @Lex.Lineages.ban_not_in_orderL), (by unfold E05_16_c5; exact @Lex.SpecialPart.onRequest_not_offence), (by unfold E05_16_c6; exact @Lex.Defences.Models.rules_override_veil), (by unfold E05_16_c7; exact @Lex.Defences.Models.no_soft_measures)⟩

def E05_17_c1 : Prop :=
  ∀ (m r : ℝ), 0 < m → 0 < Lex.Policing.abusePay m r 0

def E05_17_c2 : Prop :=
  ∀ (M m r f : ℝ), m ≤ M → M < r * f → Lex.Policing.abusePay m r f < 0

def E05_17_c3 : Prop :=
  ∀ (m r f : ℝ), Lex.Policing.abusePay m r f < 0 ↔ m < r * f

def E05_17_c4 : Prop :=
  ∀ (m r r' f : ℝ), 0 ≤ f → r ≤ r' → Lex.Policing.abusePay m r f < 0 → Lex.Policing.abusePay m r' f < 0

def E05_17_c5 : Prop :=
  ∀ (v c m f κ : ℝ), v * c + m - κ < f → Lex.Evidence.searchPay v c m f κ < 0

def E05_17_c6 : Prop :=
  ∀ (v c m κ : ℝ), Lex.Evidence.searchPay v c m 0 κ = v * c + m - κ

def E05_17_c7 : Prop :=
  ∀ (β θ E : ℝ), 0 < β → 0 < E → ((∀ (V : ℝ), θ * E ≤ β * V ↔ E ≤ V) ↔ θ = β)

def E05_17_c8 : Prop :=
  ∀ (g E V : ℝ), V ≤ 0 → 0 < E → g ≤ E → g - E ≤ 0 ∧ ¬E ≤ V

def E05_17_c9 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (x k r : ℝ), 0 ≤ r → r ≤ 1 → (1 - r) * φ x + r * φ (x - k) ≤ φ (x - r * k)

def E05_17 : Prop :=
  E05_17_c1 ∧ E05_17_c2 ∧ E05_17_c3 ∧ E05_17_c4 ∧ E05_17_c5 ∧ E05_17_c6 ∧ E05_17_c7 ∧ E05_17_c8 ∧ E05_17_c9

theorem E05_17_holds : E05_17 := by
  unfold E05_17
  exact ⟨(by unfold E05_17_c1; exact @Lex.Policing.unborne_undeters), (by unfold E05_17_c2; exact @Lex.Policing.liability_deters_all), (by unfold E05_17_c3; exact @Lex.Policing.abuse_deterred_iff), (by unfold E05_17_c4; exact @Lex.Policing.recording_deters_more), (by unfold E05_17_c5; exact @Lex.Evidence.liability_deters), (by unfold E05_17_c6; exact @Lex.Evidence.office_liability_fails), (by unfold E05_17_c7; exact @Lex.LiabilityPayer.share_aligns_iff), (by unfold E05_17_c8; exact @Lex.LiabilityPayer.intent_no_chill), (by unfold E05_17_c9; exact @Lex.LiabilityPayer.victim_mean_ge)⟩

def E05_18_c1 : Prop :=
  ∀ (g p e S : ℝ), 0 < g - p * (1 - e) * S ↔ p * (1 - e) * S < g

def E05_18_c2 : Prop :=
  ∀ (g p S : ℝ), 0 < g → p * (1 - 1) * S < g

def E05_18_c3 : Prop :=
  ∀ (p e e' S : ℝ), 0 ≤ p → 0 ≤ S → e ≤ e' → p * (1 - e') * S ≤ p * (1 - e) * S

def E05_18_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (B : Lex.Evidence.Burden C), B.PV < B.PN → C.Superior B.onClaimant B.onDefendant

def E05_18_c5 : Prop :=
  ∀ (cP cE : ℝ), 0 < cP → 0 < cE → (1 / 2 < cE / (cE + cP) ↔ cP < cE)

def E05_18 : Prop :=
  E05_18_c1 ∧ E05_18_c2 ∧ E05_18_c3 ∧ E05_18_c4 ∧ E05_18_c5

theorem E05_18_holds : E05_18 := by
  unfold E05_18
  exact ⟨(by unfold E05_18_c1; exact @Lex.Defences.feign_offends_iff), (by unfold E05_18_c2; exact @Lex.Defences.claim_alone_undeters), (by unfold E05_18_c3; exact @Lex.Defences.deterrence_falls_with_feigning), (by unfold E05_18_c4; exact @Lex.Defences.incapacity_burden), (by unfold E05_18_c5; exact @Lex.StandardsBurdens.incapacity_standard_gt_half_iff)⟩

def E05_19_c1 : Prop :=
  ∀ (g p π : ℝ), 0 < g → p * π * 0 < g

def E05_19_c2 : Prop :=
  ∀ (g p π h : ℝ), 0 < p → (p * π * (h / p) < g ↔ π * h < g)

def E05_19 : Prop :=
  E05_19_c1 ∧ E05_19_c2

theorem E05_19_holds : E05_19 := by
  unfold E05_19
  exact ⟨(by unfold E05_19_c1; exact @Lex.Defences.prior_decision_excused_undeters), (by unfold E05_19_c2; exact @Lex.Defences.prior_decision_internalizes)⟩

def E05_20_c1 : Prop :=
  ∀ (T p Smax S : ℝ), 0 ≤ p → S ≤ Smax → p * Smax < T → p * S < T

def E05_20_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (l lX : C.Law), l ∈ C.feasible → C.act l = C.act lX → (∀ (s : C.State) (b : W.Being), L.burden l s b ≤ L.burden lX s b) → (∀ (s : C.State) (b : W.Being), L.receipt lX s b ≤ L.receipt l s b) → (∃ s b, L.burden l s b < L.burden lX s b) → ¬C.Justified lX

def E05_20_c3 : Prop :=
  ∀ (T p S : ℝ), T ≤ p * S → ¬p * S < T

def E05_20 : Prop :=
  E05_20_c1 ∧ E05_20_c2 ∧ E05_20_c3

theorem E05_20_holds : E05_20 := by
  unfold E05_20
  exact ⟨(by unfold E05_20_c1; exact @Lex.Defences.duress_undeterrable), (by unfold E05_20_c2; exact @Lex.Defences.idle_burden_not_justified), (by unfold E05_20_c3; exact @Lex.Defences.minor_threat_deterred)⟩

def E05_21_c1 : Prop :=
  ∀ (g u k p S : ℝ), g - u * (p * S) < (1 - u) * g - k ↔ k < u * (p * S - g)

def E05_21_c2 : Prop :=
  ∀ (g u k : ℝ), 0 < g → 0 ≤ u → 0 < k → (1 - u) * g - k < g

def E05_21_c3 : Prop :=
  ∀ (v q S : ℝ), 0 < v → 0 < q → 0 < S → 0 < Lex.CriminalGeneral.chill v q S

def E05_21 : Prop :=
  E05_21_c1 ∧ E05_21_c2 ∧ E05_21_c3

theorem E05_21_holds : E05_21 := by
  unfold E05_21
  exact ⟨(by unfold E05_21_c1; exact @Lex.Defences.learns_iff), (by unfold E05_21_c2; exact @Lex.Defences.ignorance_excuse_no_learning), (by unfold E05_21_c3; exact @Lex.CriminalGeneral.chill_pos)⟩

def E05_22_c1 : Prop :=
  ∀ (g i x : ℝ), Lex.Policing.Offends g i x ∧ ¬Lex.Policing.Offends g 0 x ↔ x - i < g ∧ g ≤ x

def E05_22_c2 : Prop :=
  ∀ (g i ī x : ℝ), i ≤ ī → Lex.Policing.Offends g i x → Lex.Policing.Offends g ī x

def E05_22_c3 : Prop :=
  ∀ (i ī x : ℝ), ī < i → ∃ g, Lex.Policing.Offends g i x ∧ ¬Lex.Policing.Offends g ī x

def E05_22_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lU lD : C.Law), lD ∈ C.feasible → (∀ (s : C.State) (b : W.Being), C.welfare lU s b ≤ C.welfare lD s b) → (∃ s b, C.welfare lU s b < C.welfare lD s b) → C.Superior lD lU ∧ ¬C.Justified lU

def E05_22 : Prop :=
  E05_22_c1 ∧ E05_22_c2 ∧ E05_22_c3 ∧ E05_22_c4

theorem E05_22_holds : E05_22 := by
  unfold E05_22
  exact ⟨(by unfold E05_22_c1; exact @Lex.Policing.manufactured_iff), (by unfold E05_22_c2; exact @Lex.Policing.ordinary_offer_manufactures_nothing), (by unfold E05_22_c3; exact @Lex.Policing.excess_inducement_manufactures), (by unfold E05_22_c4; exact @Lex.Policing.entrapment_defence_superior)⟩

def E05_23_c1 : Prop :=
  ∀ (P : Lex.Criminal.Becker) (kd : Fin (3 : ℕ) → Lex.Kind) (hna : ∀ (b : Fin (3 : ℕ)), kd b ≠ Lex.Kind.animal),
    P.rep = (0 : ℝ) →
      P.gain ≤ P.wealth →
        ∀ (L : P.San), (Lex.ThreeActors.Crim3.Becker3.contract P kd hna).Justified L → (↑L : ℝ × ℝ).2 = (0 : ℝ)

def E05_23_c2 : Prop :=
  ∀ (P : Lex.Criminal.Becker) (kd : Fin (3 : ℕ) → Lex.Kind) (hna : ∀ (b : Fin (3 : ℕ)), kd b ≠ Lex.Kind.animal),
    P.rep = (0 : ℝ) →
      ∀ (L : P.San),
        (Lex.ThreeActors.Crim3.Becker3.contract P kd hna).Justified L →
          (0 : ℝ) < (↑L : ℝ × ℝ).2 →
            (↑L : ℝ × ℝ).1 = P.wealth ∧ (↑L : ℝ × ℝ).1 + (↑L : ℝ × ℝ).2 = P.gain ∧ P.wealth < P.gain

def E05_23_c3 : Prop :=
  ∀ (P : Lex.Criminal.Becker) (kd : Fin (3 : ℕ) → Lex.Kind) (hna : ∀ (b : Fin (3 : ℕ)), kd b ≠ Lex.Kind.animal),
    P.rep = (0 : ℝ) →
      ∀ (L : P.San),
        (0 : ℝ) < (↑L : ℝ × ℝ).2 →
          (↑L : ℝ × ℝ).1 < P.wealth → ¬(Lex.ThreeActors.Crim3.Becker3.contract P kd hna).Justified L

def E05_23_c4 : Prop :=
  ∀ (P : Lex.Criminal.Becker) (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal),
    P.rep = 0 →
      ∀ (hgw : P.gain < P.wealth),
        2 * P.gain < P.harm →
          ¬(Lex.ThreeActors.Crim3.Becker3.contract P kd hna).Justified
              ⟨(P.gain, 0), ⟨P.gain_nonneg, ⟨LT.lt.le hgw, le_rfl⟩⟩⟩

def E05_23_c5 : Prop :=
  ∀ (P : Lex.Criminal.Becker) (kd : Fin (3 : ℕ) → Lex.Kind) (hna : ∀ (b : Fin (3 : ℕ)), kd b ≠ Lex.Kind.animal),
    P.rep = (0 : ℝ) →
      ∀ (L L' : P.San),
        (↑L : ℝ × ℝ).2 = (0 : ℝ) →
          (↑L' : ℝ × ℝ).2 = (0 : ℝ) →
            P.deters L →
              (↑L : ℝ × ℝ).1 ≤ (↑L' : ℝ × ℝ).1 →
                (2 : ℝ) * (↑L' : ℝ × ℝ).1 ≤ P.harm → (Lex.ThreeActors.Crim3.Becker3.contract P kd hna).Prefers L' L

def E05_23_c6 : Prop :=
  ∀ (kd : Fin (3 : ℕ) → Lex.Kind) (hna : ∀ (b : Fin (3 : ℕ)), kd b ≠ Lex.Kind.animal),
    ∃ (P : Lex.Criminal.Becker),
      Lex.BadMinority (Lex.ThreeActors.Crim3.Becker3.contract P kd hna) ∧
        P.gain ≤ P.wealth ∧
          ∃ (L : P.San), (Lex.ThreeActors.Crim3.Becker3.contract P kd hna).Justified L ∧ (0 : ℝ) < (↑L : ℝ × ℝ).2

def E05_23 : Prop :=
  E05_23_c1 ∧ E05_23_c2 ∧ E05_23_c3 ∧ E05_23_c4 ∧ E05_23_c5 ∧ E05_23_c6

theorem E05_23_holds : E05_23 := by
  unfold E05_23
  exact ⟨(by unfold E05_23_c1; exact @Lex.ThreeActors.Crim3.Becker3.no_prison_of_solvent), (by unfold E05_23_c2; exact @Lex.ThreeActors.Crim3.Becker3.prison_only_judgmentProof), (by unfold E05_23_c3; exact @Lex.ThreeActors.Crim3.Becker3.not_justified_of_fine_room), (by unfold E05_23_c4; exact @Lex.ThreeActors.Crim3.Becker3.least_fine_not_justified), (by unfold E05_23_c5; exact @Lex.ThreeActors.Crim3.Becker3.prefers_larger_fine), (by unfold E05_23_c6; exact @Lex.ThreeActors.Crim3.incapacitation_needed)⟩

def E05_24_c1 : Prop :=
  ∀ (u : ℝ → ℝ), Lex.Chooser u → ∀ (w w' F : ℝ), 0 ≤ F → w ≤ w' → Lex.Sanctions.fineLoss u w' F ≤ Lex.Sanctions.fineLoss u w F

def E05_24_c2 : Prop :=
  ∀ (u : ℝ → ℝ), Lex.Chooser u → ∀ (p g w w' F : ℝ), 0 ≤ p → 0 ≤ F → w ≤ w' → Lex.Sanctions.DetersAt u p g w' F → Lex.Sanctions.DetersAt u p g w F

def E05_24_c3 : Prop :=
  ∀ (u : ℝ → ℝ), Lex.Chooser u → ∀ (k w wmax F : ℝ), 0 ≤ F → w ≤ wmax → k ≤ Lex.Sanctions.fineLoss u wmax F → k ≤ Lex.Sanctions.fineLoss u w F

def E05_24_c4 : Prop :=
  ∀ (u : ℝ → ℝ) (p w w' F : ℝ), 0 < p → Lex.Sanctions.fineLoss u w' F < Lex.Sanctions.fineLoss u w F → ∃ g, Lex.Sanctions.DetersAt u p g w F ∧ ¬Lex.Sanctions.DetersAt u p g w' F

def E05_24_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lD lF : C.Law) (D : Lex.Sanctions.DayFines L lD lF), (∀ (s : C.State) (b : W.Being), L.receipt lD s b = L.receipt lF s b) → (∃ s b, D.conv s b ∧ D.k < D.flat b) → C.Superior lD lF

def E05_24_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lD lF : C.Law) (D : Lex.Sanctions.DayFines L lD lF), (∀ (s : C.State) (b : W.Being), L.receipt lD s b = L.receipt lF s b) → lD ∈ C.feasible → (∃ s b, D.conv s b ∧ D.k < D.flat b) → ¬C.Justified lF

def E05_24 : Prop :=
  E05_24_c1 ∧ E05_24_c2 ∧ E05_24_c3 ∧ E05_24_c4 ∧ E05_24_c5 ∧ E05_24_c6

theorem E05_24_holds : E05_24 := by
  unfold E05_24
  exact ⟨(by unfold E05_24_c1; exact @Lex.Sanctions.fineLoss_anti), (by unfold E05_24_c2; exact @Lex.Sanctions.detersAt_of_richer), (by unfold E05_24_c3; exact @Lex.Sanctions.flat_takes_at_least), (by unfold E05_24_c4; exact @Lex.Sanctions.flat_unequal), (by unfold E05_24_c5; exact @Lex.Sanctions.DayFines.superior), (by unfold E05_24_c6; exact @Lex.Sanctions.DayFines.flat_not_justified)⟩

def E05_25_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (F : Lex.Windfalls C) (lN lK : C.Law) (o v : W.Being) (G : C.State → ℝ), (∀ (s : C.State), 0 ≤ G s) → (∃ s, 0 < G s) → (∀ (s : C.State), F.gets lK s o = F.gets lN s o - G s) → (∀ (s : C.State), F.windfall lK s o = F.windfall lN s o - G s) → (∀ (s : C.State), C.welfare lK s v = C.welfare lN s v + G s) → (∀ (s : C.State) (b : W.Being), b ≠ o → b ≠ v → C.welfare lK s b = C.welfare lN s b) → C.Superior lK lN

def E05_25_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (F : Lex.Windfalls C) (lP lC : C.Law) (o v : W.Being) (x : C.State → ℝ), (∀ (s : C.State), 0 ≤ x s) → (∃ s, 0 < x s) → (∀ (s : C.State), F.gets lC s o = F.gets lP s o) → (∀ (s : C.State), F.windfall lC s o = F.windfall lP s o - x s) → (∀ (s : C.State), C.welfare lC s v = C.welfare lP s v + x s) → (∀ (s : C.State) (b : W.Being), b ≠ o → b ≠ v → C.welfare lC s b = C.welfare lP s b) → C.Superior lC lP

def E05_25_c3 : Prop :=
  ∀ (q L m ε B : ℝ), 0 ≤ ε * B → q * L < m → q * L < m + ε * B

def E05_25_c4 : Prop :=
  ∀ (δ B π : ℝ), (∃ c ≤ B * π, δ < c) ↔ δ < B * π

def E05_25 : Prop :=
  E05_25_c1 ∧ E05_25_c2 ∧ E05_25_c3 ∧ E05_25_c4

theorem E05_25_holds : E05_25 := by
  unfold E05_25
  exact ⟨(by unfold E05_25_c1; exact @Lex.Sanctions.confiscation_superior), (by unfold E05_25_c2; exact @Lex.Sanctions.confiscation_before_prison), (by unfold E05_25_c3; exact @Lex.Sanctions.bounty_adds_incentive), (by unfold E05_25_c4; exact @Lex.Sanctions.private_overenforces_iff)⟩

def E05_26_c1 : Prop :=
  ∀ (h v tH tM τ : ℝ), 0 ≤ v → v ≤ h → 0 ≤ τ → v * tM = h * tH → v * Min.min τ tM ≤ h * Min.min τ tH

def E05_26_c2 : Prop :=
  ∀ (h v tH tM τ : ℝ), 0 < v → v < h → 0 < τ → τ < tM → v * tM = h * tH → v * Min.min τ tM < h * Min.min τ tH

def E05_26_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lM lH : C.Law), C.act lM = C.act lH → (∀ (s : C.State) (b : W.Being), L.receipt lM s b = L.receipt lH s b) → ∀ (h v : ℝ), 0 < v → v < h → ∀ (tH tM : W.Being → ℝ), (∀ (b : W.Being), v * tM b = h * tH b) → ∀ (rel : C.State → W.Being → ℝ), (∀ (s : C.State) (b : W.Being), 0 ≤ rel s b) → (∀ (s : C.State) (b : W.Being), L.burden lM s b = v * Min.min (rel s b) (tM b)) → (∀ (s : C.State) (b : W.Being), L.burden lH s b = h * Min.min (rel s b) (tH b)) → (∃ s b, 0 < rel s b ∧ rel s b < tM b) → C.Superior lM lH

def E05_26_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lH lM : C.Law), lM ∈ C.feasible → ∀ (s : C.State) (b : W.Being), C.suffering lM s b < C.suffering lH s b → ¬C.consents lH s b → C.expWelfare lH b < C.expWelfare lM b → (∀ (b' : W.Being), C.expSuffering lM b' < C.expSuffering lH b) → ¬C.ProtectsExAnte lH

def E05_26_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lM lH : C.Law), (∀ (k : C.Law), k = lM ∨ k = lH) → lM ∈ C.feasible → C.Justified lM → ∀ (A : Finset W.Being), (∀ (s : C.State), ∀ b ∉ A, C.suffering lH s b = C.suffering lM s b) → (∀ (s : C.State) (b : W.Being), C.suffering lM s b ≤ C.suffering lH s b) → ∀ (s₀ : C.State) (x : W.Being), C.suffering lM s₀ x < C.suffering lH s₀ x → ∀ (I : Lex.Institutions C) (t : ℝ), ¬Lex.Step1Veiled.VeiledProtects C lH ∧ Lex.Step1Veiled.VeiledProtects C lM ∧ Lex.Step1Veiled.CascadeV C I t = {lM}

def E05_26_c6 : Prop :=
  ∀ (k n : ℕ) (s d g : ℝ) (hk : 0 < k) (hn : 0 < n) (hd : 0 < d) (hds : d < s) (hg : 0 ≤ g),
    ∀ t ≤ 0,
      t ≤ g - s →
        (↑k * s < ↑n * d →
            Lex.Step1Veiled.step6
                (Lex.Suffering.contract (Lex.HumaneLots.hcV k n s d g hk hn hd (LT.lt.le hds) hg).spec) Finset.univ
                (Lex.Step1Veiled.CascadeV
                  (Lex.Suffering.contract (Lex.HumaneLots.hcV k n s d g hk hn hd (LT.lt.le hds) hg).spec)
                  (Lex.StepOrder.instOf (Lex.HumaneLots.hcV k n s d g hk hn hd (LT.lt.le hds) hg).spec) t) =
              {Bool.true}) ∧
          (↑n * d ≤ ↑k * s →
            Lex.Step1Veiled.step6
                (Lex.Suffering.contract (Lex.HumaneLots.hcV k n s d g hk hn hd (LT.lt.le hds) hg).spec) Finset.univ
                (Lex.Step1Veiled.CascadeV
                  (Lex.Suffering.contract (Lex.HumaneLots.hcV k n s d g hk hn hd (LT.lt.le hds) hg).spec)
                  (Lex.StepOrder.instOf (Lex.HumaneLots.hcV k n s d g hk hn hd (LT.lt.le hds) hg).spec) t) =
              {Bool.false})

def E05_26_c7 : Prop :=
  ∀ (k n : ℕ) (s d g : ℝ) (hk : 0 < k) (hn : 0 < n) (hs : 0 < s) (hsd : s < d) (hg : 0 ≤ g),
    ∀ t ≤ 0,
      t ≤ g - d →
        (↑n * d < ↑k * s →
            Lex.Step1Veiled.step6
                (Lex.Suffering.contract (Lex.HumaneLots.hcD k n s d g hk hn hs (LT.lt.le hsd) hg).spec) Finset.univ
                (Lex.Step1Veiled.CascadeV
                  (Lex.Suffering.contract (Lex.HumaneLots.hcD k n s d g hk hn hs (LT.lt.le hsd) hg).spec)
                  (Lex.StepOrder.instOf (Lex.HumaneLots.hcD k n s d g hk hn hs (LT.lt.le hsd) hg).spec) t) =
              {Bool.true}) ∧
          (↑k * s ≤ ↑n * d →
            Lex.Step1Veiled.step6
                (Lex.Suffering.contract (Lex.HumaneLots.hcD k n s d g hk hn hs (LT.lt.le hsd) hg).spec) Finset.univ
                (Lex.Step1Veiled.CascadeV
                  (Lex.Suffering.contract (Lex.HumaneLots.hcD k n s d g hk hn hs (LT.lt.le hsd) hg).spec)
                  (Lex.StepOrder.instOf (Lex.HumaneLots.hcD k n s d g hk hn hs (LT.lt.le hsd) hg).spec) t) =
              {Bool.false})

def E05_26_c8 : Prop :=
  ∀ (M : Lex.Step1Veiled.TGData), M.x = M.y → M.m < M.n → ∀ (t : ℝ), Lex.Step1Veiled.CascadeV (Lex.Suffering.contract M.spec) (Lex.StepOrder.instOf M.spec) t = {Bool.true}

def E05_26_c9 : Prop :=
  ∀ (k n s d : ℝ), 0 < n → 0 < s → (k * s < n * d ↔ k / n < d / s)

def E05_26 : Prop :=
  E05_26_c1 ∧ E05_26_c2 ∧ E05_26_c3 ∧ E05_26_c4 ∧ E05_26_c5 ∧ E05_26_c6 ∧ E05_26_c7 ∧ E05_26_c8 ∧ E05_26_c9

theorem E05_26_holds : E05_26 := by
  unfold E05_26
  exact ⟨(by unfold E05_26_c1; exact @Lex.Sanctions.humane_le), (by unfold E05_26_c2; exact @Lex.Sanctions.humane_lt), (by unfold E05_26_c3; exact @Lex.Sanctions.humane_superior), (by unfold E05_26_c4; exact @Lex.Sanctions.harsh_not_protectsExAnte), (by unfold E05_26_c5; exact @Lex.HumaneLots.humane_kept), (by unfold E05_26_c6; exact @Lex.HumaneLots.hc_victims_graver), (by unfold E05_26_c7; exact @Lex.HumaneLots.hc_detainees_graver), (by unfold E05_26_c8; exact @Lex.HumaneLots.hc_equal_burden), (by unfold E05_26_c9; exact @Lex.HumaneLots.hc_rate_iff)⟩

def E05_27_c1 : Prop :=
  ∀ (π N d r κ : ℝ), N * d - π * N * r - (π * N * d - π * N * r + κ) = (1 - π) * N * d - κ

def E05_27_c2 : Prop :=
  ∀ (π d κ : ℝ), π < 1 → 0 < d → ∃ N₀, ∀ (N : ℕ), N₀ ≤ N → κ < (1 - π) * ↑N * d

def E05_27_c3 : Prop :=
  ∀ (r : ℕ → ℝ), Antitone r → ∀ (d : ℝ) (m n : ℕ), m ≤ n → d ≤ r n → d ≤ r m

def E05_27_c4 : Prop :=
  ∀ (r : ℕ → ℝ), Antitone r → ∀ (d : ℝ) (m n : ℕ), n ≤ m → r n < d → r m < d

def E05_27 : Prop :=
  E05_27_c1 ∧ E05_27_c2 ∧ E05_27_c3 ∧ E05_27_c4

theorem E05_27_holds : E05_27 := by
  unfold E05_27
  exact ⟨(by unfold E05_27_c1; exact @Lex.Sanctions.review_gain), (by unfold E05_27_c2; exact @Lex.Sanctions.review_pays_of_long), (by unfold E05_27_c3; exact @Lex.Sanctions.detention_pays_earlier), (by unfold E05_27_c4; exact @Lex.Sanctions.parole_due)⟩

def E05_28_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lD lP : C.Law), lD ∈ C.feasible → ∀ (e : C.State → W.Being → ℝ), Lex.Contract.Excess L lD lP e → (∃ s b, 0 < e s b) → ¬C.Justified lP

def E05_28_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (k : Lex.Kind) (b : W.Being), W.actor b → ∃ s, W.kind b = k ∧ ¬C.bad s b ∨ ¬W.kind b = k ∧ C.bad s b

def E05_28_c3 : Prop :=
  ∀ (π a c H d : ℝ), 0 < π * a + (1 - π) * c → (d < π * a / (π * a + (1 - π) * c) * H ↔ d * (π * a + (1 - π) * c) < π * a * H)

def E05_28_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (P : W.Being → Prop) (b : W.Being), W.actor b → ∃ s, P b ∧ ¬C.bad s b ∨ ¬P b ∧ C.bad s b

def E05_28 : Prop :=
  E05_28_c1 ∧ E05_28_c2 ∧ E05_28_c3 ∧ E05_28_c4

theorem E05_28_holds : E05_28 := by
  unfold E05_28
  exact ⟨(by unfold E05_28_c1; exact @Lex.Sanctions.distance_requirement), (by unfold E05_28_c2; exact @Lex.Sanctions.detention_by_kind_misjudges), (by unfold E05_28_c3; exact @Lex.Sanctions.detain_iff_posterior), (by unfold E05_28_c4; exact @Lex.DueProcess.provision_misjudges)⟩

def E05_29_c1 : Prop :=
  ∀ (κ x D : ℝ), 0 ≤ κ → 0 ≤ x → x ≤ D → (1 - κ) * x ≤ D

def E05_29_c2 : Prop :=
  ∀ (κ x D : ℝ), 0 ≤ κ → 0 ≤ x → x ≤ D → 0 < κ ∧ 0 < x ∨ x < D → (1 - κ) * x < D

def E05_29_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lR lI : C.Law) (E : Lex.Sanctions.ErrorSanction L lR lI), (∃ s b, E.wrong s b ∧ (0 < E.κ ∧ 0 < E.served s b ∨ E.served s b < E.D b)) → C.Superior lR lI

def E05_29_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lR lI : C.Law) (E : Lex.Sanctions.ErrorSanction L lR lI), lR ∈ C.feasible → (∃ s b, E.wrong s b ∧ (0 < E.κ ∧ 0 < E.served s b ∨ E.served s b < E.D b)) → ¬C.Justified lI

def E05_29_c5 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal),
    ∃ (C : Lex.Contract (Lex.Worlds.pers 3 kd hna)) (lR : C.Law) (lI : C.Law),
      Lex.BadMinority C ∧
        (∀ (s : C.State), C.welfare lI s 2 < C.welfare lR s 2) ∧ C.act lR ≠ C.act lI ∧ C.Justified lI

def E05_29 : Prop :=
  E05_29_c1 ∧ E05_29_c2 ∧ E05_29_c3 ∧ E05_29_c4 ∧ E05_29_c5

theorem E05_29_holds : E05_29 := by
  unfold E05_29
  exact ⟨(by unfold E05_29_c1; exact @Lex.Sanctions.reversible_le), (by unfold E05_29_c2; exact @Lex.Sanctions.reversible_lt), (by unfold E05_29_c3; exact @Lex.Sanctions.ErrorSanction.superior), (by unfold E05_29_c4; exact @Lex.Sanctions.ErrorSanction.irreversible_not_justified), (by unfold E05_29_c5; exact @Lex.Sanctions.equal_deterrence_needed)⟩

def E05_30_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lR lI : C.Law) (E : Lex.Sanctions.ErrorSanction L lR lI), lR ∈ C.feasible → (∃ s b, E.wrong s b ∧ (0 < E.κ ∧ 0 < E.served s b ∨ E.served s b < E.D b)) → ¬C.Justified lI

def E05_30_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (b h : W.Being), W.kind b ≠ Lex.Kind.animal → W.kind h = Lex.Kind.human → W.Single h → C.chance b = C.chance h / ↑(Lex.copies b) ∧ (Lex.copies b = 1 → C.chance b = C.chance h)

def E05_30_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lT lF : C.Law), lF ∈ C.feasible → C.ParetoBetter lF lT → ¬C.Justified lT

def E05_30_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lT lR : C.Law) (R : Lex.TortureSanction.Regime C lT lR), (∀ (s : C.State) (b : W.Being), R.extra s b = 0 ∧ R.heavier s b = 0) → (∃ s b, 0 < R.gain s b) → C.Superior lR lT

def E05_30_c5 : Prop :=
  ∀ (φ : ℝ → ℝ),
    Lex.Chooser φ →
      ∀ (pT pR wT wR y : ℝ),
        0 ≤ pR →
          0 < wT →
            0 ≤ wR →
              wR ≤ wT → pR * wR = pT * wT → pT * φ (y - wT) + (1 - pT) * φ y ≤ pR * φ (y - wR) + (1 - pR) * φ y

def E05_30 : Prop :=
  E05_30_c1 ∧ E05_30_c2 ∧ E05_30_c3 ∧ E05_30_c4 ∧ E05_30_c5

theorem E05_30_holds : E05_30 := by
  unfold E05_30
  exact ⟨(by unfold E05_30_c1; exact @Lex.Sanctions.ErrorSanction.irreversible_not_justified), (by unfold E05_30_c2; exact @Lex.Sanctions.deletion_weight), (by unfold E05_30_c3; exact @Lex.PersonalRights.torture_punishment_rejected), (by unfold E05_30_c4; exact @Lex.TortureSanction.Regime.superior_of_ds), (by unfold E05_30_c5; exact @Lex.TortureSanction.certainty_over_severity)⟩

def E05_31_c1 : Prop :=
  ∀ (p s2 g : ℝ), 0 < p → (g ≤ p * s2 ↔ g / p ≤ s2)

def E05_31_c2 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal),
    ∃ (C : Lex.Contract (Lex.Worlds.pers 3 kd hna)) (lE : C.Law) (lF : C.Law),
      Lex.BadMinority C ∧
        (∃ (s : C.State), C.welfare lE s 0 < C.welfare lF s 0) ∧ C.Superior lE lF ∧ C.Justified lE ∧ ¬C.Justified lF

def E05_31_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lS lL : C.Law), lS ∈ C.feasible → C.act lS = C.act lL → (∀ (s : C.State) (b : W.Being), L.receipt lS s b = L.receipt lL s b) → ∀ (conv : C.State → W.Being → Prop) (v t t' : ℝ), 0 < v → t < t' → (∀ (s : C.State) (b : W.Being), conv s b → L.burden lS s b = v * t) → (∀ (s : C.State) (b : W.Being), conv s b → L.burden lL s b = v * t') → (∀ (s : C.State) (b : W.Being), ¬conv s b → L.burden lL s b = L.burden lS s b) → (∃ s b, conv s b) → ¬C.Justified lL

def E05_31_c4 : Prop :=
  ∀ (n : ℕ) (P : Lex.Proportionality.Setting n) (L : Lex.Proportionality.Sched n), P.Deters ↑L → L ≠ P.least → ¬P.contract.Justified L

def E05_31 : Prop :=
  E05_31_c1 ∧ E05_31_c2 ∧ E05_31_c3 ∧ E05_31_c4

theorem E05_31_holds : E05_31 := by
  unfold E05_31
  exact ⟨(by unfold E05_31_c1; exact @Lex.Sanctions.escalation_deters_iff), (by unfold E05_31_c2; exact @Lex.Sanctions.escalation_model), (by unfold E05_31_c3; exact @Lex.Sanctions.longer_term_not_justified), (by unfold E05_31_c4; exact @Lex.Proportionality.Setting.not_justified_of_excess)⟩

def E05_32_c1 : Prop :=
  ∀ (V X Xe g p s : ℝ), V - Xe - (V - X + g - p * s) = p * s - g + (X - Xe)

def E05_32_c2 : Prop :=
  ∀ (X Xe p s : ℝ), Xe < X → ∃ g, p * s - g < 0 ∧ 0 ≤ p * s - g + (X - Xe)

def E05_32_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (l l' : C.Law) (extra : C.State → W.Being → ℝ), Lex.Contract.Excess L l l' extra → l ∈ C.feasible → (∃ s b, 0 < extra s b) → ¬C.Justified l'

def E05_32 : Prop :=
  E05_32_c1 ∧ E05_32_c2 ∧ E05_32_c3

theorem E05_32_holds : E05_32 := by
  unfold E05_32
  exact ⟨(by unfold E05_32_c1; exact @Lex.Sanctions.expungement_margin), (by unfold E05_32_c2; exact @Lex.Sanctions.expungement_deters_more), (by unfold E05_32_c3; exact @Lex.Contract.Excess.not_justified)⟩

def E05_34_c1 : Prop :=
  ∀ (δ B π : ℝ), (∃ c ≤ B * π, δ < c) ↔ δ < B * π

def E05_34_c2 : Prop :=
  ∀ (q L m ε B : ℝ), 0 ≤ ε * B → q * L < m → q * L < m + ε * B

def E05_34_c3 : Prop :=
  ∀ (F : ℝ), ¬∃ b, F < b ∧ b < F

def E05_34_c4 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal),
    ∃ (C : Lex.Contract (Lex.Worlds.pers 3 kd hna)) (lPub : C.Law) (lPriv : C.Law),
      Lex.BadMinority C ∧ C.Superior lPub lPriv ∧ C.Justified lPub ∧ ¬C.Justified lPriv

def E05_34_c5 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal),
    ∃ (C : Lex.Contract (Lex.Worlds.pers 3 kd hna)) (lPub : C.Law) (lPriv : C.Law),
      Lex.BadMinority C ∧ C.Justified lPriv ∧ ∀ (T : ℕ), C.value T id lPub < C.value T id lPriv

def E05_34 : Prop :=
  E05_34_c1 ∧ E05_34_c2 ∧ E05_34_c3 ∧ E05_34_c4 ∧ E05_34_c5

theorem E05_34_holds : E05_34 := by
  unfold E05_34
  exact ⟨(by unfold E05_34_c1; exact @Lex.Sanctions.private_overenforces_iff), (by unfold E05_34_c2; exact @Lex.Sanctions.bounty_adds_incentive), (by unfold E05_34_c3; exact @Lex.Sanctions.bounty_closes_window), (by unfold E05_34_c4; exact @Lex.Sanctions.public_enforcement_model), (by unfold E05_34_c5; exact @Lex.Sanctions.public_enforcement_needed)⟩

def E05_35_c1 : Prop :=
  ∀ (e : Lex.SpecialPart.Encounter), Lex.SpecialPart.forceElement e → Lex.SpecialPart.consentElement e

def E05_35_c2 : Prop :=
  ∃ e, Lex.SpecialPart.consentElement e ∧ ¬Lex.SpecialPart.forceElement e

def E05_35_c3 : Prop :=
  ∃ e, e.consent ∧ Lex.SpecialPart.consentElement e ∧ ¬Lex.SpecialPart.forceElement e

def E05_35_c4 : Prop :=
  ∃ e, e.consent ∧ Lex.SpecialPart.consentElement e ∧ ¬Lex.SpecialPart.forceElement e

def E05_35_c5 : Prop :=
  ∃ (e : Lex.SpecialPart.Encounter), e.forced ∧ e.Valid

def E05_35 : Prop :=
  E05_35_c1 ∧ E05_35_c2 ∧ E05_35_c3 ∧ E05_35_c4 ∧ E05_35_c5

theorem E05_35_holds : E05_35 := by
  unfold E05_35
  exact ⟨(by unfold E05_35_c1; exact @Lex.SpecialPart.forceElement_sub), (by unfold E05_35_c2; exact @Lex.SpecialPart.force_element_misses), (by unfold E05_35_c3; exact @Lex.SpecialPart.deceit_misses), (by unfold E05_35_c4; exact @Lex.SpecialPart.incapacity_misses), (by unfold E05_35_c5; exact @Lex.SpecialPart.force_only_overreaches)⟩

def E05_36_c1 : Prop :=
  ∀ (a : Lex.CriminalGeneral.Act) (m : Prop), a.Listed m → a.p = 1 → a.h ≤ a.A → m ∧ a.π * a.h < a.g

def E05_36_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lT lP : C.Law), lT ∈ C.feasible → C.act lT = C.act lP → (∀ (s : C.State) (b : W.Being), L.burden lT s b ≤ L.burden lP s b) → (∀ (s : C.State) (b : W.Being), L.receipt lP s b ≤ L.receipt lT s b) → (∃ s b, L.burden lT s b < L.burden lP s b) → ¬C.Justified lP

def E05_36_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (k t : W.Being), l' ∈ C.feasible → Lex.Speech.InterestedCensor C l l' k t → Lex.Speech.DirectHarmOnly C l l' t ∅ → ¬C.Justified l

def E05_36_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (k t : W.Being), l' ∈ C.feasible → Lex.Speech.InterestedCensor C l l' k t → Lex.Speech.DirectHarmOnly C l l' t ∅ → ¬C.Justified l

def E05_36 : Prop :=
  E05_36_c1 ∧ E05_36_c2 ∧ E05_36_c3 ∧ E05_36_c4

theorem E05_36_holds : E05_36 := by
  unfold E05_36
  exact ⟨(by unfold E05_36_c1; exact @Lex.SpecialPart.defamation_listed_only_malice), (by unfold E05_36_c2; exact @Lex.SpecialPart.civil_first), (by unfold E05_36_c3; exact @Lex.SpecialPart.office_defamation_rejected), (by unfold E05_36_c4; exact @Lex.Speech.not_justified_censorship)⟩

def E05_37_c1 : Prop :=
  ∀ (q Sc c : ℝ), 0 ≤ q → 0 ≤ Sc → 0 < c → -(q * Sc) - c < 0

def E05_37_c2 : Prop :=
  ∀ (q B c : ℝ), 0 ≤ q * B - c ↔ c ≤ q * B

def E05_37_c3 : Prop :=
  ∀ (q B So : ℝ), B - q * (So + B) ≤ 0 ↔ (1 - q) * B ≤ q * So

def E05_37_c4 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal),
    ∃ (C : Lex.Contract (Lex.Worlds.pers 3 kd hna)) (lA : C.Law) (lS : C.Law),
      Lex.BadMinority C ∧ ¬C.ParetoBetter lA lS ∧ C.Superior lA lS ∧ C.Justified lA ∧ ¬C.Justified lS

def E05_37_c5 : Prop :=
  ∀ (q B V c : ℝ), 0 ≤ q → B ≤ V → 0 ≤ c → q * (B - V) - c ≤ 0

def E05_37_c6 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal),
    ∃ (C : Lex.Contract (Lex.Worlds.pers 3 kd hna)) (lA : C.Law) (lS : C.Law),
      Lex.BadMinority C ∧ ¬C.ParetoBetter lS lA ∧ C.Superior lS lA ∧ C.Justified lS ∧ ¬C.Justified lA

def E05_37_c7 : Prop :=
  ∀ (p S rL rB : ℝ), rL ≤ p * S → rB ≤ S → -(p * S) ≤ -rL ∧ -S ≤ -rB

def E05_37 : Prop :=
  E05_37_c1 ∧ E05_37_c2 ∧ E05_37_c3 ∧ E05_37_c4 ∧ E05_37_c5 ∧ E05_37_c6 ∧ E05_37_c7

theorem E05_37_holds : E05_37 := by
  unfold E05_37
  exact ⟨(by unfold E05_37_c1; exact @Lex.SpecialPart.symmetric_silence), (by unfold E05_37_c2; exact @Lex.SpecialPart.asymmetric_reports_iff), (by unfold E05_37_c3; exact @Lex.SpecialPart.harassment_deterred_iff), (by unfold E05_37_c4; exact @Lex.SpecialPart.harassment_model), (by unfold E05_37_c5; exact @Lex.SpecialPart.collusive_no_report), (by unfold E05_37_c6; exact @Lex.SpecialPart.collusive_model), (by unfold E05_37_c7; exact @Lex.Sanctions.leniency_dominant)⟩

def E05_38_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (k t : W.Being), Lex.Speech.InterestedCensor C l l' k t → Lex.Speech.DirectHarmOnly C l l' t ∅ → C.Superior l' l

def E05_38_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (k t : W.Being), l' ∈ C.feasible → Lex.Speech.InterestedCensor C l l' k t → Lex.Speech.DirectHarmOnly C l l' t ∅ → ¬C.Justified l

def E05_38_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (k t : W.Being), Lex.Speech.InterestedCensor C l l' k t → Lex.Speech.DirectHarmOnly C l l' t ∅ → C.Superior l' l

def E05_38_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (k t : W.Being), l' ∈ C.feasible → Lex.Speech.InterestedCensor C l l' k t → Lex.Speech.DirectHarmOnly C l l' t ∅ → ¬C.Justified l

def E05_38_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lOff lCls : C.Law) (k t : W.Being), Lex.Speech.InterestedCensor C lOff lCls k t → Lex.Speech.DirectHarmOnly C lOff lCls t ∅ → C.Superior lCls lOff

def E05_38_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Lex.Concentration.Exposure C) (lPub lCh : C.Law) (v H c θ A m : ℝ), E.Gives lPub v (if m ≤ θ * A then v else v - H) → (∀ (s : C.State) (b : W.Being), C.welfare lCh s b = v - c) → 0 < c → (C.Prefers lCh lPub ↔ θ * A < m ∧ c ≤ E.p * H)

def E05_38 : Prop :=
  E05_38_c1 ∧ E05_38_c2 ∧ E05_38_c3 ∧ E05_38_c4 ∧ E05_38_c5 ∧ E05_38_c6

theorem E05_38_holds : E05_38 := by
  unfold E05_38
  exact ⟨(by unfold E05_38_c1; exact @Lex.SpecialPart.misconduct_disclosure_protected), (by unfold E05_38_c2; exact @Lex.SpecialPart.sedition_rejected), (by unfold E05_38_c3; exact @Lex.Speech.censorship_superior), (by unfold E05_38_c4; exact @Lex.Speech.not_justified_censorship), (by unfold E05_38_c5; exact @Lex.AIGovernance.class_rule_superior), (by unfold E05_38_c6; exact @Lex.AIGovernance.infohazard_boundary)⟩

def E05_39_c1 : Prop :=
  ∀ (a : Lex.CriminalGeneral.Act) (m : Prop), a.Listed m → a.g ≤ a.π * a.h → a.p < 1 ∨ a.p * a.π * a.A < a.g

def E05_39_c2 : Prop :=
  ∀ (a : Lex.CriminalGeneral.Act), a.g ≤ a.π * a.h → 0 < a.g → Lex.CriminalGeneral.ListedA a False 0

def E05_39_c3 : Prop :=
  ∀ (v π h p : ℝ), 0 < p → (0 ≤ v - p * π * (h / p) ↔ π * h ≤ v)

def E05_39 : Prop :=
  E05_39_c1 ∧ E05_39_c2 ∧ E05_39_c3

theorem E05_39_holds : E05_39 := by
  unfold E05_39
  exact ⟨(by unfold E05_39_c1; exact @Lex.SpecialPart.environment_listed_legit), (by unfold E05_39_c2; exact @Lex.SpecialPart.later_generations_listed), (by unfold E05_39_c3; exact @Lex.CriminalGeneral.strict_fine_efficient)⟩

def E05_40_c1 : Prop :=
  ∀ (ρ H ha : ℝ), 0 ≤ ρ * H - ha ↔ ha ≤ ρ * H

def E05_40_c2 : Prop :=
  ∀ (v e : ℝ), Lex.CriminalGeneral.chill v 1 e = Min.min v e ∧ (Lex.CriminalGeneral.lawfulValue v 1 e = 0 ↔ v ≤ e)

def E05_40_c3 : Prop :=
  ∀ (ρ a P N : ℝ), 0 < ρ → P < N → Lex.Cyberspace.exposure ρ a P P < ρ * N

def E05_40 : Prop :=
  E05_40_c1 ∧ E05_40_c2 ∧ E05_40_c3

theorem E05_40_holds : E05_40 := by
  unfold E05_40
  exact ⟨(by unfold E05_40_c1; exact @Lex.SpecialPart.disclosure_test_iff), (by unfold E05_40_c2; exact @Lex.CriminalGeneral.strict_chill), (by unfold E05_40_c3; exact @Lex.Cyberspace.research_lowers_exposure)⟩

def E05_41_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lP lN : C.Law) (cost concern : C.State → W.Being → ℝ), Lex.HumansOnly.AnimalConcern C lP lN cost concern → (∀ (s : C.State) (b : W.Being), cost s b ≤ concern s b) → (∃ s b, cost s b < concern s b) → C.Superior lP lN

def E05_41_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lP lN : C.Law) (cost concern : C.State → W.Being → ℝ), Lex.HumansOnly.AnimalConcern C lP lN cost concern → lP ∈ C.feasible → (∀ (s : C.State) (b : W.Being), cost s b ≤ concern s b) → (∃ s b, cost s b < concern s b) → ¬C.Justified lN

def E05_41 : Prop :=
  E05_41_c1 ∧ E05_41_c2

theorem E05_41_holds : E05_41 := by
  unfold E05_41
  exact ⟨(by unfold E05_41_c1; exact @Lex.HumansOnly.AnimalConcern.superior), (by unfold E05_41_c2; exact @Lex.HumansOnly.AnimalConcern.unprotected_rejected)⟩

def E05_42_c1 : Prop :=
  ∀ (D : ℝ → ℝ), StrictMono D → ∀ (uH uC S : ℝ), 0 < S → 0 < uH - uC → Lex.Rectification.HandsOver uH uC 0 ∧ Lex.Rectification.HandsOver uH uC (Min.min S (uH - uC)) ∧ D 0 < D (Min.min S (uH - uC))

def E05_42_c2 : Prop :=
  ∀ (r p : ℝ), 0 < r → ¬Lex.Rectification.Discloses 0 r p 0

def E05_42_c3 : Prop :=
  (Lex.Worlds.Space4.spaceC Lex.Rectification.Models.TJ Set.univ Lex.Rectification.Models.wT fun x x_1 => 2).Superior Lex.Rectification.Models.TJ.deal Lex.Rectification.Models.TJ.bar ∧ (Lex.Worlds.Space4.spaceC Lex.Rectification.Models.TJ Set.univ Lex.Rectification.Models.wT fun x x_1 => 2).Superior Lex.Rectification.Models.TJ.deal Lex.Rectification.Models.TJ.blanket ∧ (Lex.Worlds.Space4.spaceC Lex.Rectification.Models.TJ Set.univ Lex.Rectification.Models.wT fun x x_1 => 2).Justified Lex.Rectification.Models.TJ.deal ∧ ¬(Lex.Worlds.Space4.spaceC Lex.Rectification.Models.TJ Set.univ Lex.Rectification.Models.wT fun x x_1 => 2).Justified Lex.Rectification.Models.TJ.bar ∧ ¬(Lex.Worlds.Space4.spaceC Lex.Rectification.Models.TJ Set.univ Lex.Rectification.Models.wT fun x x_1 => 2).Justified Lex.Rectification.Models.TJ.blanket ∧ Lex.BadMinority (Lex.Worlds.Space4.spaceC Lex.Rectification.Models.TJ Set.univ Lex.Rectification.Models.wT fun x x_1 => 2)

def E05_42_c4 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wB fun x x_1 => 2).Superior Bool.true Bool.false ∧ ¬(Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wB fun x x_1 => 2).Justified Bool.false

def E05_42 : Prop :=
  E05_42_c1 ∧ E05_42_c2 ∧ E05_42_c3 ∧ E05_42_c4

theorem E05_42_holds : E05_42 := by
  unfold E05_42
  exact ⟨(by unfold E05_42_c1; exact @Lex.Rectification.blanket_dominated), (by unfold E05_42_c2; exact @Lex.Rectification.blanket_no_disclosure), (by unfold E05_42_c3; exact @Lex.Rectification.Models.deal_consistent), (by unfold E05_42_c4; exact @Lex.Rectification.Models.blanket_wins_shallow)⟩

def E05_43_c1 : Prop :=
  ∀ (π c : ℝ), π < 1 → 0 < c → 0 < Lex.Rectification.lossAll π c

def E05_43_c2 : Prop :=
  ∀ (π α β h c v : ℝ), Lex.Rectification.lossVet π α β h c v ≤ Lex.Rectification.lossAll π c ↔ π * α * h + v ≤ (1 - π) * (1 - β) * c

def E05_43 : Prop :=
  E05_43_c1 ∧ E05_43_c2

theorem E05_43_holds : E05_43 := by
  unfold E05_43
  exact ⟨(by unfold E05_43_c1; exact @Lex.Rectification.membership_removes_innocents), (by unfold E05_43_c2; exact @Lex.Rectification.vetting_beats_all_iff)⟩

end Lex.Clauses.Qual.Annex
