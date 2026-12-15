import Lex.PersonalRights
import Lex.ConstPremises
import Lex.NationalSecurity
import Lex.EducationII

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A46

variable {W : World}

def C46_1 (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (l : C.Law) (b : W.Being) (x : W.Liberty), ¬ C.free l b x → lift l b x ∈ C.feasible →
    D.Only l (lift l b x) b → (∀ s, ¬ compt s b → C.welfare l s b ≤ C.welfare (lift l b x) s b) →
    ¬ C.WeighedFreedomStrict compt lift l ∧ ¬ C.ExAnteFreedomStrict compt lift l

theorem C46_1_iff (C : Contract W) : C46_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ D _ _ _ _ _ hx hf hO hi => PersonalRights.selfRegarding_curtailment_fails D hx hf hO hi⟩

def C46_2 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lE lN : C.Law) (u : ℝ), lN ∈ C.feasible → (∀ s, ∀ b ∈ G, C.welfare lN s b = u) →
    (∀ s b, b ∉ G → C.welfare lE s b = C.welfare lN s b) → (∃ s b, C.welfare lE s b < C.welfare lN s b) →
    (∀ s, ∑ b ∈ G, C.chance b * (C.welfare lE s b - C.welfare lN s b) ≤ 0) → ¬ C.Justified lE

theorem C46_2_iff (C : Contract W) : C46_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ hN hl ho hloss hleak =>
    PersonalRights.establishment_rejected hN hl ho hloss hleak⟩

def C46_2_stake (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l') (case : W.Being → ℝ) (e₀ β : ℝ), l' ∈ C.feasible → R.Progressive →
    (∀ b ∈ R.parties, 0 ≤ case b) → 0 ≤ β → e₀ ≤ 1 →
    (∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b) →
    R.burden < β * (1 - e₀) * R.stake case → ¬ C.Justified l

theorem C46_2_stake_iff (C : Contract W) : C46_2_stake C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R _ _ _ hl' hp hc hβ he h hlt =>
    ConstPremises.establishment_not_justified hl' R hp hc hβ he h hlt⟩

def C46_3 (C : Contract W) : Prop :=
  ∀ (l : C.Law) (s : C.State) (b : W.Being) (claim comply : C.Action) (burden alt : ℝ), W.actor b →
    C.selfish s b → C.payoffIf l s b claim = -alt → C.payoffIf l s b comply = -burden →
    (alt < burden → C.act l s b ≠ comply) ∧ (burden < alt → C.act l s b ≠ claim)

theorem C46_3_iff (C : Contract W) : C46_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ hb hs hcl hco => PersonalRights.exemption_self_selects hb hs hcl hco⟩

end A46

section A47

variable {W : World}

def C47_2 (C : Contract W) : Prop :=
  ∀ (lD lN : C.Law) (o t : W.Being), Contract.HarmInBadHands C lD lN o t → lN ∈ C.feasible → ¬ C.Justified lD

theorem C47_2_iff (C : Contract W) : C47_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ h hN => PersonalRights.permission_at_discretion_rejected h hN⟩

def C47_2_notice (C : Contract W) (I : Institutions C) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) :
    Prop :=
  ∀ l, (∀ b x, C.free l b x) → C.WeighedFreedomStrict I.competent I.lift l ∧
    l ∈ Contract.PaternalismRules C I.toLiberties bySurrender irreversible

theorem C47_2_notice_iff (C : Contract W) (I : Institutions C)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) :
    C47_2_notice C I bySurrender irreversible ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => PersonalRights.soft_measure_passes I h⟩

end A47

section A48

variable {W : World}

def C48_1 (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (l : C.Law) (b : W.Being) (x : W.Liberty), ¬ C.free l b x → lift l b x ∈ C.feasible →
    D.Only l (lift l b x) b → (∀ s, ¬ compt s b → C.welfare l s b ≤ C.welfare (lift l b x) s b) →
    ¬ C.WeighedFreedomStrict compt lift l ∧ ¬ C.ExAnteFreedomStrict compt lift l

theorem C48_1_iff (C : Contract W) : C48_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ D _ _ _ _ _ hx hf hO hi => PersonalRights.selfRegarding_curtailment_fails D hx hf hO hi⟩

def C48_2 (C : Contract W) : Prop :=
  ∀ lM lF : C.Law, lF ∈ C.feasible → C.ParetoBetter lF lM → ¬ C.Justified lM

theorem C48_2_iff (C : Contract W) : C48_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ hF h => PersonalRights.compulsory_membership_rejected hF h⟩

end A48

section A49

variable {W : World}

def C49_1 : Prop :=
  ∀ (ι : Type) (I : Finset ι) (v d g : ι → ℝ) (i₀ : ι), i₀ ∈ I → v i₀ < d i₀ → d i₀ < v i₀ + g i₀ →
    ∑ i ∈ I.filter (fun i => d i < v i + g i), (v i - d i) <
      ∑ i ∈ I.filter (fun i => 0 < v i - d i), (v i - d i)

theorem C49_1_iff : C49_1 ↔ True :=
  ⟨fun _ => trivial, fun _ _ I v d g _ hi h₁ h₂ => NationalSecurity.overclassification_loses I v d g hi h₁ h₂⟩

def C49_2 : Prop :=
  ∀ s δ c : ℝ, 0 ≤ δ → δ < 1 → 0 < c → ∃ T : ℕ, ∀ t ≥ T, s * δ ^ t < c

theorem C49_2_iff : C49_2 ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ h0 h1 hc => NationalSecurity.secrecy_expires h0 h1 hc⟩

def C49_3 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l'), R.Progressive → R.Worth →
    l' ∈ C.feasible → ¬ C.Justified l

theorem C49_3_iff (C : Contract W) : C49_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ R hp hw hf => NationalSecurity.unreviewed_classification_not_justified R hp hw hf⟩

def C49_3_indep (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l'),
    holder R.checking = holder R.acting → ¬ C.Superior l' l

theorem C49_3_indep_iff (C : Contract W) : C49_3_indep C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ R h => NationalSecurity.self_declassification_void R h⟩

def C49_4 (C : Contract W) : Prop :=
  ∀ (S : DueProcess.Sanctions C), DueProcess.Announced S → DueProcess.CostOnly S → ∀ l : C.Law,
    S.Retroactive l → ¬ C.Justified l

theorem C49_4_iff (C : Contract W) : C49_4 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ hA hC _ hr => NationalSecurity.secret_sanction_not_justified hA hC hr⟩

end A49

section A50

variable {W : World}

def C50_1 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l') (case : W.Being → ℝ) (e₀ β : ℝ), R.Progressive →
    (∀ b ∈ R.parties, 0 ≤ case b) → 0 ≤ β → e₀ ≤ 1 →
    (∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b) →
    R.burden < β * (1 - e₀) * R.stake case → l' ∈ C.feasible → ¬ C.Justified l

theorem C50_1_iff (C : Contract W) : C50_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R _ _ _ hp hc hβ he h hlt hf =>
    EducationII.dependent_not_justified R hp hc hβ he h hlt hf⟩

def C50_2 (C : Contract W) : Prop :=
  (∀ e₀ β : ℝ, EducationII.causeErr e₀ β 1 = e₀ + β * (1 - e₀)) ∧
  ∀ (l l' : C.Law) (R : Courts.Reform C l l') (case : W.Being → ℝ) (e₀ β ε : ℝ), R.Progressive →
    (∀ b ∈ R.parties, 0 ≤ case b) → 0 ≤ β → e₀ ≤ 1 → ε ≤ 1 →
    (∀ b ∈ R.parties, Courts.mass C R.wrong b = EducationII.causeErr e₀ β 1 * case b ∧
      Courts.mass C R.wrong' b = EducationII.causeErr e₀ β ε * case b) →
    R.burden < (1 - ε) * β * (1 - e₀) * R.stake case → C.Superior l' l

theorem C50_2_iff (C : Contract W) : C50_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨EducationII.causeErr_self, fun _ _ R _ _ _ _ hp hc hβ he hε h hlt =>
    EducationII.independent_cause_superior R hp hc hβ he hε h hlt⟩⟩

end A50

end Const
end Qual
end Clauses
end Lex
