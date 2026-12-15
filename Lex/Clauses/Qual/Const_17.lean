import Lex.Proportionality
import Lex.Markets
import Lex.Property
import Lex.Contracts
import Lex.Rectification
import Lex.Speech
import Lex.AIGovernance
import Lex.EducationII

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A42

def C42_1 : Prop :=
  ∀ (n : ℕ) (P : Proportionality.Setting n) (L : Proportionality.Sched n),
    Proportionality.IncreasingInHarm P.harm P.gain → P.contract3.Justified L → P.Deters L.1 →
      Proportionality.IncreasingInHarm P.harm L.1 ∧ Proportionality.MarginalDeterrence P.harm L.1

theorem C42_1_iff : C42_1 ↔ True :=
  ⟨fun _ => trivial, fun _ _ P L hg hJ hD => by
    obtain rfl := P.eq_least_of_justified3 hJ hD
    have hi := (P.least_increasing_iff).2 hg
    exact ⟨hi, (Proportionality.marginalDeterrence_iff _ _).2 hi⟩⟩

def C42_1_cond {n : ℕ} (P : Proportionality.Setting n) : Prop :=
  Proportionality.IncreasingInHarm P.harm P.least.1

theorem C42_1_cond_iff {n : ℕ} (P : Proportionality.Setting n) :
    C42_1_cond P ↔ Proportionality.IncreasingInHarm P.harm P.gain :=
  P.least_increasing_iff

end A42

section A43

variable {W : World}

def C43_1 [Fintype W.Being] (C : Contract W) : Prop :=
  ∀ (G : Type) [Fintype G] (E : C.State → Markets.Economy W.Being G)
    (alloc : C.Law → C.State → W.Being → G → ℝ) (l : C.Law) (s : C.State) (S : Finset W.Being),
    Markets.OwnBundle C E alloc → Markets.Scarce C E alloc → Markets.Rich C E alloc →
    (∃ y : W.Being → G → ℝ, (∀ b ∈ S, 0 ≤ y b) ∧ (∀ g, ∑ b ∈ S, y b g ≤ ∑ b ∈ S, alloc l s b g) ∧
      (∀ b ∈ S, C.welfare l s b ≤ (E s).u b (y b)) ∧ ∃ b ∈ S, C.welfare l s b < (E s).u b (y b)) →
    ¬ C.Justified l

theorem C43_1_iff [Fintype W.Being] (C : Contract W) : C43_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ h1 h2 h4 ht => Markets.not_justified_of_retrade h1 h2 h4 ht⟩

def C43_2 : Prop :=
  ∀ (A G : Type) [Fintype A] [Fintype G] (E : Markets.Economy A G) (p : G → ℝ) (x : A → G → ℝ) (i : A),
    E.Equilibrium p x → 0 ≤ E.endow i → E.u i (E.endow i) ≤ E.u i (x i)

theorem C43_2_iff : C43_2 ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ hE h => hE.voluntary h⟩

def C43_3_commons (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lo lq : C.Law) (A : ℝ → ℝ) (c Xs d : ℝ) (e : W.Being → ℝ)
    (κ : C.State → W.Being → ℝ), Property.Commons C G lo lq A c Xs d e κ → lq ∈ C.feasible → ¬ C.Justified lo

theorem C43_3_commons_iff (C : Contract W) : C43_3_commons C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ _ hC hq => Property.openAccess_not_justified hC hq⟩

def C43_3_trust (C : Contract W) : Prop :=
  ∀ (lp lt : C.Law) (owner later : W.Being) (u p : ℝ → ℝ) (R : ℝ) (lvl : C.Action → ℝ),
    Property.PresentOwnership C lp lt owner later u p R lvl → C.Superior lt lp

theorem C43_3_trust_iff (C : Contract W) : C43_3_trust C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ hP => Property.trusteeship_superior hP⟩

def C43_3_takings (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lk lu : C.Law) (official : W.Being) (target : C.State → W.Being) (V : C.State → ℝ)
    (v : ℝ) (w : W.Being → ℝ) (w0 : ℝ), Property.Takings C G lk lu official target V v w →
    (∀ b ∈ G, w b = w0) → C.Superior lk lu

theorem C43_3_takings_iff (C : Contract W) : C43_3_takings C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ _ hT hw => Property.compensation_superior hT hw⟩

def C43_4_consent (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (lE lV : C.Law), Contracts.ConsentDefect C x y lE lV → x ≠ y →
    C.chance x = C.chance y → W.actor x →
    (∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y) →
    lV ∈ C.feasible → ¬ C.Justified lE

theorem C43_4_consent_iff (C : Contract W) : C43_4_consent C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ h hxy hch hx hl hV => h.not_justified hxy hch hx hl hV⟩

def C43_4_term (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (g h : ℝ) (lA lT : C.Law), Contracts.ExploitativeTerm C x y g h lA lT → x ≠ y →
    C.chance x = C.chance y → 0 ≤ g → g < h → W.actor x → lT ∈ C.feasible → ¬ C.Justified lA

theorem C43_4_term_iff (C : Contract W) : C43_4_term C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ hT hxy hch hg hgh hx hT' =>
    Contracts.ExploitativeTerm.not_justified hT hxy hch hg hgh hx hT'⟩

end A43

section A44

def C44_1 : Prop :=
  (∀ vo vh : ℝ, vo ≤ Rectification.ruleTotal vo vh ∧ vh ≤ Rectification.ruleTotal vo vh) ∧
  (∀ vo vh : ℝ, vo < vh → vo < Rectification.ruleTotal vo vh) ∧
  ∀ φ : ℝ → ℝ, Chooser φ → ∀ vo vh o h : ℝ, vo ≤ vh → φ (o + vo) + φ h ≤ φ (o + vo) + φ (h + (vh - vo))

theorem C44_1_iff : C44_1 ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨Rectification.rule_total, fun _ _ h => Rectification.restitution_wastes h,
    fun _ hφ _ _ _ _ hle => Rectification.compensation_owner_same hφ hle⟩⟩

def C44_2 : Prop :=
  ∀ (vo vh : ℕ → ℝ), Antitone vo → Monotone vh → ∀ t0 : ℕ, vo t0 < vh t0 → ∀ t, t0 ≤ t → vo t < vh t

theorem C44_2_iff : C44_2 ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ ho hh _ h => Rectification.supersession ho hh h⟩

def C44_3 : Prop :=
  (∀ (c : ℝ) (n : ℕ), 0 < n → ∑ _i : Fin n, c / n = c) ∧ ∀ (c : ℝ) (k : ℕ), 0 < c → 2 ≤ k → c < k * c

theorem C44_3_iff : C44_3 ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun c _ hn => Rectification.estate_split c hn,
    fun _ _ hc hk => Rectification.fork_inflates hc hk⟩⟩

def C44_4 : Prop :=
  ∀ φ : ℝ → ℝ, Chooser φ → ∀ wP wR x : ℝ, 0 ≤ x → wP ≤ wR →
    φ (wP + x) + φ (wR + x) + φ wP + φ wR ≤ φ (wP + x) + φ wR + φ (wP + x) + φ wR

theorem C44_4_iff : C44_4 ↔ True :=
  ⟨fun _ => trivial, fun _ _ hφ _ _ _ hx h => Rectification.need_beats_descent hφ hx h⟩

def C44_5 : Prop :=
  (∀ δ p R : ℝ, 0 ≤ δ → δ ≤ 1 → 0 ≤ p → 0 ≤ R → ∀ T T' : ℕ, T ≤ T' → p * δ ^ T' * R ≤ p * δ ^ T * R) ∧
  ∀ (g δ R : ℝ) (T : ℕ), 0 < g → ¬ Rectification.Deterred g 0 δ R T

theorem C44_5_iff : C44_5 ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ h0 h1 hp hR _ _ h => Rectification.delay_weakens h0 h1 hp hR h,
    fun _ _ _ T hg => Rectification.never_rectified_undeters hg T⟩⟩

def C44_6 : Prop :=
  ∀ φ : ℝ → ℝ, Chooser φ → ∀ (n : ℕ) (w g c k : ℝ), 0 ≤ k → c ≤ (n + 1) * k → c ≤ g →
    n * φ (w - k) + φ (w + g - k) ≤ n * φ w + φ (w + g - c)

theorem C44_6_iff : C44_6 ↔ True :=
  ⟨fun _ => trivial, fun _ _ hφ _ _ _ _ _ hk hck hg => Rectification.heir_repays_gain hφ hk hck hg⟩

def C44_7 {W : World} (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (heir : W.Being), l' ∈ C.feasible → (∀ s, C.welfare l s heir ≤ C.welfare l' s heir) →
    (∃ s, C.welfare l s heir < C.welfare l' s heir) → (∀ s b, b ≠ heir → C.welfare l s b = C.welfare l' s b) →
    ¬ C.Justified l

theorem C44_7_iff {W : World} (C : Contract W) : C44_7 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ hl' hc hlt hout => Rectification.heir_sanction_rejected hl' hc hlt hout⟩

end A44

section A45

variable {W : World}

def C45_1 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (k t : W.Being), Speech.InterestedCensor C l l' k t → Speech.DirectHarmOnly C l l' t ∅ →
    C.Superior l' l

theorem C45_1_iff (C : Contract W) : C45_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ hc hD => Speech.censorship_superior hc hD⟩

def C45_2_label : Prop :=
  ∀ (Θ X V : Type) [Fintype Θ] [Fintype X] [Fintype V] [DecidableEq X] (π : Θ → ℝ) (u : Bool → Θ → ℝ)
    (Pj : Θ → X × V → ℝ) (keep : X → V → Bool),
    Speech.value π u (Speech.garble Pj (Speech.det (Speech.censored keep))) ≤ Speech.value π u Pj

theorem C45_2_label_iff : C45_2_label ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ π u Pj keep => Speech.labelling_beats_suppression π u Pj keep⟩

def C45_2_self : Prop :=
  ∀ (feas : Set Speech.Models.Regime) (g H : ℝ), Speech.Models.Regime.court ∈ feas →
    ¬ (Speech.Models.regimeM feas g H).Justified .censor

theorem C45_2_self_iff : C45_2_self ↔ True :=
  ⟨fun _ => trivial, fun _ _ g H h => Speech.Models.censor_not_justified h g H⟩

def C45_3 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (k t : W.Being) (D : Set W.Being), C.Justified l → l' ∈ C.feasible →
    Speech.InterestedCensor C l l' k t → Speech.DirectHarmOnly C l l' t D →
    ∃ c ∈ D, c ≠ t ∧ ∃ φ, Chooser φ ∧ C.expect φ l' c < C.expect φ l c

theorem C45_3_iff (C : Contract W) : C45_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ h hf hc hD => Speech.speech_boundary h hf hc hD⟩

def C45_4 : Prop :=
  ∀ (feas : Set Speech.Models.Regime) (g H : ℝ), (Speech.Models.regimeM feas g H).Superior .court .censor

theorem C45_4_iff : C45_4 ↔ True :=
  ⟨fun _ => trivial, fun _ feas g H => Speech.Models.court_superior_censor feas g H⟩

def C45_5 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (a d : W.Being) (D : Set W.Being), C.Justified l → l' ∈ C.feasible →
    Speech.Exposure C l l' a d → Speech.DirectHarmOnly C l l' d D →
    ∃ c ∈ D, c ≠ d ∧ ∃ φ, Chooser φ ∧ C.expect φ l' c < C.expect φ l c

theorem C45_5_iff (C : Contract W) : C45_5 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ h hf he hD => Speech.privacy_boundary h hf he hD⟩

def C45_7 (C : Contract W) : Prop :=
  ∀ (E : Concentration.Exposure C) (lPub lCh : C.Law) (v H c θ A m : ℝ),
    E.Gives lPub v (if m ≤ θ * A then v else v - H) → (∀ s b, C.welfare lCh s b = v - c) → 0 < c →
    (C.Prefers lCh lPub ↔ (θ * A < m ∧ c ≤ E.p * H))

theorem C45_7_iff (C : Contract W) : C45_7 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ _ hPub hCh hc => AIGovernance.infohazard_boundary _ hPub hCh hc⟩

def C45_7_disc (C : Contract W) : Prop :=
  ∀ (lOff lCls : C.Law) (k t : W.Being), lCls ∈ C.feasible → Speech.InterestedCensor C lOff lCls k t →
    Speech.DirectHarmOnly C lOff lCls t ∅ → ¬ C.Justified lOff

theorem C45_7_disc_iff (C : Contract W) : C45_7_disc C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ hf hc hD => AIGovernance.discretion_not_justified hf hc hD⟩

def C45_7_gen (C : Contract W) : Prop :=
  ∀ (ctrl : W.Being → Prop), (∀ s b, C.bad s b → ctrl b) → ∀ x y : W.Being, W.actor x → W.actor y →
    ctrl x ∧ 0 < Contract.pBad C x ∧ Contract.pBad C x = Contract.pBad C y

theorem C45_7_gen_iff (C : Contract W) (hE : C.EqualBadChance) : C45_7_gen C ↔ True :=
  ⟨fun _ => trivial, fun _ _ h _ _ hx hy => AIGovernance.restriction_general hE h hx hy⟩

def C45_8 (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (l l' : C.Law) (k t : W.Being), l' ∈ C.feasible → Speech.InterestedCensor C l l' k t →
    D.Only l l' t → ¬ C.Justified l

theorem C45_8_iff (C : Contract W) : C45_8 C ↔ True :=
  ⟨fun _ => trivial, fun _ D _ _ _ _ hf hc hD => EducationII.viewpoint_not_justified D hf hc hD⟩

end A45

end Const
end Qual
end Clauses
end Lex
