import Lex.Sanctions
import Lex.PersonalRights
import Lex.Speech
import Lex.Bottlenecks

open Finset Filter

namespace Lex.SpecialPart

open Contract (superior_irrefl not_superior_of_lt superior_of_paretoBetter Ledger HarmInBadHands)
open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff)
open CriminalGeneral (AwardDeters awardDeters_iff awardDeters_harm awardDeters_mono no_claimant ListedA
  listedA_of_listed listedA_no_claimant listed_of_untraced listed_of_judgmentProof listedA_no_claimant_wanted band_iff
  least_le_harm_iff band_prob_iff)
open Proportionality (grade2_iff)

section BandVeil

variable {W : World} {C : Contract W} {R : Type}

theorem harmSevere_of_band (D : Criminal.DeterCase C R) (hw : D.wV = D.wA) (hph : D.pen ≤ D.harm) :
    D.HarmSevere :=
  ⟨hw.le, by rw [hw]; linarith⟩

theorem listing_superior (D : Criminal.DeterCase C R) {r : R} (hd : D.Deters r) (hw : D.wV = D.wA)
    (hph : D.pen ≤ D.harm) (hp : D.Pays r) : C.Superior (D.law r) (D.law D.never) :=
  D.superior hd (harmSevere_of_band D hw hph) hp

theorem unlisted_not_justified (D : Criminal.DeterCase C R) {r : R} (hd : D.Deters r) (hw : D.wV = D.wA)
    (hph : D.pen ≤ D.harm) (hp : D.Pays r) : ¬ C.Justified (D.law D.never) :=
  D.never_not_justified hd (harmSevere_of_band D hw hph) hp

end BandVeil

section Grading

theorem witness_spared_iff (g p p' S1 S2 : ℝ) : g - p' * S2 ≤ g - p * S1 ↔ p * S1 ≤ p' * S2 := by
  constructor <;> intro h <;> linarith

theorem cap_invites_greater {g p p' Smax S2 : ℝ} (hp' : 0 ≤ p') (hpp : p' < p) (hS : 0 < Smax) (hS2 : S2 ≤ Smax) :
    g - p * Smax < g - p' * S2 := by
  have h1 : p' * S2 ≤ p' * Smax := mul_le_mul_of_nonneg_left hS2 hp'
  have h2 : p' * Smax < p * Smax := mul_lt_mul_of_pos_right hpp hS
  linarith

theorem sparing_needs_steeper {g p p' S1 S2 : ℝ} (hp' : 0 < p') (hpp : p' < p) (hS1 : 0 < S1)
    (h : g - p' * S2 ≤ g - p * S1) : S1 < S2 := by
  have h0 : p * S1 ≤ p' * S2 := (witness_spared_iff g p p' S1 S2).1 h
  by_contra hc
  have h1 : p' * S2 ≤ p' * S1 := mul_le_mul_of_nonneg_left (not_lt.1 hc) hp'.le
  have h2 : p' * S1 < p * S1 := mul_lt_mul_of_pos_right hpp hS1
  linarith

end Grading

section Life

noncomputable def killHarm (πn πr h : ℝ) : CriminalGeneral.Mind → ℝ
  | .none => 0
  | .negligence => πn * h
  | .recklessness => πr * h
  | .knowledge => h
  | .purpose => h

theorem homicide_grading {πn πr h : ℝ} (hh : 0 < h) (h0 : 0 < πn) (h1 : πn < πr) (h2 : πr < 1)
    (L : CriminalGeneral.Mind → ℝ) (l1 : L .none < L .negligence) (l2 : L .negligence < L .recklessness)
    (l3 : L .recklessness < L .knowledge) (l4 : L .knowledge ≤ L .purpose) :
    Proportionality.MarginalDeterrence (killHarm πn πr h) L :=
  CriminalGeneral.mpc_grading _ L (show (0 : ℝ) < πn * h from mul_pos h0 hh)
    (show πn * h < πr * h from mul_lt_mul_of_pos_right h1 hh)
    (show πr * h < h by nlinarith) rfl l1 l2 l3 l4

theorem killing_listed (a : CriminalGeneral.Act) (hg : 0 < a.g) : ListedA a True 0 :=
  listedA_no_claimant a trivial hg

variable {W : World} {C : Contract W}

theorem onRequest_not_offence {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    (D : Disapproval C) {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b) (hx : ¬ C.free l b x)
    (hf : lift l b x ∈ C.feasible) (hD : D.Only l (lift l b x) b) (hu : Criminal.OfUse C lift l b x) :
    ¬ C.WeighedFreedomStrict compt lift l :=
  Criminal.criminalizing_not_weighedStrict hb hx hf (Criminal.selfRegarding_of_disapproval D hD) hu

theorem least_indep_harm {a b : CriminalGeneral.Act} (hg : a.g = b.g) (hp : a.p = b.p) (hπ : a.π = b.π) :
    a.least = b.least := by
  unfold CriminalGeneral.Act.least
  rw [hg, hp, hπ]

theorem diluted_underdeters (a : CriminalGeneral.Act) (hg : 0 < a.g) {k : ℝ} (hk : 1 < k) :
    ¬ a.Deters (a.least / k) := by
  rw [a.deters_iff]
  have hl : 0 < a.least := div_pos hg a.pπ_pos
  have : a.least / k < a.least := div_lt_self hl hk
  intro h
  linarith

noncomputable def delHarm (h k : ℝ) : Bool → ℝ := fun last => if last then h else h / k

theorem copy_harm_lt {h k : ℝ} (hh : 0 < h) (hk : 1 < k) : delHarm h k false < delHarm h k true := by
  simp only [delHarm, Bool.false_eq_true, ite_false, ite_true]
  exact div_lt_self hh hk

theorem deletion_marginal_iff {h k : ℝ} (hh : 0 < h) (hk : 1 < k) (L : Bool → ℝ) :
    Proportionality.MarginalDeterrence (delHarm h k) L ↔ L false < L true :=
  grade2_iff _ L (copy_harm_lt hh hk)

end Life

section Body

variable (a : CriminalGeneral.Act)

theorem property_reading_gap {v : ℝ} (hv : a.p * a.π * v < a.g) (hg : a.g ≤ a.p * a.π * a.h) (hA : a.h ≤ a.A) :
    ¬ AwardDeters a v ∧ a.TortSuffices := by
  refine ⟨fun h => ?_, ?_⟩
  · have h0 : a.g ≤ a.p * a.π * min v a.A := h
    have h1 : a.p * a.π * min v a.A ≤ a.p * a.π * v := mul_le_mul_of_nonneg_left (min_le_left _ _) a.pπ_pos.le
    exact absurd (h0.trans h1) (not_le.2 hv)
  · show a.g ≤ a.p * a.π * min a.h a.A
    rw [min_eq_left hA]
    exact hg

theorem alteration_listed (hg : 0 < a.g) : ListedA a True 0 :=
  listedA_no_claimant a trivial hg

end Body

section Liberty

theorem release_iff (γ p d d' S S' : ℝ) :
    γ * d' - p * S' ≤ γ * d - p * S ↔ γ * (d' - d) ≤ p * (S' - S) := by
  rw [mul_sub, mul_sub]
  constructor <;> intro h <;> linarith

theorem flat_never_releases {γ p d d' S : ℝ} (hγ : 0 < γ) (hd : d < d') : γ * d - p * S < γ * d' - p * S := by
  have := mul_lt_mul_of_pos_left hd hγ
  linarith

theorem rising_releases {γ p σ d d' : ℝ} (hd : d ≤ d') (hσ : γ ≤ p * σ) :
    γ * d' - p * (σ * d') ≤ γ * d - p * (σ * d) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hσ)]

variable {W : World} {C : Contract W}

theorem unconsented_copy_dilutes {W' : World} {C' : Contract W'} {h : W.Being} {h' : W'.Being}
    (hh : W.kind h = .human) (hs : W.Single h) (hh' : W'.kind h' = .human) (hs' : W'.Single h') (hnorm : C.chance h = C'.chance h') {b : W.Being}
    {b' : W'.Being} (hb : W.kind b ≠ .animal) (hb' : W'.kind b' ≠ .animal) (hk : copies b < copies b') :
    C'.chance b' < C.chance b :=
  Lineages.fork_dilutes hh hs hh' hs' hnorm hb hb' hk

theorem confinement_at_will_rejected {lA lK : C.Law} {k t : W.Being} (h : Contract.HarmInBadHands C lA lK k t)
    (hK : lK ∈ C.feasible) : ¬ C.Justified lA :=
  h.not_justified hK

end Liberty

section Sexual

structure Encounter where
  consent : Prop
  capacity : Prop
  deceived : Prop
  coerced : Prop
  forced : Prop

def Encounter.Valid (e : Encounter) : Prop := e.consent ∧ e.capacity ∧ ¬ e.deceived ∧ ¬ e.coerced

def consentElement (e : Encounter) : Prop := ¬ e.Valid

def forceElement (e : Encounter) : Prop := e.forced ∧ ¬ e.Valid

theorem forceElement_sub (e : Encounter) (h : forceElement e) : consentElement e := h.2

theorem force_element_misses :
    ∃ e : Encounter, consentElement e ∧ ¬ forceElement e :=
  ⟨⟨False, True, False, False, False⟩, fun h => h.1, fun h => h.1⟩

theorem deceit_misses : ∃ e : Encounter, e.consent ∧ consentElement e ∧ ¬ forceElement e :=
  ⟨⟨True, True, True, False, False⟩, trivial, fun h => h.2.2.1 trivial, fun h => h.1⟩

theorem incapacity_misses : ∃ e : Encounter, e.consent ∧ consentElement e ∧ ¬ forceElement e :=
  ⟨⟨True, False, False, False, False⟩, trivial, fun h => h.2.1, fun h => h.1⟩

theorem force_only_overreaches : ∃ e : Encounter, e.forced ∧ e.Valid :=
  ⟨⟨True, True, False, False, True⟩, trivial, trivial, trivial, not_false, not_false⟩

variable {W : World} {C : Contract W}

theorem consensual_not_offence {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    (D : Disapproval C) {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b) (hx : ¬ C.free l b x)
    (hf : lift l b x ∈ C.feasible) (hD : D.Only l (lift l b x) b) (hu : Criminal.OfUse C lift l b x) :
    ¬ C.WeighedFreedomStrict compt lift l :=
  Criminal.criminalizing_not_weighedStrict hb hx hf (Criminal.selfRegarding_of_disapproval D hD) hu

end Sexual

section Property

theorem liability_invites_theft {p v : ℝ} (hp : p < 1) (hv : 0 < v) : p * v < v := by
  nlinarith

theorem theft_deterred_iff {p v S : ℝ} : v ≤ p * (v + S) ↔ (1 - p) * v ≤ p * S :=
  Sanctions.confiscation_deters_iff

theorem kicker_le_value_iff {p v : ℝ} (hp : 0 < p) (hv : 0 < v) : (1 - p) * v / p ≤ v ↔ 1 / 2 ≤ p := by
  rw [div_le_iff₀ hp]
  constructor
  · intro h
    by_contra hc
    have hc' : p < 1 / 2 := not_le.1 hc
    have : 0 < (1 - 2 * p) * v := mul_pos (by linarith) hv
    nlinarith
  · intro h
    nlinarith

theorem receiving_deters_iff {R p S pr Sr : ℝ} : R - pr * Sr ≤ p * S ↔ R ≤ p * S + pr * Sr := by
  constructor <;> intro h <;> linarith

theorem receiving_reaches {p S pr Sr : ℝ} (h : 0 < pr * Sr) :
    ∃ R, p * S < R ∧ R - pr * Sr ≤ p * S :=
  ⟨p * S + pr * Sr, by linarith, by linarith⟩

end Property

section Computer

theorem disclosure_test_iff (ρ H ha : ℝ) : 0 ≤ ρ * H - ha ↔ ha ≤ ρ * H := sub_nonneg

theorem impersonation_grading {hf hd : ℝ} (hpos : 0 < hd) (L : Bool → ℝ) :
    Proportionality.MarginalDeterrence (fun imp => if imp then hf + hd else hf) L ↔ L false < L true :=
  grade2_iff _ L (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith)

end Computer

section Honour

theorem defamation_listed_only_malice (a : CriminalGeneral.Act) {m : Prop} (hl : a.Listed m) (hp : a.p = 1)
    (hA : a.h ≤ a.A) : m ∧ a.π * a.h < a.g :=
  a.listed_solvent hl hp hA

variable {W : World} {C : Contract W}

theorem civil_first (L : Ledger C) {lT lP : C.Law} (hl : lT ∈ C.feasible) (hact : C.act lT = C.act lP)
    (hb : ∀ s b, L.burden lT s b ≤ L.burden lP s b) (hr : ∀ s b, L.receipt lP s b ≤ L.receipt lT s b)
    (hlt : ∃ s b, L.burden lT s b < L.burden lP s b) : ¬ C.Justified lP :=
  CriminalGeneral.nonmonetary_not_justified L hl hact hb hr hlt

theorem office_defamation_rejected {l l' : C.Law} {k t : W.Being} (hf : l' ∈ C.feasible)
    (hc : Speech.InterestedCensor C l l' k t) (hD : Speech.DirectHarmOnly C l l' t ∅) : ¬ C.Justified l :=
  Speech.not_justified_censorship hf hc hD

end Honour

section Justice

theorem perjury_harm_mono {δ δ' H : ℝ} (hH : 0 < H) (h : δ < δ') : δ * H < δ' * H :=
  mul_lt_mul_of_pos_right h hH

theorem perversion_ge_perjury {e δ H : ℝ} (hH : 0 ≤ H) (h : e + δ ≤ 1) : δ * H ≤ (1 - e) * H :=
  mul_le_mul_of_nonneg_right (by linarith) hH

theorem false_accusation_grading {c ε S S' : ℝ} (hε : 0 < ε) (h : S < S') : c + ε * S < c + ε * S' := by
  have := mul_lt_mul_of_pos_left h hε
  linarith

variable {W : World} {C : Contract W}

theorem perjury_offence_superior (F : Windfalls C) {lN lO : C.Law} {o v : W.Being} {G : C.State → ℝ}
    (hG : ∀ s, 0 ≤ G s) (hpos : ∃ s, 0 < G s)
    (hgo : ∀ s, F.gets lO s o = F.gets lN s o - G s) (hwo : ∀ s, F.windfall lO s o = F.windfall lN s o - G s)
    (hv : ∀ s, C.welfare lO s v = C.welfare lN s v + G s)
    (hrest : ∀ s b, b ≠ o → b ≠ v → C.welfare lO s b = C.welfare lN s b) : C.Superior lO lN :=
  Sanctions.confiscation_superior F hG hpos hgo hwo hv hrest

end Justice

section Corruption

theorem bribe_window_iff {σo V : ℝ} : (∃ B, σo ≤ B ∧ B ≤ V) ↔ σo ≤ V :=
  ⟨fun ⟨_, h1, h2⟩ => h1.trans h2, fun h => ⟨σo, le_rfl, h⟩⟩

theorem symmetric_silence {q Sc c : ℝ} (hq : 0 ≤ q) (hS : 0 ≤ Sc) (hc : 0 < c) : -(q * Sc) - c < 0 := by
  nlinarith [mul_nonneg hq hS]

theorem asymmetric_reports_iff {q B c : ℝ} : 0 ≤ q * B - c ↔ c ≤ q * B := sub_nonneg

theorem harassment_deterred_iff {q B So : ℝ} : B - q * (So + B) ≤ 0 ↔ (1 - q) * B ≤ q * So := by
  rw [show B - q * (So + B) = (1 - q) * B - q * So by ring]
  exact sub_nonpos

theorem collusive_no_report {q B V c : ℝ} (hq : 0 ≤ q) (hBV : B ≤ V) (hc : 0 ≤ c) : q * (B - V) - c ≤ 0 := by
  nlinarith [mul_nonneg hq (sub_nonneg.2 hBV)]

theorem vote_sale_externality {m N πv x : ℝ} (hm : 0 < m) :
    (∃ b, πv * x < b ∧ m * b < N * x) ↔ m * (πv * x) < N * x := by
  constructor
  · rintro ⟨b, h1, h2⟩
    have := mul_lt_mul_of_pos_left h1 hm
    linarith
  · intro h
    refine ⟨(πv * x + N * x / m) / 2, ?_, ?_⟩
    · have : πv * x < N * x / m := by rw [lt_div_iff₀ hm]; linarith
      linarith
    · have e : m * ((πv * x + N * x / m) / 2) = (m * (πv * x) + N * x) / 2 := by
        field_simp
      rw [e]
      linarith

variable {W : World} {C : Contract W}

theorem bribery_rejected {lB lK : C.Law} {k t : W.Being} (h : Contract.HarmInBadHands C lB lK k t)
    (hK : lK ∈ C.feasible) : ¬ C.Justified lB :=
  h.not_justified hK

end Corruption

section Safety

theorem diffuse_no_suit {h c n : ℝ} (hn : 0 < n) (h' : h < c * n) : h / n < c := by
  rw [div_lt_iff₀ hn]
  exact h'

end Safety

section Capabilities

theorem capability_damages_fail {θ A m : ℝ} (hθ : 0 ≤ θ) (hm : θ * A < m) (D : ℝ) :
    Bottlenecks.recover θ D A < m :=
  Bottlenecks.undeterred hθ hm D

theorem after_catastrophe {m : ℝ} (hm : 0 < m) (D A : ℝ) : Bottlenecks.recover 0 D A < m :=
  Bottlenecks.unrecoverable hm D A

theorem slip_grading {s s' H : ℝ} (hH : 0 < H) (hs : s < s') (L : Bool → ℝ) :
    Proportionality.MarginalDeterrence (fun big => if big then s' * H else s * H) L ↔ L false < L true :=
  grade2_iff _ L (by simp only [Bool.false_eq_true, ite_false, ite_true]; exact mul_lt_mul_of_pos_right hs hH)

end Capabilities

section Order

variable {W : World} {C : Contract W}

theorem sedition_rejected {l l' : C.Law} {k t : W.Being} (hf : l' ∈ C.feasible)
    (hc : Speech.InterestedCensor C l l' k t) (hD : Speech.DirectHarmOnly C l l' t ∅) : ¬ C.Justified l :=
  Speech.not_justified_censorship hf hc hD

theorem misconduct_disclosure_protected {l l' : C.Law} {k t : W.Being} (hc : Speech.InterestedCensor C l l' k t)
    (hD : Speech.DirectHarmOnly C l l' t ∅) : C.Superior l' l :=
  Speech.censorship_superior hc hD

theorem membership_not_offence (L : Ledger C) {lS lA : C.Law} (hl : lS ∈ C.feasible) (hact : C.act lS = C.act lA)
    (hb : ∀ s b, L.burden lS s b ≤ L.burden lA s b) (hr : ∀ s b, L.receipt lA s b ≤ L.receipt lS s b)
    (hlt : ∃ s b, L.burden lS s b < L.burden lA s b) : ¬ C.Justified lA :=
  CriminalGeneral.association_not_justified L hl hact hb hr hlt

end Order

section Environment

variable (a : CriminalGeneral.Act)

theorem environment_listed_legit {m : Prop} (hl : a.Listed m) (hw : a.g ≤ a.π * a.h) :
    a.p < 1 ∨ a.p * a.π * a.A < a.g :=
  a.listed_legit hl hw

theorem later_generations_listed (hw : a.g ≤ a.π * a.h) (hg : 0 < a.g) : ListedA a False 0 :=
  listedA_no_claimant_wanted a hw hg

end Environment

section Manipulation

variable {W : World} {C : Contract W}

theorem manipulation_permitted_rejected {lA lR : C.Law} {k t : W.Being} (h : Contract.HarmInBadHands C lA lR k t)
    (hR : lR ∈ C.feasible) : ¬ C.Justified lA :=
  h.not_justified hR

end Manipulation

section Models

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

def commitsK (l : Bool) (s : Fin 3 × Bool) : Bool := decide (s.1 = 0) && (!l || !s.2)

def convK (l : Bool) (s : Fin 3 × Bool) : Bool := l && decide (s.1 = 0) && !s.2

noncomputable def wK (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if b = 0 then 0 - (if convK l s = true then 1 else 0)
  else if b = 1 then 0 - (if commitsK l s = true then 2 else 0) else 0

noncomputable abbrev cK : Contract (Worlds.pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Bool Bool Unit wK (fun _ _ _ => ()) (fun _ _ => True)

noncomputable def caseK : Criminal.DeterCase (cK (kd := kd) (hna := hna)) Bool where
  offender := 0
  victim := 1
  offender_actor := trivial
  offender_ne_victim := show (0 : Fin 3) ≠ 1 by decide
  law := id
  law_feasible _ := Set.mem_univ _
  never := false
  wA := 0
  wV := 0
  pen := 1
  harm := 2
  pen_pos := one_pos
  harm_pos := two_pos
  commits l s := commitsK l s = true
  convicted l s := convK l s = true
  never_convicts s := by simp [convK]
  welfare_offender l s := by
    show wK l s 0 = _
    by_cases h : convK l s = true <;> simp [wK, h]
  welfare_victim l s := by
    show wK l s 1 = _
    by_cases h : commitsK l s = true <;> simp [wK, h]
  welfare_other l s b h0 h1 := by
    show wK l s b = wK false s b
    fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [wK]

theorem listing_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (D : Criminal.DeterCase C Bool), BadMinority C ∧ D.Deters true ∧
      D.wV = D.wA ∧ D.pen ≤ D.harm ∧ D.Pays true ∧ C.Justified (D.law true) ∧ ¬ C.Justified (D.law D.never) := by
  let D := caseK (kd := kd) (hna := hna)
  have hd : D.Deters true := by
    intro s h
    have h' : commitsK true s = true := h
    show commitsK false s = true
    simp only [commitsK, Bool.and_eq_true, Bool.not_true, Bool.false_or, Bool.not_false, Bool.true_or,
      and_true] at h' ⊢
    exact h'.1
  have hw : D.wV = D.wA := rfl
  have hph : D.pen ≤ D.harm := by show (1 : ℝ) ≤ 2; norm_num
  have hp : D.Pays true := by
    simp [D, Criminal.DeterCase.Pays, Criminal.DeterCase.pConv, Criminal.DeterCase.pPrev, caseK, convK, commitsK]
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    norm_num
  have hsup := listing_superior D hd hw hph hp
  exact ⟨cK, D, mk3_badMinority _ _ _, hd, hw, hph, hp,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), unlisted_not_justified D hd hw hph hp⟩

def commitsB (l : Bool) (s : Fin 3 × Fin 3) : Bool := decide (s.1 = 0) && (!l || decide (s.2 = 0))

def convB (l : Bool) (s : Fin 3 × Fin 3) : Bool := l && decide (s.1 = 0) && decide (s.2 = 0)

noncomputable def wB (l : Bool) (s : Fin 3 × Fin 3) (b : Fin 3) : ℝ :=
  if b = 0 then 0 - (if convB l s = true then 3 else 0)
  else if b = 1 then 0 - (if commitsB l s = true then 2 else 0) else 0

noncomputable abbrev cB : Contract (Worlds.pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) (Fin 3) Bool Unit wB (fun _ _ _ => ()) (fun _ _ => True)

noncomputable def caseB : Criminal.DeterCase (cB (kd := kd) (hna := hna)) Bool where
  offender := 0
  victim := 1
  offender_actor := trivial
  offender_ne_victim := show (0 : Fin 3) ≠ 1 by decide
  law := id
  law_feasible _ := Set.mem_univ _
  never := false
  wA := 0
  wV := 0
  pen := 3
  harm := 2
  pen_pos := by norm_num
  harm_pos := two_pos
  commits l s := commitsB l s = true
  convicted l s := convB l s = true
  never_convicts s := by simp [convB]
  welfare_offender l s := by
    show wB l s 0 = _
    by_cases h : convB l s = true <;> simp [wB, h]
  welfare_victim l s := by
    show wB l s 1 = _
    by_cases h : commitsB l s = true <;> simp [wB, h]
  welfare_other l s b h0 h1 := by
    show wB l s b = wB false s b
    fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [wB]

theorem cK_eq : cK (kd := kd) (hna := hna) = CriminalGeneral.mkDeter (kd := kd) (hna := hna) Bool 1 2 commitsK convK :=
  rfl

theorem cB_eq : cB (kd := kd) (hna := hna) = CriminalGeneral.mkDeter (kd := kd) (hna := hna) (Fin 3) 3 2 commitsB convB :=
  rfl

theorem band_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (D : Criminal.DeterCase C Bool), BadMinority C ∧ D.Deters true ∧
      D.wV = D.wA ∧ D.harm < D.pen ∧ D.Pays true ∧ ¬ D.HarmSevere ∧
      (∀ T, C.value T id (D.law D.never) < C.value T id (D.law true)) ∧
      (∀ T, C.value T (fun x => min x (-2)) (D.law true) < C.value T (fun x => min x (-2)) (D.law D.never)) ∧
      C.Justified (D.law D.never) := by
  let D := caseB (kd := kd) (hna := hna)
  have hd : D.Deters true := by
    intro s h
    have h' : commitsB true s = true := h
    show commitsB false s = true
    simp only [commitsB, Bool.and_eq_true, Bool.not_true, Bool.false_or, Bool.not_false, Bool.true_or,
      and_true] at h' ⊢
    exact h'.1
  have hp : D.Pays true := by
    simp [D, Criminal.DeterCase.Pays, Criminal.DeterCase.pConv, Criminal.DeterCase.pPrev, caseB, convB, commitsB]
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num
  have hns : ¬ D.HarmSevere := fun h => by
    have := h.finish
    change (0 : ℝ) - 2 ≤ 0 - 3 at this
    norm_num at this
  have hid : ∀ T, (cB (kd := kd) (hna := hna)).value T id false < (cB (kd := kd) (hna := hna)).value T id true :=
    fun T => by
      rw [mk3_value, mk3_value]
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, wB, convB, commitsB]
      norm_num
  have hmin : ∀ T, (cB (kd := kd) (hna := hna)).value T (fun x => min x (-2)) true <
      (cB (kd := kd) (hna := hna)).value T (fun x => min x (-2)) false := fun T => by
    rw [mk3_value, mk3_value]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, wB, convB, commitsB]
    norm_num
  exact ⟨cB, D, mk3_badMinority _ _ _, hd, rfl, by show (2 : ℝ) < 3; norm_num, hp, hns, hid, hmin,
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min (-2)) (Filter.Eventually.of_forall hmin))⟩

noncomputable def σDC (v : Fin 5) (l : Bool) (s : Fin 4) (b : Fin 5) : ℝ :=
  (if b = v ∧ (s = 0 ∨ (s = 1 ∧ l = false)) then 3 / 2 else 0) + (if b = 0 ∧ s = 0 ∧ l = true then 1 else 0)

theorem σDC_nonneg (v : Fin 5) (l : Bool) (s : Fin 4) (b : Fin 5) : 0 ≤ σDC v l s b := by
  unfold σDC
  split_ifs <;> norm_num

noncomputable abbrev cDC (v : Fin 5) : Contract Lineages.M.world :=
  Lineages.M.con Bool (σDC v) (σDC_nonneg v) fun _ _ => True

theorem dilution_model :
    Lineages.M.world.kind 3 = .ai ∧ copies (W := Lineages.M.world) (3 : Fin 5) = 2 ∧
      Lineages.M.world.kind 2 = .human ∧
      (∀ T, (cDC 2).value T id false < (cDC 2).value T id true) ∧ (cDC 2).Justified true ∧
      (∀ T, (cDC 3).value T id true < (cDC 3).value T id false) ∧ (cDC 3).Justified false := by
  have h2 : ∀ T, (cDC 2).value T id false < (cDC 2).value T id true := fun T => by
    unfold Contract.value
    rw [Lineages.M.upto_all]
    simp [σDC, Lineages.M.chanceM, Fin.sum_univ_four, Fin.sum_univ_five]
    norm_num
  have h3 : ∀ T, (cDC 3).value T id true < (cDC 3).value T id false := fun T => by
    unfold Contract.value
    rw [Lineages.M.upto_all]
    simp [σDC, Lineages.M.chanceM, Fin.sum_univ_four, Fin.sum_univ_five]
    norm_num
  refine ⟨rfl, Lineages.M.copies_ai, rfl, h2, ⟨Set.mem_univ _, fun l' _ => ?_⟩, h3,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall h2)
    · exact superior_irrefl _
  · cases l'
    · exact superior_irrefl _
    · exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall h3)

noncomputable def wBH (l : Bool) (s : Fin 3 × Unit) : Fin 3 → ℝ :=
  if l then (if s.1 = 1 then ![-1, 0, 0] else fun _ => 0) else (if s.1 = 0 then ![0, -2, 0] else fun _ => 0)

theorem harassment_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lA lS : C.Law), BadMinority C ∧ ¬ C.ParetoBetter lA lS ∧
      C.Superior lA lS ∧ C.Justified lA ∧ ¬ C.Justified lS := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wBH (fun _ _ _ => ()) (fun _ _ => True)
  have hsup : C.Superior true false := by
    refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · rw [mk3_value, mk3_value]
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, wBH]
      linarith [hφ.1 (show (-2 : ℝ) ≤ -1 by norm_num)]
    · rw [mk3_value, mk3_value]
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, wBH]
  have hnp : ¬ C.ParetoBetter true false := fun h => by
    have := h.1 ((1 : Fin 3), ()) 0
    change wBH false ((1 : Fin 3), ()) 0 ≤ wBH true ((1 : Fin 3), ()) 0 at this
    norm_num [wBH] at this
  exact ⟨C, true, false, mk3_badMinority _ _ _, hnp, hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), fun hj => hj.2 true (Set.mem_univ _) hsup⟩

noncomputable def wBC (l : Bool) (s : Fin 3 × Unit) : Fin 3 → ℝ :=
  if l = true ∧ s.1 = 0 then ![0, 1, -2] else fun _ => 0

theorem collusive_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lA lS : C.Law), BadMinority C ∧ ¬ C.ParetoBetter lS lA ∧
      C.Superior lS lA ∧ C.Justified lS ∧ ¬ C.Justified lA := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wBC (fun _ _ _ => ()) (fun _ _ => True)
  have hR : Contract.Regressive C true false 0 := fun s b => by
    have e : C.welfare false s b = 0 := by
      show wBC false s b = 0
      simp [wBC]
    exact ⟨fun _ => e.ge, fun _ => e.le⟩
  have hloss : ∃ s b, C.welfare true s b < C.welfare false s b :=
    ⟨((0 : Fin 3), ()), 2, by
      show wBC true ((0 : Fin 3), ()) 2 < wBC false ((0 : Fin 3), ()) 2
      norm_num [wBC]⟩
  have hnet : ∀ᶠ T in atTop, Contract.netGain C true false T ≤ 0 := Filter.Eventually.of_forall fun T => by
    rw [← Contract.value_id_sub, mk3_value, mk3_value]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, wBC]
  have hsup : C.Superior false true := (Contract.superior_iff_of_regressive hR hloss).2 hnet
  have hnp : ¬ C.ParetoBetter false true := fun h => by
    have := h.1 ((0 : Fin 3), ()) 1
    change wBC true ((0 : Fin 3), ()) 1 ≤ wBC false ((0 : Fin 3), ()) 1 at this
    norm_num [wBC] at this
  exact ⟨C, true, false, mk3_badMinority _ _ _, hnp, hsup,
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hsup), fun hj => hj.2 false (Set.mem_univ _) hsup⟩

noncomputable def wMN (l : Bool) (s : Fin 3 × Unit) : Fin 3 → ℝ :=
  if l = false ∧ s.1 = 1 then ![-2, 0, 0] else fun _ => 0

theorem manipulation_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lA lR : C.Law), BadMinority C ∧
      Contract.HarmInBadHands C lA lR 1 0 ∧ C.Justified lR ∧ ¬ C.Justified lA := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wMN (fun _ _ _ => ()) (fun _ _ => True)
  have hH : Contract.HarmInBadHands C false true 1 0 := by
    refine ⟨trivial, fun s => ?_, fun s hs => ?_, fun s b hb => ?_⟩
    · show wMN false s 0 ≤ wMN true s 0
      by_cases h : s.1 = 1 <;> simp [wMN, h]
    · have h1 : s.1 = 1 := (show (1 : Fin 3) = s.1 from hs).symm
      show wMN false s 0 < wMN true s 0
      simp [wMN, h1]
    · show wMN false s b ≤ wMN true s b
      by_cases h : s.1 = 1
      · fin_cases b
        · exact absurd rfl hb
        · simp [wMN, h]
        · simp [wMN, h]
      · simp [wMN, h]
  have hsup := hH.superior
  exact ⟨C, false, true, mk3_badMinority _ _ _, hH,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), hH.not_justified (Set.mem_univ _)⟩

noncomputable def wPJ (l : Bool) (s : Fin 3 × Unit) : Fin 3 → ℝ :=
  if l = false ∧ s.1 = 0 then ![0, -2, 0] else fun _ => 0

noncomputable def gainPJ (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l = false ∧ s.1 = 0 ∧ b = 0 then 2 else 0

theorem perjury_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (F : Windfalls C) (lN lO : C.Law) (G : C.State → ℝ), BadMinority C ∧
      (∀ s, F.gets lO s 0 = F.gets lN s 0 - G s) ∧ (∀ s, F.windfall lO s 0 = F.windfall lN s 0 - G s) ∧
      C.Justified lO ∧ ¬ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wPJ (fun _ _ _ => ()) (fun _ _ => True)
  let F : Windfalls C := Windfalls.ofGain C gainPJ (fun l s b => by unfold gainPJ; split_ifs <;> norm_num)
  let G : C.State → ℝ := fun s => if s.1 = 0 then 2 else 0
  have hgo : ∀ s, F.gets true s 0 = F.gets false s 0 - G s := fun s => by
    show wPJ true s 0 + gainPJ true s 0 = wPJ false s 0 + gainPJ false s 0 - G s
    by_cases h : s.1 = 0 <;> simp [wPJ, gainPJ, G, h]
  have hwo : ∀ s, F.windfall true s 0 = F.windfall false s 0 - G s := fun s => by
    show gainPJ true s 0 = gainPJ false s 0 - G s
    by_cases h : s.1 = 0 <;> simp [gainPJ, G, h]
  have hsup : C.Superior true false := by
    refine perjury_offence_superior F (o := 0) (v := 1) (G := G) (fun s => ?_) ⟨((0 : Fin 3), ()), ?_⟩ hgo hwo
      (fun s => ?_) (fun s b h0 h1 => ?_)
    · show 0 ≤ (if s.1 = 0 then (2 : ℝ) else 0)
      split_ifs <;> norm_num
    · show (0 : ℝ) < if ((0 : Fin 3), ()).1 = 0 then 2 else 0
      norm_num
    · show wPJ true s 1 = wPJ false s 1 + G s
      by_cases h : s.1 = 0 <;> simp [wPJ, G, h]
    · show wPJ true s b = wPJ false s b
      fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · by_cases h : s.1 = 0 <;> simp [wPJ, h]
  exact ⟨C, F, false, true, G, mk3_badMinority _ _ _, hgo, hwo,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), fun hj => hj.2 true (Set.mem_univ _) hsup⟩

noncomputable def wCS (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![1, 1, 0] else fun _ => 0

noncomputable def disCS (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if l = true ∧ b = 2 then 3 else 0

theorem consensual_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (D : Disapproval C) (lO lN : C.Law), BadMinority C ∧
      D.Only lO lN 0 ∧ ¬ C.WeighedFreedomStrict (fun _ _ => True) (fun _ _ _ => lN) lO ∧ C.Justified lN ∧
      ¬ C.Justified lO := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wCS (fun _ _ _ => ()) (fun l b => l = true ∨ b ≠ 0)
  let D : Disapproval C :=
    ⟨fun l s b => wCS l s b - disCS l s b, disCS, fun l s b => by unfold disCS; split_ifs <;> norm_num,
      fun l s b => by show wCS l s b = wCS l s b - disCS l s b + disCS l s b; ring⟩
  have hD : D.Only false true 0 := by
    intro s c hc
    show wCS false s c - disCS false s c - (wCS true s c - disCS true s c) ≤ disCS true s c - disCS false s c
    fin_cases c
    · exact absurd rfl hc
    · norm_num [wCS, disCS]
    · norm_num [wCS, disCS]
  have hx : ¬ C.free false 0 () := by
    rintro (h | h)
    · exact Bool.false_ne_true h
    · exact h rfl
  have hu : Criminal.OfUse C (fun _ _ _ => true) false 0 () :=
    ⟨((0 : Fin 3), ()), by show wCS false ((0 : Fin 3), ()) 0 < wCS true ((0 : Fin 3), ()) 0; norm_num [wCS]⟩
  have hsup : C.Superior true false := superior_of_paretoBetter ⟨fun s b => by
      show wCS false s b ≤ wCS true s b
      fin_cases b <;> norm_num [wCS],
    ⟨((0 : Fin 3), ()), 0, by show wCS false ((0 : Fin 3), ()) 0 < wCS true ((0 : Fin 3), ()) 0; norm_num [wCS]⟩⟩
  exact ⟨C, D, false, true, mk3_badMinority _ _ _, hD,
    consensual_not_offence D (fun _ => trivial) hx (Set.mem_univ _) hD hu,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), fun hj => hj.2 true (Set.mem_univ _) hsup⟩

noncomputable def wCS' (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![1, 1, -3] else fun _ => 0

theorem disapproval_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lO lN : C.Law), BadMinority C ∧
      (∀ T, C.value T id lN < C.value T id lO) ∧ C.Justified lO := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wCS' (fun _ _ _ => ()) (fun l b => l = true ∨ b ≠ 0)
  have hid : ∀ T, C.value T id true < C.value T id false := fun T => by
    rw [mk3_value, mk3_value]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, wCS']
  exact ⟨C, false, true, mk3_badMinority _ _ _, hid,
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hid))⟩

end Models

@[deprecated (since := "2026-12-11")] alias AwardDeters := CriminalGeneral.AwardDeters
@[deprecated (since := "2026-12-11")] alias awardDeters_iff := CriminalGeneral.awardDeters_iff
@[deprecated (since := "2026-12-11")] alias awardDeters_harm := CriminalGeneral.awardDeters_harm
@[deprecated (since := "2026-12-11")] alias awardDeters_mono := CriminalGeneral.awardDeters_mono
@[deprecated (since := "2026-12-11")] alias no_claimant := CriminalGeneral.no_claimant
@[deprecated (since := "2026-12-11")] alias ListedA := CriminalGeneral.ListedA
@[deprecated (since := "2026-12-11")] alias listedA_of_listed := CriminalGeneral.listedA_of_listed
@[deprecated (since := "2026-12-11")] alias listedA_no_claimant := CriminalGeneral.listedA_no_claimant
@[deprecated (since := "2026-12-11")] alias listed_of_untraced := CriminalGeneral.listed_of_untraced
@[deprecated (since := "2026-12-11")] alias listed_of_judgmentProof := CriminalGeneral.listed_of_judgmentProof
@[deprecated (since := "2026-12-11")] alias listedA_no_claimant_wanted := CriminalGeneral.listedA_no_claimant_wanted
@[deprecated (since := "2026-12-11")] alias band_iff := CriminalGeneral.band_iff
@[deprecated (since := "2026-12-11")] alias least_le_harm_iff := CriminalGeneral.least_le_harm_iff
@[deprecated (since := "2026-12-11")] alias band_prob_iff := CriminalGeneral.band_prob_iff
@[deprecated (since := "2026-12-11")] alias grade2_iff := Proportionality.grade2_iff
@[deprecated (since := "2026-12-11")] alias copy_pays_iff := Criminal.DeterCase.copy_pays_iff
@[deprecated (since := "2026-12-11")] alias last_pays_iff := Criminal.DeterCase.last_pays_iff

end Lex.SpecialPart
