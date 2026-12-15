import Lex.RuleResidues

open Finset Filter

namespace Lex.RulesAbove

open Contract

section Order

variable {W : World} {C : Contract W}

theorem ruleBase_perm {rules rules' : List (Set C.Law)} (hp : rules.Perm rules')
    (h : ∃ l ∈ C.feasible, ∀ R ∈ rules, l ∈ R) : ruleBase C rules = ruleBase C rules' := by
  have h' : ∃ l ∈ C.feasible, ∀ R ∈ rules', l ∈ R := by
    obtain ⟨l, hl, hR⟩ := h
    exact ⟨l, hl, fun R hR' => hR R (hp.mem_iff.2 hR')⟩
  rw [ruleBase_eq_of_all h, ruleBase_eq_of_all h']
  ext l
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun _ => forall_congr' fun R => imp_congr_left hp.mem_iff

theorem orderL_perm (I : Institutions C) (t : ℝ) {rules rules' : List (Set C.Law)} (hp : rules.Perm rules')
    (h : ∃ l ∈ C.feasible, ∀ R ∈ rules, l ∈ R) : OrderL C I t rules = OrderL C I t rules' := by
  simp only [OrderL, JustifiedRules, ruleBase_perm hp h]

theorem ruleBaseLeast_perm {ι : Type*} {rules rules' : List (C.Law → Set ι)} (hp : rules.Perm rules')
    (h : ∃ l ∈ C.feasible, ∀ br ∈ rules, l ∈ RuleResidues.Meets br) :
    RuleResidues.ruleBaseLeast C rules = RuleResidues.ruleBaseLeast C rules' := by
  have h' : ∃ l ∈ C.feasible, ∀ br ∈ rules', l ∈ RuleResidues.Meets br := by
    obtain ⟨l, hl, hR⟩ := h
    exact ⟨l, hl, fun br hb => hR br (hp.mem_iff.2 hb)⟩
  rw [RuleResidues.ruleBaseLeast_eq h, RuleResidues.ruleBaseLeast_eq h']
  refine ruleBase_perm (hp.map _) ?_
  obtain ⟨l, hl, hR⟩ := h
  refine ⟨l, hl, fun R hR' => ?_⟩
  obtain ⟨br, hb, rfl⟩ := List.mem_map.1 hR'
  exact hR br hb

theorem joint_of_separable {α β γ : Type*} (pP : C.Law → α) (pT : C.Law → β) (pK : C.Law → γ)
    {P T K : Set C.Law} (hP : ∀ l l', pP l = pP l' → l' ∈ P → l ∈ P) (hT : ∀ l l', pT l = pT l' → l' ∈ T → l ∈ T)
    (hK : ∀ l l', pK l = pK l' → l' ∈ K → l ∈ K)
    (hcomb : ∀ a ∈ C.feasible, ∀ b ∈ C.feasible, ∀ c ∈ C.feasible,
      ∃ l ∈ C.feasible, pP l = pP a ∧ pT l = pT b ∧ pK l = pK c)
    (ha : ∃ a ∈ C.feasible, a ∈ P) (hb : ∃ b ∈ C.feasible, b ∈ T) (hc : ∃ c ∈ C.feasible, c ∈ K) :
    ∃ l ∈ C.feasible, ∀ R ∈ [P, T, K], l ∈ R := by
  obtain ⟨a, haF, haP⟩ := ha
  obtain ⟨b, hbF, hbT⟩ := hb
  obtain ⟨c, hcF, hcK⟩ := hc
  obtain ⟨l, hl, h1, h2, h3⟩ := hcomb a haF b hbF c hcF
  refine ⟨l, hl, fun R hR => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact hP l a h1 haP
  · exact hT l b h2 hbT
  · exact hK l c h3 hcK

theorem order_idle_of_separable (I : Institutions C) (t : ℝ) {α β γ : Type*} (pP : C.Law → α) (pT : C.Law → β)
    (pK : C.Law → γ) {P T K : Set C.Law} (hP : ∀ l l', pP l = pP l' → l' ∈ P → l ∈ P)
    (hT : ∀ l l', pT l = pT l' → l' ∈ T → l ∈ T) (hK : ∀ l l', pK l = pK l' → l' ∈ K → l ∈ K)
    (hcomb : ∀ a ∈ C.feasible, ∀ b ∈ C.feasible, ∀ c ∈ C.feasible,
      ∃ l ∈ C.feasible, pP l = pP a ∧ pT l = pT b ∧ pK l = pK c)
    (ha : ∃ a ∈ C.feasible, a ∈ P) (hb : ∃ b ∈ C.feasible, b ∈ T) (hc : ∃ c ∈ C.feasible, c ∈ K)
    {rules' : List (Set C.Law)} (hp : [P, T, K].Perm rules') :
    OrderL C I t [P, T, K] = OrderL C I t rules' :=
  orderL_perm I t hp (joint_of_separable pP pT pK hP hT hK hcomb ha hb hc)

theorem consent_no_conflict {α β : Type*} (pP : C.Law → α) (pT : C.Law → β) {P T : Set C.Law}
    (hP : ∀ l l', pP l = pP l' → l' ∈ P → l ∈ P) (hT : ∀ l l', pT l = pT l' → l' ∈ T → l ∈ T)
    (hcomb : ∀ a ∈ C.feasible, ∀ b ∈ C.feasible, ∃ l ∈ C.feasible, pP l = pP a ∧ pT l = pT b)
    (ha : ∃ a ∈ C.feasible, a ∈ P) (hb : ∃ b ∈ C.feasible, b ∈ T) :
    (∃ l ∈ C.feasible, l ∈ P ∧ l ∈ T) ∧ ruleBase C [P, T] = ruleBase C [T, P] := by
  obtain ⟨a, haF, haP⟩ := ha
  obtain ⟨b, hbF, hbT⟩ := hb
  obtain ⟨l, hl, h1, h2⟩ := hcomb a haF b hbF
  have hj : ∃ l ∈ C.feasible, ∀ R ∈ [P, T], l ∈ R := ⟨l, hl, fun R hR => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · exact hP l a h1 haP
    · exact hT l b h2 hbT⟩
  exact ⟨⟨l, hl, hP l a h1 haP, hT l b h2 hbT⟩, ruleBase_perm (List.Perm.swap T P []) hj⟩

end Order

structure PairModel where
  W : World
  C : Contract W
  lP : C.Law
  lB : C.Law

namespace PairModel

def PermRejected (S : Set PairModel) : Prop :=
  (∀ M ∈ S, M.C.Prefers M.lB M.lP) ∧
    ∃ M ∈ S, ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, M.C.value T φ M.lP < M.C.value T φ M.lB

def BanRejected (S : Set PairModel) : Prop :=
  (∀ M ∈ S, M.C.Prefers M.lP M.lB) ∧
    ∃ M ∈ S, ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, M.C.value T φ M.lB < M.C.value T φ M.lP

theorem permRejected_of_superior {S : Set PairModel} (hne : S.Nonempty)
    (h : ∀ M ∈ S, M.C.Superior M.lB M.lP) : PermRejected S := by
  obtain ⟨M, hM⟩ := hne
  exact ⟨fun M' hM' => (h M' hM').1, M, hM, (h M hM).2⟩

theorem not_permRejected {S : Set PairModel} {M : PairModel} (hM : M ∈ S) (h : ¬ M.C.Prefers M.lB M.lP) :
    ¬ PermRejected S :=
  fun hr => h (hr.1 M hM)

theorem not_banRejected {S : Set PairModel} {M : PairModel} (hM : M ∈ S) (h : ¬ M.C.Prefers M.lP M.lB) :
    ¬ BanRejected S :=
  fun hr => h (hr.1 M hM)

theorem ban_safe_of_weak {S : Set PairModel} {M : PairModel} (hM : M ∈ S) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : ∀ᶠ T in atTop, M.C.value T φ M.lP < M.C.value T φ M.lB) : ¬ BanRejected S := by
  refine not_banRejected hM fun hp => ?_
  obtain ⟨T, h1, h2⟩ := (h.and (hp.apply φ hφ)).exists
  exact absurd h2 (not_le.2 h1)

theorem ban_only {S : Set PairModel} (h : PermRejected S) : ¬ BanRejected S := by
  obtain ⟨-, M, hM, φ, hφ, hev⟩ := h
  exact ban_safe_of_weak hM hφ hev

theorem split_across {S : Set PairModel} {M₁ M₂ : PairModel} (h₁ : M₁ ∈ S) (hs₁ : M₁.C.Superior M₁.lB M₁.lP)
    (h₂ : M₂ ∈ S) (hs₂ : M₂.C.Superior M₂.lP M₂.lB) : ¬ PermRejected S ∧ ¬ BanRejected S :=
  ⟨not_permRejected h₂ (not_prefers_of_superior hs₂), not_banRejected h₁ (not_prefers_of_superior hs₁)⟩

theorem ban_safe_deep {S : Set PairModel} {M : PairModel} (hM : M ∈ S) {lo hi : ℝ}
    (hB : Banded M.C M.lP M.lB lo hi) (hd : RuleResidues.DeepestLoss M.C M.lP M.lB lo) : ¬ BanRejected S :=
  ban_safe_of_weak hM (chooser_min lo) (RuleResidues.cautious_prefers_ban hB hd)

theorem not_prefers_of_net {M : PairModel} (hnet : ∀ᶠ T in atTop, 0 < netGain M.C M.lP M.lB T) :
    ¬ M.C.Prefers M.lB M.lP := fun hp => by
  obtain ⟨T, h1, h2⟩ := ((netGain_nonpos_of_prefers hp).and hnet).exists
  linarith

def InRegion (M : PairModel) : Prop :=
  ∃ (o : M.W.Being) (G : Finset M.W.Being) (A : ℝ) (hon : M.C.State → ℝ) (lo hi u : ℝ),
    Exception M.C M.lP M.lB o G A hon ∧ Banded M.C M.lP M.lB lo hi ∧ lo < hi ∧
      (∀ s, ¬ M.C.bad s o → hon s ≤ u) ∧ VeilRanked.Region u (pBad M.C o / mass M.C) A

theorem InRegion.superior {M : PairModel} (h : M.InRegion) : M.C.Superior M.lB M.lP := by
  obtain ⟨o, G, A, hon, lo, hi, u, hE, hB, hlh, hu, hreg⟩ := h
  exact VeilRanked.rule_superior_of_region hE hB hlh hu hreg

theorem permRejected_of_region {S : Set PairModel} (hne : S.Nonempty) (h : ∀ M ∈ S, M.InRegion) :
    PermRejected S ∧ ¬ BanRejected S := by
  have hr := permRejected_of_superior hne fun M hM => (h M hM).superior
  exact ⟨hr, ban_only hr⟩

theorem inRegion_certified {M : PairModel} {o : M.W.Being} {G : Finset M.W.Being} {A : ℝ} {hon : M.C.State → ℝ}
    (hE : Exception M.C M.lP M.lB o G A hon) {lo hi : ℝ} (hB : Banded M.C M.lP M.lB lo hi) (hlh : lo < hi)
    {c e S D : ℝ} (hcert : ∀ s, ¬ M.C.bad s o → hon s ≤ PersonalRights.useGain c e S D)
    (hreg : VeilRanked.Region (PersonalRights.useGain c e S D) (pBad M.C o / mass M.C) A) : M.InRegion :=
  ⟨o, G, A, hon, lo, hi, _, hE, hB, hlh, hcert, hreg⟩

theorem inRegion_doom {M : PairModel} {o : M.W.Being} {G : Finset M.W.Being} {A : ℝ} {hon : M.C.State → ℝ}
    (hE : Exception M.C M.lP M.lB o G A hon) {lo hi : ℝ} (hB : Banded M.C M.lP M.lB lo hi) (hlh : lo < hi)
    {c e g D : ℝ} (hj : ∀ s, ¬ M.C.bad s o → hon s ≤ VeilRanked.doomGain c e g D)
    (hreg : VeilRanked.Region (VeilRanked.doomGain c e g D) (pBad M.C o / mass M.C) A) : M.InRegion :=
  ⟨o, G, A, hon, lo, hi, _, hE, hB, hlh, hj, hreg⟩

def DeepSplit (M : PairModel) : Prop :=
  ∃ lo hi : ℝ, Banded M.C M.lP M.lB lo hi ∧ lo < hi ∧ RuleResidues.DeepestLoss M.C M.lP M.lB lo ∧
    ∀ᶠ T in atTop, 0 < netGain M.C M.lP M.lB T

theorem torture_residue {S : Set PairModel} (hne : S.Nonempty) (h : ∀ M ∈ S, M.InRegion ∨ M.DeepSplit) :
    ¬ BanRejected S ∧ (∀ M ∈ S, M.InRegion → M.C.Superior M.lB M.lP) ∧
      (∀ M ∈ S, M.DeepSplit → ¬ M.C.Prefers M.lB M.lP) ∧ (PermRejected S ↔ ∀ M ∈ S, M.InRegion) := by
  obtain ⟨M₀, hM₀⟩ := hne
  have hsafe : ¬ BanRejected S := by
    rcases h M₀ hM₀ with hr | ⟨lo, hi, hB, -, hd, -⟩
    · exact not_banRejected hM₀ (not_prefers_of_superior hr.superior)
    · exact ban_safe_deep hM₀ hB hd
  have hds : ∀ M ∈ S, M.DeepSplit → ¬ M.C.Prefers M.lB M.lP :=
    fun M _ ⟨_, _, _, _, _, hnet⟩ => not_prefers_of_net hnet
  refine ⟨hsafe, fun M _ hr => hr.superior, hds, ⟨fun hr M hM => ?_, fun hall =>
    (permRejected_of_region ⟨M₀, hM₀⟩ hall).1⟩⟩
  rcases h M hM with h1 | h2
  · exact h1
  · exact absurd (hr.1 M hM) (hds M hM h2)

theorem bomb_blocks (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ M : PairModel, M.C.Superior M.lP M.lB ∧ ∀ S, M ∈ S → ¬ PermRejected S := by
  obtain ⟨C, lT, lB, -, -, -, hsup, -, -⟩ := RankedRules.Models.bomb_boundary (kd := kd) (hna := hna)
  exact ⟨⟨_, C, lT, lB⟩, hsup, fun S hS => not_permRejected hS (not_prefers_of_superior hsup)⟩

theorem trolley_blocks (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ M : PairModel, M.C.Superior M.lP M.lB ∧ ∀ S, M ∈ S → ¬ PermRejected S := by
  obtain ⟨C, lP, lK, -, hsup, -, -⟩ := RankedRules.Models.sacrifice_boundary (kd := kd) (hna := hna)
  exact ⟨⟨_, C, lK, lP⟩, hsup, fun S hS => not_permRejected hS (not_prefers_of_superior hsup)⟩

theorem judgmentProof_blocks (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ M : PairModel, M.C.Superior M.lP M.lB ∧ ∀ S, M ∈ S → ¬ PermRejected S := by
  obtain ⟨C, lE, lN, -, hsup, -, -⟩ := RankedRules.Models.judgmentProof_boundary (kd := kd) (hna := hna)
  exact ⟨⟨_, C, lE, lN⟩, hsup, fun S hS => not_permRejected hS (not_prefers_of_superior hsup)⟩

theorem risk_blocks (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ M : PairModel, ¬ M.C.Prefers M.lB M.lP ∧ ¬ M.C.Prefers M.lP M.lB ∧
    ∀ S, M ∈ S → ¬ PermRejected S ∧ ¬ BanRejected S := by
  obtain ⟨C, lC, lL, -, -, hU, hM, -, -⟩ := RankedRules.Models.risk_boundary (kd := kd) (hna := hna)
  have h1 : ¬ C.Prefers lL lC := fun hp => by
    obtain ⟨T, hT⟩ := (hp.apply _ (chooser_min 0)).exists
    exact absurd hT (not_le.2 (hM T))
  have h2 : ¬ C.Prefers lC lL := fun hp => by
    obtain ⟨T, hT⟩ := (hp.apply _ chooser_id).exists
    exact absurd hT (not_le.2 (hU T))
  exact ⟨⟨_, C, lC, lL⟩, h1, h2, fun S hS => ⟨not_permRejected hS h1, not_banRejected hS h2⟩⟩

end PairModel

section Liberty

variable {W : World} {C : Contract W}

theorem protects_of_consent {lL : C.Law}
    (h : ∀ s b, ∀ l' ∈ C.feasible, C.suffering l' s b < C.suffering lL s b → C.consents lL s b) :
    ProtectsExAnte C lL :=
  fun s b l' hl' hlt => Or.inl (h s b l' hl' hlt)

theorem liberty_of_consent (I : Institutions C) {S : Set C.Law} {lC lL : C.Law} (hL : lL ∈ S)
    (hP : VeiledProtects C lL) (hWL : WeighedFreedomStrict C I.competent I.lift lL)
    (hWC : ¬ WeighedFreedomStrict C I.competent I.lift lC) :
    lL ∈ stepFreedom C I S ∧ lC ∉ stepFreedom C I S := by
  have h1 : lL ∈ stepSuffering C S := mem_filterOr hL hP
  exact ⟨mem_filterOr h1 hWL, fun hC => hWC (filterOr_of_exists ⟨lL, h1, hWL⟩ hC)⟩

theorem permission_fails_step1 {lP lB : C.Law} (hB : lB ∈ C.feasible) {s : C.State} {v : W.Being}
    (hsuf : C.suffering lB s v < C.suffering lP s v) (hnc : ¬ C.consents lP s v)
    (hw : C.expWelfare lP v < C.expWelfare lB v)
    (hdeep : ∀ b', expSuffering C lP b' < expSuffering C lB b' → expSuffering C lB b' < expSuffering C lP v) :
    ¬ ProtectsExAnte C lP := fun h => by
  rcases h s v lB hB hsuf with hc | hle | ⟨b', h1, h2⟩
  · exact hnc hc
  · exact absurd hle (not_le.2 hw)
  · exact absurd h2 (not_le.2 (hdeep b' h1))

theorem liberty_fails_veiled {lC lL : C.Law} (hC : lC ∈ C.feasible) (hle : ∀ s b, C.suffering lC s b ≤ C.suffering lL s b)
    {s : C.State} {v : W.Being} (hlt : C.suffering lC s v < C.suffering lL s v) (hnc : ¬ C.consents lL s v) :
    ¬ VeiledProtects C lL :=
  not_veiledProtects_of_lt hC hle hlt hnc

theorem liberty_passes_of_consent {lL : C.Law}
    (h : ∀ l' ∈ C.feasible, ∀ s b, C.suffering l' s b < C.suffering lL s b → C.consents lL s b) :
    VeiledProtects C lL :=
  veiledProtects_of_consent h

theorem consented_risk_kept (I : Institutions C) {S : Set C.Law} {lC lL : C.Law} (hL : lL ∈ S)
    (h : ∀ l' ∈ C.feasible, ∀ s b, C.suffering l' s b < C.suffering lL s b → C.consents lL s b)
    (hWL : WeighedFreedomStrict C I.competent I.lift lL) (hWC : ¬ WeighedFreedomStrict C I.competent I.lift lC) :
    lL ∈ stepFreedom C I S ∧ lC ∉ stepFreedom C I S :=
  liberty_of_consent I hL (liberty_passes_of_consent h) hWL hWC

theorem step1_keeps_ban {S : Set C.Law} {lP lB : C.Law} (hBS : lB ∈ S) (hPB : VeiledProtects C lB)
    (hP : ¬ VeiledProtects C lP) : lB ∈ stepSuffering C S ∧ lP ∉ stepSuffering C S :=
  ⟨mem_filterOr hBS hPB, fun h => hP (filterOr_of_exists ⟨lB, hBS, hPB⟩ h)⟩

end Liberty

end Lex.RulesAbove
