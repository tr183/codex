import Lex.SettledFamilies
import Lex.QuorumSize

namespace Lex
namespace Step1Residues

open Contract Filter ChoicesSettled SettledFamilies

section Pair

variable {W : World} {C : Contract W}

def Harmed (C : Contract W) (l l' : C.Law) (b : W.Being) : Prop :=
  ∃ s, C.suffering l' s b < C.suffering l s b ∧ ¬ C.consents l s b ∧ C.expWelfare l b < C.expWelfare l' b

def Spares (C : Contract W) (l l' : C.Law) (b : W.Being) : Prop :=
  expSuffering C l b < expSuffering C l' b

structure TwoSided (C : Contract W) (lA lN : C.Law) : Prop where
  feas : ∀ k ∈ C.feasible, k = lA ∨ k = lN
  memA : lA ∈ C.feasible
  memN : lN ∈ C.feasible
  sides : ∀ b, (∀ s, C.suffering lN s b ≤ C.suffering lA s b) ∨ (∀ s, C.suffering lA s b ≤ C.suffering lN s b)

theorem TwoSided.symm {lA lN : C.Law} (h : TwoSided C lA lN) : TwoSided C lN lA :=
  ⟨fun k hk => (h.feas k hk).symm, h.memN, h.memA, fun b => (h.sides b).symm⟩

theorem expSuffering_lt {l l' : C.Law} {b : W.Being} (h : ∀ s, C.suffering l s b ≤ C.suffering l' s b)
    {s₀ : C.State} (h₀ : C.suffering l s₀ b < C.suffering l' s₀ b) : expSuffering C l b < expSuffering C l' b :=
  Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (h s) (C.prob_pos s).le)
    ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left h₀ (C.prob_pos s₀)⟩

theorem expSuffering_zero {l : C.Law} {b : W.Being} (h : ∀ s, C.suffering l s b = 0) : expSuffering C l b = 0 := by
  unfold expSuffering
  exact Finset.sum_eq_zero fun s _ => by rw [h s, mul_zero]

theorem TwoSided.spares {lA lN : C.Law} (h : TwoSided C lA lN) {s : C.State} {v : W.Being}
    (hs : C.suffering lA s v < C.suffering lN s v) : Spares C lA lN v := by
  rcases h.sides v with h1 | h1
  · exact absurd (h1 s) (not_le.2 hs)
  · exact expSuffering_lt h1 hs

theorem TwoSided.spares_of_harmed {lA lN : C.Law} (h : TwoSided C lA lN) {a : W.Being} (ha : Harmed C lA lN a) :
    Spares C lN lA a := by
  obtain ⟨s, hs, -, -⟩ := ha
  exact h.symm.spares hs

theorem protects_pair_iff {lA lN : C.Law} (hf : ∀ k ∈ C.feasible, k = lA ∨ k = lN) (hN : lN ∈ C.feasible) :
    ProtectsExAnte C lA ↔
      ∀ a, Harmed C lA lN a → ∃ v, Spares C lA lN v ∧ expSuffering C lA a ≤ expSuffering C lN v := by
  constructor
  · rintro h a ⟨s, hs, hc, hw⟩
    rcases h s a lN hN hs with h | h | ⟨v, h1, h2⟩
    · exact absurd h hc
    · exact absurd h (not_le.2 hw)
    · exact ⟨v, h1, h2⟩
  · intro h s b k hk hlt
    rcases hf k hk with e | e
    · rw [e] at hlt
      exact absurd hlt (lt_irrefl _)
    · rw [e] at hlt ⊢
      by_cases hc : C.consents lA s b
      · exact Or.inl hc
      · by_cases hw : C.expWelfare lN b ≤ C.expWelfare lA b
        · exact Or.inr (Or.inl hw)
        · exact Or.inr (Or.inr (h b ⟨s, hlt, hc, not_le.1 hw⟩))

theorem fails_pair_iff {lA lN : C.Law} (hf : ∀ k ∈ C.feasible, k = lA ∨ k = lN) (hN : lN ∈ C.feasible) :
    ¬ ProtectsExAnte C lA ↔
      ∃ a, Harmed C lA lN a ∧ ∀ v, Spares C lA lN v → expSuffering C lN v < expSuffering C lA a := by
  rw [protects_pair_iff hf hN]
  constructor
  · intro h
    by_contra hne
    refine h fun a ha => ?_
    by_contra hv
    refine hne ⟨a, ha, fun v hsv => ?_⟩
    by_contra hle
    exact hv ⟨v, hsv, not_lt.1 hle⟩
  · rintro ⟨a, ha, hav⟩ h
    obtain ⟨v, hsv, hle⟩ := h a ha
    exact absurd (hav v hsv) (not_lt.2 hle)

theorem TwoSided.one_passes {lA lN : C.Law} (h : TwoSided C lA lN) : ProtectsExAnte C lA ∨ ProtectsExAnte C lN := by
  by_cases hA : ProtectsExAnte C lA
  · exact Or.inl hA
  · right
    obtain ⟨a, ha, hav⟩ := (fails_pair_iff h.feas h.memN).1 hA
    refine (protects_pair_iff h.symm.feas h.symm.memN).2 fun v hv => ⟨a, h.spares_of_harmed ha, ?_⟩
    obtain ⟨s, hs, -, -⟩ := hv
    exact (hav v (h.spares hs)).le

theorem p5_pair {lA lN : C.Law} (hJ : {l | C.Justified l} = {lA, lN}) (hA : ProtectsExAnte C lA)
    (hN : ¬ ProtectsExAnte C lN) : stepP5 C = {lA} := by
  show filterOr C {l | C.Justified l} (ProtectsExAnte C) = {lA}
  rw [hJ]
  exact filterOr_pair hA hN

theorem TwoSided.cascade {lA lN : C.Law} (h : TwoSided C lA lN)
    (hJ : {l | C.Justified l} = {lA, lN}) :
    (¬ ProtectsExAnte C lN → stepP5 C = {lA}) ∧ (¬ ProtectsExAnte C lA → stepP5 C = {lN}) ∧
      (ProtectsExAnte C lA → ProtectsExAnte C lN → stepP5 C = {lA, lN}) := by
  refine ⟨fun hn => p5_pair hJ (h.one_passes.resolve_right hn) hn, fun hn => ?_, fun ha hn => ?_⟩
  · rw [Set.pair_comm] at hJ
    exact p5_pair hJ (h.one_passes.resolve_left hn) hn
  · show filterOr C {l | C.Justified l} (ProtectsExAnte C) = {lA, lN}
    rw [hJ]
    refine ChecksOrder.filterOr_eq_of_const fun _ _ l hl _ => ?_
    rcases hl with hl | hl
    · rw [hl]; exact ha
    · rw [Set.mem_singleton_iff] at hl; rw [hl]; exact hn

theorem spared_only {lA lN : C.Law} {a : W.Being} (hA : ∀ s b, b ≠ a → C.suffering lA s b ≤ C.suffering lN s b)
    {b : W.Being} (hb : Spares C lN lA b) : b = a := by
  by_contra hne
  exact absurd hb (not_lt.2 (expSuffering_le fun s => hA s b hne))

theorem one_target_cascade {lA lN : C.Law} (h : TwoSided C lA lN)
    (hJ : {l | C.Justified l} = {lA, lN}) {a : W.Being} :
    (Harmed C lA lN a → (∀ v, Spares C lA lN v → expSuffering C lN v < expSuffering C lA a) →
        stepP5 C = {lN}) ∧
      ((∀ s b, b ≠ a → C.suffering lA s b ≤ C.suffering lN s b) →
        (∃ v, Harmed C lN lA v ∧ expSuffering C lA a < expSuffering C lN v) → stepP5 C = {lA}) := by
  refine ⟨fun ha hav => (h.cascade hJ).2.1 ((fails_pair_iff h.feas h.memN).2 ⟨a, ha, hav⟩), fun hA hv => ?_⟩
  obtain ⟨v, hv, hlt⟩ := hv
  refine (h.cascade hJ).1 ((fails_pair_iff h.symm.feas h.symm.memN).2 ⟨v, hv, fun b hb => ?_⟩)
  rw [spared_only hA hb]
  exact hlt

theorem two_groups_cascade {lA lN : C.Law} (h : TwoSided C lA lN)
    (hJ : {l | C.Justified l} = {lA, lN}) {α β : ℝ}
    (hα : ∀ b, Spares C lN lA b → expSuffering C lA b = α) (hβ : ∀ b, Spares C lA lN b → expSuffering C lN b = β)
    (ha : ∃ a, Harmed C lA lN a) (hv : ∃ v, Harmed C lN lA v) :
    (β < α → stepP5 C = {lN}) ∧ (α < β → stepP5 C = {lA}) := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨v, hv⟩ := hv
  refine ⟨fun hlt => (h.cascade hJ).2.1 ((fails_pair_iff h.feas h.memN).2 ⟨a, ha, fun w hw => ?_⟩),
    fun hlt => (h.cascade hJ).1 ((fails_pair_iff h.symm.feas h.symm.memN).2 ⟨v, hv, fun w hw => ?_⟩)⟩
  · rw [hβ w hw, hα a (h.spares_of_harmed ha)]
    exact hlt
  · rw [hα w hw, hβ v (h.symm.spares_of_harmed hv)]
    exact hlt

theorem two_groups_tie {lA lN : C.Law} (h : TwoSided C lA lN) {α : ℝ}
    (hα : ∀ b, Spares C lN lA b → expSuffering C lA b = α) (hβ : ∀ b, Spares C lA lN b → expSuffering C lN b = α)
    (hsA : ∃ v, Spares C lA lN v) (hsN : ∃ a, Spares C lN lA a) :
    ProtectsExAnte C lA ∧ ProtectsExAnte C lN := by
  obtain ⟨v, hsv⟩ := hsA
  obtain ⟨a, hsa⟩ := hsN
  refine ⟨(protects_pair_iff h.feas h.memN).2 fun b hb => ⟨v, hsv, ?_⟩,
    (protects_pair_iff h.symm.feas h.symm.memN).2 fun b hb => ⟨a, hsa, ?_⟩⟩
  · rw [hα b (h.spares_of_harmed hb), hβ v hsv]
  · rw [hβ b (h.symm.spares_of_harmed hb), hα a hsa]

theorem graver_of_state {lA lN : C.Law} {a v : W.Being} (h : ∀ s, C.suffering lN s v ≤ C.suffering lA s a)
    {s₀ : C.State} (h₀ : C.suffering lN s₀ v < C.suffering lA s₀ a) : expSuffering C lN v < expSuffering C lA a :=
  Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (h s) (C.prob_pos s).le)
    ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left h₀ (C.prob_pos s₀)⟩

end Pair

section Common

variable {W : World} {C : Contract W}

theorem common_passes {l l' : C.Law} (hf : ∀ k ∈ C.feasible, k = l ∨ k = l') {G : Set W.Being}
    (hout : ∀ s b, b ∉ G → C.suffering l s b = 0) {e e' : ℝ} (he : ∀ b ∈ G, expSuffering C l b = e)
    (he' : ∀ b ∈ G, expSuffering C l' b = e') (hlt : e < e') : ProtectsExAnte C l := by
  intro s b k hk hk'
  rcases hf k hk with h | h
  · rw [h] at hk'
    exact absurd hk' (lt_irrefl _)
  · rw [h] at hk' ⊢
    have hb : b ∈ G := by
      by_contra hb
      rw [hout s b hb] at hk'
      exact absurd hk' (not_lt.2 (C.suffering_nonneg l' s b))
    refine Or.inr (Or.inr ⟨b, ?_, ?_⟩) <;> rw [he b hb, he' b hb]
    · exact hlt
    · exact hlt.le

theorem common_fails {l l' : C.Law} (hf' : l' ∈ C.feasible) {G : Set W.Being}
    (hout : ∀ s b, b ∉ G → C.suffering l s b = 0 ∧ C.suffering l' s b = 0) {e e' : ℝ}
    (he : ∀ b ∈ G, expSuffering C l b = e) (he' : ∀ b ∈ G, expSuffering C l' b = e') (hle : e' ≤ e)
    {x : W.Being} (hx : Harmed C l l' x) : ¬ ProtectsExAnte C l := by
  obtain ⟨s, hs, hc, hw⟩ := hx
  intro h
  rcases h s x l' hf' hs with h | h | ⟨b, h1, -⟩
  · exact hc h
  · exact absurd h (not_le.2 hw)
  · by_cases hb : b ∈ G
    · rw [he b hb, he' b hb] at h1
      exact absurd hle (not_le.2 h1)
    · rw [expSuffering_zero fun s => (hout s b hb).1, expSuffering_zero fun s => (hout s b hb).2] at h1
      exact lt_irrefl _ h1

theorem common_cascade {l l' : C.Law} (hJ : {k | C.Justified k} = {l, l'})
    (hf : ∀ k ∈ C.feasible, k = l ∨ k = l') (hl : l ∈ C.feasible) {G : Set W.Being}
    (hout : ∀ s b, b ∉ G → C.suffering l s b = 0 ∧ C.suffering l' s b = 0) {e e' : ℝ}
    (he : ∀ b ∈ G, expSuffering C l b = e) (he' : ∀ b ∈ G, expSuffering C l' b = e') (hlt : e < e')
    {x : W.Being} (hx : Harmed C l' l x) : stepP5 C = {l} :=
  p5_pair hJ (common_passes hf (fun s b hb => (hout s b hb).1) he he' hlt)
    (common_fails hl (fun s b hb => (hout s b hb).symm) he' he hlt.le hx)

theorem filterOr_none {S : Set C.Law} {P : C.Law → Prop} (h : ∀ k ∈ S, ¬ P k) : filterOr C S P = S :=
  General.Cascade.filterOr_of_none h

theorem common_tie_idle {l l' : C.Law} (hJ : {k | C.Justified k} = {l, l'}) (hl : l ∈ C.feasible)
    (hl' : l' ∈ C.feasible) {G : Set W.Being}
    (hout : ∀ s b, b ∉ G → C.suffering l s b = 0 ∧ C.suffering l' s b = 0) {e : ℝ}
    (he : ∀ b ∈ G, expSuffering C l b = e) (he' : ∀ b ∈ G, expSuffering C l' b = e)
    {x y : W.Being} (hx : Harmed C l l' x) (hy : Harmed C l' l y) :
    ¬ ProtectsExAnte C l ∧ ¬ ProtectsExAnte C l' ∧ stepP5 C = {l, l'} := by
  have h1 := common_fails hl' hout he he' le_rfl hx
  have h2 := common_fails hl (fun s b hb => (hout s b hb).symm) he' he le_rfl hy
  refine ⟨h1, h2, ?_⟩
  show filterOr C {k | C.Justified k} (ProtectsExAnte C) = {l, l'}
  rw [hJ]
  refine filterOr_none fun k hk => ?_
  rcases hk with rfl | hk
  · exact h1
  · rw [Set.mem_singleton_iff] at hk; rw [hk]; exact h2

end Common

section Residues

variable {W : World} {C : Contract W}

theorem cascade_liberty {I : Institutions C} {t : ℝ} {lM lL : C.Law} {b : W.Being} {x : W.Liberty}
    (hJ : {l | C.Justified l} = {lM, lL}) (hf : ∀ k ∈ C.feasible, k = lM ∨ k = lL)
    (hle : ∀ s y, C.suffering lL s y ≤ C.suffering lM s y) (hx : ¬ C.free lM b x) (hlift : I.lift lM b x = lL)
    (hfeas : lL ∈ C.feasible) (hu : ∀ᶠ T in atTop, C.value T id lM ≤ C.value T id lL)
    (hF : WeighedFreedomStrict C I.competent I.lift lL) : C.Cascade I t = {lL} := by
  have hP : VeiledProtects C lL := protective_end_passes_veiled fun k hk s y => by
    rcases hf k hk with rfl | rfl
    · exact hle s y
    · exact le_rfl
  exact (freedom_settles hJ hx hlift hfeas hu hF).2 fun h => h.2 hP

theorem cascade_liberty_step1 {I : Institutions C} {t : ℝ} {lM lL : C.Law}
    (hJ : {l | C.Justified l} = {lM, lL}) (hf : ∀ k ∈ C.feasible, k = lM ∨ k = lL) (hfeas : lL ∈ C.feasible)
    (hle : ∀ s y, C.suffering lL s y ≤ C.suffering lM s y) {y : W.Being} (hy : Harmed C lM lL y) :
    C.Cascade I t = {lL} := by
  have hP : VeiledProtects C lL := protective_end_passes_veiled fun k hk s y => by
    rcases hf k hk with rfl | rfl
    · exact hle s y
    · exact le_rfl
  obtain ⟨s, hs, hc, -⟩ := hy
  rw [Set.pair_comm] at hJ
  exact step1_settles_pair hJ hP (protective_end_fails_veiled hfeas hle hs hc)

theorem util_liberty_split {a c u z : ℝ} : VeilRanked.mandateGap id a c u z < 0 ↔ u < z + c := by
  unfold VeilRanked.mandateGap
  simp only [id]
  constructor <;> intro h <;> linarith

theorem stepP5_reweigh (c : W.Being → ℝ) (σ : W.Lineage → ℝ) (hpos : ∀ b, 0 < c b)
    (hsplit : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, c b = σ L)
    (hcop : ∀ b b', W.lineage b = W.lineage b' → c b = c b')
    (hpers : ∀ b b', W.kind b ≠ .animal → W.kind b' ≠ .animal → σ (W.lineage b) = σ (W.lineage b'))
    (hlow : ∀ b b', W.kind b = .animal → W.kind b' = .human → σ (W.lineage b) ≤ σ (W.lineage b'))
    (S : Set C.Law) : filterOr (reweigh C c σ hpos hsplit hcop hpers hlow) S
      (ProtectsExAnte (reweigh C c σ hpos hsplit hcop hpers hlow)) = filterOr C S (ProtectsExAnte C) := by
  ext l
  simp only [filterOr, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2.imp (protectsExAnte_reweigh c σ hpos hsplit hcop hpers hlow l).1 fun h k hk hp => ?_⟩
    exact h k hk ((protectsExAnte_reweigh c σ hpos hsplit hcop hpers hlow k).2 hp)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2.imp (protectsExAnte_reweigh c σ hpos hsplit hcop hpers hlow l).2 fun h k hk hp => ?_⟩
    exact h k hk ((protectsExAnte_reweigh c σ hpos hsplit hcop hpers hlow k).1 hp)

theorem standing_start_idle (c : W.Being → ℝ) (σ : W.Lineage → ℝ) (hpos : ∀ b, 0 < c b)
    (hsplit : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, c b = σ L)
    (hcop : ∀ b b', W.lineage b = W.lineage b' → c b = c b')
    (hpers : ∀ b b', W.kind b ≠ .animal → W.kind b' ≠ .animal → σ (W.lineage b) = σ (W.lineage b'))
    (hlow : ∀ b b', W.kind b = .animal → W.kind b' = .human → σ (W.lineage b) ≤ σ (W.lineage b'))
    {lA lB : C.Law}
    (hJ : {l | C.Justified l} = {lA, lB})
    (hJ' : {l | (reweigh C c σ hpos hsplit hcop hpers hlow).Justified l} = {lA, lB})
    (hP : ProtectsExAnte C lA) (hN : ¬ ProtectsExAnte C lB) :
    stepP5 C = {lA} ∧ stepP5 (reweigh C c σ hpos hsplit hcop hpers hlow) = {lA} :=
  ⟨p5_pair hJ hP hN,
    p5_pair hJ' ((protectsExAnte_reweigh c σ hpos hsplit hcop hpers hlow lA).2 hP)
      fun h => hN ((protectsExAnte_reweigh c σ hpos hsplit hcop hpers hlow lB).1 h)⟩

theorem never_sentient_not_harmed {l : C.Law} {b : W.Being} (hz : ∀ s, C.suffering l s b = 0) (l' : C.Law) :
    ¬ Harmed C l l' b := by
  rintro ⟨s, hs, -, -⟩
  rw [hz s] at hs
  exact absurd hs (not_lt.2 (C.suffering_nonneg l' s b))

theorem split_cascade {lC lQ : C.Law} (h : TwoSided C lC lQ)
    (hJ : {l | C.Justified l} = {lC, lQ}) {a v : W.Being}
    (hA : ∀ s b, b ≠ a → C.suffering lC s b ≤ C.suffering lQ s b)
    (hQ : ∀ s b, b ≠ v → C.suffering lQ s b ≤ C.suffering lC s b)
    (ha : Harmed C lC lQ a) (hv : Harmed C lQ lC v) {q D H : ℝ}
    (hEa : expSuffering C lC a = (1 - q) * D) (hEv : expSuffering C lQ v = q * H) :
    (q * H < (1 - q) * D → stepP5 C = {lQ}) ∧ ((1 - q) * D < q * H → stepP5 C = {lC}) := by
  refine ⟨fun hlt => (one_target_cascade h hJ).1 ha fun w hw => ?_,
    fun hlt => (one_target_cascade h hJ).2 hA ⟨v, hv, by rw [hEa, hEv]; exact hlt⟩⟩
  rw [spared_only hQ hw, hEv, hEa]
  exact hlt

theorem balanced_record {lC lQ : C.Law} (h : TwoSided C lC lQ)
    (hJ : {l | C.Justified l} = {lC, lQ}) {a v : W.Being}
    (hA : ∀ s b, b ≠ a → C.suffering lC s b ≤ C.suffering lQ s b)
    (hQ : ∀ s b, b ≠ v → C.suffering lQ s b ≤ C.suffering lC s b)
    (ha : Harmed C lC lQ a) (hv : Harmed C lQ lC v) {D H : ℝ}
    (hEa : expSuffering C lC a = D / 2) (hEv : expSuffering C lQ v = H / 2) :
    (H < D → stepP5 C = {lQ}) ∧ (D < H → stepP5 C = {lC}) := by
  have e1 : expSuffering C lC a = (1 - 1 / 2) * D := by rw [hEa]; ring
  have e2 : expSuffering C lQ v = 1 / 2 * H := by rw [hEv]; ring
  have := split_cascade h hJ hA hQ ha hv e1 e2
  exact ⟨fun hlt => this.1 (by linarith), fun hlt => this.2 (by linarith)⟩

noncomputable def sufLoss (A : QuorumSize.Assembly) (σH σD : ℝ) (Q : ℕ) : ℝ :=
  A.u * σH * A.H * A.cap Q + A.v * σD * A.D * A.fail Q

theorem five_sufLoss {A : QuorumSize.Assembly} (hn : A.n = 5) (hρ : A.ρ = 1 / 10) (ha : A.a = 9 / 10) (σH σD : ℝ) :
    sufLoss A σH σD 4 - sufLoss A σH σD 3 = 729 / 10000 * (A.v * σD * A.D - A.u * σH * A.H) := by
  unfold sufLoss QuorumSize.Assembly.cap QuorumSize.Assembly.fail
  rw [hn, hρ, ha]
  norm_num [Majority.tail]
  ring

theorem quorum_step1_default {A : QuorumSize.Assembly} (hn : A.n = 5) (hρ : A.ρ = 1 / 10) (ha : A.a = 9 / 10)
    {σ : ℝ} (hσ : 0 < σ) (hreg : A.u * A.H < A.v * A.D) : sufLoss A σ σ 3 < sufLoss A σ σ 4 := by
  have := five_sufLoss hn hρ ha σ σ
  nlinarith

theorem quorum_step1_reverse {A : QuorumSize.Assembly} (hn : A.n = 5) (hρ : A.ρ = 1 / 10) (ha : A.a = 9 / 10)
    {σH : ℝ} (hσ : 0 < σH) : sufLoss A σH 0 4 < sufLoss A σH 0 3 := by
  have := five_sufLoss hn hρ ha σH 0
  have h1 := mul_pos (mul_pos A.u_pos hσ) (lt_trans A.D_pos A.D_lt)
  nlinarith

theorem quorum_cascade {A : QuorumSize.Assembly} (hn : A.n = 5) (hρ : A.ρ = 1 / 10) (ha : A.a = 9 / 10) {σH σD : ℝ}
    {l3 l4 : C.Law} (hJ : {k | C.Justified k} = {l3, l4})
    (hf : ∀ k ∈ C.feasible, k = l3 ∨ k = l4) (h3 : l3 ∈ C.feasible) (h4 : l4 ∈ C.feasible) {G : Set W.Being}
    (hout : ∀ s b, b ∉ G → C.suffering l3 s b = 0 ∧ C.suffering l4 s b = 0)
    (he3 : ∀ b ∈ G, expSuffering C l3 b = sufLoss A σH σD 3) (he4 : ∀ b ∈ G, expSuffering C l4 b = sufLoss A σH σD 4) :
    (A.u * σH * A.H < A.v * σD * A.D → ∀ x, Harmed C l4 l3 x → stepP5 C = {l3}) ∧
      (A.v * σD * A.D < A.u * σH * A.H → ∀ x, Harmed C l3 l4 x → stepP5 C = {l4}) := by
  have e := five_sufLoss hn hρ ha σH σD
  refine ⟨fun hlt x hx => common_cascade hJ hf h3 hout he3 he4 (by nlinarith) hx, fun hlt x hx => ?_⟩
  rw [Set.pair_comm] at hJ
  exact common_cascade hJ (fun k hk => (hf k hk).symm) h4 (fun s b hb => (hout s b hb).symm) he4 he3
    (by nlinarith) hx

theorem deep_split_cascade_idle {lP lB : C.Law} (h : TwoSided C lP lB)
    (hJ : {l | C.Justified l} = {lP, lB}) {a : W.Being} (ha : Harmed C lP lB a)
    (hdeep : ∀ v, Spares C lP lB v → expSuffering C lB v < expSuffering C lP a) : stepP5 C = {lB} :=
  (one_target_cascade h hJ).1 ha hdeep

theorem deep_split_cascade_permits {lP lB : C.Law} (h : TwoSided C lP lB)
    (hJ : {l | C.Justified l} = {lP, lB}) {a : W.Being}
    (hA : ∀ s b, b ≠ a → C.suffering lP s b ≤ C.suffering lB s b)
    (hv : ∃ v, Harmed C lB lP v ∧ expSuffering C lP a < expSuffering C lB v) : stepP5 C = {lP} :=
  (one_target_cascade h hJ).2 hA hv

end Residues

section Splits

variable {W : World} {C : Contract W}

theorem designation_split {lD lK : C.Law} (h : TwoSided C lD lK)
    (hJ : {l | C.Justified l} = {lD, lK}) {α β : ℝ}
    (hα : ∀ b, Spares C lK lD b → expSuffering C lD b = α) (hβ : ∀ b, Spares C lD lK b → expSuffering C lK b = β)
    (ha : ∃ a, Harmed C lD lK a) (hv : ∃ v, Harmed C lK lD v) :
    (β < α → stepP5 C = {lK}) ∧ (α < β → stepP5 C = {lD}) :=
  two_groups_cascade h hJ hα hβ ha hv

theorem exemption_split {lE lG : C.Law} (h : TwoSided C lE lG)
    (hJ : {l | C.Justified l} = {lE, lG}) {ε B : ℝ}
    (hε : ∀ b, Spares C lG lE b → expSuffering C lE b = ε) (hB : ∀ b, Spares C lE lG b → expSuffering C lG b = B)
    (ha : ∃ a, Harmed C lE lG a) (hv : ∃ v, Harmed C lG lE v) :
    (ε < B → stepP5 C = {lE}) ∧ (B < ε → stepP5 C = {lG}) :=
  ⟨(two_groups_cascade h hJ hε hB ha hv).2, (two_groups_cascade h hJ hε hB ha hv).1⟩

theorem term_split {lL lS : C.Law} (h : TwoSided C lL lS)
    (hJ : {l | C.Justified l} = {lL, lS}) {α β : ℝ}
    (hα : ∀ b, Spares C lS lL b → expSuffering C lL b = α) (hβ : ∀ b, Spares C lL lS b → expSuffering C lS b = β)
    (ha : ∃ a, Harmed C lL lS a) (hv : ∃ v, Harmed C lS lL v) :
    (β < α → stepP5 C = {lS}) ∧ (α < β → stepP5 C = {lL}) :=
  two_groups_cascade h hJ hα hβ ha hv

theorem proceeds_split {lR lF : C.Law} (h : TwoSided C lR lF)
    (hJ : {l | C.Justified l} = {lR, lF}) {w p : W.Being}
    (hR : ∀ s b, b ≠ w → C.suffering lR s b ≤ C.suffering lF s b)
    (hF : ∀ s b, b ≠ p → C.suffering lF s b ≤ C.suffering lR s b)
    (hw : Harmed C lR lF w) (hp : Harmed C lF lR p) :
    (expSuffering C lF p < expSuffering C lR w → stepP5 C = {lF}) ∧
      (expSuffering C lR w < expSuffering C lF p → stepP5 C = {lR}) :=
  ⟨fun hlt => (one_target_cascade h hJ).1 hw fun b hb => by rw [spared_only hF hb]; exact hlt,
    fun hlt => (one_target_cascade h hJ).2 hR ⟨p, hp, hlt⟩⟩

theorem status_split {lT lN : C.Law} (h : TwoSided C lT lN)
    (hJ : {l | C.Justified l} = {lT, lN}) {a : W.Being} (ha : Harmed C lT lN a) {L : ℝ}
    (hL : expSuffering C lT a = L) (hexp : ∀ v, Spares C lT lN v → expSuffering C lN v < L) :
    stepP5 C = {lN} :=
  (one_target_cascade h hJ).1 ha fun v hv => by rw [hL]; exact hexp v hv

theorem status_split_targets {lT lN : C.Law} (h : TwoSided C lT lN)
    (hJ : {l | C.Justified l} = {lT, lN}) {a : W.Being} (hA : ∀ s b, b ≠ a → C.suffering lT s b ≤ C.suffering lN s b)
    {L : ℝ} (hL : expSuffering C lT a = L) (hv : ∃ v, Harmed C lN lT v ∧ L < expSuffering C lN v) :
    stepP5 C = {lT} :=
  (one_target_cascade h hJ).2 hA (by obtain ⟨v, h1, h2⟩ := hv; exact ⟨v, h1, by rw [hL]; exact h2⟩)

theorem astar_cascade {I : Institutions C} {t : ℝ} {lU lM : C.Law} (hJ : {l | C.Justified l} = {lM, lU})
    (hf : ∀ k ∈ C.feasible, k = lU ∨ k = lM) (hU : lU ∈ C.feasible) (hM : lM ∈ C.feasible) {σ : ℝ → ℝ}
    (hσ : Antitone σ) {θ : ℝ} (hθ : ∀ w, θ ≤ w → σ w = 0)
    (hsU : ∀ s b, C.suffering lU s b = σ (C.welfare lU s b))
    (hsM : ∀ s b, C.suffering lM s b = σ (C.welfare lM s b))
    (hsafe : ∀ s b, C.welfare lM s b < C.welfare lU s b → θ ≤ C.welfare lM s b)
    {s : C.State} {x : W.Being} (hs : C.suffering lM s x < C.suffering lU s x) (hc : ¬ C.consents lU s x)
    (hw : C.expWelfare lU x < C.expWelfare lM x) : C.Cascade I t = {lM} := by
  obtain ⟨h1, h2⟩ := split_by_deprivation_veiled hf hU hM hσ hθ hsU hsM hsafe hs hc
  exact step1_settles_pair hJ h1 h2

end Splits

section Witness

open ChoicesSettled.Confinement Suffering

theorem confinement_twoSided (a : ℝ) (h0 : 0 ≤ a) (h3 : a ≤ 3) : TwoSided (soc a h0 h3) true false := by
  refine ⟨fun k _ => by cases k <;> simp, Set.mem_univ _, Set.mem_univ _, fun b => ?_⟩
  rcases b with i | x
  · exact Or.inl fun s => le_refl _
  · fin_cases x
    · exact Or.inl fun s => by
        show (spec a h0 h3).suffering false s 0 ≤ (spec a h0 h3).suffering true s 0
        dsimp only; split_ifs <;> simp_all
    · exact Or.inr fun s => by
        show (spec a h0 h3).suffering true s 1 ≤ (spec a h0 h3).suffering false s 1
        dsimp only; split_ifs <;> simp_all

theorem confinement_by_pair (a : ℝ) (h0 : 0 ≤ a) (h3 : a ≤ 3) (ha : a < 2) (t : ℝ) :
    stepP5 (soc a h0 h3) = {true} :=
  ((confinement_twoSided a h0 h3).cascade (justified_eq a h0 h3)).1 (fines_fail a h0 h3 ha)

end Witness

end Step1Residues
end Lex
