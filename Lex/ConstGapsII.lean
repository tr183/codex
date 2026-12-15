import Lex.RegulationMenu
import Lex.TermsEmergencies
import Lex.GeneralTheorems

open Finset Filter

namespace Lex.ConstGapsII

open Contract

variable {W : World} {C : Contract W}

section Freedom

variable {G : Finset W.Being} {lf lr : C.Law} {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ}

open Classical in

noncomputable def ownGain (compt : C.State → W.Being → Prop) (b : W.Being) (y : C.State → ℝ) (m : ℝ)
    (s : C.State) : ℝ :=
  if compt s b then max (y s - m) 0 else 0

theorem valueP_judged_mono {compt : C.State → W.Being → Prop} {l l₁ l₂ : C.Law} {b : W.Being}
    (h : ∀ s c, C.welfare l₁ s c ≤ C.welfare l₂ s c) (T : ℕ) :
    valueP C T id (judged C compt l l₁ b) ≤ valueP C T id (judged C compt l l₂ b) := by
  classical
  unfold valueP
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left ?_ (weight_pos s c).le
  simp only [id, judged]
  split_ifs
  · exact max_le_max (h s c) le_rfl
  · exact h s c

theorem eventually_subset_upto (G : Finset W.Being) : ∀ᶠ T in atTop, G ⊆ W.upto T :=
  (eventually_ge_atTop (G.sup W.gen)).mono fun _ hT _ hc =>
    W.mem_upto.2 ((Finset.le_sup (f := W.gen) hc).trans hT)

theorem Regulation.value_sub_judged (hR : C.Regulation G lf lr base m y) {b : W.Being} (hb : b ∈ G)
    (compt : C.State → W.Being → Prop) {T : ℕ} (hT : G ⊆ W.upto T) :
    C.value T id lr - valueP C T id (judged C compt lr lf b) =
      ∑ c ∈ G, C.chance c * ∑ s ∈ C.states, C.prob s * (y s - m) -
        C.chance b * ∑ s ∈ C.states, C.prob s * ownGain compt b y m s := by
  classical
  have hterm : ∀ s c, C.welfare lr s c - judged C compt lr lf b s c =
      (if c ∈ G then y s - m else 0) - (if c = b then ownGain compt b y m s else 0) := by
    intro s c
    unfold judged ownGain
    by_cases hc : c ∈ G
    · rw [hR.regulated s c hc, hR.market s c hc, ite_eq_left hc]
      by_cases hcb : c = b
      · subst hcb
        by_cases hk : compt s c
        · rw [ite_eq_left ⟨rfl, hk⟩, ite_eq_left rfl, ite_eq_left hk]
          rcases le_total m (y s) with h | h
          · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
          · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · rw [ite_eq_right (fun h => hk h.2), ite_eq_left rfl, ite_eq_right hk]; ring
      · rw [ite_eq_right (fun h => hcb h.1), ite_eq_right hcb]; ring
    · have hcb : c ≠ b := fun h => hc (h ▸ hb)
      rw [ite_eq_right (fun h => hcb h.1), ite_eq_right hc, ite_eq_right hcb, hR.outside s c hc]; ring
  have hbT : b ∈ W.upto T := hT hb
  have hinner : ∀ s ∈ C.states, ∑ c ∈ W.upto T, C.prob s * C.chance c *
      (C.welfare lr s c - judged C compt lr lf b s c) =
      ∑ c ∈ G, C.prob s * C.chance c * (y s - m) - C.prob s * C.chance b * ownGain compt b y m s := by
    intro s _
    simp only [hterm, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hT, Finset.sum_ite_eq' _ _ _, ite_eq_left hbT,
      Finset.sum_sub_distrib]
  have hdiff : C.value T id lr - valueP C T id (judged C compt lr lf b) =
      ∑ s ∈ C.states, ∑ c ∈ W.upto T, C.prob s * C.chance c *
        (C.welfare lr s c - judged C compt lr lf b s c) := by
    unfold Contract.value valueP
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [id]; ring
  rw [hdiff, Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  · exact Finset.sum_congr rfl fun s _ => by ring

theorem Regulation.freedom_protected_iff (hR : C.Regulation G lf lr base m y) {b : W.Being} (hb : b ∈ G)
    (compt : C.State → W.Being → Prop) {lb : C.Law} (hlb : ∀ s c, C.welfare lb s c = C.welfare lf s c) :
    (∀ᶠ T in atTop, valueP C T id (judged C compt lr lb b) < C.value T id lr) ↔
      C.chance b * ∑ s ∈ C.states, C.prob s * ownGain compt b y m s <
        ∑ c ∈ G, C.chance c * ∑ s ∈ C.states, C.prob s * (y s - m) := by
  have heq : ∀ T, valueP C T id (judged C compt lr lb b) = valueP C T id (judged C compt lr lf b) := fun T =>
    le_antisymm (valueP_judged_mono (fun s c => (hlb s c).le) T) (valueP_judged_mono (fun s c => (hlb s c).ge) T)
  simp only [heq]
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and (eventually_subset_upto G)).exists
    have := Regulation.value_sub_judged hR hb compt h2
    linarith
  · intro h
    exact (eventually_subset_upto G).mono fun T hT => by
      have := Regulation.value_sub_judged hR hb compt hT
      linarith

theorem Regulation.weighedFreedomStrict_protected (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s)
    {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    (hlift : ∀ b x, ¬ C.free lr b x → lift lr b x ∈ C.feasible →
      (∀ s c, C.welfare (lift lr b x) s c ≤ C.welfare lf s c) ∧
      (b ∈ G → C.chance b * ∑ s ∈ C.states, C.prob s * ownGain compt b y m s <
        ∑ c ∈ G, C.chance c * ∑ s ∈ C.states, C.prob s * (y s - m))) :
    WeighedFreedomStrict C compt lift lr := by
  intro b x hx hfe
  obtain ⟨hle, hcond⟩ := hlift b x hx hfe
  by_cases hb : b ∈ G
  · have h := (Regulation.freedom_protected_iff hR hb compt (lb := lf) (fun _ _ => rfl)).2 (hcond hb)
    exact h.mono fun T hT => lt_of_le_of_lt (valueP_judged_mono hle T) hT
  · filter_upwards [hR.utilitarian hG hgt] with T hT
    refine lt_of_le_of_lt ?_ hT
    simp only [valueP, Contract.value]
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left ?_ (weight_pos s c).le
    simp only [id, judged]
    split_ifs with h
    · rw [h.1]
      exact max_le (hle s b) (hR.outside s b hb).le
    · exact hle s c

theorem Regulation.self_protection_fails {b : W.Being} (hR : C.Regulation {b} lf lr base m y)
    {compt : C.State → W.Being → Prop} (hall : ∀ s, compt s b) {lb : C.Law}
    (hlb : ∀ s c, C.welfare lb s c = C.welfare lf s c) :
    ¬ ∀ᶠ T in atTop, valueP C T id (judged C compt lr lb b) < C.value T id lr := by
  rw [Regulation.freedom_protected_iff hR (Finset.mem_singleton_self b) compt hlb, Finset.sum_singleton, not_lt]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (C.chance_pos b).le
  unfold ownGain
  rw [ite_eq_left (hall s)]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (C.prob_pos s).le

end Freedom

section Menu

variable {G : Finset W.Being} {lf lr : C.Law} {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ}

def CautiousBeaten (C : Contract W) (l l₀ : C.Law) : Prop :=
  ∃ k : ℝ, (∀ s b, C.welfare l s b ≤ C.welfare l₀ s b ∨ k ≤ C.welfare l₀ s b) ∧
    ∃ s b, C.welfare l s b < C.welfare l₀ s b ∧ C.welfare l s b < k

theorem not_superior_of_cautious {l l₀ : C.Law} (h : CautiousBeaten C l l₀) : ¬ C.Superior l l₀ := by
  obtain ⟨k, hk, s₀, b₀, hlt, hltk⟩ := h
  refine not_superior_of_lt (chooser_min k) ((eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_)
  have hle : ∀ s c, min (C.welfare l s c) k ≤ min (C.welfare l₀ s c) k := by
    intro s c
    rcases hk s c with h | h
    · exact min_le_min_right _ h
    · rw [min_eq_right h]; exact min_le_right _ _
  have hst : min (C.welfare l s₀ b₀) k < min (C.welfare l₀ s₀ b₀) k := by
    rw [min_eq_left hltk.le]; exact lt_min hlt hltk
  unfold Contract.value
  refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (hle s c) (weight_pos s c).le) ⟨s₀, C.mem_states s₀, ?_⟩
  exact Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (hle s₀ c) (weight_pos s₀ c).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hst (weight_pos s₀ b₀)⟩

def Blocked (C : Contract W) (l l₀ : C.Law) : Prop :=
  (∀ s b, C.welfare l s b ≤ C.welfare l₀ s b) ∨ CautiousBeaten C l l₀ ∨
    ∀ᶠ T in atTop, C.value T id l < C.value T id l₀

theorem Blocked.not_superior {l l₀ : C.Law} (h : Blocked C l l₀) : ¬ C.Superior l l₀ := by
  rcases h with h | h | h
  · exact not_superior_of_le h
  · exact not_superior_of_cautious h
  · exact not_superior_of_lt chooser_id h

theorem Regulation.both_justified_of_cautious (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s) {s1 : C.State} (hs1 : y s1 < m)
    (hf : lf ∈ C.feasible) (hr : lr ∈ C.feasible)
    (hmenu : ∀ l ∈ C.feasible, l ≠ lf → l ≠ lr → Blocked C l lf ∧ Blocked C l lr) :
    C.Justified lf ∧ C.Justified lr := by
  have h := RegulationMenu.Regulation.justified_iff hR hG hgt hs1 hf hr
  exact ⟨h.1.2 fun l hl h1 h2 => (hmenu l hl h1 h2).1.not_superior,
    h.2.2 fun l hl h1 h2 => (hmenu l hl h1 h2).2.not_superior⟩

end Menu

section Terms

open TermsEmergencies

theorem Frequency.outside_rejected (M : Frequency C) (hsub : M.law '' Set.Ioi 0 ⊆ C.feasible) {t : ℝ}
    (ht : 0 < t) (hj : C.Justified (M.law t)) : M.tB ≤ t ∧ t ≤ M.tU := by
  have mem : ∀ x, 0 < x → M.law x ∈ C.feasible := fun x hx => hsub ⟨x, hx, rfl⟩
  refine ⟨?_, ?_⟩
  · by_contra h
    exact hj.2 _ (mem _ M.tB_pos) (M.short_rejected ht (not_le.1 h))
  · by_contra h
    exact hj.2 _ (mem _ M.tU_pos) (M.long_rejected (not_le.1 h))

theorem Frequency.justified_wider_iff (M : Frequency C) (hsub : M.law '' Set.Ioi 0 ⊆ C.feasible) {t : ℝ}
    (ht : 0 < t) :
    C.Justified (M.law t) ↔ (M.tB ≤ t ∧ t ≤ M.tU) ∧
      ∀ l' ∈ C.feasible, l' ∉ M.law '' Set.Ioi 0 → ¬ C.Superior l' (M.law t) := by
  constructor
  · intro hj
    exact ⟨Frequency.outside_rejected M hsub ht hj, fun l' hl' _ => hj.2 l' hl'⟩
  · rintro ⟨⟨h1, h2⟩, hout⟩
    refine (General.justified_iff_of_family (F := M.law '' Set.Ioi 0)
      ⟨hsub ⟨t, ht, rfl⟩, ⟨t, ht, rfl⟩, fun l' _ hin => ?_⟩).2 hout
    obtain ⟨t', ht', rfl⟩ := hin
    rcases lt_trichotomy t' t with h | h | h
    · exact M.shorter_not_superior ht' h h2
    · subst h; exact superior_irrefl _
    · exact M.longer_not_superior h1 h

theorem Frequency.cascade_in_range (M : Frequency C) (hsub : M.law '' Set.Ioi 0 ⊆ C.feasible)
    {I : Institutions C} {τ : ℝ} {t : ℝ} (ht : 0 < t) (h : M.law t ∈ Cascade C I τ) : M.tB ≤ t ∧ t ≤ M.tU :=
  Frequency.outside_rejected M hsub ht (cascade_justified h)

theorem TermLimits.outside_rejected (M : TermLimits C) {N : ℕ}
    (hsub : M.law '' {n | 1 ≤ n ∧ n ≤ N} ⊆ C.feasible) (hN : M.m + 1 ≤ N) {n : ℕ} (hn : 1 ≤ n)
    (hj : C.Justified (M.law n)) : M.m + 1 ≤ n ∧ (M.pG ≤ M.m * M.pB → n = M.m + 1) := by
  have mem : ∀ k, 1 ≤ k → k ≤ N → M.law k ∈ C.feasible := fun k h1 h2 => hsub ⟨k, ⟨h1, h2⟩, rfl⟩
  have h1 : M.m + 1 ≤ n := by
    by_contra h
    exact hj.2 _ (mem _ (by omega) hN) (M.short_rejected hn (by omega))
  refine ⟨h1, fun hq => ?_⟩
  by_contra h
  exact hj.2 _ (mem _ (by omega) hN) (M.limit_superior hq (by omega))

theorem TermLimits.justified_wider_iff (M : TermLimits C) {N : ℕ}
    (hsub : M.law '' {n | 1 ≤ n ∧ n ≤ N} ⊆ C.feasible) (hN : M.m + 1 ≤ N) {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    C.Justified (M.law n) ↔ (M.m + 1 ≤ n ∧ (M.pG ≤ M.m * M.pB → n = M.m + 1)) ∧
      ∀ l' ∈ C.feasible, l' ∉ M.law '' {n | 1 ≤ n ∧ n ≤ N} → ¬ C.Superior l' (M.law n) := by
  constructor
  · intro hj
    exact ⟨TermLimits.outside_rejected M hsub hN hn hj, fun l' hl' _ => hj.2 l' hl'⟩
  · rintro ⟨⟨h1, h2⟩, hout⟩
    refine (General.justified_iff_of_family (F := M.law '' {n | 1 ≤ n ∧ n ≤ N})
      ⟨hsub ⟨n, ⟨hn, hnN⟩, rfl⟩, ⟨n, ⟨hn, hnN⟩, rfl⟩, fun l' _ hin => ?_⟩).2 hout
    obtain ⟨k, ⟨hk1, -⟩, rfl⟩ := hin
    rcases lt_trichotomy k n with h | h | h
    · by_cases hq : M.pG ≤ M.m * M.pB
      · have e := h2 hq
        subst e
        refine M.not_superior_mean ?_
        rw [M.vB_short h.le, M.vB_short le_rfl, M.vG_eq, M.vG_eq]
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        have hlt : (1 : ℝ) / ((M.m + 1 : ℕ) : ℝ) < 1 / (k : ℝ) :=
          one_div_lt_one_div_of_lt hk0 (by exact_mod_cast h)
        nlinarith [M.pB_pos, M.pG_pos]
      · exact M.shorter_not_superior (not_le.1 hq) hk1 h1 h
    · subst h; exact superior_irrefl _
    · exact M.longer_not_superior h1 h

theorem TermLimits.cascade_in_range (M : TermLimits C) {N : ℕ}
    (hsub : M.law '' {n | 1 ≤ n ∧ n ≤ N} ⊆ C.feasible) (hN : M.m + 1 ≤ N) {I : Institutions C} {τ : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (h : M.law n ∈ Cascade C I τ) : M.m + 1 ≤ n ∧ (M.pG ≤ M.m * M.pB → n = M.m + 1) :=
  TermLimits.outside_rejected M hsub hN hn (cascade_justified h)

theorem Sunset.outside_rejected (M : Sunset C) (hsub : M.law '' Set.Ici 0 ⊆ C.feasible) (hA : 0 ≤ M.A) {D : ℝ}
    (hj : C.Justified (M.law D)) : D ≤ M.Dstar := by
  by_contra h
  exact hj.2 _ (hsub ⟨_, M.dstar_nonneg hA, rfl⟩) (M.sunset_superior hA (not_le.1 h))

theorem Sunset.justified_wider_iff (M : Sunset C) (hsub : M.law '' Set.Ici 0 ⊆ C.feasible) (hA : 0 ≤ M.A) {D : ℝ}
    (hD : 0 ≤ D) :
    C.Justified (M.law D) ↔ D ≤ M.Dstar ∧
      ∀ l' ∈ C.feasible, l' ∉ M.law '' Set.Ici 0 → ¬ C.Superior l' (M.law D) := by
  constructor
  · intro hj
    exact ⟨Sunset.outside_rejected M hsub hA hj, fun l' hl' _ => hj.2 l' hl'⟩
  · rintro ⟨hDs, hout⟩
    refine (General.justified_iff_of_family (F := M.law '' Set.Ici 0)
      ⟨hsub ⟨D, hD, rfl⟩, ⟨D, hD, rfl⟩, fun l' _ hin => ?_⟩).2 hout
    obtain ⟨D', -, rfl⟩ := hin
    rcases lt_trichotomy D' D with h | h | h
    · exact M.shorter_not_superior h hDs
    · subst h; exact superior_irrefl _
    · exact M.longer_not_superior hD hDs h

theorem Sunset.cascade_in_range (M : Sunset C) (hsub : M.law '' Set.Ici 0 ⊆ C.feasible) (hA : 0 ≤ M.A)
    {I : Institutions C} {τ : ℝ} {D : ℝ} (h : M.law D ∈ Cascade C I τ) : D ≤ M.Dstar :=
  Sunset.outside_rejected M hsub hA (cascade_justified h)

end Terms

namespace Models

open RegulationMenu RegulationMenu.Models MarketFailures.Models

noncomputable def zC : Fin 3 → ℝ := fun s => if s = 0 then 3 else if s = 1 then 0 else -2

theorem zC_bounds : ∀ s, -100 ≤ zC s ∧ zC s ≤ 200 := fun s => by
  unfold zC; split_ifs <;> norm_num

theorem menu3_cautious :
    (menu3 zC zC_bounds).Justified 0 ∧ (menu3 zC zC_bounds).Justified 1 ∧
      ¬ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ MixBounded (menu3 zC zC_bounds) 0 1 t ((menu3 zC zC_bounds).welfare 2) ∧
      BadMinority (menu3 zC zC_bounds) := by
  have hb := menu3_band zC zC_bounds
  have hs1 : gC3 2 < 0 := by norm_num [gC3]
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  · rintro ⟨t, ht0, ht1, hmix, -⟩
    have h := hmix 0 1
    change wM zC 2 0 1 ≤ t * wM zC 0 0 1 + (1 - t) * wM zC 1 0 1 at h
    norm_num [wM, zC, gC3] at h
    linarith
  all_goals
    have hJ := Regulation.both_justified_of_cautious (menu3_regulation zC zC_bounds)
      ⟨1, Finset.mem_singleton_self 1⟩ hb.1 hs1 (Set.mem_univ _) (Set.mem_univ _) fun l _ h0 h1 => by
        have hl : l = 2 := by fin_cases l <;> simp_all
        subst hl
        refine ⟨Or.inr (Or.inl ⟨0, fun s b => ?_, 2, 1, ?_⟩), Or.inr (Or.inl ⟨2, fun s b => ?_, 1, 1, ?_⟩)⟩
        · show wM zC 2 s b ≤ wM zC 0 s b ∨ (0 : ℝ) ≤ wM zC 0 s b
          right; simp [wM]
        · show wM zC 2 2 1 < wM zC 0 2 1 ∧ wM zC 2 2 1 < 0
          norm_num [wM, zC]
        · show wM zC 2 s b ≤ wM zC 1 s b ∨ (2 : ℝ) ≤ wM zC 1 s b
          fin_cases s <;> fin_cases b <;> norm_num [wM, zC, gC3]
        · show wM zC 2 1 1 < wM zC 1 1 1 ∧ wM zC 2 1 1 < 2
          norm_num [wM, zC, gC3]
  · exact hJ.1
  · exact hJ.2

end Models

end Lex.ConstGapsII
