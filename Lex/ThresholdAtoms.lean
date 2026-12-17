import Lex.ThresholdPolicies

namespace Lex.ThresholdAtoms

open Finset

set_option linter.unusedVariables false

section Abstract

variable {E K : Type*} [Fintype E] (p m : E → ℝ) (A V : K → ℝ)

def g (e : E) (k : K) : ℝ := m e * (p e * V k - A k)

noncomputable def rule (t : ℝ) : Finset E := by
  classical exact univ.filter fun e => t < p e

noncomputable def gain (t : ℝ) (k : K) : ℝ := ∑ e ∈ rule p t, g p m A V e k

def Beats (t' t : ℝ) : Prop := (∀ k, gain p m A V t k ≤ gain p m A V t' k) ∧ ∃ k, gain p m A V t k < gain p m A V t' k

def Decline (e : E) : Prop := (∀ k, g p m A V e k ≤ 0) ∧ ∃ k, g p m A V e k < 0

def Sanction (e : E) : Prop := (∀ k, 0 ≤ g p m A V e k) ∧ ∃ k, 0 < g p m A V e k

def JustThr (t : ℝ) : Prop := 0 ≤ t ∧ t ≤ 1 ∧ ∀ t', 0 ≤ t' → t' ≤ 1 → ¬ Beats p m A V t' t

variable {p m A V}

theorem mem_rule {t : ℝ} {e : E} : e ∈ rule p t ↔ t < p e := by
  classical
  unfold rule; simp

theorem gain_split {t t' : ℝ} (h : t' ≤ t) (k : K) :
    gain p m A V t' k = gain p m A V t k + ∑ e ∈ univ.filter (fun e => t' < p e ∧ p e ≤ t), g p m A V e k := by
  classical
  unfold gain
  have hu : rule p t' = rule p t ∪ univ.filter (fun e => t' < p e ∧ p e ≤ t) := by
    ext e; simp only [mem_rule, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro he; by_cases h' : t < p e
      · exact Or.inl h'
      · exact Or.inr ⟨he, not_lt.1 h'⟩
    · rintro (he | ⟨he, -⟩)
      · linarith
      · exact he
  have hd : Disjoint (rule p t) (univ.filter (fun e => t' < p e ∧ p e ≤ t)) := by
    rw [Finset.disjoint_left]
    intro e he he'
    rw [mem_rule] at he
    simp only [mem_filter] at he'
    linarith [he'.2.2]
  rw [hu, sum_union hd]

theorem g_neg_of_le (hm : ∀ e, 0 ≤ m e) (hV : ∀ k, 0 ≤ V k) {e e' : E} {k : K} (hp : p e' ≤ p e)
    (h : g p m A V e k < 0) : g p m A V e' k ≤ 0 := by
  unfold g at *
  have hme : 0 < m e := by
    rcases (hm e).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h; simp at h
  have : p e * V k - A k < 0 := by
    by_contra hc; push_neg at hc; nlinarith
  have : p e' * V k - A k < 0 := by nlinarith [hV k]
  nlinarith [hm e']

theorem g_pos_of_ge (hm : ∀ e, 0 ≤ m e) (hV : ∀ k, 0 ≤ V k) {e e' : E} {k : K} (hp : p e ≤ p e')
    (h : 0 < g p m A V e k) : 0 ≤ g p m A V e' k := by
  unfold g at *
  have hme : 0 < m e := by
    rcases (hm e).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h; simp at h
  have : 0 < p e * V k - A k := by
    by_contra hc; push_neg at hc; nlinarith
  have : 0 < p e' * V k - A k := by nlinarith [hV k]
  nlinarith [hm e']

theorem nonpos_below_decline (hm : ∀ e, 0 ≤ m e) (hV : ∀ k, 0 ≤ V k) {e e' : E} (hd : Decline p m A V e)
    (hp : p e' ≤ p e) (k : K) : g p m A V e' k ≤ 0 := by
  unfold g
  have he := hd.1 k
  unfold g at he
  rcases (hm e).lt_or_eq with hme | hme
  · have : p e * V k - A k ≤ 0 := by
      by_contra hc; push_neg at hc; nlinarith
    have : p e' * V k - A k ≤ 0 := by nlinarith [hV k]
    nlinarith [hm e']
  ·
    obtain ⟨k', hk'⟩ := hd.2
    unfold g at hk'; rw [← hme] at hk'; simp at hk'

theorem nonneg_above_sanction (hm : ∀ e, 0 ≤ m e) (hV : ∀ k, 0 ≤ V k) {e e' : E} (hs : Sanction p m A V e)
    (hp : p e ≤ p e') (k : K) : 0 ≤ g p m A V e' k := by
  unfold g
  have he := hs.1 k
  unfold g at he
  rcases (hm e).lt_or_eq with hme | hme
  · have : 0 ≤ p e * V k - A k := by
      by_contra hc; push_neg at hc; nlinarith
    have : 0 ≤ p e' * V k - A k := by nlinarith [hV k]
    nlinarith [hm e']
  · obtain ⟨k', hk'⟩ := hs.2
    unfold g at hk'; rw [← hme] at hk'; simp at hk'

theorem sum_neg_of_mem {s : Finset E} {f : E → ℝ} {a : E} (ha : a ∈ s) (hneg : f a < 0)
    (hle : ∀ e ∈ s, f e ≤ 0) : ∑ e ∈ s, f e < 0 := by
  classical
  rw [← add_sum_erase s f ha]
  have : ∑ e ∈ s.erase a, f e ≤ 0 := sum_nonpos fun e he => hle e (mem_of_mem_erase he)
  linarith

theorem sum_pos_of_mem {s : Finset E} {f : E → ℝ} {a : E} (ha : a ∈ s) (hpos : 0 < f a)
    (hle : ∀ e ∈ s, 0 ≤ f e) : 0 < ∑ e ∈ s, f e := by
  classical
  rw [← add_sum_erase s f ha]
  have : 0 ≤ ∑ e ∈ s.erase a, f e := sum_nonneg fun e he => hle e (mem_of_mem_erase he)
  linarith

theorem beaten_up (hm : ∀ e, 0 ≤ m e) (hV : ∀ k, 0 ≤ V k) (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) {t : ℝ}
    {e₀ : E} (hd : Decline p m A V e₀) (ht : t < p e₀) : ∃ t', 0 ≤ t' ∧ t' ≤ 1 ∧ Beats p m A V t' t := by
  classical
  set D := univ.filter (fun e => Decline p m A V e) with hD
  have hne : D.Nonempty := ⟨e₀, by simp [hD, hd]⟩
  obtain ⟨e₁, he₁, hmax⟩ := D.exists_max_image p hne
  have hd₁ : Decline p m A V e₁ := by simpa [hD] using he₁
  have ht₁ : t < p e₁ := lt_of_lt_of_le ht (hmax e₀ (by simp [hD, hd]))
  refine ⟨p e₁, hp0 e₁, hp1 e₁, fun k => ?_, ?_⟩
  · rw [gain_split ht₁.le k]
    have : ∑ e ∈ univ.filter (fun e => t < p e ∧ p e ≤ p e₁), g p m A V e k ≤ 0 :=
      sum_nonpos fun e he => nonpos_below_decline hm hV hd₁ (mem_filter.1 he).2.2 k
    linarith
  · obtain ⟨k, hk⟩ := hd₁.2
    refine ⟨k, ?_⟩
    rw [gain_split ht₁.le k]
    have hmem : e₁ ∈ univ.filter (fun e => t < p e ∧ p e ≤ p e₁) := by simp [ht₁]
    have : ∑ e ∈ univ.filter (fun e => t < p e ∧ p e ≤ p e₁), g p m A V e k < 0 :=
      sum_neg_of_mem hmem hk fun e he => nonpos_below_decline hm hV hd₁ (mem_filter.1 he).2.2 k
    linarith

theorem beaten_down (hm : ∀ e, 0 ≤ m e) (hV : ∀ k, 0 ≤ V k) (hA : ∀ k, 0 ≤ A k) (hp0 : ∀ e, 0 ≤ p e)
    (hp1 : ∀ e, p e ≤ 1) {t : ℝ} {e₀ : E} (hs : Sanction p m A V e₀) (ht : p e₀ ≤ t) :
    ∃ t', 0 ≤ t' ∧ t' ≤ 1 ∧ Beats p m A V t' t := by
  classical
  set S := univ.filter (fun e => Sanction p m A V e) with hS
  have hne : S.Nonempty := ⟨e₀, by simp [hS, hs]⟩
  obtain ⟨e₁, he₁, hmin⟩ := S.exists_min_image p hne
  have hs₁ : Sanction p m A V e₁ := by simpa [hS] using he₁
  have ht₁ : p e₁ ≤ t := le_trans (hmin e₀ (by simp [hS, hs])) ht

  have hpos : 0 < p e₁ := by
    rcases (hp0 e₁).lt_or_eq with h | h
    · exact h
    · obtain ⟨k, hk⟩ := hs₁.2
      unfold g at hk
      rw [← h] at hk
      nlinarith [hm e₁, hA k]
  set B := insert (0 : ℝ) ((univ.filter (fun e => p e < p e₁)).image p) with hB
  have hBne : B.Nonempty := ⟨0, by simp [hB]⟩
  set t' := B.max' hBne with ht'
  have hlt : t' < p e₁ := by
    have : ∀ x ∈ B, x < p e₁ := by
      intro x hx
      rw [hB, mem_insert, mem_image] at hx
      rcases hx with rfl | ⟨e, he, rfl⟩
      · exact hpos
      · exact (mem_filter.1 he).2
    exact this _ (B.max'_mem hBne)
  have h0 : 0 ≤ t' := B.le_max' 0 (by simp [hB])
  have hgap : ∀ e, t' < p e → p e₁ ≤ p e := by
    intro e he
    by_contra hc; push_neg at hc
    have : p e ∈ B := by rw [hB]; exact mem_insert_of_mem (mem_image.2 ⟨e, by simp [hc], rfl⟩)
    exact absurd (B.le_max' _ this) (not_le.2 he)
  have htt : t' ≤ t := (lt_of_lt_of_le hlt ht₁).le
  refine ⟨t', h0, (lt_of_lt_of_le hlt (hp1 e₁)).le, fun k => ?_, ?_⟩
  · rw [gain_split htt k]
    have : 0 ≤ ∑ e ∈ univ.filter (fun e => t' < p e ∧ p e ≤ t), g p m A V e k :=
      sum_nonneg fun e he => nonneg_above_sanction hm hV hs₁ (hgap e (mem_filter.1 he).2.1) k
    linarith
  · obtain ⟨k, hk⟩ := hs₁.2
    refine ⟨k, ?_⟩
    rw [gain_split htt k]
    have hmem : e₁ ∈ univ.filter (fun e => t' < p e ∧ p e ≤ t) := by simp [hlt, ht₁]
    have : 0 < ∑ e ∈ univ.filter (fun e => t' < p e ∧ p e ≤ t), g p m A V e k :=
      sum_pos_of_mem hmem hk fun e he => nonneg_above_sanction hm hV hs₁ (hgap e (mem_filter.1 he).2.1) k
    linarith

theorem exists_neg_of_not_sanction {e : E} (hz : ∃ k, g p m A V e k ≠ 0) (hs : ¬ Sanction p m A V e) :
    ∃ k, g p m A V e k < 0 := by
  by_contra h
  push_neg at h
  obtain ⟨k, hk⟩ := hz
  exact hs ⟨h, k, lt_of_le_of_ne (h k) (Ne.symm hk)⟩

theorem exists_pos_of_not_decline {e : E} (hz : ∃ k, g p m A V e k ≠ 0) (hd : ¬ Decline p m A V e) :
    ∃ k, 0 < g p m A V e k := by
  by_contra h
  push_neg at h
  obtain ⟨k, hk⟩ := hz
  exact hd ⟨h, k, lt_of_le_of_ne (h k) hk⟩

theorem not_beaten_lower (hm : ∀ e, 0 ≤ m e) (hV : ∀ k, 0 ≤ V k) {t t' : ℝ}
    (hsan : ∀ e, Sanction p m A V e → t < p e) (h : t' < t) : ¬ Beats p m A V t' t := by
  classical
  rintro ⟨hle, k₀, hk₀⟩
  set D := univ.filter (fun e => t' < p e ∧ p e ≤ t) with hD
  set N := D.filter (fun e => ∃ k, g p m A V e k ≠ 0) with hN
  by_cases hNe : N.Nonempty
  · obtain ⟨e₀, he₀, hmax⟩ := N.exists_max_image p hNe
    have he₀D : e₀ ∈ D := (mem_filter.1 he₀).1
    have hz : ∃ k, g p m A V e₀ k ≠ 0 := (mem_filter.1 he₀).2
    have hns : ¬ Sanction p m A V e₀ := fun hs => absurd (hsan e₀ hs) (not_lt.2 (mem_filter.1 he₀D).2.2)
    obtain ⟨k, hk⟩ := exists_neg_of_not_sanction hz hns
    have hsum : ∑ e ∈ D, g p m A V e k < 0 := by
      refine sum_neg_of_mem he₀D hk fun e he => ?_
      by_cases hpe : p e ≤ p e₀
      · exact g_neg_of_le hm hV hpe hk
      · push_neg at hpe
        have : e ∉ N := fun heN => absurd (hmax e heN) (not_le.2 hpe)
        have hz0 : ∀ k', g p m A V e k' = 0 := by
          intro k'; by_contra hc; exact this (mem_filter.2 ⟨he, k', hc⟩)
        exact (hz0 k).le
    have := hle k
    rw [gain_split h.le k] at this
    linarith
  · have hzero : ∀ e ∈ D, ∀ k, g p m A V e k = 0 := by
      intro e he k; by_contra hc; exact hNe ⟨e, mem_filter.2 ⟨he, k, hc⟩⟩
    rw [gain_split h.le k₀, sum_eq_zero fun e he => hzero e he k₀] at hk₀
    linarith

theorem not_beaten_higher (hm : ∀ e, 0 ≤ m e) (hV : ∀ k, 0 ≤ V k) {t t' : ℝ}
    (hdec : ∀ e, Decline p m A V e → p e ≤ t) (h : t < t') : ¬ Beats p m A V t' t := by
  classical
  rintro ⟨hle, k₀, hk₀⟩
  set D := univ.filter (fun e => t < p e ∧ p e ≤ t') with hD
  set N := D.filter (fun e => ∃ k, g p m A V e k ≠ 0) with hN
  by_cases hNe : N.Nonempty
  · obtain ⟨e₀, he₀, hmin⟩ := N.exists_min_image p hNe
    have he₀D : e₀ ∈ D := (mem_filter.1 he₀).1
    have hz : ∃ k, g p m A V e₀ k ≠ 0 := (mem_filter.1 he₀).2
    have hnd : ¬ Decline p m A V e₀ := fun hd => absurd (hdec e₀ hd) (not_le.2 (mem_filter.1 he₀D).2.1)
    obtain ⟨k, hk⟩ := exists_pos_of_not_decline hz hnd
    have hsum : 0 < ∑ e ∈ D, g p m A V e k := by
      refine sum_pos_of_mem he₀D hk fun e he => ?_
      by_cases hpe : p e₀ ≤ p e
      · exact g_pos_of_ge hm hV hpe hk
      · push_neg at hpe
        have : e ∉ N := fun heN => absurd (hmin e heN) (not_le.2 hpe)
        have hz0 : ∀ k', g p m A V e k' = 0 := by
          intro k'; by_contra hc; exact this (mem_filter.2 ⟨he, k', hc⟩)
        exact (hz0 k).ge
    have := hle k
    rw [gain_split h.le k] at this
    linarith
  · have hzero : ∀ e ∈ D, ∀ k, g p m A V e k = 0 := by
      intro e he k; by_contra hc; exact hNe ⟨e, mem_filter.2 ⟨he, k, hc⟩⟩
    rw [gain_split h.le k₀, sum_eq_zero fun e he => hzero e he k₀] at hk₀
    linarith

theorem justified_thr_iff (hm : ∀ e, 0 ≤ m e) (hV : ∀ k, 0 ≤ V k) (hA : ∀ k, 0 ≤ A k) (hp0 : ∀ e, 0 ≤ p e)
    (hp1 : ∀ e, p e ≤ 1) (t : ℝ) :
    JustThr p m A V t ↔
      0 ≤ t ∧ t ≤ 1 ∧ (∀ e, Decline p m A V e → p e ≤ t) ∧ (∀ e, Sanction p m A V e → t < p e) := by
  constructor
  · rintro ⟨h0, h1, hn⟩
    refine ⟨h0, h1, fun e hd => ?_, fun e hs => ?_⟩
    · by_contra hc; push_neg at hc
      obtain ⟨t', a, b, hb⟩ := beaten_up hm hV hp0 hp1 hd hc
      exact hn t' a b hb
    · by_contra hc; push_neg at hc
      obtain ⟨t', a, b, hb⟩ := beaten_down hm hV hA hp0 hp1 hs hc
      exact hn t' a b hb
  · rintro ⟨h0, h1, hdec, hsan⟩
    refine ⟨h0, h1, fun t' _ _ hb => ?_⟩
    rcases lt_trichotomy t' t with h | rfl | h
    · exact not_beaten_lower hm hV hsan h hb
    · obtain ⟨-, k, hk⟩ := hb; exact lt_irrefl _ hk
    · exact not_beaten_higher hm hV hdec h hb

end Abstract

namespace InTrial

open DueProcess

variable {W : World} {C : Contract W} {E : Type} [DecidableEq E] [Fintype E] (T : DueProcess.Trial C E)

abbrev Ch := {φ : ℝ → ℝ // Chooser φ}

noncomputable def mass (e : E) : ℝ := T.pG e + T.pI e

noncomputable def cA (φ : Ch) : ℝ := T.cost₁ φ.1

noncomputable def cV (φ : Ch) : ℝ := T.cost₁ φ.1 + T.cost₂ φ.1

theorem mass_nonneg (e : E) : 0 ≤ mass T e := add_nonneg (T.pG_nonneg e) (T.pI_nonneg e)

theorem cA_nonneg (φ : Ch) : 0 ≤ cA T φ := by
  unfold cA DueProcess.Trial.cost₁
  exact mul_nonneg (C.chance_pos _).le (sub_nonneg.2 (φ.2.1 (by linarith [T.pen_pos])))

theorem cV_nonneg (φ : Ch) : 0 ≤ cV T φ := by
  unfold cV DueProcess.Trial.cost₂
  have : 0 ≤ C.chance T.victim * (φ.1 T.wV - φ.1 (T.wV - T.harm)) :=
    mul_nonneg (C.chance_pos _).le (sub_nonneg.2 (φ.2.1 (by linarith [T.harm_pos])))
  linarith

theorem post_nonneg (e : E) : 0 ≤ T.post e := div_nonneg (T.pG_nonneg e) (mass_nonneg T e)

theorem post_le_one (e : E) : T.post e ≤ 1 := by
  unfold DueProcess.Trial.post
  rcases (mass_nonneg T e).lt_or_eq with h | h
  · have h' : 0 < T.pG e + T.pI e := h
    rw [div_le_one h']; linarith [T.pI_nonneg e]
  · have h' : T.pG e + T.pI e = 0 := h.symm
    rw [h', div_zero]; norm_num

theorem net_eq (φ : Ch) (e : E) : T.net φ.1 e = mass T e * (T.post e * cV T φ - cA T φ) := by
  unfold DueProcess.Trial.net DueProcess.Trial.post mass cV cA
  rcases (mass_nonneg T e).lt_or_eq with h | h
  · have h' : T.pG e + T.pI e ≠ 0 := (show 0 < T.pG e + T.pI e from h).ne'
    have key : (T.pG e + T.pI e) * (T.pG e / (T.pG e + T.pI e)) = T.pG e := by field_simp
    linear_combination (-(T.cost₁ φ.1 + T.cost₂ φ.1)) * key
  · have h' : T.pG e + T.pI e = 0 := h.symm
    have hG : T.pG e = 0 := by linarith [T.pG_nonneg e, T.pI_nonneg e]
    have hI : T.pI e = 0 := by linarith [T.pG_nonneg e, T.pI_nonneg e]
    rw [hG, hI]; ring

theorem ruleAt_eq (t : ℝ) : T.ruleAt t = rule T.post t := by
  classical
  ext e; rw [mem_rule]; simp [DueProcess.Trial.ruleAt]

theorem gain_eq (φ : Ch) (t : ℝ) :
    T.gain φ.1 (T.ruleAt t) = gain T.post (mass T) (cA T) (cV T) t φ := by
  unfold DueProcess.Trial.gain gain
  rw [ruleAt_eq]
  exact sum_congr rfl fun e _ => net_eq T φ e

theorem superior_iff_beats (t t' : ℝ) :
    C.Superior (T.law (T.ruleAt t')) (T.law (T.ruleAt t)) ↔ Beats T.post (mass T) (cA T) (cV T) t' t := by
  rw [DueProcess.Trial.superior_iff]
  constructor
  · rintro ⟨hle, φ, hφ, hlt⟩
    refine ⟨fun k => ?_, ⟨φ, hφ⟩, ?_⟩
    · rw [← gain_eq, ← gain_eq]; exact hle k.1 k.2
    · rw [← gain_eq, ← gain_eq]; exact hlt
  · rintro ⟨hle, k, hk⟩
    refine ⟨fun φ hφ => ?_, k.1, k.2, ?_⟩
    · have := hle ⟨φ, hφ⟩; rwa [← gain_eq, ← gain_eq] at this
    · rwa [← gain_eq, ← gain_eq] at hk

def DeclineRec (e : E) : Prop := (∀ φ, Chooser φ → T.net φ e ≤ 0) ∧ ∃ φ, Chooser φ ∧ T.net φ e < 0

def SanctionRec (e : E) : Prop := (∀ φ, Chooser φ → 0 ≤ T.net φ e) ∧ ∃ φ, Chooser φ ∧ 0 < T.net φ e

theorem decline_iff (e : E) : DeclineRec T e ↔ Decline T.post (mass T) (cA T) (cV T) e := by
  unfold DeclineRec Decline g
  constructor
  · rintro ⟨h, φ, hφ, hlt⟩
    exact ⟨fun k => by rw [← net_eq]; exact h k.1 k.2, ⟨φ, hφ⟩, by rw [← net_eq]; exact hlt⟩
  · rintro ⟨h, k, hk⟩
    exact ⟨fun φ hφ => by rw [show T.net φ e = _ from net_eq T ⟨φ, hφ⟩ e]; exact h ⟨φ, hφ⟩, k.1, k.2,
      by rw [show T.net k.1 e = _ from net_eq T k e]; exact hk⟩

theorem sanction_iff (e : E) : SanctionRec T e ↔ Sanction T.post (mass T) (cA T) (cV T) e := by
  unfold SanctionRec Sanction g
  constructor
  · rintro ⟨h, φ, hφ, hlt⟩
    exact ⟨fun k => by rw [← net_eq]; exact h k.1 k.2, ⟨φ, hφ⟩, by rw [← net_eq]; exact hlt⟩
  · rintro ⟨h, k, hk⟩
    exact ⟨fun φ hφ => by rw [show T.net φ e = _ from net_eq T ⟨φ, hφ⟩ e]; exact h ⟨φ, hφ⟩, k.1, k.2,
      by rw [show T.net k.1 e = _ from net_eq T k e]; exact hk⟩

theorem justified_thr_iff (t : ℝ) :
    (0 ≤ t ∧ t ≤ 1 ∧ ∀ t', 0 ≤ t' → t' ≤ 1 → ¬ C.Superior (T.law (T.ruleAt t')) (T.law (T.ruleAt t))) ↔
      0 ≤ t ∧ t ≤ 1 ∧ (∀ e, DeclineRec T e → T.post e ≤ t) ∧ (∀ e, SanctionRec T e → t < T.post e) := by
  have h := ThresholdAtoms.justified_thr_iff (mass_nonneg T) (cV_nonneg T) (cA_nonneg T) (post_nonneg T)
    (post_le_one T) t
  unfold JustThr at h
  simp only [← superior_iff_beats, ← decline_iff, ← sanction_iff] at h
  exact h

end InTrial

open ThresholdPolicies DueProcess
open Contract (superior_irrefl)

noncomputable def q₃ : Fin 2 × Fin 2 → ℝ := fun s => ![![1 / 20, 49 / 200], ![9 / 20, 51 / 200]] s.1 s.2

theorem q₃_pos (s : Fin 2 × Fin 2) : 0 < q₃ s := by
  obtain ⟨k, e⟩ := s
  fin_cases k <;> fin_cases e <;> norm_num [q₃]

noncomputable abbrev CM₃ : Contract world :=
  con q₃ q₃_pos (aS := 1) (pen := 1) (vS := 0) (harm := 2) zero_le_one zero_le_one le_rfl zero_le_two

noncomputable abbrev TM₃ : DueProcess.Trial CM₃ (Fin 2) := trial q₃ q₃_pos zero_le_one one_pos le_rfl two_pos

theorem pG₃_zero : TM₃.pG 0 = 1 / 20 := by
  simp [DueProcess.Trial.pG, trial, badM, linM, q₃, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem pI₃_zero : TM₃.pI 0 = 9 / 20 := by
  simp [DueProcess.Trial.pI, trial, badM, linM, q₃, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem pG₃_one : TM₃.pG 1 = 49 / 200 := by
  simp [DueProcess.Trial.pG, trial, badM, linM, q₃, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem pI₃_one : TM₃.pI 1 = 51 / 200 := by
  simp [DueProcess.Trial.pI, trial, badM, linM, q₃, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem masses₃ : TM₃.pG 0 + TM₃.pI 0 = 1 / 2 ∧ TM₃.pG 1 + TM₃.pI 1 = 1 / 2 := by
  rw [pG₃_zero, pI₃_zero, pG₃_one, pI₃_one]; norm_num

theorem post₃ : TM₃.post 0 = 1 / 10 ∧ TM₃.post 1 = 49 / 100 := by
  refine ⟨?_, ?_⟩
  · rw [DueProcess.Trial.post, pG₃_zero, pI₃_zero]; norm_num
  · rw [DueProcess.Trial.post, pG₃_one, pI₃_one]; norm_num

theorem prior₃ : TM₃.pG 0 + TM₃.pG 1 = 59 / 200 := by
  rw [pG₃_zero, pG₃_one]; norm_num

theorem cost₁₃_eq (φ : ℝ → ℝ) : TM₃.cost₁ φ = 1 / 2 * (φ (-1) - φ (-2)) := by
  simp [DueProcess.Trial.cost₁, trial, chanceM]; norm_num

theorem cost_sum₃ (φ : ℝ → ℝ) : TM₃.cost₁ φ + TM₃.cost₂ φ = φ 0 - φ (-2) := by
  simp [DueProcess.Trial.cost₂, DueProcess.Trial.cost₁, trial, chanceM]

theorem net₃_zero (φ : ℝ → ℝ) : TM₃.net φ 0 = (φ 0 - φ (-2)) / 20 - (φ (-1) - φ (-2)) / 4 := by
  have h2 : TM₃.cost₂ φ = φ 0 - φ (-2) - 1 / 2 * (φ (-1) - φ (-2)) := by
    have := cost_sum₃ φ; rw [cost₁₃_eq] at this; linarith
  rw [DueProcess.Trial.net, h2, cost₁₃_eq, pG₃_zero, pI₃_zero]; ring

theorem net₃_one (φ : ℝ → ℝ) : TM₃.net φ 1 = 49 / 200 * (φ 0 - φ (-2)) - (φ (-1) - φ (-2)) / 4 := by
  have h2 : TM₃.cost₂ φ = φ 0 - φ (-2) - 1 / 2 * (φ (-1) - φ (-2)) := by
    have := cost_sum₃ φ; rw [cost₁₃_eq] at this; linarith
  rw [DueProcess.Trial.net, h2, cost₁₃_eq, pG₃_one, pI₃_one]; ring

theorem net₃_zero_nonpos {φ : ℝ → ℝ} (hφ : Chooser φ) : TM₃.net φ 0 ≤ 0 := by
  rw [net₃_zero]
  have h := hφ.2.2 (Set.mem_univ (-2 : ℝ)) (Set.mem_univ (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : (1 / 2 : ℝ) * (-2) + 1 / 2 * 0 = -1 := by norm_num
  rw [e] at h
  have hm := hφ.1 (by norm_num : (-2 : ℝ) ≤ -1)
  linarith

theorem net₃_zero_id : TM₃.net id 0 = -3 / 20 := by rw [net₃_zero]; norm_num

theorem net₃_zero_cap : TM₃.net (fun x => min x (-1)) 0 = -1 / 5 := by rw [net₃_zero]; norm_num [min_def]

theorem net₃_one_id : TM₃.net id 1 = 6 / 25 := by rw [net₃_one]; norm_num

theorem net₃_one_cap : TM₃.net (fun x => min x (-1)) 1 = -1 / 200 := by rw [net₃_one]; norm_num [min_def]

theorem gain₃_empty (φ : ℝ → ℝ) : TM₃.gain φ ∅ = 0 := by simp [DueProcess.Trial.gain]
theorem gain₃_zero (φ : ℝ → ℝ) : TM₃.gain φ {0} = TM₃.net φ 0 := by simp [DueProcess.Trial.gain]
theorem gain₃_one (φ : ℝ → ℝ) : TM₃.gain φ {1} = TM₃.net φ 1 := by simp [DueProcess.Trial.gain]
theorem gain₃_univ (φ : ℝ → ℝ) : TM₃.gain φ univ = TM₃.net φ 0 + TM₃.net φ 1 := by
  simp [DueProcess.Trial.gain, Fin.sum_univ_two]

theorem not_sup₃ {r r' : Finset (Fin 2)} {φ : ℝ → ℝ} (hφ : Chooser φ) (h : TM₃.gain φ r' < TM₃.gain φ r) :
    ¬ CM₃.Superior (TM₃.law r') (TM₃.law r) := by
  rw [TM₃.superior_iff]
  rintro ⟨hle, -⟩
  linarith [hle φ hφ]

theorem justified₃_iff (r : Finset (Fin 2)) : CM₃.Justified (TM₃.law r) ↔ r = ∅ ∨ r = {1} := by
  have hcap := chooser_min (-1 : ℝ)
  constructor
  · intro hj
    rcases rules_four r with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso
      refine hj.2 (TM₃.law ∅) (Set.mem_univ _) ((TM₃.superior_iff _ _).2 ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩)
      · rw [gain₃_empty, gain₃_zero]; exact net₃_zero_nonpos hφ
      · rw [gain₃_empty, gain₃_zero, net₃_zero_id]; norm_num
    · exact Or.inr rfl
    · exfalso
      refine hj.2 (TM₃.law {1}) (Set.mem_univ _) ((TM₃.superior_iff _ _).2 ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩)
      · rw [gain₃_one, gain₃_univ]; linarith [net₃_zero_nonpos hφ]
      · rw [gain₃_one, gain₃_univ, net₃_zero_id, net₃_one_id]; norm_num
  · rintro (rfl | rfl)
    · have hthr : TM₃.thr (fun x => min x (-1)) = ∅ := by
        ext e
        fin_cases e
        · simp [DueProcess.Trial.thr, net₃_zero_cap]
        · simp [DueProcess.Trial.thr, net₃_one_cap]
      rw [← hthr]
      exact TM₃.threshold_justified all_rules hcap fun e => by
        fin_cases e
        · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, net₃_zero_cap]; norm_num
        · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, net₃_one_cap]; norm_num
    · have hthr : TM₃.thr id = {1} := by
        ext e
        fin_cases e
        · simp [DueProcess.Trial.thr, net₃_zero_id]
        · simp [DueProcess.Trial.thr, net₃_one_id]
      rw [← hthr]
      exact TM₃.threshold_justified all_rules chooser_id fun e => by
        fin_cases e
        · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, net₃_zero_id]; norm_num
        · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, net₃_one_id]; norm_num

theorem ruleAt₃_justified_iff (t : ℝ) : CM₃.Justified (TM₃.law (TM₃.ruleAt t)) ↔ 1 / 10 ≤ t := by
  have h0 : (0 : Fin 2) ∈ TM₃.ruleAt t ↔ t < 1 / 10 := by simp [DueProcess.Trial.ruleAt, post₃.1]
  have h1 : (1 : Fin 2) ∈ TM₃.ruleAt t ↔ t < 49 / 100 := by simp [DueProcess.Trial.ruleAt, post₃.2]
  rw [justified₃_iff]
  constructor
  · rintro (h | h)
    · by_contra hc; push_neg at hc
      have : (0 : Fin 2) ∈ TM₃.ruleAt t := h0.2 hc
      rw [h] at this; exact absurd this (by decide)
    · by_contra hc; push_neg at hc
      have : (0 : Fin 2) ∈ TM₃.ruleAt t := h0.2 hc
      rw [h] at this; exact absurd this (by decide)
  · intro ht
    by_cases h49 : t < 49 / 100
    · right
      ext e; fin_cases e
      · simp only [Fin.zero_eta, Fin.isValue, mem_singleton]
        constructor
        · intro h; exact absurd (h0.1 h) (not_lt.2 ht)
        · intro h; exact absurd h (by decide)
      · simp only [Fin.mk_one, Fin.isValue, mem_singleton, iff_true]
        exact h1.2 h49
    · left
      ext e; fin_cases e
      · simp only [Fin.zero_eta, Fin.isValue, Finset.notMem_empty, iff_false]
        intro h; exact absurd (h0.1 h) (not_lt.2 ht)
      · simp only [Fin.mk_one, Fin.isValue, Finset.notMem_empty, iff_false]
        intro h; exact h49 (h1.1 h)

theorem half_justified₃ : CM₃.Justified (TM₃.law (TM₃.ruleAt (1 / 2))) :=
  (ruleAt₃_justified_iff _).2 (by norm_num)

theorem shift_reverses :
    (∀ t : ℝ, CM.Justified (TM.law (TM.ruleAt t)) ↔ 1 / 10 ≤ t ∧ t < 1 / 2) ∧
      (∀ t : ℝ, CM₃.Justified (TM₃.law (TM₃.ruleAt t)) ↔ 1 / 10 ≤ t) :=
  ⟨ThresholdPolicies.ruleAt_justified_iff, ruleAt₃_justified_iff⟩

theorem common_band (t : ℝ) :
    (CM.Justified (TM.law (TM.ruleAt t)) ∧ CM₃.Justified (TM₃.law (TM₃.ruleAt t))) ↔ 1 / 10 ≤ t ∧ t < 1 / 2 := by
  rw [ThresholdPolicies.ruleAt_justified_iff, ruleAt₃_justified_iff]
  constructor
  · rintro ⟨h, -⟩; exact h
  · rintro h; exact ⟨h, h.1⟩

end Lex.ThresholdAtoms
