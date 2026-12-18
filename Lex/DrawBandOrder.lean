import Lex.DrawRanges
import Lex.Axioms

open Set

namespace Lex.DrawBandOrder

open DrawRanges MinCascade

def FloorR (mA mB L t : ℝ) : Prop := (t < 1 → L ≤ mB) ∧ (0 < t → L ≤ mA)

def SuffD (Vs Vw : (ℝ → ℝ) → ℝ → ℝ) (S : Set ℝ) (t : ℝ) : Prop :=
  ∀ u ∈ S, DrawRanges.Beats Vs u t → ∀ φ, Chooser φ → Vw φ u ≤ Vw φ t

theorem suffD_of_permitted {V Vw : (ℝ → ℝ) → ℝ → ℝ} {S : Set ℝ} (hS : S ⊆ Icc 0 1) {t : ℝ}
    (ht : Permitted V t) : SuffD V Vw S t :=
  fun u hu hb => absurd hb (ht.2 u (hS hu))

theorem undom_eq_zero {S : Set ℝ} (Suff Free Rights : ℝ → Prop) (mA mB L : ℝ) (hS : S ⊆ Icc 0 1)
    (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∉ S) (hsuff : Suff 0) (hfree0 : Free 0)
    (hfree : ∀ t ∈ S, t ≠ 0 → ¬ Free t) (hR : ∀ t ∈ S, Rights t → Rights 0) :
    undom [Suff, Free, Rights, FloorR mA mB L] S = {0} := by
  ext t
  simp only [undom, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨htS, hnd⟩
    by_contra hne
    refine hnd 0 h0 ⟨fun P hP hPt => ?_, Free, by simp, hfree0, hfree t htS hne⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact hsuff
    · exact hfree0
    · exact hR t htS hPt
    · have ht1 : t < 1 := lt_of_le_of_ne (hS htS).2 fun h => h1 (h ▸ htS)
      exact ⟨fun _ => hPt.1 ht1, fun h => absurd h (lt_irrefl 0)⟩
  · rintro rfl
    refine ⟨h0, fun b hb ⟨hall, P, hP, hPb, hP0⟩ => ?_⟩
    have hb0 : b = 0 := by
      by_contra hne
      exact hfree b hb hne (hall Free (by simp) hfree0)
    subst hb0
    exact hP0 hPb

theorem undom_eq_self_of_const {α : Type*} (Ps : List (α → Prop)) (S : Set α)
    (h : ∀ P ∈ Ps, ∀ a ∈ S, ∀ b ∈ S, P a → P b) : undom Ps S = S := by
  ext a
  refine ⟨fun h' => h'.1, fun ha => ⟨ha, fun b hb ⟨_, P, hP, hPb, hPa⟩ => hPa (h P hP b hb a ha hPb)⟩⟩

section Band

variable {p c d : ℝ}

def Left (p c d : ℝ) : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted (Precaution.V p 0 c d) t}

theorem left_sub : Left p c d ⊆ Icc 0 1 := fun _ h => h.1

theorem zero_mem_left (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) : (0 : ℝ) ∈ Left p c d := by
  have hm : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  exact ⟨hm, (Precaution.permitted_iff hp hc hd htot hm).2 (clamp01_mem _).1⟩

theorem one_not_mem_left (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) : (1 : ℝ) ∉ Left p c d := by
  intro h
  have := (Precaution.certain_permitted_iff hp hc hd htot).1 h.2
  linarith

theorem mem_left_iff (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) {t : ℝ} :
    t ∈ Left p c d ↔ 0 ≤ t ∧ t ≤ d / (c + d) := by
  have hcd : 0 < c + d := by linarith
  have h1 : d / (c + d) ≤ 1 := by rw [div_le_one hcd]; linarith
  have h0 : 0 ≤ d / (c + d) := div_nonneg hd.le hcd.le
  constructor
  · rintro ⟨hm, hP⟩
    have := (Precaution.permitted_iff hp hc hd htot hm).1 hP
    rw [show (0 + d) / (c + d) = d / (c + d) by ring, clamp01_of_mem h0 h1] at this
    exact ⟨hm.1, this⟩
  · rintro ⟨ht0, ht⟩
    have hm : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, ht.trans h1⟩
    refine ⟨hm, (Precaution.permitted_iff hp hc hd htot hm).2 ?_⟩
    rw [show (0 + d) / (c + d) = d / (c + d) by ring, clamp01_of_mem h0 h1]
    exact ht

theorem band_draws_curtails (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) (Free Rights : ℝ → Prop)
    (hfree0 : Free 0) (hfree : ∀ t ∈ Left p c d, t ≠ 0 → ¬ Free t)
    (hR : ∀ t ∈ Left p c d, Rights t → Rights 0) (L : ℝ) :
    undom [SuffD (Precaution.V p 0 c d) (Precaution.V p 0 c d) (Left p c d), Free, Rights, FloorR (-c) (-d) L]
      (Left p c d) = {0} :=
  undom_eq_zero _ Free Rights (-c) (-d) L left_sub (zero_mem_left hp hc hd htot) (one_not_mem_left hp hc hd htot)
    (suffD_of_permitted left_sub (zero_mem_left hp hc hd htot).2) hfree0 hfree hR

theorem total_lt (htot : p * d < c) {t : ℝ} (ht : 0 < t) :
    Precaution.V p 0 c d id t < Precaution.V p 0 c d id 0 := by
  rw [Precaution.V_eq]
  simp only [twoVal, id]
  nlinarith

def FreeT (p c d : ℝ) (t : ℝ) : Prop := t = 0 ∨ Precaution.V p 0 c d id 0 < Precaution.V p 0 c d id t

theorem band_draws_curtails_total (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) (Rights : ℝ → Prop)
    (hR : ∀ t ∈ Left p c d, Rights t → Rights 0) (L : ℝ) :
    undom [SuffD (Precaution.V p 0 c d) (Precaution.V p 0 c d) (Left p c d), FreeT p c d, Rights,
      FloorR (-c) (-d) L] (Left p c d) = {0} :=
  band_draws_curtails hp hc hd htot (FreeT p c d) Rights (Or.inl rfl)
    (fun _ ht hne h => h.elim hne fun hlt =>
      absurd hlt (not_lt.mpr (total_lt htot (lt_of_le_of_ne ht.1.1 (Ne.symm hne))).le)) hR L

theorem band_draws_free (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) (hcd : c ≤ d)
    (Rights : ℝ → Prop) (hR : ∀ a ∈ Left p c d, ∀ b ∈ Left p c d, Rights a → Rights b) (L : ℝ) :
    undom [SuffD (Precaution.V p 0 c d) (Precaution.V p 0 c d) (Left p c d), fun _ => True, Rights,
      FloorR (-c) (-d) L] (Left p c d) = Left p c d := by
  refine undom_eq_self_of_const _ _ fun P hP a ha b hb hPa => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact suffD_of_permitted left_sub hb.2
  · trivial
  · exact hR a ha b hb hPa
  · have hb1 : b < 1 := lt_of_le_of_ne hb.1.2 fun h => one_not_mem_left hp hc hd htot (h ▸ hb)
    have ha1 : a < 1 := lt_of_le_of_ne ha.1.2 fun h => one_not_mem_left hp hc hd htot (h ▸ ha)
    have hLd : L ≤ -d := hPa.1 ha1
    exact ⟨fun _ => hLd, fun _ => by linarith⟩

end Band

section Pair

variable {p c d : ℝ}

theorem pair_util (htot : p * d < c) : Precaution.V p 0 c d id 1 < Precaution.V p 0 c d id 0 :=
  total_lt htot one_pos

theorem pair_cautious (hp : 0 < p) (hc : 0 < c) (hcd : c < d) :
    Precaution.V p 0 c d (fun x => min x (-c)) 0 < Precaution.V p 0 c d (fun x => min x (-c)) 1 := by
  rw [Precaution.V_eq]
  simp only [twoVal]
  have e1 : min (-0 : ℝ) (-c) = -c := min_eq_right (by linarith)
  have e2 : min (-0 - d + 0 * d : ℝ) (-c) = -d := by rw [min_eq_left] <;> linarith
  have e3 : min (0 - 0 * c : ℝ) (-c) = -c := min_eq_right (by linarith)
  have e4 : min (-0 - d + 1 * d : ℝ) (-c) = -c := min_eq_right (by linarith)
  have e5 : min (0 - 1 * c : ℝ) (-c) = -c := by rw [min_eq_left] <;> linarith
  rw [e1, e2, e3, e4, e5]
  nlinarith

theorem pair_suff (hp : 0 < p) (hc : 0 < c) (hcd : c < d) (htot : p * d < c) :
    ¬ DrawRanges.Beats (Precaution.V p 0 c d) 1 0 ∧ ¬ DrawRanges.Beats (Precaution.V p 0 c d) 0 1 :=
  ⟨fun h => absurd (h.1 id chooser_id) (not_le.mpr (pair_util htot)),
    fun h => absurd (h.1 _ (chooser_min (-c))) (not_le.mpr (pair_cautious hp hc hcd))⟩

theorem pair_suffD (hp : 0 < p) (hc : 0 < c) (hcd : c < d) (htot : p * d < c) {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    SuffD (Precaution.V p 0 c d) (Precaution.V p 0 c d) {0, 1} t := by
  intro u hu hb
  rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
  · exact fun φ _ => le_rfl
  · exact absurd hb (pair_suff hp hc hcd htot).1
  · exact absurd hb (pair_suff hp hc hcd htot).2
  · exact fun φ _ => le_rfl

theorem band_pair_curtails (hp : 0 < p) (hc : 0 < c) (hcd : c < d) (htot : p * d < c) (Rights : ℝ → Prop) :
    undom [SuffD (Precaution.V p 0 c d) (Precaution.V p 0 c d) {0, 1}, FreeT p c d, Rights,
      FloorR (-c) (-d) (-c)] {0, 1} = {0, 1} := by
  ext t
  refine ⟨fun h => h.1, fun ht => ⟨ht, fun b hb ⟨hall, P, hP, hPb, hPt⟩ => ?_⟩⟩
  have hs : ∀ x ∈ ({0, 1} : Set ℝ), SuffD (Precaution.V p 0 c d) (Precaution.V p 0 c d) {0, 1} x :=
    fun x hx => pair_suffD hp hc hcd htot hx
  rcases ht with rfl | rfl <;> rcases hb with rfl | rfl
  · exact hPt hPb
  ·
    rcases hall (FreeT p c d) (by simp) (Or.inl rfl) with h | h
    · exact one_ne_zero h
    · exact absurd h (not_lt.mpr (pair_util htot).le)
  ·
    have := hall (FloorR (-c) (-d) (-c)) (by simp) ⟨fun h => absurd h (lt_irrefl 1), fun _ => le_rfl⟩
    have := this.1 one_pos
    linarith
  · exact hPt hPb

theorem band_pair_free (hp : 0 < p) (hc : 0 < c) (hcd : c < d) (htot : p * d < c) (Rights : ℝ → Prop)
    (hR : Rights 0 ↔ Rights 1) :
    undom [SuffD (Precaution.V p 0 c d) (Precaution.V p 0 c d) {0, 1}, fun _ => True, Rights,
      FloorR (-c) (-d) (-c)] {0, 1} = {1} := by
  have hfl1 : FloorR (-c) (-d) (-c) 1 := ⟨fun h => absurd h (lt_irrefl 1), fun _ => le_rfl⟩
  have hfl0 : ¬ FloorR (-c) (-d) (-c) 0 := fun h => by have := h.1 one_pos; linarith
  ext t
  simp only [undom, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht, hnd⟩
    rcases ht with rfl | rfl
    · refine absurd ?_ (hnd 1 (by simp))
      refine ⟨fun P hP hP0 => ?_, FloorR (-c) (-d) (-c), by simp, hfl1, hfl0⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl
      · exact pair_suffD hp hc hcd htot (by simp)
      · trivial
      · exact hR.1 hP0
      · exact absurd hP0 hfl0
    · exact rfl
  · rintro rfl
    refine ⟨by simp, fun b hb ⟨hall, P, hP, hPb, hP1⟩ => ?_⟩
    rcases hb with rfl | rfl
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl
      · exact hP1 (pair_suffD hp hc hcd htot (by simp))
      · exact hP1 trivial
      · exact hP1 (hR.1 hPb)
      · exact hfl0 hPb
    · exact hP1 hPb

theorem pair_sustainable (hcd : c < d) :
    FloorR (-c) (-d) (-c) 1 ∧ ∀ L, -c < L → ∀ t ∈ ({0, 1} : Set ℝ), ¬ FloorR (-c) (-d) L t := by
  refine ⟨⟨fun h => absurd h (lt_irrefl 1), fun _ => le_rfl⟩, fun L hL t ht h => ?_⟩
  rcases ht with rfl | rfl
  · have := h.1 one_pos; linarith
  · have := h.2 one_pos; linarith

end Pair

theorem record_left {p t : ℝ} (hp : 0 < p) (hpd : p * 3 < 2) : t ∈ Left p 2 3 ↔ 0 ≤ t ∧ t ≤ 3 / 5 := by
  rw [mem_left_iff hp (by norm_num) (by norm_num) hpd]
  norm_num

theorem record_K2 {p : ℝ} (hp : 0 < p) (hpd : p * 3 < 2) (Rights : ℝ → Prop)
    (hR : ∀ t ∈ Left p 2 3, Rights t → Rights 0) (L : ℝ) :
    undom [SuffD (Precaution.V p 0 2 3) (Precaution.V p 0 2 3) (Left p 2 3), FreeT p 2 3, Rights,
      FloorR (-2) (-3) L] (Left p 2 3) = {0} :=
  band_draws_curtails_total hp (by norm_num) (by norm_num) hpd Rights hR L

theorem undom_eq_single {α : Type*} (Ps : List (α → Prop)) (S : Set α) {a : α} (ha : a ∈ S)
    (hall : ∀ P ∈ Ps, ∀ b ∈ S, P b → P a) (hsep : ∀ b ∈ S, b ≠ a → ∃ P ∈ Ps, P a ∧ ¬ P b) :
    undom Ps S = {a} := by
  ext b
  simp only [undom, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hb, hnd⟩
    by_contra hne
    obtain ⟨P, hP, hPa, hPb⟩ := hsep b hb hne
    exact hnd a ha ⟨fun Q hQ hQb => hall Q hQ b hb hQb, P, hP, hPa, hPb⟩
  · rintro rfl
    exact ⟨ha, fun c hc ⟨_, P, hP, hPc, hPa⟩ => hPa (hall P hP c hc hPc)⟩

theorem undom_floor_only {α : Type*} (Suff Free Rights F : α → Prop) (S : Set α)
    (hc : ∀ P ∈ [Suff, Free, Rights], ∀ a ∈ S, ∀ b ∈ S, P a → P b) :
    undom [Suff, Free, Rights, F] S = {a | a ∈ S ∧ (F a ∨ ∀ b ∈ S, ¬ F b)} := by
  have hc' : ∀ P ∈ [Suff, Free, Rights, F], P ≠ F → ∀ a ∈ S, ∀ b ∈ S, P a → P b := by
    intro P hP hne a ha b hb hPa
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact hc _ (by simp) a ha b hb hPa
    · exact hc _ (by simp) a ha b hb hPa
    · exact hc _ (by simp) a ha b hb hPa
    · exact absurd rfl hne
  ext a
  simp only [undom, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ha, hnd⟩
    refine ⟨ha, ?_⟩
    by_contra h
    push Not at h
    obtain ⟨hFa, b, hb, hFb⟩ := h
    refine hnd b hb ⟨fun P hP hPa => ?_, F, by simp, hFb, hFa⟩
    by_cases hPF : P = F
    · subst hPF; exact hFb
    · exact hc' P hP hPF a ha b hb hPa
  · rintro ⟨ha, hF⟩
    refine ⟨ha, fun b hb ⟨_, P, hP, hPb, hPa⟩ => ?_⟩
    by_cases hPF : P = F
    · subst hPF
      rcases hF with hFa | hnone
      · exact hPa hFa
      · exact hnone b hb hPb
    · exact hPa (hc' P hP hPF b hb a ha hPb)

theorem draws_curtails_general (V : (ℝ → ℝ) → ℝ → ℝ) (mA mB : ℝ) (h0 : Permitted V 0) (h1 : ¬ Permitted V 1)
    (htot : ∀ t, 0 < t → V id t < V id 0) (Rights : ℝ → Prop)
    (hR : ∀ t ∈ {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted V t}, Rights t → Rights 0) (L : ℝ) :
    undom [SuffD V V {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted V t}, fun t => t = 0 ∨ V id 0 < V id t, Rights,
      FloorR mA mB L] {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted V t} = {0} := by
  have hS : {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted V t} ⊆ Icc 0 1 := fun _ h => h.1
  exact undom_eq_zero _ _ Rights mA mB L hS ⟨⟨le_rfl, zero_le_one⟩, h0⟩ (fun h => h1 h.2)
    (suffD_of_permitted hS h0) (Or.inl rfl)
    (fun t ht hne h => h.elim hne fun hlt =>
      absurd hlt (not_lt.mpr (htot t (lt_of_le_of_ne ht.1.1 (Ne.symm hne))).le)) hR

section Conviction

variable {q D H : ℝ}

def ConvLeft (q D H : ℝ) : Set ℝ := {u | u ∈ Icc (0 : ℝ) 1 ∧ Permitted (Conviction.V q 0 D H) u}

theorem mem_convLeft_iff (hq0 : 0 < q) (hq1 : q < 1) (hD : 0 < D) (hH : 0 < H) (hev : (1 - q) * D < q * H)
    {u : ℝ} : u ∈ ConvLeft q D H ↔ H / (D + H) ≤ u ∧ u ≤ 1 := by
  have hDH : 0 < D + H := by linarith
  have h1 : H / (D + H) ≤ 1 := by rw [div_le_one hDH]; linarith
  have h0 : 0 ≤ H / (D + H) := div_nonneg hH.le hDH.le
  constructor
  · rintro ⟨hm, hP⟩
    have := (Conviction.permitted_iff hq0 hq1 hD hH hev hm).1 hP
    rw [show (H - 0) / (D + H) = H / (D + H) by ring, clamp01_of_mem h0 h1] at this
    exact ⟨this, hm.2⟩
  · rintro ⟨hu0, hu1⟩
    have hm : u ∈ Icc (0 : ℝ) 1 := ⟨h0.trans hu0, hu1⟩
    refine ⟨hm, (Conviction.permitted_iff hq0 hq1 hD hH hev hm).2 ?_⟩
    rw [show (H - 0) / (D + H) = H / (D + H) by ring, clamp01_of_mem h0 h1]
    exact hu0

theorem conviction_kept_alone (hq0 : 0 < q) (hq1 : q < 1) (hD : 0 < D) (hH : 0 < H) (hev : (1 - q) * D < q * H)
    (hDH : D < H) (Free Rights : ℝ → Prop)
    (hc : ∀ P ∈ [Free, Rights], ∀ a ∈ ConvLeft q D H, ∀ b ∈ ConvLeft q D H, P a → P b) :
    undom [SuffD (Conviction.V q 0 D H) (Conviction.V q 0 D H) (ConvLeft q D H), Free, Rights,
      FloorR (-D) (-H) (-D)] (ConvLeft q D H) = {1} := by
  have hS : ConvLeft q D H ⊆ Icc 0 1 := fun _ h => h.1
  have h1 : (1 : ℝ) ∈ ConvLeft q D H := (mem_convLeft_iff hq0 hq1 hD hH hev).2
    ⟨by rw [div_le_one (by linarith)]; linarith, le_rfl⟩
  rw [undom_floor_only _ _ _ _ _ fun P hP a ha b hb hPa => ?_]
  · ext u
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu, hF | hnone⟩
      · by_contra hne
        have hu1 : u < 1 := lt_of_le_of_ne hu.1.2 hne
        have := hF.1 hu1
        linarith
      · exact absurd ⟨fun h => absurd h (lt_irrefl 1), fun _ => le_rfl⟩ (hnone 1 h1)
    · rintro rfl
      exact ⟨h1, Or.inl ⟨fun h => absurd h (lt_irrefl 1), fun _ => le_rfl⟩⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact suffD_of_permitted hS hb.2
    · exact hc _ (by simp) a ha b hb hPa
    · exact hc _ (by simp) a ha b hb hPa

theorem conviction_all_kept (hq0 : 0 < q) (hq1 : q < 1) (hD : 0 < D) (hH : 0 < H) (hev : (1 - q) * D < q * H)
    (Free Rights : ℝ → Prop)
    (hc : ∀ P ∈ [Free, Rights], ∀ a ∈ ConvLeft q D H, ∀ b ∈ ConvLeft q D H, P a → P b) :
    undom [SuffD (Conviction.V q 0 D H) (Conviction.V q 0 D H) (ConvLeft q D H), Free, Rights,
      FloorR (-D) (-H) (-H)] (ConvLeft q D H) = ConvLeft q D H := by
  have hS : ConvLeft q D H ⊆ Icc 0 1 := fun _ h => h.1
  have hpos : ∀ u ∈ ConvLeft q D H, 0 < u := fun u hu =>
    lt_of_lt_of_le (div_pos hH (by linarith)) ((mem_convLeft_iff hq0 hq1 hD hH hev).1 hu).1
  refine undom_eq_self_of_const _ _ fun P hP a ha b hb hPa => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact suffD_of_permitted hS hb.2
  · exact hc _ (by simp) a ha b hb hPa
  · exact hc _ (by simp) a ha b hb hPa
  · have hle : -H ≤ -D := hPa.2 (hpos a ha)
    exact ⟨fun _ => le_rfl, fun _ => hle⟩

theorem conviction_draw_floor (hDH : D < H) {u L : ℝ} (hu : u < 1) (hL : -D ≤ L) : ¬ FloorR (-D) (-H) L u :=
  fun h => by have := h.1 hu; linarith

end Conviction

section Precaution

variable {p c d : ℝ}

noncomputable def PrecS (p d : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  drawVal ![p, 1 - p, p, 1 - p] ![0, 0, 0, 0] ![-d, 0, 0, 0]

theorem precS_eq (p d : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    PrecS p d φ t = p * φ (-d + t * d) + (1 - p) * φ 0 + p * φ 0 + (1 - p) * φ 0 := by
  simp only [PrecS, drawVal, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring_nf

theorem precS_mono (hp : 0 ≤ p) (hd : 0 ≤ d) {φ : ℝ → ℝ} (hφ : Chooser φ) {t u : ℝ} (htu : t ≤ u) :
    PrecS p d φ t ≤ PrecS p d φ u := by
  rw [precS_eq, precS_eq]
  have := hφ.1 (show -d + t * d ≤ -d + u * d by nlinarith)
  nlinarith

theorem prec_suff_iff (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) {t : ℝ}
    (ht : t ∈ Left p c d) :
    SuffD (PrecS p d) (Precaution.V p 0 c d) (Left p c d) t ↔ t = d / (c + d) := by
  have hτ : d / (c + d) ∈ Left p c d :=
    (mem_left_iff hp hc hd htot).2 ⟨div_nonneg hd.le (by linarith), le_rfl⟩
  have htle : t ≤ d / (c + d) := ((mem_left_iff hp hc hd htot).1 ht).2
  constructor
  · intro h
    by_contra hne
    have hlt : t < d / (c + d) := lt_of_le_of_ne htle hne
    have hb : DrawRanges.Beats (PrecS p d) (d / (c + d)) t := by
      refine ⟨fun φ hφ => precS_mono hp.le hd.le hφ hlt.le, id, chooser_id, ?_⟩
      rw [precS_eq, precS_eq]
      simp only [id]
      have := mul_pos (mul_pos hp (sub_pos.2 hlt)) hd
      nlinarith
    have hw := h _ hτ hb

    have hstrict : Precaution.V p 0 c d id (d / (c + d)) < Precaution.V p 0 c d id t := by
      rw [Precaution.V_eq]
      simp only [twoVal, id]
      nlinarith
    exact hτ.2.2 t ht.1 ⟨hw, id, chooser_id, hstrict⟩
  · rintro rfl u hu hb
    obtain ⟨_, φ, hφ, hlt⟩ := hb
    have hule : u ≤ d / (c + d) := ((mem_left_iff hp hc hd htot).1 hu).2
    exact absurd hlt (not_lt.mpr (precS_mono hp.le hd.le hφ hule))

theorem prec_kept (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) (hcd : c ≤ d)
    (Rights : ℝ → Prop) (hR : ∀ a ∈ Left p c d, ∀ b ∈ Left p c d, Rights a → Rights b) (L : ℝ) :
    undom [SuffD (PrecS p d) (Precaution.V p 0 c d) (Left p c d), fun _ => True, Rights, FloorR (-c) (-d) L]
      (Left p c d) = {d / (c + d)} := by
  have hτ : d / (c + d) ∈ Left p c d :=
    (mem_left_iff hp hc hd htot).2 ⟨div_nonneg hd.le (by linarith), le_rfl⟩
  have hlt1 : ∀ b ∈ Left p c d, b < 1 := fun b hb =>
    lt_of_le_of_ne hb.1.2 fun h => one_not_mem_left hp hc hd htot (h ▸ hb)
  refine undom_eq_single _ _ hτ (fun P hP b hb hPb => ?_) (fun b hb hne => ?_)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact (prec_suff_iff hp hc hd htot hτ).2 rfl
    · trivial
    · exact hR b hb _ hτ hPb
    · have hLd : L ≤ -d := hPb.1 (hlt1 b hb)
      exact ⟨fun _ => hLd, fun _ => by linarith⟩
  · exact ⟨_, by simp, (prec_suff_iff hp hc hd htot hτ).2 rfl,
      fun h => hne ((prec_suff_iff hp hc hd htot hb).1 h)⟩

theorem prec_record (Rights : ℝ → Prop) (hR : ∀ a ∈ Left (1 / 2) 2 3, ∀ b ∈ Left (1 / 2) 2 3, Rights a → Rights b)
    (L : ℝ) :
    undom [SuffD (PrecS (1 / 2) 3) (Precaution.V (1 / 2) 0 2 3) (Left (1 / 2) 2 3), fun _ => True, Rights,
      FloorR (-2) (-3) L] (Left (1 / 2) 2 3) = {3 / 5} := by
  rw [prec_kept (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Rights hR L]
  norm_num

end Precaution

theorem floor_zero_alone (Suff Free Rights : ℝ → Prop) (S : Set ℝ) (hS : S ⊆ Icc 0 1) (h0 : (0 : ℝ) ∈ S)
    (hc : ∀ P ∈ [Suff, Free, Rights], ∀ a ∈ S, ∀ b ∈ S, P a → P b) {mA mB L : ℝ} (hA : mA < L) (hB : L ≤ mB) :
    undom [Suff, Free, Rights, FloorR mA mB L] S = {0} := by
  rw [undom_floor_only _ _ _ _ _ hc]
  have hF0 : FloorR mA mB L 0 := ⟨fun _ => hB, fun h => absurd h (lt_irrefl 0)⟩
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht, hF | hnone⟩
    · by_contra hne
      have := hF.2 (lt_of_le_of_ne (hS ht).1 (Ne.symm hne))
      linarith
    · exact absurd hF0 (hnone 0 h0)
  · rintro rfl
    exact ⟨h0, Or.inl hF0⟩

section Suspicion

variable {x D H : ℝ}

noncomputable def SuspV (x D H : ℝ) : (ℝ → ℝ) → ℝ → ℝ := twoVal (fun _ => 0) x (-H) H (1 - x) 0 D

def SuspLeft (x D H : ℝ) : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted (SuspV x D H) t}

theorem mem_suspLeft_iff (hx0 : 0 < x) (hx1 : x < 1) (hD : 0 < D) (hH : 0 < H) (htot : x * H < (1 - x) * D)
    {t : ℝ} : t ∈ SuspLeft x D H ↔ 0 ≤ t ∧ t ≤ H / (D + H) := by
  have hDH : 0 < D + H := by linarith
  have h1 : H / (D + H) ≤ 1 := by rw [div_le_one hDH]; linarith
  have h0 : 0 ≤ H / (D + H) := div_nonneg hH.le hDH.le
  have hcr : cross (-H) H 0 D = H / (D + H) := by unfold cross; rw [add_comm H D]; ring
  constructor
  · rintro ⟨hm, hP⟩
    have := (twoGroup_permitted_iff_of_lt hx0 (by linarith) hH hD htot hm).1 hP
    rw [hcr, clamp01_of_mem h0 h1] at this
    exact ⟨hm.1, this⟩
  · rintro ⟨ht0, ht⟩
    have hm : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, ht.trans h1⟩
    refine ⟨hm, (twoGroup_permitted_iff_of_lt hx0 (by linarith) hH hD htot hm).2 ?_⟩
    rw [hcr, clamp01_of_mem h0 h1]
    exact ht

theorem suspicion_curtails (hx0 : 0 < x) (hx1 : x < 1) (hD : 0 < D) (hH : 0 < H) (htot : x * H < (1 - x) * D)
    (Rights : ℝ → Prop) (hR : ∀ t ∈ SuspLeft x D H, Rights t → Rights 0) (L : ℝ) :
    undom [SuffD (SuspV x D H) (SuspV x D H) (SuspLeft x D H), fun t => t = 0 ∨ SuspV x D H id 0 < SuspV x D H id t,
      Rights, FloorR (-D) (-H) L] (SuspLeft x D H) = {0} := by
  have hmem := fun t => mem_suspLeft_iff (t := t) hx0 hx1 hD hH htot
  have h0 : (0 : ℝ) ∈ SuspLeft x D H := (hmem 0).2 ⟨le_rfl, div_nonneg hH.le (by linarith)⟩
  refine draws_curtails_general (SuspV x D H) (-D) (-H) h0.2 ?_ ?_ Rights hR L
  · intro h
    have := ((hmem 1).1 ⟨⟨zero_le_one, le_rfl⟩, h⟩).2
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  · intro t ht
    simp only [SuspV, twoVal, id]
    nlinarith

theorem suspicion_free (hx0 : 0 < x) (hx1 : x < 1) (hD : 0 < D) (hH : 0 < H) (htot : x * H < (1 - x) * D)
    (hHD : H < D) (Rights : ℝ → Prop) (hR : ∀ a ∈ SuspLeft x D H, ∀ b ∈ SuspLeft x D H, Rights a → Rights b) :
    undom [SuffD (SuspV x D H) (SuspV x D H) (SuspLeft x D H), fun _ => True, Rights, FloorR (-D) (-H) (-H)]
      (SuspLeft x D H) = {0} := by
  have hS : SuspLeft x D H ⊆ Icc 0 1 := fun _ h => h.1
  refine floor_zero_alone _ _ _ _ hS ((mem_suspLeft_iff hx0 hx1 hD hH htot).2
    ⟨le_rfl, div_nonneg hH.le (by linarith)⟩) (fun P hP a ha b hb hPa => ?_) (by linarith) le_rfl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact suffD_of_permitted hS hb.2
  · trivial
  · exact hR a ha b hb hPa

theorem suspicion_record {t : ℝ} : t ∈ SuspLeft (1 / 3) 2 1 ↔ 0 ≤ t ∧ t ≤ 1 / 3 := by
  rw [mem_suspLeft_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end Suspicion

theorem prec_kept_high_cost {p c d : ℝ} (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) (hdc : d < c)
    (Rights : ℝ → Prop) (hR : ∀ a ∈ Left p c d, ∀ b ∈ Left p c d, Rights a → Rights b) :
    undom [SuffD (PrecS p d) (Precaution.V p 0 c d) (Left p c d), fun _ => True, Rights, FloorR (-c) (-d) (-d)]
      (Left p c d) = {0, d / (c + d)} := by
  have hτpos : 0 < d / (c + d) := div_pos hd (by linarith)
  have hτ : d / (c + d) ∈ Left p c d := (mem_left_iff hp hc hd htot).2 ⟨hτpos.le, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Left p c d := zero_mem_left hp hc hd htot
  have hsuff := fun {t} (ht : t ∈ Left p c d) => prec_suff_iff hp hc hd htot ht
  have hfl : ∀ t ∈ Left p c d, (FloorR (-c) (-d) (-d) t ↔ t = 0) := by
    intro t ht
    constructor
    · intro h
      by_contra hne
      have := h.2 (lt_of_le_of_ne ht.1.1 (Ne.symm hne))
      linarith
    · rintro rfl
      exact ⟨fun _ => le_rfl, fun h => absurd h (lt_irrefl 0)⟩
  ext t
  simp only [undom, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht, hnd⟩
    by_contra hne
    push Not at hne
    refine hnd _ hτ ⟨fun P hP hPt => ?_, _, by simp, (hsuff hτ).2 rfl, fun h => hne.2 ((hsuff ht).1 h)⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact absurd ((hsuff ht).1 hPt) hne.2
    · trivial
    · exact hR t ht _ hτ hPt
    · exact absurd ((hfl t ht).1 hPt) hne.1
  · intro ht
    have htS : t ∈ Left p c d := by rcases ht with rfl | rfl; exacts [h0, hτ]
    refine ⟨htS, fun b hb ⟨hall, P, hP, hPb, hPt⟩ => ?_⟩
    rcases ht with rfl | rfl
    ·
      have hb0 : b = 0 := (hfl b hb).1 (hall _ (by simp) ((hfl 0 h0).2 rfl))
      subst hb0; exact hPt hPb
    ·
      have hbτ : b = d / (c + d) := (hsuff hb).1 (hall _ (by simp) ((hsuff hτ).2 rfl))
      subst hbτ; exact hPt hPb

theorem prec_high_cost_record (Rights : ℝ → Prop)
    (hR : ∀ a ∈ Left (1 / 2) 4 3, ∀ b ∈ Left (1 / 2) 4 3, Rights a → Rights b) :
    undom [SuffD (PrecS (1 / 2) 3) (Precaution.V (1 / 2) 0 4 3) (Left (1 / 2) 4 3), fun _ => True, Rights,
      FloorR (-4) (-3) (-3)] (Left (1 / 2) 4 3) = {0, 3 / 7} := by
  rw [prec_kept_high_cost (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Rights hR]
  norm_num

theorem draws_curtails_general_s (Vs V : (ℝ → ℝ) → ℝ → ℝ) (mA mB : ℝ) (hs0 : Permitted Vs 0)
    (h0 : Permitted V 0) (h1 : ¬ Permitted V 1) (htot : ∀ t, 0 < t → V id t < V id 0) (Rights : ℝ → Prop)
    (hR : ∀ t ∈ {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted V t}, Rights t → Rights 0) (L : ℝ) :
    undom [SuffD Vs V {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted V t}, fun t => t = 0 ∨ V id 0 < V id t, Rights,
      FloorR mA mB L] {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted V t} = {0} := by
  have hS : {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted V t} ⊆ Icc 0 1 := fun _ h => h.1
  exact undom_eq_zero _ _ Rights mA mB L hS ⟨⟨le_rfl, zero_le_one⟩, h0⟩ (fun h => h1 h.2)
    (suffD_of_permitted hS hs0) (Or.inl rfl)
    (fun t ht hne h => h.elim hne fun hlt =>
      absurd hlt (not_lt.mpr (htot t (lt_of_le_of_ne ht.1.1 (Ne.symm hne))).le)) hR

theorem measure_curtails_any_g {p g c d : ℝ} (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) (hg : g < c)
    (Vs : (ℝ → ℝ) → ℝ → ℝ) (hVs : Vs = Precaution.V p g c d ∨ Vs = Precaution.V p 0 c d) (mA mB : ℝ)
    (Rights : ℝ → Prop)
    (hR : ∀ t ∈ {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted (Precaution.V p g c d) t}, Rights t → Rights 0) (L : ℝ) :
    undom [SuffD Vs (Precaution.V p g c d) {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted (Precaution.V p g c d) t},
      fun t => t = 0 ∨ Precaution.V p g c d id 0 < Precaution.V p g c d id t, Rights, FloorR mA mB L]
      {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted (Precaution.V p g c d) t} = {0} := by
  have hm0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hperm0 : ∀ g', Permitted (Precaution.V p g' c d) 0 := fun g' =>
    (Precaution.permitted_iff hp hc hd htot hm0).2 (clamp01_mem _).1
  refine draws_curtails_general_s Vs _ mA mB ?_ (hperm0 g) ?_ ?_ Rights hR L
  · rcases hVs with rfl | rfl
    · exact hperm0 g
    · exact hperm0 0
  · intro h
    have := (Precaution.certain_permitted_iff hp hc hd htot).1 h
    linarith
  · intro t ht
    rw [Precaution.V_eq]
    simp only [twoVal, id]
    nlinarith

theorem interior_all_kept (Suff Free Rights : ℝ → Prop) (S : Set ℝ) (hS : S ⊆ Ioo 0 1)
    (hc : ∀ P ∈ [Suff, Free, Rights], ∀ a ∈ S, ∀ b ∈ S, P a → P b) (mA mB L : ℝ) :
    undom [Suff, Free, Rights, FloorR mA mB L] S = S := by
  refine undom_eq_self_of_const _ _ fun P hP a ha b hb hPa => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact hc _ (by simp) a ha b hb hPa
  · exact hc _ (by simp) a ha b hb hPa
  · exact hc _ (by simp) a ha b hb hPa
  · exact ⟨fun _ => hPa.1 (hS ha).2, fun _ => hPa.2 (hS ha).1⟩

end Lex.DrawBandOrder
