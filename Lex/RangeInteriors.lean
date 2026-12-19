import Lex.DrawBandOrder
import Lex.MarketSplitFloor
import Lex.NydMxiIntl
import Lex.FloorCases
import Lex.RobustJudgment

noncomputable section

open Set

namespace Lex.RangeInteriors

open DrawRanges DrawBandOrder MinCascade

section Suspicion

variable {x D H : ℝ}

theorem mem_suspLeft_above_iff (hx0 : 0 < x) (hx1 : x < 1) (hD : 0 < D) (hH : 0 < H)
    (htot : (1 - x) * D < x * H) {t : ℝ} : t ∈ SuspLeft x D H ↔ H / (D + H) ≤ t ∧ t ≤ 1 := by
  have hDH : 0 < D + H := by linarith
  have h1 : H / (D + H) ≤ 1 := by rw [div_le_one hDH]; linarith
  have h0 : 0 ≤ H / (D + H) := div_nonneg hH.le hDH.le
  have hcr : cross (-H) H 0 D = H / (D + H) := by unfold cross; rw [add_comm H D]; ring
  constructor
  · rintro ⟨hm, hP⟩
    have := (twoGroup_permitted_iff hx0 (by linarith) hH hD htot hm).1 hP
    rw [hcr, clamp01_of_mem h0 h1] at this
    exact ⟨this, hm.2⟩
  · rintro ⟨ht0, ht1⟩
    have hm : t ∈ Icc (0 : ℝ) 1 := ⟨h0.trans ht0, ht1⟩
    refine ⟨hm, (twoGroup_permitted_iff hx0 (by linarith) hH hD htot hm).2 ?_⟩
    rw [hcr, clamp01_of_mem h0 h1]
    exact ht0

theorem pos_of_mem_above (hx0 : 0 < x) (hx1 : x < 1) (hD : 0 < D) (hH : 0 < H)
    (htot : (1 - x) * D < x * H) {t : ℝ} (ht : t ∈ SuspLeft x D H) : 0 < t :=
  lt_of_lt_of_le (div_pos hH (by linarith)) ((mem_suspLeft_above_iff hx0 hx1 hD hH htot).1 ht).1

theorem susp_above_total (htot : (1 - x) * D < x * H) {t : ℝ} (ht : 0 < t) :
    SuspV x D H id 0 < SuspV x D H id t := by
  simp only [SuspV, twoVal, id]
  nlinarith [mul_pos ht (sub_pos.2 htot)]

theorem susp_above_free_passes (hx0 : 0 < x) (hx1 : x < 1) (hD : 0 < D) (hH : 0 < H)
    (htot : (1 - x) * D < x * H) {t : ℝ} (ht : t ∈ SuspLeft x D H) :
    t = 0 ∨ SuspV x D H id 0 < SuspV x D H id t :=
  Or.inr (susp_above_total htot (pos_of_mem_above hx0 hx1 hD hH htot ht))

theorem susp_above_kept_alone (hx0 : 0 < x) (hx1 : x < 1) (hD : 0 < D) (hH : 0 < H)
    (htot : (1 - x) * D < x * H) (hDH : D < H) (Free Rights : ℝ → Prop)
    (hc : ∀ P ∈ [Free, Rights], ∀ a ∈ SuspLeft x D H, ∀ b ∈ SuspLeft x D H, P a → P b) :
    undom [SuffD (SuspV x D H) (SuspV x D H) (SuspLeft x D H), Free, Rights, FloorR (-D) (-H) (-D)]
      (SuspLeft x D H) = {1} := by
  have hS : SuspLeft x D H ⊆ Icc 0 1 := fun _ h => h.1
  have h1 : (1 : ℝ) ∈ SuspLeft x D H := (mem_suspLeft_above_iff hx0 hx1 hD hH htot).2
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

theorem susp_above_curtails_alone (hx0 : 0 < x) (hx1 : x < 1) (hD : 0 < D) (hH : 0 < H)
    (htot : (1 - x) * D < x * H) (hDH : D < H) (Rights : ℝ → Prop)
    (hR : ∀ a ∈ SuspLeft x D H, ∀ b ∈ SuspLeft x D H, Rights a → Rights b) :
    undom [SuffD (SuspV x D H) (SuspV x D H) (SuspLeft x D H),
      fun t => t = 0 ∨ SuspV x D H id 0 < SuspV x D H id t, Rights, FloorR (-D) (-H) (-D)]
      (SuspLeft x D H) = {1} := by
  refine susp_above_kept_alone hx0 hx1 hD hH htot hDH _ Rights fun P hP a ha b hb hPa => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl
  · exact susp_above_free_passes hx0 hx1 hD hH htot hb
  · exact hR a ha b hb hPa

theorem susp_above_all_kept (hx0 : 0 < x) (hx1 : x < 1) (hD : 0 < D) (hH : 0 < H)
    (htot : (1 - x) * D < x * H) (hHD : H ≤ D) (Free Rights : ℝ → Prop)
    (hc : ∀ P ∈ [Free, Rights], ∀ a ∈ SuspLeft x D H, ∀ b ∈ SuspLeft x D H, P a → P b) (L : ℝ) :
    undom [SuffD (SuspV x D H) (SuspV x D H) (SuspLeft x D H), Free, Rights, FloorR (-D) (-H) L]
      (SuspLeft x D H) = SuspLeft x D H := by
  have hS : SuspLeft x D H ⊆ Icc 0 1 := fun _ h => h.1
  refine undom_eq_self_of_const _ _ fun P hP a ha b hb hPa => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact suffD_of_permitted hS hb.2
  · exact hc _ (by simp) a ha b hb hPa
  · exact hc _ (by simp) a ha b hb hPa
  · have hLD : L ≤ -D := hPa.2 (pos_of_mem_above hx0 hx1 hD hH htot ha)
    exact ⟨fun _ => by linarith, fun _ => hLD⟩

theorem susp_below_all_kept (hx0 : 0 < x) (hx1 : x < 1) (hD : 0 < D) (hH : 0 < H)
    (htot : x * H < (1 - x) * D) (hDH : D ≤ H) (Rights : ℝ → Prop)
    (hR : ∀ a ∈ SuspLeft x D H, ∀ b ∈ SuspLeft x D H, Rights a → Rights b) (L : ℝ) :
    undom [SuffD (SuspV x D H) (SuspV x D H) (SuspLeft x D H), fun _ => True, Rights, FloorR (-D) (-H) L]
      (SuspLeft x D H) = SuspLeft x D H := by
  have hS : SuspLeft x D H ⊆ Icc 0 1 := fun _ h => h.1
  have hlt1 : ∀ u ∈ SuspLeft x D H, u < 1 := fun u hu => by
    have h := ((mem_suspLeft_iff hx0 hx1 hD hH htot).1 hu).2
    have : H / (D + H) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  refine undom_eq_self_of_const _ _ fun P hP a ha b hb hPa => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact suffD_of_permitted hS hb.2
  · trivial
  · exact hR a ha b hb hPa
  · have hLH : L ≤ -H := hPa.1 (hlt1 a ha)
    exact ⟨fun _ => hLH, fun _ => by linarith⟩

theorem susp_above_example {t : ℝ} : t ∈ SuspLeft (1 / 2) 1 2 ↔ 2 / 3 ≤ t ∧ t ≤ 1 := by
  rw [mem_suspLeft_above_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end Suspicion

section PrecautionG

variable {p g c d : ℝ}

def LeftG (p g c d : ℝ) : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted (Precaution.V p g c d) t}

theorem mem_leftG_iff (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) {t : ℝ} :
    t ∈ LeftG p g c d ↔ 0 ≤ t ∧ t ≤ clamp01 ((g + d) / (c + d)) := by
  constructor
  · rintro ⟨hm, hP⟩
    exact ⟨hm.1, (Precaution.permitted_iff hp hc hd htot hm).1 hP⟩
  · rintro ⟨h0, h1⟩
    have hm : t ∈ Icc (0 : ℝ) 1 := ⟨h0, h1.trans (clamp01_mem _).2⟩
    exact ⟨hm, (Precaution.permitted_iff hp hc hd htot hm).2 h1⟩

theorem tau_mem (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) :
    clamp01 ((g + d) / (c + d)) ∈ LeftG p g c d :=
  (mem_leftG_iff hp hc hd htot).2 ⟨(clamp01_mem _).1, le_rfl⟩

theorem zero_mem_leftG (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) : (0 : ℝ) ∈ LeftG p g c d :=
  (mem_leftG_iff hp hc hd htot).2 ⟨le_rfl, (clamp01_mem _).1⟩

theorem precG_total (u t : ℝ) :
    Precaution.V p g c d id u - Precaution.V p g c d id t = (u - t) * (p * d - c) := by
  rw [Precaution.V_eq, twoVal_id_sub]; ring

theorem leftG_eq_zero (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) (hgd : g + d ≤ 0) :
    LeftG p g c d = {0} := by
  have hz : clamp01 ((g + d) / (c + d)) = 0 := by
    unfold clamp01
    exact max_eq_left (le_trans (min_le_right _ _) (div_nonpos_of_nonpos_of_nonneg hgd (by linarith)))
  ext t
  rw [mem_leftG_iff hp hc hd htot, hz, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, h1⟩; exact le_antisymm h1 h0
  · rintro rfl; exact ⟨le_rfl, le_rfl⟩

theorem precS_strict (hp : 0 < p) (hd : 0 < d) (t u : ℝ) (h : t < u) : PrecS p d id t < PrecS p d id u := by
  rw [precS_eq, precS_eq]
  simp only [id]
  nlinarith [mul_pos (mul_pos hp (sub_pos.2 h)) hd]

theorem precG_suff_iff (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) {Vs : (ℝ → ℝ) → ℝ → ℝ}
    (hmono : ∀ φ, Chooser φ → ∀ t u, t ≤ u → Vs φ t ≤ Vs φ u) (hstrict : ∀ t u, t < u → Vs id t < Vs id u)
    {t : ℝ} (ht : t ∈ LeftG p g c d) :
    SuffD Vs (Precaution.V p g c d) (LeftG p g c d) t ↔ t = clamp01 ((g + d) / (c + d)) := by
  have hτ : clamp01 ((g + d) / (c + d)) ∈ LeftG p g c d := tau_mem hp hc hd htot
  have htle : t ≤ clamp01 ((g + d) / (c + d)) := ((mem_leftG_iff hp hc hd htot).1 ht).2
  constructor
  · intro h
    by_contra hne
    have hlt : t < clamp01 ((g + d) / (c + d)) := lt_of_le_of_ne htle hne
    have hb : DrawRanges.Beats Vs (clamp01 ((g + d) / (c + d))) t :=
      ⟨fun φ hφ => hmono φ hφ _ _ hlt.le, id, chooser_id, hstrict _ _ hlt⟩
    have hw := h _ hτ hb
    have hstr : Precaution.V p g c d id (clamp01 ((g + d) / (c + d))) < Precaution.V p g c d id t := by
      have e := precG_total (p := p) (g := g) (c := c) (d := d) (clamp01 ((g + d) / (c + d))) t
      nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 htot)]
    exact hτ.2.2 t ht.1 ⟨hw, id, chooser_id, hstr⟩
  · intro heq u hu hb
    obtain ⟨_, φ, hφ, hlt⟩ := hb
    have hule : u ≤ clamp01 ((g + d) / (c + d)) := ((mem_leftG_iff hp hc hd htot).1 hu).2
    rw [heq] at hlt
    exact absurd hlt (not_lt.mpr (hmono φ hφ _ _ hule))

theorem precG_kept (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) (hcg : c ≤ g + d)
    {Vs : (ℝ → ℝ) → ℝ → ℝ} (hmono : ∀ φ, Chooser φ → ∀ t u, t ≤ u → Vs φ t ≤ Vs φ u)
    (hstrict : ∀ t u, t < u → Vs id t < Vs id u) (Rights : ℝ → Prop)
    (hR : ∀ a ∈ LeftG p g c d, ∀ b ∈ LeftG p g c d, Rights a → Rights b) (L : ℝ) :
    undom [SuffD Vs (Precaution.V p g c d) (LeftG p g c d), fun _ => True, Rights,
      FloorR (min (-g) (-c)) (min (-g - d) 0) L] (LeftG p g c d) = {clamp01 ((g + d) / (c + d))} := by
  have hτ : clamp01 ((g + d) / (c + d)) ∈ LeftG p g c d := tau_mem hp hc hd htot
  have hsuff := fun {t : ℝ} (ht : t ∈ LeftG p g c d) => precG_suff_iff hp hc hd htot hmono hstrict ht
  have hAB : min (-g - d) 0 ≤ min (-g) (-c) :=
    le_min ((min_le_left _ _).trans (by linarith)) ((min_le_left _ _).trans (by linarith))
  refine undom_eq_single _ _ hτ (fun P hP b hb hPb => ?_) (fun b hb hne => ?_)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact (hsuff hτ).2 rfl
    · trivial
    · exact hR b hb _ hτ hPb
    · rcases lt_or_eq_of_le hb.1.2 with hb1 | hb1
      · have hLB : L ≤ min (-g - d) 0 := hPb.1 hb1
        exact ⟨fun _ => hLB, fun _ => hLB.trans hAB⟩
      · subst hb1
        have h1 : clamp01 ((g + d) / (c + d)) = 1 :=
          le_antisymm (clamp01_mem _).2 ((mem_leftG_iff hp hc hd htot).1 hb).2
        rw [h1]; exact hPb
  · exact ⟨_, by simp, (hsuff hτ).2 rfl, fun h => hne ((hsuff hb).1 h)⟩

theorem precG_kept_low (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) (hg0 : 0 < g + d)
    (hgc : g + d < c) {Vs : (ℝ → ℝ) → ℝ → ℝ} (hmono : ∀ φ, Chooser φ → ∀ t u, t ≤ u → Vs φ t ≤ Vs φ u)
    (hstrict : ∀ t u, t < u → Vs id t < Vs id u) (Rights : ℝ → Prop)
    (hR : ∀ a ∈ LeftG p g c d, ∀ b ∈ LeftG p g c d, Rights a → Rights b) :
    undom [SuffD Vs (Precaution.V p g c d) (LeftG p g c d), fun _ => True, Rights,
      FloorR (min (-g) (-c)) (min (-g - d) 0) (-g - d)] (LeftG p g c d) = {0, clamp01 ((g + d) / (c + d))} := by
  have hτ : clamp01 ((g + d) / (c + d)) ∈ LeftG p g c d := tau_mem hp hc hd htot
  have h0 : (0 : ℝ) ∈ LeftG p g c d := zero_mem_leftG hp hc hd htot
  have hsuff := fun {t : ℝ} (ht : t ∈ LeftG p g c d) => precG_suff_iff hp hc hd htot hmono hstrict ht
  have hfl : ∀ t ∈ LeftG p g c d, (FloorR (min (-g) (-c)) (min (-g - d) 0) (-g - d) t ↔ t = 0) := by
    intro t ht
    constructor
    · intro h
      by_contra hne
      have h2 := (h.2 (lt_of_le_of_ne ht.1.1 (Ne.symm hne))).trans (min_le_right _ _)
      linarith
    · rintro rfl
      exact ⟨fun _ => le_min le_rfl (by linarith), fun h => absurd h (lt_irrefl 0)⟩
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
    have htS : t ∈ LeftG p g c d := by rcases ht with rfl | rfl; exacts [h0, hτ]
    refine ⟨htS, fun b hb ⟨hall, P, hP, hPb, hPt⟩ => ?_⟩
    rcases ht with rfl | rfl
    · have hb0 : b = 0 := (hfl b hb).1 (hall _ (by simp) ((hfl 0 h0).2 rfl))
      subst hb0; exact hPt hPb
    · have hbτ : b = clamp01 ((g + d) / (c + d)) := (hsuff hb).1 (hall _ (by simp) ((hsuff hτ).2 rfl))
      subst hbτ; exact hPt hPb

theorem precG_goods_mid (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) (hgc : g < c)
    (hcg : c ≤ g + d) (Rights : ℝ → Prop) (hR : ∀ a ∈ LeftG p g c d, ∀ b ∈ LeftG p g c d, Rights a → Rights b)
    (L : ℝ) :
    undom [fun _ => True, fun _ => True, Rights, FloorR (min (-g) (-c)) (min (-g - d) 0) L] (LeftG p g c d) =
      LeftG p g c d := by
  have hAB : min (-g - d) 0 ≤ min (-g) (-c) :=
    le_min ((min_le_left _ _).trans (by linarith)) ((min_le_left _ _).trans (by linarith))
  have hlt1 : ∀ b ∈ LeftG p g c d, b < 1 := fun b hb =>
    lt_of_le_of_ne hb.1.2 fun h => by
      have := (Precaution.certain_permitted_iff hp hc hd htot).1 (h ▸ hb.2)
      linarith
  refine undom_eq_self_of_const _ _ fun P hP a ha b hb hPa => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · exact hR a ha b hb hPa
  · have hLB : L ≤ min (-g - d) 0 := hPa.1 (hlt1 a ha)
    exact ⟨fun _ => hLB, fun _ => hLB.trans hAB⟩

theorem precG_goods_high (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) (hcg : c ≤ g)
    (Rights : ℝ → Prop) (hR : ∀ a ∈ LeftG p g c d, ∀ b ∈ LeftG p g c d, Rights a → Rights b) :
    undom [fun _ => True, fun _ => True, Rights, FloorR (min (-g) (-c)) (min (-g - d) 0) (-g)] (LeftG p g c d) =
      {1} := by
  have h1 : (1 : ℝ) ∈ LeftG p g c d :=
    ⟨⟨zero_le_one, le_rfl⟩, (Precaution.certain_permitted_iff hp hc hd htot).2 hcg⟩
  rw [undom_floor_only _ _ _ _ _ fun P hP a ha b hb hPa => ?_]
  · ext u
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    have hF1 : FloorR (min (-g) (-c)) (min (-g - d) 0) (-g) 1 :=
      ⟨fun h => absurd h (lt_irrefl 1), fun _ => le_min le_rfl (by linarith)⟩
    constructor
    · rintro ⟨hu, hF | hnone⟩
      · by_contra hne
        have hu1 : u < 1 := lt_of_le_of_ne hu.1.2 hne
        have := (hF.1 hu1).trans (min_le_left _ _)
        linarith
      · exact absurd hF1 (hnone 1 h1)
    · rintro rfl
      exact ⟨h1, Or.inl hF1⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · trivial
    · trivial
    · exact hR a ha b hb hPa

theorem precG_goods_low (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) (hg0 : 0 < g + d)
    (hgc : g + d < c) (Rights : ℝ → Prop) (hR : ∀ a ∈ LeftG p g c d, ∀ b ∈ LeftG p g c d, Rights a → Rights b) :
    undom [fun _ => True, fun _ => True, Rights, FloorR (min (-g) (-c)) (min (-g - d) 0) (-g - d)]
      (LeftG p g c d) = {0} := by
  have h0 : (0 : ℝ) ∈ LeftG p g c d := zero_mem_leftG hp hc hd htot
  rw [undom_floor_only _ _ _ _ _ fun P hP a ha b hb hPa => ?_]
  · ext u
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    have hF0 : FloorR (min (-g) (-c)) (min (-g - d) 0) (-g - d) 0 :=
      ⟨fun _ => le_min le_rfl (by linarith), fun h => absurd h (lt_irrefl 0)⟩
    constructor
    · rintro ⟨hu, hF | hnone⟩
      · by_contra hne
        have := (hF.2 (lt_of_le_of_ne hu.1.1 (Ne.symm hne))).trans (min_le_right _ _)
        linarith
      · exact absurd hF0 (hnone 0 h0)
    · rintro rfl
      exact ⟨h0, Or.inl hF0⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · trivial
    · trivial
    · exact hR a ha b hb hPa

theorem precG_kept_precS (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) (hcg : c ≤ g + d)
    (Rights : ℝ → Prop) (hR : ∀ a ∈ LeftG p g c d, ∀ b ∈ LeftG p g c d, Rights a → Rights b) (L : ℝ) :
    undom [SuffD (PrecS p d) (Precaution.V p g c d) (LeftG p g c d), fun _ => True, Rights,
      FloorR (min (-g) (-c)) (min (-g - d) 0) L] (LeftG p g c d) = {clamp01 ((g + d) / (c + d))} :=
  precG_kept hp hc hd htot hcg (fun _ hφ _ _ h => precS_mono hp.le hd.le hφ h) (precS_strict hp hd) Rights hR L

theorem precG_example (Rights : ℝ → Prop)
    (hR : ∀ a ∈ LeftG (1 / 2) 1 2 3, ∀ b ∈ LeftG (1 / 2) 1 2 3, Rights a → Rights b) (L : ℝ) :
    undom [SuffD (PrecS (1 / 2) 3) (Precaution.V (1 / 2) 1 2 3) (LeftG (1 / 2) 1 2 3), fun _ => True, Rights,
      FloorR (min (-1) (-2)) (min (-1 - 3) 0) L] (LeftG (1 / 2) 1 2 3) = {4 / 5} := by
  rw [precG_kept_precS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Rights hR L,
    clamp01_of_mem (by norm_num) (by norm_num)]
  norm_num

end PrecautionG

section Legacy

open MarketSplitFloor

variable {n w d c r : ℝ}

def LegacyV (n w d c r : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  twoVal (fun _ => 0) n (w - r * c) (r * c) 1 (w + d - r * c) (c * (1 - r))

theorem legacyV_apply (hc : c ≠ 0) (φ : ℝ → ℝ) (x : ℝ) :
    LegacyV n w d c r φ (x / c) = n * φ (w - r * (c - x)) + φ (w + d - x - r * (c - x)) := by
  have h1 : x / c * (r * c) = r * x := by
    rw [show x / c * (r * c) = r * x * (c / c) by ring, div_self hc, mul_one]
  have h2 : x / c * (c * (1 - r)) = x * (1 - r) := by
    rw [show x / c * (c * (1 - r)) = x * (1 - r) * (c / c) by ring, div_self hc, mul_one]
  simp only [LegacyV, twoVal]
  rw [h1, h2, show w - r * c + r * x = w - r * (c - x) by ring,
    show w + d - r * c - x * (1 - r) = w + d - x - r * (c - x) by ring]
  ring

theorem legacy_permitted_iff (hn : 0 < n) (hc : 0 < c) (hr0 : 0 < r) (hr1 : r < 1) (hrev : 1 < (n + 1) * r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Permitted (LegacyV n w d c r) t ↔ clamp01 (d / c) ≤ t := by
  unfold LegacyV
  rw [twoGroup_permitted_iff hn one_pos (mul_pos hr0 hc) (mul_pos hc (by linarith))
    (by nlinarith [mul_pos hc (sub_pos.2 hrev)]) ht]
  have : cross (w - r * c) (r * c) (w + d - r * c) (c * (1 - r)) = d / c := by
    unfold cross
    rw [show w + d - r * c - (w - r * c) = d by ring, show r * c + c * (1 - r) = c by ring]
  rw [this]

theorem clamp_mul (hc : 0 < c) (d : ℝ) : clamp01 (d / c) * c = max 0 (min d c) := by
  unfold clamp01
  have e : d / c * c = d := by field_simp
  rw [max_mul_of_nonneg _ _ hc.le, min_mul_of_nonneg _ _ hc.le, zero_mul, one_mul, e]
  exact congrArg (max 0) (min_comm _ _)

theorem legacy_part_permitted_iff (hn : 0 < n) (hc : 0 < c) (hr0 : 0 < r) (hr1 : r < 1)
    (hrev : 1 < (n + 1) * r) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) c) :
    Permitted (LegacyV n w d c r) (x / c) ↔ max 0 (min d c) ≤ x := by
  have ht : x / c ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx.1 hc.le, (div_le_one hc).2 hx.2⟩
  rw [legacy_permitted_iff hn hc hr0 hr1 hrev ht, le_div_iff₀ hc, clamp_mul hc]

theorem legacy_level_all (hn : 0 < n) (hc : 0 < c) (hr0 : 0 < r) (hr1 : r < 1) (hrev : 1 < (n + 1) * r)
    (hd : d ≤ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) c) : Permitted (LegacyV n w d c r) (x / c) := by
  rw [legacy_part_permitted_iff hn hc hr0 hr1 hrev hx]
  exact max_le hx.1 ((min_le_left _ _).trans (hd.trans hx.1))

theorem legacy_guarantee_clamp (hc : 0 < c) (hr0 : 0 < r) (hr1 : r < 1) {x : ℝ} (hx0 : 0 ≤ x) (hxc : x ≤ c)
    (hne : x ≠ max 0 (min d c)) : legacyG w d c r x < legacyG w d c r (max 0 (min d c)) := by
  rcases le_or_gt 0 d with hd | hd
  · have e : max 0 (min d c) = min d c := max_eq_right (le_min hd hc.le)
    rw [e] at hne ⊢
    exact legacy_part_guarantee hr0 hr1 hxc hne
  · have e : max 0 (min d c) = 0 := max_eq_left ((min_le_left _ _).trans hd.le)
    rw [e] at hne ⊢
    have hx : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hne)
    unfold legacyG
    have e0 : min (w + d - 0 - r * (c - 0)) (w - r * (c - 0)) = w + d - r * c := by
      rw [min_eq_left (by linarith)]; ring
    rw [e0]
    exact lt_of_le_of_lt (min_le_left _ _) (by nlinarith [mul_pos hx (sub_pos.2 hr1)])

def LegacyLeft (d c : ℝ) : Set ℝ := {x | x ∈ Icc (0 : ℝ) c ∧ max 0 (min d c) ≤ x}

theorem legacy_left_kept (Ps : List (ℝ → Prop)) (hc : 0 < c) (hr0 : 0 < r) (hr1 : r < 1)
    (hcst : ∀ Q ∈ Ps, ∀ x ∈ LegacyLeft d c, ∀ y ∈ LegacyLeft d c, (Q x ↔ Q y)) :
    undom (Ps ++ [fun x => legacyG w d c r (max 0 (min d c)) ≤ legacyG w d c r x]) (LegacyLeft d c) =
      {max 0 (min d c)} :=
  undom_floor_argmax Ps (legacyG w d c r) hcst
    ⟨⟨le_max_left _ _, max_le hc.le (min_le_right _ _)⟩, le_rfl⟩
    fun _ hx hne => legacy_guarantee_clamp hc hr0 hr1 hx.1.1 hx.1.2 hne

end Legacy

section Charge

open Lex.International Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Economy ι)

def part (p : ι) (δ : ℝ) : ι → ℝ := Function.update E.aN p (E.aN p + δ)

theorem part_zero (p : ι) : part E p 0 = E.aN := by
  unfold part; rw [add_zero, Function.update_eq_self]

theorem sum_part (p : ι) (δ : ℝ) : ∑ j, part E p δ j = ∑ j, E.aN j + δ := by
  unfold part
  rw [Finset.sum_update_of_mem (Finset.mem_univ p), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ E.aN (Finset.mem_univ p)]
  ring

theorem part_insider (p : ι) (δ : ℝ) : E.U (part E p δ) p = E.U E.aN p - E.κ p * δ ^ 2 / 2 := by
  unfold Economy.U
  rw [sum_part]
  have hu : part E p δ p = E.aN p + δ := by unfold part; simp
  rw [hu]
  have hk := (E.κ_pos p).ne'
  have hb : E.β p = E.κ p * E.aN p := by unfold Economy.aN; field_simp
  rw [hb]
  ring

theorem part_outsider (p : ι) {j : ι} (hj : j ≠ p) (δ : ℝ) :
    E.U (part E p δ) j = E.U E.aN j + E.β j * δ := by
  unfold Economy.U
  rw [sum_part]
  have hu : part E p δ j = E.aN j := by unfold part; simp [hj]
  rw [hu]
  ring

theorem part_surplus (p : ι) (δ : ℝ) :
    E.S (part E p δ) = E.S E.aN + E.n p * E.κ p * ((E.aE p - E.aN p) * δ - δ ^ 2 / 2) := by
  rw [E.S_eq, E.S_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ (fun i => E.B * E.aN i -
    E.n i * E.κ i * E.aN i ^ 2 / 2) (Finset.mem_univ p)]
  have hrest : ∑ i ∈ Finset.univ.erase p, (E.B * part E p δ i - E.n i * E.κ i * part E p δ i ^ 2 / 2) =
      ∑ i ∈ Finset.univ.erase p, (E.B * E.aN i - E.n i * E.κ i * E.aN i ^ 2 / 2) :=
    Finset.sum_congr rfl fun i hi => by
      have : part E p δ i = E.aN i := by unfold part; simp [Finset.ne_of_mem_erase hi]
      rw [this]
  rw [hrest]
  have hu : part E p δ p = E.aN p + δ := by unfold part; simp
  rw [hu]
  have hd := E.aE_sub_aN p
  have hn := (E.n_pos p).ne'
  have hk := (E.κ_pos p).ne'
  have hB : E.B = E.n p * E.β p + E.n p * E.κ p * (E.aE p - E.aN p) := by
    rw [hd]; field_simp; ring
  have hb : E.β p = E.κ p * E.aN p := by unfold Economy.aN; field_simp
  rw [hB, hb]
  ring

def CV (p : ι) (φ : ℝ → ℝ) (δ : ℝ) : ℝ := ∑ i, E.n i * φ (E.U (part E p δ) i)

theorem cv_id (p : ι) (δ : ℝ) : CV E p id δ = E.S (part E p δ) := by
  unfold CV Economy.S; rfl

theorem cv_id_lt (p : ι) {δ₁ δ₂ : ℝ} (h12 : δ₁ < δ₂) (h2 : δ₂ ≤ E.aE p - E.aN p) :
    CV E p id δ₁ < CV E p id δ₂ := by
  rw [cv_id, cv_id, part_surplus, part_surplus]
  have hnk := mul_pos (E.n_pos p) (E.κ_pos p)
  nlinarith [mul_pos hnk (mul_pos (sub_pos.2 h12)
    (by linarith : (0 : ℝ) < 2 * (E.aE p - E.aN p) - δ₁ - δ₂))]

theorem cv_step (p : ι) {δ₁ δ₂ : ℝ} (h12 : δ₁ ≤ δ₂) (h2 : δ₂ ≤ E.aE p - E.aN p)
    (hsep : ∀ j, j ≠ p → 0 < E.β j → E.U (part E p δ₂) j ≤ E.U (part E p δ₂) p)
    {φ : ℝ → ℝ} (hφ : Chooser φ) : CV E p φ δ₁ ≤ CV E p φ δ₂ := by
  unfold CV
  refine Chooser.sum_chooser_le_of_noCross (S := Finset.univ) (w := E.n) (x := fun i => E.U (part E p δ₂) i)
    (y := fun i => E.U (part E p δ₁) i) (fun i _ => (E.n_pos i).le) ?_ ?_ hφ
  · intro i _ j _ hi hj
    have hip : i = p := by
      by_contra hne
      have e1 := part_outsider E p hne δ₁
      have e2 := part_outsider E p hne δ₂
      have : E.β i * δ₁ ≤ E.β i * δ₂ := mul_le_mul_of_nonneg_left h12 (E.β_nonneg i)
      linarith
    subst hip
    by_cases hjp : j = i
    · subst hjp; exact le_rfl
    · have e1 := part_outsider E i hjp δ₁
      have e2 := part_outsider E i hjp δ₂
      have hβ : 0 < E.β j := by
        by_contra hb
        have h0' : E.β j = 0 := le_antisymm (not_lt.1 hb) (E.β_nonneg j)
        rw [h0'] at e1 e2
        linarith
      exact hsep j hjp hβ
  · have e1 := part_surplus E p δ₁
    have e2 := part_surplus E p δ₂
    unfold Economy.S at e1 e2
    have hnk := mul_pos (E.n_pos p) (E.κ_pos p)
    nlinarith [mul_nonneg hnk.le (mul_nonneg (sub_nonneg.2 h12)
      (by linarith : (0 : ℝ) ≤ 2 * (E.aE p - E.aN p) - δ₁ - δ₂))]

theorem partial_every (p : ι) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ E.aE p - E.aN p)
    (hsep : ∀ j, j ≠ p → 0 < E.β j → E.U (part E p δ) j ≤ E.U (part E p δ) p) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ i, E.n i * φ (E.U E.aN i) ≤ ∑ i, E.n i * φ (E.U (part E p δ) i) := by
  have h := cv_step E p hδ0 hδ hsep hφ
  unfold CV at h
  rwa [part_zero] at h

theorem cv_cautious (p : ι) {δ₁ δ₂ : ℝ} (h0 : 0 ≤ δ₁) (h12 : δ₁ < δ₂)
    (habove : ∀ j, j ≠ p → 0 < E.β j → E.U (part E p δ₁) p ≤ E.U (part E p δ₁) j) :
    CV E p (fun x => min x (E.U (part E p δ₁) p)) δ₂ < CV E p (fun x => min x (E.U (part E p δ₁) p)) δ₁ := by
  have hp2 : E.U (part E p δ₂) p < E.U (part E p δ₁) p := by
    rw [part_insider, part_insider]
    have hsq : δ₁ ^ 2 < δ₂ ^ 2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left hsq (E.κ_pos p)]
  have hterm : ∀ i, i ≠ p → E.n i * min (E.U (part E p δ₂) i) (E.U (part E p δ₁) p) =
      E.n i * min (E.U (part E p δ₁) i) (E.U (part E p δ₁) p) := by
    intro i hip
    rcases (E.β_nonneg i).lt_or_eq with hβ | hβ
    · have h1 := habove i hip hβ
      have h2 : E.U (part E p δ₁) p ≤ E.U (part E p δ₂) i := by
        rw [part_outsider E p hip] at h1 ⊢
        have := mul_le_mul_of_nonneg_left h12.le hβ.le
        linarith
      rw [min_eq_right h1, min_eq_right h2]
    · rw [part_outsider E p hip, part_outsider E p hip, ← hβ]
      simp
  simp only [CV]
  apply Finset.sum_lt_sum
  · intro i _
    rcases eq_or_ne i p with rfl | hip
    · rw [min_eq_left hp2.le, min_self]
      exact mul_le_mul_of_nonneg_left hp2.le (E.n_pos i).le
    · exact (hterm i hip).le
  · refine ⟨p, Finset.mem_univ p, ?_⟩
    rw [min_eq_left hp2.le, min_self]
    exact mul_lt_mul_of_pos_left hp2 (E.n_pos p)

def CBeats (p : ι) (δ' δ : ℝ) : Prop :=
  (∀ φ, Chooser φ → CV E p φ δ ≤ CV E p φ δ') ∧ ∃ φ, Chooser φ ∧ CV E p φ δ < CV E p φ δ'

def CPermitted (p : ι) (δ : ℝ) : Prop :=
  δ ∈ Icc 0 (E.aE p - E.aN p) ∧ ∀ δ' ∈ Icc 0 (E.aE p - E.aN p), ¬ CBeats E p δ' δ

theorem cpermitted_of_above (p : ι) {δ : ℝ} (hδ : δ ∈ Icc 0 (E.aE p - E.aN p))
    (habove : ∀ j, j ≠ p → 0 < E.β j → E.U (part E p δ) p ≤ E.U (part E p δ) j) : CPermitted E p δ := by
  refine ⟨hδ, fun δ' hδ' ⟨hw, φ, hφ, hs⟩ => ?_⟩
  rcases lt_trichotomy δ' δ with hlt | rfl | hgt
  · have h1 := hw id chooser_id
    have h2 := cv_id_lt E p hlt hδ.2
    linarith
  · exact lt_irrefl _ hs
  · have h1 := hw _ (chooser_min (E.U (part E p δ) p))
    have h2 := cv_cautious E p hδ.1 hgt habove
    linarith

theorem cbeats_of_below (p : ι) {δ δ' : ℝ} (hlt : δ < δ') (h2 : δ' ≤ E.aE p - E.aN p)
    (hsep : ∀ j, j ≠ p → 0 < E.β j → E.U (part E p δ') j ≤ E.U (part E p δ') p) : CBeats E p δ' δ :=
  ⟨fun _ hφ => cv_step E p hlt.le h2 hsep hφ, id, chooser_id, cv_id_lt E p hlt h2⟩

def Above (p : ι) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ j, j ≠ p → 0 < E.β j → E.U (part E p δ) p ≤ E.U (part E p δ) j

theorem above_mono (p : ι) : Monotone (Above E p) := by
  intro δ δ' hle ⟨h0, h⟩
  refine ⟨h0.trans hle, fun j hj hβ => ?_⟩
  have h1 := h j hj hβ
  rw [part_insider, part_outsider E p hj] at h1 ⊢
  have hsq : δ ^ 2 ≤ δ' ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq (E.κ_pos p).le, mul_le_mul_of_nonneg_left hle hβ.le]

theorem above_on_band (p : ι) {δL : ℝ} (hL : δL ∈ Icc 0 (E.aE p - E.aN p))
    (hlev : ∀ j, j ≠ p → 0 < E.β j → E.U (part E p δL) j = E.U (part E p δL) p) :
    ∀ δ ∈ Icc δL (E.aE p - E.aN p), Above E p δ := by
  have hA : Above E p δL := ⟨hL.1, fun j hj hβ => (hlev j hj hβ).ge⟩
  have hB : Above E p (E.aE p - E.aN p) := above_mono E p hL.2 hA
  intro δ hδ
  exact of_eq_true (RobustJudgment.band_common (above_mono E p) (eq_true hA) (eq_true hB) δ hδ)

theorem cpermitted_iff_level (p : ι) {δL : ℝ} (hL : δL ∈ Icc 0 (E.aE p - E.aN p))
    (hlev : ∀ j, j ≠ p → 0 < E.β j → E.U (part E p δL) j = E.U (part E p δL) p) {δ : ℝ}
    (hδ : δ ∈ Icc 0 (E.aE p - E.aN p)) : CPermitted E p δ ↔ δL ≤ δ := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact h.2 δL hL (cbeats_of_below E p hlt hL.2 fun j hj hβ => (hlev j hj hβ).le)
  · intro hle
    exact cpermitted_of_above E p hδ (above_on_band E p hL hlev δ ⟨hle, hδ.2⟩).2

theorem cpermitted_iff_full (p : ι)
    (hsep : ∀ j, j ≠ p → 0 < E.β j → E.U (part E p (E.aE p - E.aN p)) j ≤ E.U (part E p (E.aE p - E.aN p)) p)
    {δ : ℝ} (hδ : δ ∈ Icc 0 (E.aE p - E.aN p)) : CPermitted E p δ ↔ δ = E.aE p - E.aN p := by
  constructor
  · intro h
    by_contra hne
    exact h.2 _ ⟨hδ.1.trans hδ.2, le_rfl⟩
      (cbeats_of_below E p (lt_of_le_of_ne hδ.2 hne) le_rfl hsep)
  · rintro rfl
    refine ⟨hδ, fun δ' hδ' ⟨hw, φ, hφ, hs⟩ => ?_⟩
    rcases lt_or_eq_of_le hδ'.2 with hlt | rfl
    · have h1 := hw id chooser_id
      have h2 := cv_id_lt E p hlt le_rfl
      linarith
    · exact lt_irrefl _ hs

theorem cpermitted_all (p : ι)
    (h0 : ∀ j, j ≠ p → 0 < E.β j → E.U (part E p 0) p ≤ E.U (part E p 0) j) {δ : ℝ}
    (hδ : δ ∈ Icc 0 (E.aE p - E.aN p)) : CPermitted E p δ :=
  cpermitted_of_above E p hδ (above_mono E p hδ.1 ⟨le_rfl, h0⟩).2

def G (p : ι) (δ : ℝ) : ℝ := Finset.univ.inf' ⟨p, Finset.mem_univ p⟩ fun i => E.U (part E p δ) i

theorem charge_kept (Ps : List (ℝ → Prop)) (p : ι) {S : Set ℝ} {a : ℝ} (ha : a ∈ S) (hmin : ∀ δ ∈ S, a ≤ δ)
    (h0 : 0 ≤ a) (hworst : ∀ i, E.U (part E p a) p ≤ E.U (part E p a) i)
    (hcst : ∀ Q ∈ Ps, ∀ x ∈ S, ∀ y ∈ S, (Q x ↔ Q y)) :
    undom (Ps ++ [fun δ => G E p a ≤ G E p δ]) S = {a} :=
  MarketSplitFloor.undom_floor_argmax Ps (G E p) hcst ha fun δ hδ hne => by
    have hlt : a < δ := lt_of_le_of_ne (hmin δ hδ) (Ne.symm hne)
    have hGa : G E p a = E.U (part E p a) p := by
      unfold G
      exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ p)) (Finset.le_inf' _ _ fun i _ => hworst i)
    have hGd : G E p δ ≤ E.U (part E p δ) p := by
      unfold G; exact Finset.inf'_le _ (Finset.mem_univ p)
    rw [hGa]
    refine lt_of_le_of_lt hGd ?_
    rw [part_insider, part_insider]
    have hsq : a ^ 2 < δ ^ 2 := by nlinarith [h0]
    nlinarith [mul_lt_mul_of_pos_left hsq (E.κ_pos p)]

end Charge

theorem durability_band :
    {p : ℝ | 0 < p ∧ p < 1 ∧ ∀ π ∈ FloorCases.PF p, FloorCases.FL π} = Set.Ioc 0 (2 / 3) := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
  constructor
  · rintro ⟨h0, h1, h⟩
    exact ⟨h0, (FloorCases.continuum_iff h0 h1).1 h⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h0, by linarith, (FloorCases.continuum_iff h0 (by linarith)).2 h1⟩

end Lex.RangeInteriors
