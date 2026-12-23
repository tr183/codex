import Lex.WSMkt
import Lex.SmallTable
import Lex.MenuModels
import Lex.GroupLift

namespace Lex.EqualLevels

open MinCascade CostlyTwoGroupOrder WSMkt Filter

theorem undom_four {α : Type*} {S : Set α} {P F R Q : α → Prop} (hP : ∀ a ∈ S, ∀ b ∈ S, (P a ↔ P b))
    (hF : ∀ a ∈ S, F a) (hR : ∀ a ∈ S, ∀ b ∈ S, (R a ↔ R b)) {m : α} (hm : m ∈ S) (hQ : Q m) :
    undom [P, F, R, Q] S = {a | a ∈ S ∧ Q a} := by
  ext a
  simp only [undom, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ha, hn⟩
    refine ⟨ha, ?_⟩
    by_contra hQa
    refine hn m hm ⟨fun T hT hTa => ?_, Q, by simp, hQ, hQa⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl
    exacts [(hP a ha m hm).1 hTa, hF m hm, (hR a ha m hm).1 hTa, hQ]
  · rintro ⟨ha, hQa⟩
    refine ⟨ha, fun b hb ⟨_, T, hT, hTb, hTa⟩ => hTa ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl
    exacts [(hP b hb a ha).1 hTb, hF a ha, (hR b hb a ha).1 hTb, hQa]

section Weighted

variable {n₁ n₂ lam u v G L : ℝ}

theorem exists_top (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) :
    ∃ m, wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m) := by
  rcases le_total (wgR n₁ n₂ lam u v G L) (wgF n₁ n₂ lam u v) with h | h
  · exact ⟨wFstar n₁ n₂ lam u v, by rw [wguar_Fstar hn₁ hn₂ hl]; exact (max_eq_left h).le⟩
  · exact ⟨wRstar n₁ n₂ lam u v G L, by rw [wguar_Rstar hn₁ hn₂ hl]; exact (max_eq_right h).le⟩

theorem top_set (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) :
    (wgF n₁ n₂ lam u v < wgR n₁ n₂ lam u v G L →
      {m | wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m)} = {wRstar n₁ n₂ lam u v G L}) ∧
    (wgR n₁ n₂ lam u v G L < wgF n₁ n₂ lam u v →
      {m | wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m)} = {wFstar n₁ n₂ lam u v}) ∧
    (wgF n₁ n₂ lam u v = wgR n₁ n₂ lam u v G L →
      {m | wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m)} =
        {wFstar n₁ n₂ lam u v, wRstar n₁ n₂ lam u v G L}) := by
  have hR : wtstar n₁ n₂ lam u v G L = wgR n₁ n₂ lam u v G L →
      wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L (wRstar n₁ n₂ lam u v G L)) := fun h => by
    rw [wguar_Rstar hn₁ hn₂ hl]; exact h.le
  have hF : wtstar n₁ n₂ lam u v G L = wgF n₁ n₂ lam u v →
      wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L (wFstar n₁ n₂ lam u v)) := fun h => by
    rw [wguar_Fstar hn₁ hn₂ hl]; exact h.le
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have ht : wtstar n₁ n₂ lam u v G L = wgR n₁ n₂ lam u v G L := max_eq_right h.le
    ext m
    refine ⟨fun hm => ?_, fun hm => by rw [Set.mem_singleton_iff.1 hm]; exact hR ht⟩
    rcases wtop_cases hn₁ hn₂ hl hm with ⟨-, -, e⟩ | ⟨-, e, -⟩
    · rw [ht] at e; exact absurd e h.ne
    · exact e
  · have ht : wtstar n₁ n₂ lam u v G L = wgF n₁ n₂ lam u v := max_eq_left h.le
    ext m
    refine ⟨fun hm => ?_, fun hm => by rw [Set.mem_singleton_iff.1 hm]; exact hF ht⟩
    rcases wtop_cases hn₁ hn₂ hl hm with ⟨-, e, -⟩ | ⟨-, -, e⟩
    · exact e
    · rw [ht] at e; exact absurd e h.ne
  · ext m
    constructor
    · intro hm
      rcases wtop_cases hn₁ hn₂ hl hm with ⟨-, e, -⟩ | ⟨-, e, -⟩
      exacts [Or.inl e, Or.inr e]
    · rintro (e | e)
      · rw [e]; exact hF (max_eq_left h.ge)
      · rw [Set.mem_singleton_iff.1 e]; exact hR (max_eq_right h.le)

variable {Suff Rights : Law → Prop} {phi : Prop}

theorem od_top_w (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) (hphi : phi)
    (hS : ∀ a ∈ wJm n₁ n₂ lam u v G L, ∀ b ∈ wJm n₁ n₂ lam u v G L, (Suff a ↔ Suff b))
    (hRt : ∀ a ∈ wJm n₁ n₂ lam u v G L, ∀ b ∈ wJm n₁ n₂ lam u v G L, (Rights a ↔ Rights b)) :
    undom (wtests n₁ n₂ lam u v G L Suff Rights phi) (wJm n₁ n₂ lam u v G L) =
      {m | wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m)} := by
  obtain ⟨m, hm⟩ := exists_top (u := u) (v := v) (G := G) (L := L) hn₁ hn₂ hl
  refine (undom_four hS (fun _ _ => Or.inr hphi) hRt (wtop_mem hn₁ hn₂ hl hm) hm).trans ?_
  ext a
  exact ⟨fun h => h.2, fun h => ⟨wtop_mem hn₁ hn₂ hl h, h⟩⟩

theorem od_eq_w (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) (heq : wgF n₁ n₂ lam u v = wgR n₁ n₂ lam u v G L)
    (hphi : phi) (hS : ∀ a ∈ wJm n₁ n₂ lam u v G L, ∀ b ∈ wJm n₁ n₂ lam u v G L, (Suff a ↔ Suff b))
    (hRt : ∀ a ∈ wJm n₁ n₂ lam u v G L, ∀ b ∈ wJm n₁ n₂ lam u v G L, (Rights a ↔ Rights b)) :
    undom (wtests n₁ n₂ lam u v G L Suff Rights phi) (wJm n₁ n₂ lam u v G L) =
      {wFstar n₁ n₂ lam u v, wRstar n₁ n₂ lam u v G L} :=
  (od_top_w hn₁ hn₂ hl hphi hS hRt).trans ((top_set hn₁ hn₂ hl).2.2 heq)

theorem both_kept_iff_w (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) (hphi : phi)
    (hS : ∀ a ∈ wJm n₁ n₂ lam u v G L, ∀ b ∈ wJm n₁ n₂ lam u v G L, (Suff a ↔ Suff b))
    (hRt : ∀ a ∈ wJm n₁ n₂ lam u v G L, ∀ b ∈ wJm n₁ n₂ lam u v G L, (Rights a ↔ Rights b)) :
    undom (wtests n₁ n₂ lam u v G L Suff Rights phi) (wJm n₁ n₂ lam u v G L) =
        {wFstar n₁ n₂ lam u v, wRstar n₁ n₂ lam u v G L} ↔
      wgF n₁ n₂ lam u v = wgR n₁ n₂ lam u v G L := by
  refine ⟨fun h => ?_, fun h => od_eq_w hn₁ hn₂ hl h hphi hS hRt⟩
  rw [od_top_w hn₁ hn₂ hl hphi hS hRt] at h
  have hF : wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L (wFstar n₁ n₂ lam u v)) :=
    h.ge (Or.inl rfl)
  have hR : wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L (wRstar n₁ n₂ lam u v G L)) :=
    h.ge (Or.inr rfl)
  rw [wguar_Fstar hn₁ hn₂ hl] at hF
  rw [wguar_Rstar hn₁ hn₂ hl] at hR
  exact le_antisymm ((le_max_left _ _).trans hR) ((le_max_right _ _).trans hF)

theorem od_fails_le_w (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) (hle : wgR n₁ n₂ lam u v G L ≤ wgF n₁ n₂ lam u v)
    (hphi : ¬ phi) (hS : ∀ a ∈ wJm n₁ n₂ lam u v G L, ∀ b ∈ wJm n₁ n₂ lam u v G L, (Suff a ↔ Suff b))
    (hRt : ∀ a ∈ wJm n₁ n₂ lam u v G L, ∀ b ∈ wJm n₁ n₂ lam u v G L, (Rights a ↔ Rights b)) :
    undom (wtests n₁ n₂ lam u v G L Suff Rights phi) (wJm n₁ n₂ lam u v G L) = {wFstar n₁ n₂ lam u v} := by
  have hM : wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L (wFstar n₁ n₂ lam u v)) := by
    rw [wguar_Fstar hn₁ hn₂ hl]; exact (max_eq_left hle).le
  have hMJ := wtop_mem hn₁ hn₂ hl hM
  refine undom_eq_singleton _ hMJ fun l hl' hne => ⟨fun P hP hPl => ?_, ?_⟩
  · rcases mem_wtests.1 hP with rfl | rfl | rfl | rfl
    exacts [(hS l hl' _ hMJ).1 hPl, Or.inl rfl, (hRt l hl' _ hMJ).1 hPl, hM]
  · by_cases hfl : wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L l)
    · rcases wtop_cases hn₁ hn₂ hl hfl with ⟨-, e, -⟩ | ⟨h1, -, -⟩
      · exact absurd e hne
      · refine ⟨_, mem_wtests.2 (Or.inr (Or.inl rfl)), Or.inl rfl, fun h => ?_⟩
        rcases h with h | h
        · rw [h1] at h; exact absurd h (by decide)
        · exact hphi h
    · exact ⟨_, mem_wtests.2 (Or.inr (Or.inr (Or.inr rfl))), hM, hfl⟩

theorem undom_split {α : Type*} {S : Set α} {P F R Q : α → Prop} (hP : ∀ a ∈ S, ∀ b ∈ S, (P a ↔ P b))
    (hR : ∀ a ∈ S, ∀ b ∈ S, (R a ↔ R b)) {m : α} (hm : m ∈ S) (hQ : ∀ a, Q a ↔ a = m) (hF : ¬ F m) :
    undom [P, F, R, Q] S = insert m {a | a ∈ S ∧ F a} := by
  ext a
  simp only [undom, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨ha, hn⟩
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    refine hn m hm ⟨fun T hT hTa => ?_, Q, by simp, (hQ m).2 rfl, fun h' => h1 ((hQ a).1 h')⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl
    exacts [(hP a ha m hm).1 hTa, absurd ⟨ha, hTa⟩ h2, (hR a ha m hm).1 hTa, (hQ m).2 rfl]
  · rintro (rfl | ⟨ha, hFa⟩)
    · refine ⟨hm, fun b hb hd => ?_⟩
      have hb' := (hQ b).1 (hd.1 Q (by simp) ((hQ a).2 rfl))
      obtain ⟨-, T, -, h1, h2⟩ := hd
      rw [hb'] at h1; exact h2 h1
    · refine ⟨ha, fun b hb hd => ?_⟩
      have hFb := hd.1 F (by simp) hFa
      obtain ⟨-, T, hT, hTb, hTa⟩ := hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl | rfl
      · exact hTa ((hP b hb a ha).1 hTb)
      · exact hTa hFa
      · exact hTa ((hR b hb a ha).1 hTb)
      · rw [(hQ b).1 hTb] at hFb; exact hF hFb

theorem od_fails_lt_w (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) (hlt : wgF n₁ n₂ lam u v < wgR n₁ n₂ lam u v G L)
    (hphi : ¬ phi) (hS : ∀ a ∈ wJm n₁ n₂ lam u v G L, ∀ b ∈ wJm n₁ n₂ lam u v G L, (Suff a ↔ Suff b))
    (hRt : ∀ a ∈ wJm n₁ n₂ lam u v G L, ∀ b ∈ wJm n₁ n₂ lam u v G L, (Rights a ↔ Rights b)) :
    undom (wtests n₁ n₂ lam u v G L Suff Rights phi) (wJm n₁ n₂ lam u v G L) =
      insert (wRstar n₁ n₂ lam u v G L) {m | m ∈ wJm n₁ n₂ lam u v G L ∧ m.1 = false} := by
  have ht := (top_set (u := u) (v := v) (G := G) (L := L) hn₁ hn₂ hl).1 hlt
  have hQ : ∀ m, wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m) ↔ m = wRstar n₁ n₂ lam u v G L :=
    fun m => (Set.ext_iff.1 ht m).trans Set.mem_singleton_iff
  refine (undom_split hS hRt (wtop_mem hn₁ hn₂ hl ((hQ _).2 rfl)) hQ ?_).trans ?_
  · rintro (h | h)
    · exact absurd h (by simp [wRstar])
    · exact hphi h
  · ext m
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, hphi, or_false]

theorem total_w (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) (m : Law) :
    n₁ * (wlev n₁ n₂ lam u v G L m).1 + n₂ * (wlev n₁ n₂ lam u v G L m).2 =
      n₁ * (base u v G L m.1).1 + n₂ * (base u v G L m.1).2 - (lam - 1) * |m.2| := by
  unfold wlev
  rcases le_total 0 m.2 with hs | hs
  · rw [wshift_of_nonneg hl hs, abs_of_nonneg hs]; simp only; field_simp; ring
  · rw [wshift_of_nonpos hl hs, abs_of_nonpos hs]; simp only; field_simp; ring

theorem free_zero_mem (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) (hGL : n₁ * G < n₂ * L) :
    ((false, 0) : Law) ∈ wJm n₁ n₂ lam u v G L := by
  intro m hm
  obtain ⟨-, φ, hφ, hs⟩ := id hm
  have h1 := hm.1 id chooser_id
  simp only [id] at h1
  rw [total_w hn₁ hn₂ hl, total_w hn₁ hn₂ hl] at h1
  obtain ⟨f, s⟩ := m
  have hp : 0 ≤ (lam - 1) * |s| := mul_nonneg (by linarith) (abs_nonneg s)
  cases f
  · have h2 : (lam - 1) * |s| ≤ 0 := by simp only [abs_zero, mul_zero] at h1; linarith
    have h3 : |s| = 0 := by
      rcases mul_eq_zero.1 (le_antisymm h2 hp) with h | h
      · linarith
      · exact h
    rw [abs_eq_zero.1 h3] at hs
    exact lt_irrefl _ hs
  · simp only [base, abs_zero, mul_zero] at h1
    nlinarith

theorem weqLevel_mul_ge (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) {x y : ℝ} (h : y ≤ x) :
    (n₁ + lam * n₂) * weqLevel n₁ n₂ lam x y = n₁ * x + lam * n₂ * y := by
  rcases h.eq_or_lt with e | h
  · subst e
    have h1 := weqLevel_mul_le hn₁ hn₂ hl (le_refl y)
    have h2 : 0 < lam * n₁ + n₂ := by nlinarith
    have h3 : weqLevel n₁ n₂ lam y y = y := by
      apply mul_left_cancel₀ h2.ne'; rw [h1]; ring
    rw [h3]; ring
  · exact weqLevel_mul_lt hn₁ hn₂ hl h

theorem first_sub_w (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) (hvu : v ≤ u) (h : v - L ≤ u + G) :
    (n₁ + lam * n₂) * (wgR n₁ n₂ lam u v G L - wgF n₁ n₂ lam u v) = n₁ * G - lam * n₂ * L := by
  have h1 := weqLevel_mul_ge hn₁ hn₂ hl hvu
  have h2 := weqLevel_mul_ge hn₁ hn₂ hl h
  unfold wgR wgF
  linear_combination h2 - h1

theorem first_eq_iff_w (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) (hvu : v ≤ u) (h : v - L ≤ u + G) :
    wgF n₁ n₂ lam u v = wgR n₁ n₂ lam u v G L ↔ n₁ * G = lam * n₂ * L := by
  have hk := first_sub_w hn₁ hn₂ hl hvu h
  have hp : 0 < n₁ + lam * n₂ := by nlinarith
  constructor
  · intro e; rw [e, sub_self, mul_zero] at hk; linarith
  · intro e; rw [e, sub_self] at hk
    linarith [(mul_eq_zero.1 hk).resolve_left hp.ne']

theorem first_lt_iff_w (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) (hvu : v ≤ u) (h : v - L ≤ u + G) :
    wgF n₁ n₂ lam u v < wgR n₁ n₂ lam u v G L ↔ lam * n₂ * L < n₁ * G := by
  have hk := first_sub_w hn₁ hn₂ hl hvu h
  have hp : 0 < n₁ + lam * n₂ := by nlinarith
  constructor
  · intro e; have := mul_pos hp (sub_pos.2 e); linarith
  · intro e
    have : 0 < (n₁ + lam * n₂) * (wgR n₁ n₂ lam u v G L - wgF n₁ n₂ lam u v) := by rw [hk]; linarith
    exact sub_pos.1 (pos_of_mul_pos_right this hp.le)

theorem third_eq_iff_w (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) (huv : u ≤ v) (h : u + G ≤ v - L) :
    wgF n₁ n₂ lam u v = wgR n₁ n₂ lam u v G L ↔ lam * n₁ * G = n₂ * L := by
  have h1 := weqLevel_mul_le hn₁ hn₂ hl huv
  have h2 := weqLevel_mul_le hn₁ hn₂ hl h
  have hp : 0 < lam * n₁ + n₂ := by nlinarith
  have hk : (lam * n₁ + n₂) * (wgR n₁ n₂ lam u v G L - wgF n₁ n₂ lam u v) = lam * n₁ * G - n₂ * L := by
    unfold wgR wgF; linear_combination h2 - h1
  constructor
  · intro e; rw [e, sub_self, mul_zero] at hk; linarith
  · intro e; rw [e, sub_self] at hk
    linarith [(mul_eq_zero.1 hk).resolve_left hp.ne']

theorem middle_eq_iff_w (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) (huv : u ≤ v) (h : v - L ≤ u + G) :
    wgF n₁ n₂ lam u v = wgR n₁ n₂ lam u v G L ↔
      (n₁ + lam * n₂) * (lam * n₁ * u + n₂ * v) = (lam * n₁ + n₂) * (n₁ * (u + G) + lam * n₂ * (v - L)) := by
  have h1 := weqLevel_mul_le hn₁ hn₂ hl huv
  have h2 := weqLevel_mul_ge hn₁ hn₂ hl h
  have hp : 0 < lam * n₁ + n₂ := by nlinarith
  have hq : 0 < n₁ + lam * n₂ := by nlinarith
  unfold wgR wgF
  rw [← h1, ← h2]
  constructor
  · intro e; rw [e]; ring
  · intro e
    apply mul_left_cancel₀ (mul_pos hq hp).ne'
    linear_combination e

theorem mean_le (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {φ : ℝ → ℝ} (hφ : Chooser φ) {p q g : ℝ}
    (h : n₁ * p + n₂ * q ≤ (n₁ + n₂) * g) : n₁ * φ p + n₂ * φ q ≤ (n₁ + n₂) * φ g := by
  have hs : 0 < n₁ + n₂ := by linarith
  have hj := Chooser.jensen2 hφ (p := n₁ / (n₁ + n₂)) (a := p) (b := q) (by positivity)
    ((div_le_one hs).2 (by linarith))
  have e : 1 - n₁ / (n₁ + n₂) = n₂ / (n₁ + n₂) := by field_simp; ring
  rw [e] at hj
  have hm : n₁ / (n₁ + n₂) * p + n₂ / (n₁ + n₂) * q ≤ g := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hs]; linarith
  have h1 := hj.trans (hφ.1 hm)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hs] at h1
  linarith

theorem regressive_le {m n a : ℝ} (hm : 0 < m) (hn : 0 < n) (hl : 1 < lam) (ha : 0 ≤ a) {φ : ℝ → ℝ} (hφ : Chooser φ)
    {p q : ℝ} (hpq : p ≤ q) : m * φ (p - lam * a / m) + n * φ (q + a / n) ≤ m * φ p + n * φ q := by
  have h1 : 0 ≤ lam * a / m := by positivity
  have h2 : 0 ≤ a / n := by positivity
  have hs := Chooser.secant_le' hφ (x₁ := p - lam * a / m) (y₁ := p) (x₂ := q) (y₂ := q + a / n) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have hd : 0 ≤ φ p - φ (p - lam * a / m) := sub_nonneg.2 (hφ.1 (by linarith))
  rcases ha.eq_or_lt with e | ha
  · subst e; simp
  have k : lam * (n * (φ (q + a / n) - φ q)) ≤ m * (φ p - φ (p - lam * a / m)) := by
    have e1 : (φ (q + a / n) - φ q) * (p - (p - lam * a / m)) * (m * n / a) =
        lam * (n * (φ (q + a / n) - φ q)) := by field_simp; ring
    have e2 : (φ p - φ (p - lam * a / m)) * (q + a / n - q) * (m * n / a) = m * (φ p - φ (p - lam * a / m)) := by
      field_simp; ring
    rw [← e1, ← e2]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  have hd' : 0 ≤ φ (q + a / n) - φ q := sub_nonneg.2 (hφ.1 (by linarith))
  nlinarith [mul_nonneg hn.le hd']

theorem beaten_of_low (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) {s x y : ℝ}
    (h : guar (wshift n₁ n₂ lam s x y) < min x y) :
    ∃ s', WBeats n₁ n₂ (wshift n₁ n₂ lam s' x y) (wshift n₁ n₂ lam s x y) := by
  have hz : wshift n₁ n₂ lam 0 x y = (x, y) := by simp [wshift]
  have hA : n₁ * (s / n₁) = s := mul_div_cancel₀ s hn₁.ne'
  have hB : n₂ * (lam * s / n₂) = lam * s := mul_div_cancel₀ _ hn₂.ne'
  have hA' : n₁ * (lam * s / n₁) = lam * s := mul_div_cancel₀ _ hn₁.ne'
  have hB' : n₂ * (s / n₂) = s := mul_div_cancel₀ s hn₂.ne'
  have hl0 : 0 < lam := by linarith
  rcases le_total 0 s with hs | hs
  · rw [wshift_of_nonneg hl hs] at h ⊢
    unfold guar at h
    simp only at h
    have hs1 : 0 ≤ s / n₁ := by positivity
    have hlow : y - lam * s / n₂ < min x y := by
      rcases min_lt_iff.1 h with h1 | h1
      · linarith [min_le_left x y]
      · exact h1
    have hspos : 0 < s := by
      rcases hs.eq_or_lt with e | e
      · subst e; have := min_le_right x y; simp at hlow
      · exact e
    rcases le_or_gt x y with hxy | hxy
    ·
      rw [min_eq_left hxy] at hlow
      refine ⟨weqShift n₁ n₂ lam x y, ?_⟩
      rw [wshift_weqShift hn₁ hn₂ hl]
      set g := weqLevel n₁ n₂ lam x y with hg
      have hE := weqLevel_mul_le hn₁ hn₂ hl hxy
      rw [← hg] at hE
      have hgx : x ≤ g := by
        have hD : 0 < lam * n₁ + n₂ := by nlinarith
        refine le_of_mul_le_mul_left ?_ hD
        rw [hE]; nlinarith
      have hq : n₂ * (y - lam * s / n₂) < n₂ * g := mul_lt_mul_of_pos_left (by linarith) hn₂
      have hsg : n₁ * (g - x) < s := by
        have : lam * (n₁ * (g - x)) < lam * s := by nlinarith
        exact lt_of_mul_lt_mul_left this hl0.le
      have ht : n₁ * (x + s / n₁) + n₂ * (y - lam * s / n₂) < (n₁ + n₂) * g := by
        have : (lam - 1) * (n₁ * (g - x)) < (lam - 1) * s := mul_lt_mul_of_pos_left hsg (by linarith)
        nlinarith
      exact ⟨fun φ hφ => by simp only; linarith [mean_le hn₁ hn₂ hφ ht.le], id, chooser_id, by
        simp only [id]; linarith⟩
    ·
      refine ⟨0, ?_⟩
      rw [hz]
      refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
      · have := regressive_le hn₂ hn₁ hl hs hφ hxy.le
        simp only; linarith
      · simp only [id]; nlinarith
  · rw [wshift_of_nonpos hl hs] at h ⊢
    unfold guar at h
    simp only at h
    have hs1 : s / n₂ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs hn₂.le
    have hlow : x + lam * s / n₁ < min x y := by
      rcases min_lt_iff.1 h with h1 | h1
      · exact h1
      · linarith [min_le_right x y]
    have hsneg : s < 0 := by
      rcases hs.eq_or_lt with e | e
      · subst e; have := min_le_left x y; simp at hlow
      · exact e
    rcases le_or_gt y x with hxy | hxy
    · rw [min_eq_right hxy] at hlow
      refine ⟨weqShift n₁ n₂ lam x y, ?_⟩
      rw [wshift_weqShift hn₁ hn₂ hl]
      set g := weqLevel n₁ n₂ lam x y with hg
      have hE := weqLevel_mul_ge hn₁ hn₂ hl hxy
      rw [← hg] at hE
      have hgy : y ≤ g := by
        have hD : 0 < n₁ + lam * n₂ := by nlinarith
        refine le_of_mul_le_mul_left ?_ hD
        rw [hE]; nlinarith
      have hq : n₁ * (x + lam * s / n₁) < n₁ * g := mul_lt_mul_of_pos_left (by linarith) hn₁
      have hsg : n₂ * (g - y) < -s := by
        have : lam * (n₂ * (g - y)) < lam * -s := by nlinarith
        exact lt_of_mul_lt_mul_left this hl0.le
      have ht : n₁ * (x + lam * s / n₁) + n₂ * (y - s / n₂) < (n₁ + n₂) * g := by
        have : (lam - 1) * (n₂ * (g - y)) < (lam - 1) * -s := mul_lt_mul_of_pos_left hsg (by linarith)
        nlinarith
      exact ⟨fun φ hφ => by simp only; linarith [mean_le hn₁ hn₂ hφ ht.le], id, chooser_id, by
        simp only [id]; linarith⟩
    · refine ⟨0, ?_⟩
      rw [hz]
      refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
      · have := regressive_le hn₁ hn₂ hl (neg_nonneg.2 hs) hφ hxy.le
        have e1 : x - lam * -s / n₁ = x + lam * s / n₁ := by ring
        have e2 : y + -s / n₂ = y - s / n₂ := by ring
        rw [e1, e2] at this
        simp only; linarith
      · simp only [id]; nlinarith

theorem low_le_guar (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) {m : Law} (hm : m ∈ wJm n₁ n₂ lam u v G L) :
    min (base u v G L m.1).1 (base u v G L m.1).2 ≤ guar (wlev n₁ n₂ lam u v G L m) := by
  by_contra h
  obtain ⟨s', hs'⟩ := beaten_of_low hn₁ hn₂ hl (not_le.1 h)
  exact hm (m.1, s') hs'

end Weighted

section Equal

variable {lam u v G L : ℝ} {Suff Rights : Law → Prop} {phi : Prop}

theorem od_eq (hl : 1 < lam) (heq : gF u v lam = gR u v G L lam) (hphi : phi)
    (hS : ∀ a ∈ Jm u v G L lam, ∀ b ∈ Jm u v G L lam, (Suff a ↔ Suff b))
    (hRt : ∀ a ∈ Jm u v G L lam, ∀ b ∈ Jm u v G L lam, (Rights a ↔ Rights b)) :
    undom (tests u v G L lam Suff Rights phi) (Jm u v G L lam) = {Fstar u v lam, Rstar u v G L lam} := by
  have hF : tstar u v G L lam ≤ guar (lev u v G L lam (Fstar u v lam)) := by
    rw [guar_Fstar hl]; exact (max_eq_left heq.ge).le
  have hR : tstar u v G L lam ≤ guar (lev u v G L lam (Rstar u v G L lam)) := by
    rw [guar_Rstar hl]; exact (max_eq_right heq.le).le
  refine (undom_four hS (fun _ _ => Or.inr hphi) hRt (top_mem_J hl hF) hF).trans ?_
  ext a
  constructor
  · rintro ⟨-, h⟩
    rcases top_cases hl h with ⟨-, e, -⟩ | ⟨-, e, -⟩
    exacts [Or.inl e, Or.inr e]
  · rintro (e | e)
    · rw [e]; exact ⟨top_mem_J hl hF, hF⟩
    · rw [Set.mem_singleton_iff.1 e]; exact ⟨top_mem_J hl hR, hR⟩

theorem gF_eq_gR_iff (hl : 1 < lam) :
    gF u v lam = gR u v G L lam ↔ (G - L) + (lam - 1) * (min (u + G) (v - L) - min u v) = 0 := by
  rw [← gR_sub_gF hl]
  have h1 : (0 : ℝ) < 1 + lam := by linarith
  constructor
  · intro h; rw [h, sub_self, mul_zero]
  · intro h; linarith [(mul_eq_zero.1 h).resolve_left h1.ne']

theorem first_eq_iff (hl : 1 < lam) (hG : 0 < G) (hL : 0 < L) (hvu : v ≤ u) :
    gF u v lam = gR u v G L lam ↔ G = lam * L := by
  rw [gF_eq_gR_iff hl, min_eq_right hvu, min_eq_right (by linarith : v - L ≤ u + G)]
  constructor <;> intro h <;> linarith

theorem middle_eq_iff (hl : 1 < lam) (huv : u ≤ v) (hmid : v - L ≤ u + G) :
    gF u v lam = gR u v G L lam ↔ (lam - 1) * (u - v + L) = G - L := by
  rw [gF_eq_gR_iff hl, min_eq_left huv, min_eq_right hmid]
  constructor <;> intro h <;> linarith

theorem third_eq_iff (hl : 1 < lam) (hG : 0 ≤ G) (hL : 0 ≤ L) (h3 : u + G ≤ v - L) :
    gF u v lam = gR u v G L lam ↔ L = lam * G := by
  rw [gF_eq_gR_iff hl, min_eq_left (by linarith : u ≤ v), min_eq_left h3]
  constructor <;> intro h <;> linarith

end Equal

section InContract

open Contract

variable {W : World} {C : Contract W} {law : Law → C.Law} {n₁ n₂ lam u v G L : ℝ}

structure Menu (C : Contract W) (law : Law → C.Law) (n₁ n₂ lam u v G L : ℝ) : Prop where
  feas : ∀ k, k ∈ C.feasible ↔ ∃ m, law m = k
  value : ∃ k : ℝ, 0 < k ∧ ∃ r : ℕ → (ℝ → ℝ) → ℝ, ∀ᶠ T in atTop, ∀ φ m, C.value T φ (law m) =
    k * (n₁ * φ (wlev n₁ n₂ lam u v G L m).1 + n₂ * φ (wlev n₁ n₂ lam u v G L m).2) + r T φ
  floor : ∀ m, Floor C (wtstar n₁ n₂ lam u v G L) (law m) ↔
    wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m)
  free : ∀ s b x, C.free (law (false, s)) b x
  holds : ∀ m m' b r, C.holds (law m) b r ↔ C.holds (law m') b r
  suff : ∀ m ∈ wJm n₁ n₂ lam u v G L, ∀ m' ∈ wJm n₁ n₂ lam u v G L, negS C (law m) = negS C (law m')

namespace Menu

theorem superior_iff (h : Menu C law n₁ n₂ lam u v G L) (m m' : Law) :
    C.Superior (law m) (law m') ↔ WBeats n₁ n₂ (wlev n₁ n₂ lam u v G L m) (wlev n₁ n₂ lam u v G L m') := by
  obtain ⟨k, hk, r, h⟩ := h.value
  constructor
  · rintro ⟨hp, φ, hφ, hs⟩
    refine ⟨fun ψ hψ => ?_, φ, hφ, ?_⟩
    · obtain ⟨T, h1, h2⟩ := (h.and hp).exists
      have := h2 ψ hψ
      rw [h1, h1] at this
      exact le_of_mul_le_mul_left (by linarith) hk
    · obtain ⟨T, h1, h2⟩ := (h.and hs).exists
      rw [h1, h1] at h2
      exact lt_of_mul_lt_mul_left (by linarith) hk.le
  · rintro ⟨hp, φ, hφ, hs⟩
    refine ⟨h.mono fun T hT ψ hψ => ?_, φ, hφ, h.mono fun T hT => ?_⟩
    · rw [hT, hT]; linarith [mul_le_mul_of_nonneg_left (hp ψ hψ) hk.le]
    · rw [hT, hT]; linarith [mul_lt_mul_of_pos_left hs hk]

theorem justified_iff (h : Menu C law n₁ n₂ lam u v G L) (m : Law) :
    C.Justified (law m) ↔ m ∈ wJm n₁ n₂ lam u v G L := by
  constructor
  · exact fun hj m' hb => hj.2 (law m') ((h.feas _).2 ⟨m', rfl⟩) ((h.superior_iff m' m).2 hb)
  · refine fun hm => ⟨(h.feas _).2 ⟨m, rfl⟩, fun k hk hs => ?_⟩
    obtain ⟨m', rfl⟩ := (h.feas k).1 hk
    exact hm m' ((h.superior_iff m' m).1 hs)

theorem undom_image {α β : Type*} (f : α → β) (P F R Q : β → Prop) (S : Set α) :
    undom [P, F, R, Q] (f '' S) = f '' undom [P ∘ f, F ∘ f, R ∘ f, Q ∘ f] S := by
  have hd : ∀ a b, Dom [P, F, R, Q] (f a) (f b) ↔ Dom [P ∘ f, F ∘ f, R ∘ f, Q ∘ f] a b := fun a b => by
    simp [Dom]
  ext k
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hn⟩
    exact ⟨a, ⟨ha, fun b hb h => hn _ ⟨b, hb, rfl⟩ ((hd a b).2 h)⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hn⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩ h
    exact hn b hb ((hd a b).1 h)

theorem od_eq_image (h : Menu C law n₁ n₂ lam u v G L) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (compt : C.State → W.Being → Prop) {phi : Prop} (hphi : ∀ s, FreedomTest C compt (law (true, s)) ↔ phi) :
    OrderOfDecision C A {k | C.Justified k} compt (wtstar n₁ n₂ lam u v G L) =
      law '' undom (wtests n₁ n₂ lam u v G L (fun m => SufferingTest C A {k | C.Justified k} (law m))
        (fun m => RightsTestR C A (law m)) phi) (wJm n₁ n₂ lam u v G L) := by
  have hJ : {k | C.Justified k} = law '' wJm n₁ n₂ lam u v G L := by
    ext k
    constructor
    · intro hk
      obtain ⟨m, rfl⟩ := (h.feas k).1 hk.1
      exact ⟨m, (h.justified_iff m).1 hk, rfl⟩
    · rintro ⟨m, hm, rfl⟩; exact (h.justified_iff m).2 hm
  have hF : FreedomTest C compt ∘ law = fun m => m.1 = false ∨ phi := by
    funext m
    obtain ⟨f, s⟩ := m
    cases f
    · exact propext (iff_of_true (freedomTest_of_free C (h.free s)) (Or.inl rfl))
    · exact propext ((hphi s).trans ⟨Or.inr, fun e => e.resolve_left (by simp)⟩)
  have hQ : Floor C (wtstar n₁ n₂ lam u v G L) ∘ law =
      fun m => wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m) := by
    funext m; exact propext (h.floor m)
  have e : ∀ S : Set C.Law, S = law '' wJm n₁ n₂ lam u v G L →
      OrderOfDecision C A S compt (wtstar n₁ n₂ lam u v G L) =
        law '' undom (wtests n₁ n₂ lam u v G L (fun m => SufferingTest C A S (law m))
          (fun m => RightsTestR C A (law m)) phi) (wJm n₁ n₂ lam u v G L) := by
    intro S hSe
    unfold OrderOfDecision odTests
    rw [show undom [SufferingTest C A S, FreedomTest C compt, RightsTestR C A, Floor C (wtstar n₁ n₂ lam u v G L)] S =
      undom [SufferingTest C A S, FreedomTest C compt, RightsTestR C A, Floor C (wtstar n₁ n₂ lam u v G L)]
        (law '' wJm n₁ n₂ lam u v G L) from congrArg _ hSe, undom_image, hF, hQ]
    rfl
  exact e _ hJ

theorem suff_tie (h : Menu C law n₁ n₂ lam u v G L) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) :
    ∀ a ∈ wJm n₁ n₂ lam u v G L, ∀ b ∈ wJm n₁ n₂ lam u v G L,
      (SufferingTest C A {k | C.Justified k} (law a) ↔ SufferingTest C A {k | C.Justified k} (law b)) := by
  have key : ∀ a ∈ wJm n₁ n₂ lam u v G L, SufferingTest C A {k | C.Justified k} (law a) := by
    intro a ha
    refine OrderOnSplits.sufferingTest_of_negS_eq C A fun k' hk' => ?_
    obtain ⟨m', rfl⟩ := (h.feas k').1 hk'.1
    exact h.suff m' ((h.justified_iff m').1 hk') a ha
  exact fun a ha b hb => iff_of_true (key a ha) (key b hb)

theorem rights_tie (h : Menu C law n₁ n₂ lam u v G L) (hT : ∀ a b, AlikeReading.TiedAlike C id (law a) (law b)) :
    ∀ a ∈ wJm n₁ n₂ lam u v G L, ∀ b ∈ wJm n₁ n₂ lam u v G L, (RightsTest C (law a) ↔ RightsTest C (law b)) :=
  fun a _ b _ => PairModels.rights_iff_of_same (fun x r => h.holds a b x r) (hT a b)

theorem rights_tieR (h : Menu C law n₁ n₂ lam u v G L) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (hT : ∀ a b, AlikeReading.TiedAlike C A (law a) (law b)) :
    ∀ a ∈ wJm n₁ n₂ lam u v G L, ∀ b ∈ wJm n₁ n₂ lam u v G L,
      (RightsTestR C A (law a) ↔ RightsTestR C A (law b)) :=
  fun a _ b _ => AlikeReading.rightsTestR_congr (fun x r => h.holds a b x r) (hT a b)

theorem verdict (h : Menu C law n₁ n₂ lam u v G L) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam)
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (compt : C.State → W.Being → Prop)
    (hp : ∀ s, FreedomTest C compt (law (true, s)))
    (hT : ∀ a b, AlikeReading.TiedAlike C A (law a) (law b)) :
    (wgF n₁ n₂ lam u v < wgR n₁ n₂ lam u v G L →
      OrderOfDecision C A {k | C.Justified k} compt (wtstar n₁ n₂ lam u v G L) =
        {law (wRstar n₁ n₂ lam u v G L)}) ∧
    (wgR n₁ n₂ lam u v G L < wgF n₁ n₂ lam u v →
      OrderOfDecision C A {k | C.Justified k} compt (wtstar n₁ n₂ lam u v G L) = {law (wFstar n₁ n₂ lam u v)}) ∧
    (wgF n₁ n₂ lam u v = wgR n₁ n₂ lam u v G L →
      OrderOfDecision C A {k | C.Justified k} compt (wtstar n₁ n₂ lam u v G L) =
        {law (wFstar n₁ n₂ lam u v), law (wRstar n₁ n₂ lam u v G L)}) := by
  rw [h.od_eq_image A compt (phi := True) fun s => iff_of_true (hp s) trivial,
    od_top_w hn₁ hn₂ hl trivial (h.suff_tie A) (h.rights_tieR A hT)]
  obtain ⟨h1, h2, h3⟩ := top_set (u := u) (v := v) (G := G) (L := L) hn₁ hn₂ hl
  exact ⟨fun e => by rw [h1 e, Set.image_singleton], fun e => by rw [h2 e, Set.image_singleton], fun e => by
    rw [h3 e, Set.image_pair]⟩

theorem verdict_fails (h : Menu C law n₁ n₂ lam u v G L) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam)
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (compt : C.State → W.Being → Prop)
    (hp : ∀ s, ¬ FreedomTest C compt (law (true, s)))
    (hT : ∀ a b, AlikeReading.TiedAlike C A (law a) (law b)) :
    (wgR n₁ n₂ lam u v G L ≤ wgF n₁ n₂ lam u v →
      OrderOfDecision C A {k | C.Justified k} compt (wtstar n₁ n₂ lam u v G L) = {law (wFstar n₁ n₂ lam u v)}) ∧
    (wgF n₁ n₂ lam u v < wgR n₁ n₂ lam u v G L →
      OrderOfDecision C A {k | C.Justified k} compt (wtstar n₁ n₂ lam u v G L) =
        insert (law (wRstar n₁ n₂ lam u v G L)) {k | C.Justified k ∧ ∃ s, law (false, s) = k}) := by
  rw [h.od_eq_image A compt (phi := False) fun s => iff_of_false (hp s) not_false]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [od_fails_le_w hn₁ hn₂ hl e not_false (h.suff_tie A) (h.rights_tieR A hT), Set.image_singleton]
  · rw [od_fails_lt_w hn₁ hn₂ hl e not_false (h.suff_tie A) (h.rights_tieR A hT), Set.image_insert_eq]
    congr 1
    ext k
    constructor
    · rintro ⟨⟨f, s⟩, ⟨hm, hf⟩, rfl⟩
      obtain rfl : f = false := hf
      exact ⟨(h.justified_iff _).2 hm, s, rfl⟩
    · rintro ⟨hk, s, rfl⟩
      exact ⟨(false, s), ⟨(h.justified_iff _).1 hk, rfl⟩, rfl⟩

end Menu

end InContract

namespace Example

open Contract
open Lex.Checks.TwoOffices (world)

noncomputable def w (u v G L : ℝ) (m : Law) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 ∨ b = 1 then (wlev 2 3 2 u v G L m).1 else (wlev 2 3 2 u v G L m).2

variable {u v G L : ℝ} {free : Law → Fin 5 → Prop}

theorem guar_le_w (m : Law) (s : Fin 3) (b : Fin 5) : guar (wlev 2 3 2 u v G L m) ≤ w u v G L m s b := by
  unfold w guar; split_ifs
  exacts [min_le_left _ _, min_le_right _ _]

theorem menu (hu : 0 ≤ u) (hv : 0 ≤ v) (hG : 0 ≤ u + G) (hL : 0 ≤ v - L) (hf : ∀ s b, free (false, s) b) :
    Menu (SmallTable.mk (w u v G L) free) (fun m => m) 2 3 2 u v G L where
  feas k := iff_of_true (Set.mem_univ _) ⟨k, rfl⟩
  value := by
    refine ⟨3, by norm_num, fun _ _ => 0, Eventually.of_forall fun T φ m => ?_⟩
    rw [SmallTable.value_eq]
    simp [w, Fin.sum_univ_five]; ring
  floor m := by
    constructor
    · intro h
      have h0 : _ ≤ w u v G L m 0 0 := h (0 : Fin 3) (0 : Fin 5)
      have h2 : _ ≤ w u v G L m 0 2 := h (0 : Fin 3) (2 : Fin 5)
      simp only [w] at h0 h2
      exact le_min (by simpa using h0) (by simpa using h2)
    · exact fun h s b => h.trans (guar_le_w m s b)
  free s b _ := hf s b
  holds _ _ _ _ := Iff.rfl
  suff := by
    have key : ∀ m ∈ wJm 2 3 2 u v G L, negS (SmallTable.mk (w u v G L) free) m = fun _ _ => 0 := by
      intro m hm
      refine SmallTable.negS_zero fun s b => le_trans ?_ (guar_le_w m s b)
      refine le_trans ?_ (low_le_guar (by norm_num) (by norm_num) (by norm_num) hm)
      obtain ⟨f, x⟩ := m
      cases f
      exacts [le_min hu hv, le_min hG hL]
    intro m hm m' hm'
    rw [key m hm, key m' hm']

theorem tied {wf : Law → Fin 3 → Fin 5 → ℝ} {free : Law → Fin 5 → Prop}
    (A : ((SmallTable.mk wf free).State → world.Being → ℝ) → (SmallTable.mk wf free).State → world.Being → ℝ)
    (a b : Law) : AlikeReading.TiedAlike (SmallTable.mk wf free) A a b :=
  AlikeReading.TiedAlike.of_uniform fun _ _ _ _ _ => Iff.rfl

theorem both (A : ((SmallTable.mk (w 4 2 3 1)).State → world.Being → ℝ) →
      (SmallTable.mk (w 4 2 3 1)).State → world.Being → ℝ)
    (compt : (SmallTable.mk (w 4 2 3 1)).State → world.Being → Prop) :
    OrderOfDecision (SmallTable.mk (w 4 2 3 1)) A {k | (SmallTable.mk (w 4 2 3 1)).Justified k} compt
        (wtstar 2 3 2 4 2 3 1) = {(wFstar 2 3 2 4 2 : Law), wRstar 2 3 2 4 2 3 1} :=
  ((menu (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun _ _ => trivial).verdict (by norm_num) (by norm_num)
    (by norm_num) A compt (fun _ => freedomTest_of_free _ fun _ _ => trivial) (tied _)).2.2
    ((first_eq_iff_w (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num))

noncomputable abbrev cR (u v G L : ℝ) : Contract world :=
  SmallTable.mk (w u v G L) fun m b => b = 2 → m.1 = false

theorem restriction_fails (hGL : 2 * G ≤ 3 * L) (compt : (cR u v G L).State → world.Being → Prop) (s : ℝ) :
    ¬ FreedomTest (cR u v G L) compt ((true, s) : Law) := by
  have hv : ∀ T (m : Law), (cR u v G L).value T id m =
      3 * (2 * (wlev 2 3 2 u v G L m).1 + 3 * (wlev 2 3 2 u v G L m).2) := fun T m => by
    rw [SmallTable.value_eq]; simp [w, Fin.sum_univ_five]; ring
  refine GroupLift.fails_of_lift (C := cR u v G L) (b := (2 : Fin 5)) (x := ()) (l' := ((false, s) : Law))
    (fun h => absurd (h rfl) (by simp)) ⟨fun _ => rfl, fun c z hn => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
      fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩ (Set.mem_univ _) (Eventually.of_forall fun T => ?_).frequently
  · have hc : c ≠ 2 := fun e => hn ⟨e, rfl⟩
    exact iff_of_true (fun e => absurd e hc) fun e => absurd e hc
  · unfold GroupLift.change
    rw [hv, hv, total_w (by norm_num) (by norm_num) (by norm_num),
      total_w (by norm_num) (by norm_num) (by norm_num)]
    simp only [base]; linarith

theorem freer_alone (A : ((cR 0 8 3 4).State → world.Being → ℝ) → (cR 0 8 3 4).State → world.Being → ℝ)
    (compt : (cR 0 8 3 4).State → world.Being → Prop) :
    wgF 2 3 2 0 8 = wgR 2 3 2 0 8 3 4 ∧
      OrderOfDecision (cR 0 8 3 4) A {k | (cR 0 8 3 4).Justified k} compt (wtstar 2 3 2 0 8 3 4) =
        {(wFstar 2 3 2 0 8 : Law)} := by
  have e : wgF 2 3 2 0 8 = wgR 2 3 2 0 8 3 4 :=
    (third_eq_iff_w (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  exact ⟨e, ((menu (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun _ _ _ => rfl).verdict_fails (by norm_num)
    (by norm_num) (by norm_num) A compt (restriction_fails (by norm_num) compt) (tied _)).1 e.ge⟩

theorem both_forms (A : ((cR 0 4 1 1).State → world.Being → ℝ) → (cR 0 4 1 1).State → world.Being → ℝ)
    (compt : (cR 0 4 1 1).State → world.Being → Prop) :
    (wRstar 2 3 2 0 4 1 1 : Law) ∈
        OrderOfDecision (cR 0 4 1 1) A {k | (cR 0 4 1 1).Justified k} compt (wtstar 2 3 2 0 4 1 1) ∧
      ((false, 0) : Law) ∈
        OrderOfDecision (cR 0 4 1 1) A {k | (cR 0 4 1 1).Justified k} compt (wtstar 2 3 2 0 4 1 1) := by
  have h1 := weqLevel_mul_le (n₁ := 2) (n₂ := 3) (lam := 2) (by norm_num) (by norm_num) (by norm_num)
    (show (0 : ℝ) ≤ 4 by norm_num)
  have h2 := weqLevel_mul_le (n₁ := 2) (n₂ := 3) (lam := 2) (by norm_num) (by norm_num) (by norm_num)
    (show (0 : ℝ) + 1 ≤ 4 - 1 by norm_num)
  have e : wgF 2 3 2 0 4 < wgR 2 3 2 0 4 1 1 := by unfold wgF wgR; linarith
  have hm := menu (u := 0) (v := 4) (G := 1) (L := 1) (free := fun m b => b = 2 → m.1 = false) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) fun _ _ _ => rfl
  rw [(hm.verdict_fails (by norm_num) (by norm_num) (by norm_num) A compt (restriction_fails (by norm_num) compt) (tied _)).2 e]
  exact ⟨Or.inl rfl, Or.inr ⟨(hm.justified_iff _).2
    (free_zero_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)), 0, rfl⟩⟩

end Example

end Lex.EqualLevels
