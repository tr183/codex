import Lex.EqualLevels
import Lex.HigherMinimum

namespace Lex.EqualizingUnderWant

open Finset Contract FiniteLots MinCascade CostlyTwoGroup WSMkt EqualLevels HigherMinimum

abbrev Law := Bool × ℝ

abbrev guar (p : ℝ × ℝ) : ℝ := min p.1 p.2

theorem total_free {n₁ n₂ lam u v G L : ℝ} (h1 : 0 < n₁) (h2 : 0 < n₂) (hl : 1 < lam) (s : ℝ) :
    n₁ * (wlev n₁ n₂ lam u v G L ((false, s) : Law)).1 + n₂ * (wlev n₁ n₂ lam u v G L ((false, s) : Law)).2 =
      n₁ * u + n₂ * v - (lam - 1) * |s| := total_w h1 h2 hl _

theorem total_bound {n₁ n₂ lam u v G L : ℝ} (h1 : 0 < n₁) (h2 : 0 < n₂) (hl : 1 < lam) (s : ℝ) :
    n₁ * (wlev n₁ n₂ lam u v G L ((true, s) : Law)).1 + n₂ * (wlev n₁ n₂ lam u v G L ((true, s) : Law)).2 =
      n₁ * (u + G) + n₂ * (v - L) - (lam - 1) * |s| := total_w h1 h2 hl _

section Tests

variable {α : Type*} {S : Set α} {P F R Q : α → Prop} {m : α}

theorem undom_pass (hR : ∀ a ∈ S, ∀ b ∈ S, (R a ↔ R b)) (hm : m ∈ S) (h1 : P m) (h2 : F m) (h3 : Q m) :
    undom [P, F, R, Q] S = {a | a ∈ S ∧ P a ∧ F a ∧ Q a} := by
  ext a
  simp only [undom, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ha, hn⟩
    have key : ∀ T ∈ [P, F, R, Q], T m → T a := fun T hT hTm => by
      by_contra hTa
      refine hn m hm ⟨fun T' hT' hT'a => ?_, T, hT, hTm, hTa⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT'
      rcases hT' with rfl | rfl | rfl | rfl
      exacts [h1, h2, (hR a ha m hm).1 hT'a, h3]
    exact ⟨ha, key P (by simp) h1, key F (by simp) h2, key Q (by simp) h3⟩
  · rintro ⟨ha, p1, p2, p3⟩
    refine ⟨ha, fun b hb ⟨_, T, hT, hTb, hTa⟩ => hTa ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl
    exacts [p1, p2, (hR b hb a ha).1 hTb, p3]

theorem undom_beside (hR : ∀ a ∈ S, ∀ b ∈ S, (R a ↔ R b)) (hm : m ∈ S) (h1 : P m) (h2 : ¬ F m) (h3 : ∀ a ∈ S, (Q a ↔ a = m)) :
    undom [P, F, R, Q] S = insert m {a | a ∈ S ∧ F a ∧ (P a ∨ ∀ b ∈ S, F b → ¬ P b)} := by
  ext a
  simp only [undom, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨ha, hn⟩
    by_cases e : a = m
    · exact Or.inl e
    refine Or.inr ⟨ha, ?_, ?_⟩
    · by_contra hF
      refine hn m hm ⟨fun T hT hTa => ?_, Q, by simp, (h3 m hm).2 rfl, fun h => e ((h3 a ha).1 h)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl | rfl
      exacts [h1, absurd hTa hF, (hR a ha m hm).1 hTa, (h3 m hm).2 rfl]
    · by_contra hc
      push Not at hc
      obtain ⟨hPa, b, hb, hFb, hPb⟩ := hc
      refine hn b hb ⟨fun T hT hTa => ?_, P, by simp, hPb, hPa⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl | rfl
      exacts [hPb, hFb, (hR a ha b hb).1 hTa, absurd ((h3 a ha).1 hTa) e]
  · rintro (rfl | ⟨ha, hFa, hPa⟩)
    · refine ⟨hm, fun b hb ⟨h, T, hT, hTb, hTa⟩ => ?_⟩
      have e : b = a := (h3 b hb).1 (h Q (by simp) ((h3 a hm).2 rfl))
      exact hTa (e ▸ hTb)
    · refine ⟨ha, fun b hb ⟨h, T, hT, hTb, hTa⟩ => ?_⟩
      have hFb : F b := h F (by simp) hFa
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl | rfl
      · exact (hPa.resolve_left hTa) b hb hFb hTb
      · exact hTa hFa
      · exact hTa ((hR b hb a ha).1 hTb)
      · exact h2 ((h3 b hb).1 hTb ▸ hFb)

end Tests

variable {W : World} {C : Contract W} {law : Law → C.Law} {n₁ n₂ lam u v G L M : ℝ} {s : ℝ → ℝ}
  {compt : C.State → W.Being → Prop}

noncomputable def levels (n₁ n₂ lam u v G L : ℝ) (m : Law) : Fin 2 → ℝ :=
  ![(wlev n₁ n₂ lam u v G L m).1, (wlev n₁ n₂ lam u v G L m).2]

structure Menu (C : Contract W) (law : Law → C.Law) (n₁ n₂ lam u v G L : ℝ) (s : ℝ → ℝ) (M : ℝ) : Prop where
  n1 : 0 < n₁
  n2 : 0 < n₂
  cost : 1 < lam
  feas : ∀ k, k ∈ C.feasible ↔ ∃ m, law m = k
  gives : ∀ m m', OnLots C (C.welfare (law m)) (C.welfare (law m')) univ ![n₁, n₂] (levels n₁ n₂ lam u v G L m)
    (levels n₁ n₂ lam u v G L m')
  suf : ∀ m m', OnLots C (negS C (law m)) (negS C (law m')) univ ![n₁, n₂] (fun i => -s (levels n₁ n₂ lam u v G L m i))
    (fun i => -s (levels n₁ n₂ lam u v G L m' i))
  s0 : ∀ x, 0 ≤ s x
  anti : Antitone s
  strict : ∀ x y, x < y → 0 < s x → s y < s x
  floor : ∀ t m, Floor C t (law m) ↔ t ≤ M ∧ t ≤ guar (wlev n₁ n₂ lam u v G L m)
  free : ∀ t b x, C.free (law (false, t)) b x
  rights : ∀ m m', RightsTest C (law m) ↔ RightsTest C (law m')

namespace Menu

variable (H : Menu C law n₁ n₂ lam u v G L s M)
include H

theorem pos (i : Fin 2) : 0 < (![n₁, n₂] : Fin 2 → ℝ) i := by
  fin_cases i
  · exact H.n1
  · exact H.n2

theorem superior_iff (m m' : Law) :
    C.Superior (law m) (law m') ↔ WBeats n₁ n₂ (wlev n₁ n₂ lam u v G L m) (wlev n₁ n₂ lam u v G L m') := by
  rw [FiniteLots.superior_iff (H.gives m m')]
  unfold Sup Weak WBeats levels
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem justified_iff (m : Law) : C.Justified (law m) ↔ m ∈ wJm n₁ n₂ lam u v G L := by
  constructor
  · exact fun hj m' hb => hj.2 (law m') ((H.feas _).2 ⟨m', rfl⟩) ((H.superior_iff m' m).2 hb)
  · refine fun hm => ⟨(H.feas _).2 ⟨m, rfl⟩, fun k hk hs => ?_⟩
    obtain ⟨m', rfl⟩ := (H.feas k).1 hk
    exact hm m' ((H.superior_iff m' m).1 hs)

theorem exists_law {k : C.Law} (hk : C.Justified k) : ∃ m, law m = k := (H.feas k).1 hk.1

omit H in
theorem guar_le (m : Law) (i : Fin 2) : guar (wlev n₁ n₂ lam u v G L m) ≤ levels n₁ n₂ lam u v G L m i := by
  unfold guar levels
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

omit H in
theorem guar_at (m : Law) : ∃ i, levels n₁ n₂ lam u v G L m i = guar (wlev n₁ n₂ lam u v G L m) := by
  unfold guar levels
  rcases min_choice (wlev n₁ n₂ lam u v G L m).1 (wlev n₁ n₂ lam u v G L m).2 with e | e
  · exact ⟨0, e.symm⟩
  · exact ⟨1, e.symm⟩

theorem levels_top {m : Law} (hm : wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m)) (i : Fin 2) :
    levels n₁ n₂ lam u v G L m i = wtstar n₁ n₂ lam u v G L := by
  unfold levels
  rw [wtop_lev H.n1 H.n2 H.cost hm]
  fin_cases i <;> rfl

theorem higher {m m' : Law} (h : guar (wlev n₁ n₂ lam u v G L m') < guar (wlev n₁ n₂ lam u v G L m)) :
    Higher univ ![n₁, n₂] (levels n₁ n₂ lam u v G L m) (levels n₁ n₂ lam u v G L m') := by
  obtain ⟨i, hi⟩ := guar_at (n₁ := n₁) (n₂ := n₂) (lam := lam) (u := u) (v := v) (G := G) (L := L) m'
  exact ⟨fun i _ => H.pos i, i, mem_univ _, fun j _ => hi ▸ h.trans_le (guar_le m j)⟩

theorem suff_top {m : Law} (hm : wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m)) :
    SufferingTest C id {k | C.Justified k} (law m) := by
  intro k hk h
  exfalso
  obtain ⟨m', rfl⟩ := H.exists_law hk
  have h' := (superiorP_iff (H.suf m' m)).1 h
  rcases lt_or_ge (guar (wlev n₁ n₂ lam u v G L m')) (wtstar n₁ n₂ lam u v G L) with hlt | hge
  · exact (H.higher (hlt.trans_le hm)).suffering_not_sup H.s0 H.anti H.strict h'
  · refine not_sup_of_same (fun i _ _ => ?_) h'
    rw [H.levels_top hm, H.levels_top hge]

theorem rights_tie : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k},
    (AlikeReading.RightsTestR C id a ↔ AlikeReading.RightsTestR C id b) := by
  intro a ha b hb
  obtain ⟨m, rfl⟩ := H.exists_law ha
  obtain ⟨m', rfl⟩ := H.exists_law hb
  exact H.rights m m'

theorem top_justified {m : Law} (hm : wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m)) : C.Justified (law m) :=
  (H.justified_iff m).2 (wtop_mem H.n1 H.n2 H.cost hm)

theorem kept_of_top {t : ℝ} {m : Law} (hm : wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m))
    (hf : FreedomTest C compt (law m)) (ht : t ≤ M) (ht' : t ≤ wtstar n₁ n₂ lam u v G L) :
    OrderOfDecision C id {k | C.Justified k} compt t =
      {k | C.Justified k ∧ SufferingTest C id {k | C.Justified k} k ∧ FreedomTest C compt k ∧ Floor C t k} :=
  undom_pass H.rights_tie (H.top_justified hm) (H.suff_top hm) hf ((H.floor t m).2 ⟨ht, ht'.trans hm⟩)

theorem kept_at_level {m : Law} (hm : wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m))
    (hf : FreedomTest C compt (law m)) (hM : wtstar n₁ n₂ lam u v G L ≤ M) :
    OrderOfDecision C id {k | C.Justified k} compt (wtstar n₁ n₂ lam u v G L) =
      law '' {m | wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m) ∧ FreedomTest C compt (law m)} := by
  rw [H.kept_of_top hm hf hM le_rfl]
  ext k
  constructor
  · rintro ⟨hk, -, h2, h3⟩
    obtain ⟨m', rfl⟩ := H.exists_law hk
    exact ⟨m', ⟨((H.floor _ m').1 h3).2, h2⟩, rfl⟩
  · rintro ⟨m', ⟨h1, h2⟩, rfl⟩
    exact ⟨H.top_justified h1, H.suff_top h1, h2, (H.floor _ m').2 ⟨hM, h1⟩⟩

theorem F_top (h : wgR n₁ n₂ lam u v G L ≤ wgF n₁ n₂ lam u v) :
    wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L (wFstar n₁ n₂ lam u v)) := by
  exact (max_eq_left h).le.trans (wguar_Fstar H.n1 H.n2 H.cost).ge

theorem R_top (h : wgF n₁ n₂ lam u v ≤ wgR n₁ n₂ lam u v G L) :
    wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L (wRstar n₁ n₂ lam u v G L)) := by
  exact (max_eq_right h).le.trans (wguar_Rstar H.n1 H.n2 H.cost).ge

theorem F_free : FreedomTest C compt (law (wFstar n₁ n₂ lam u v)) := freedomTest_of_free C (H.free _)

theorem verdict (hM : wtstar n₁ n₂ lam u v G L ≤ M) (hp : FreedomTest C compt (law (wRstar n₁ n₂ lam u v G L))) :
    (wgF n₁ n₂ lam u v < wgR n₁ n₂ lam u v G L →
      OrderOfDecision C id {k | C.Justified k} compt (wtstar n₁ n₂ lam u v G L) = {law (wRstar n₁ n₂ lam u v G L)}) ∧
    (wgF n₁ n₂ lam u v = wgR n₁ n₂ lam u v G L →
      OrderOfDecision C id {k | C.Justified k} compt (wtstar n₁ n₂ lam u v G L) =
        {law (wFstar n₁ n₂ lam u v), law (wRstar n₁ n₂ lam u v G L)}) := by
  obtain ⟨h1, -, h3⟩ := top_set (u := u) (v := v) (G := G) (L := L) H.n1 H.n2 H.cost
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [H.kept_at_level (H.R_top e.le) hp hM]
    have e1 : {m | wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m) ∧ FreedomTest C compt (law m)} =
        {wRstar n₁ n₂ lam u v G L} := by
      ext m
      have := Set.ext_iff.1 (h1 e) m
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at this ⊢
      exact ⟨fun h => this.1 h.1, fun h => ⟨this.2 h, h ▸ hp⟩⟩
    rw [e1, Set.image_singleton]
  · rw [H.kept_at_level (H.R_top e.le) hp hM]
    have e1 : {m | wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m) ∧ FreedomTest C compt (law m)} =
        {wFstar n₁ n₂ lam u v, wRstar n₁ n₂ lam u v G L} := by
      ext m
      have := Set.ext_iff.1 (h3 e) m
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢
      refine ⟨fun h => this.1 h.1, fun h => ⟨this.2 h, ?_⟩⟩
      rcases h with rfl | rfl
      exacts [H.F_free, hp]
    rw [e1, Set.image_pair]

theorem freer_alone (hM : wtstar n₁ n₂ lam u v G L ≤ M) (h : wgR n₁ n₂ lam u v G L < wgF n₁ n₂ lam u v) :
    OrderOfDecision C id {k | C.Justified k} compt (wtstar n₁ n₂ lam u v G L) = {law (wFstar n₁ n₂ lam u v)} := by
  rw [H.kept_at_level (H.F_top h.le) H.F_free hM]
  have h2 := (top_set (u := u) (v := v) (G := G) (L := L) H.n1 H.n2 H.cost).2.1 h
  have e1 : {m | wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m) ∧ FreedomTest C compt (law m)} =
      {wFstar n₁ n₂ lam u v} := by
    ext m
    have := Set.ext_iff.1 h2 m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at this ⊢
    exact ⟨fun h => this.1 h.1, fun h => ⟨this.2 h, h ▸ H.F_free⟩⟩
  rw [e1, Set.image_singleton]

theorem verdict_fails (hM : wtstar n₁ n₂ lam u v G L ≤ M) (hp : ¬ FreedomTest C compt (law (wRstar n₁ n₂ lam u v G L)))
    (h : wgR n₁ n₂ lam u v G L ≤ wgF n₁ n₂ lam u v) :
    OrderOfDecision C id {k | C.Justified k} compt (wtstar n₁ n₂ lam u v G L) = {law (wFstar n₁ n₂ lam u v)} := by
  rcases h.lt_or_eq with h | h
  · exact H.freer_alone hM h
  rw [H.kept_at_level (H.F_top h.le) H.F_free hM]
  have h2 := (top_set (u := u) (v := v) (G := G) (L := L) H.n1 H.n2 H.cost).2.2 h.symm
  have e1 : {m | wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m) ∧ FreedomTest C compt (law m)} =
      {wFstar n₁ n₂ lam u v} := by
    ext m
    have := Set.ext_iff.1 h2 m
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢
    refine ⟨fun h => (this.1 h.1).resolve_right fun e => hp (e ▸ h.2), fun h => ⟨this.2 (Or.inl h), h ▸ H.F_free⟩⟩
  rw [e1, Set.image_singleton]

theorem verdict_fails_lt (hM : wtstar n₁ n₂ lam u v G L ≤ M) (hp : ∀ t, ¬ FreedomTest C compt (law (true, t)))
    (h : wgF n₁ n₂ lam u v < wgR n₁ n₂ lam u v G L) :
    OrderOfDecision C id {k | C.Justified k} compt (wtstar n₁ n₂ lam u v G L) =
      insert (law (wRstar n₁ n₂ lam u v G L)) {k | C.Justified k ∧ (∃ t, law (false, t) = k) ∧
        (SufferingTest C id {k | C.Justified k} k ∨
          ∀ t, C.Justified (law (false, t)) → ¬ SufferingTest C id {k | C.Justified k} (law (false, t)))} := by
  have hR := H.R_top h.le
  have h1 := (top_set (u := u) (v := v) (G := G) (L := L) H.n1 H.n2 H.cost).1 h
  have hfr : ∀ k, C.Justified k → (FreedomTest C compt k ↔ ∃ t, law (false, t) = k) := by
    intro k hk
    obtain ⟨⟨f, t⟩, rfl⟩ := H.exists_law hk
    constructor
    · intro hF
      cases f
      · exact ⟨t, rfl⟩
      · exact absurd hF (hp t)
    · rintro ⟨t', e⟩
      rw [← e]; exact freedomTest_of_free C (H.free t')
  have key := undom_beside (S := {k | C.Justified k}) (P := SufferingTest C id {k | C.Justified k}) (F := FreedomTest C compt)
    (R := AlikeReading.RightsTestR C id) (Q := Floor C (wtstar n₁ n₂ lam u v G L)) H.rights_tie (H.top_justified hR)
    (H.suff_top hR) (hp _) fun a ha => ?_
  · refine Eq.trans key ?_
    congr 1
    ext k
    constructor
    · rintro ⟨hk, hF, hP⟩
      refine ⟨hk, (hfr k hk).1 hF, hP.imp_right fun hn t ht => hn _ ht (freedomTest_of_free C (H.free t))⟩
    · rintro ⟨hk, hF, hP⟩
      refine ⟨hk, (hfr k hk).2 hF, hP.imp_right fun hn b hb hFb => ?_⟩
      obtain ⟨t, rfl⟩ := (hfr b hb).1 hFb
      exact hn t hb
  · obtain ⟨m, rfl⟩ := H.exists_law ha
    have hm := Set.ext_iff.1 h1 m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hm
    constructor
    · intro hfl
      rw [hm.1 ((H.floor _ m).1 hfl).2]
    · intro e
      rw [e]; exact (H.floor _ _).2 ⟨hM, hR⟩

theorem some_free_kept (hM : wtstar n₁ n₂ lam u v G L ≤ M) (hp : ∀ t, ¬ FreedomTest C compt (law (true, t)))
    (h : wgF n₁ n₂ lam u v < wgR n₁ n₂ lam u v G L) (hj : ∃ t, C.Justified (law (false, t))) :
    ∃ t, law (false, t) ∈ OrderOfDecision C id {k | C.Justified k} compt (wtstar n₁ n₂ lam u v G L) := by
  rw [H.verdict_fails_lt hM hp h]
  by_cases hs : ∃ t, C.Justified (law (false, t)) ∧ SufferingTest C id {k | C.Justified k} (law (false, t))
  · obtain ⟨t, h1, h2⟩ := hs
    exact ⟨t, Or.inr ⟨h1, ⟨t, rfl⟩, Or.inl h2⟩⟩
  · push Not at hs
    obtain ⟨t, ht⟩ := hj
    exact ⟨t, Or.inr ⟨ht, ⟨t, rfl⟩, Or.inr hs⟩⟩

theorem kept_of_pass {t : ℝ} {k₀ : C.Law} (h0 : C.Justified k₀) (h1 : SufferingTest C id {k | C.Justified k} k₀)
    (h2 : FreedomTest C compt k₀) (h3 : Floor C t k₀) : OrderOfDecision C id {k | C.Justified k} compt t =
      {k | C.Justified k ∧ SufferingTest C id {k | C.Justified k} k ∧ FreedomTest C compt k ∧ Floor C t k} :=
  undom_pass H.rights_tie h0 h1 h2 h3

theorem top_kept (hM : M ≤ wtstar n₁ n₂ lam u v G L) {m : Law} (hm : wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m))
    (hn : ∀ k, C.Justified k → SufferingTest C id {k | C.Justified k} k → FreedomTest C compt k → ¬ Floor C M k) :
    law m ∈ OrderOfDecision C id {k | C.Justified k} compt M := by
  have hs : SufferingTest C id {k | C.Justified k} (law m) := H.suff_top hm
  have hq : Floor C M (law m) := (H.floor M m).2 ⟨le_rfl, hM.trans hm⟩
  show law m ∈ undom [SufferingTest C id {k | C.Justified k}, FreedomTest C compt, AlikeReading.RightsTestR C id, Floor C M]
    {k | C.Justified k}
  refine ⟨H.top_justified hm, fun b hb ⟨h, T, hT, hTb, hTm⟩ => ?_⟩
  have p := h (SufferingTest C id {k | C.Justified k}) (by simp) hs
  have q := h (Floor C M) (by simp) hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · exact hTm hs
  · exact hn b hb p hTb q
  · exact hTm ((H.rights_tie b hb _ (H.top_justified hm)).1 hTb)
  · exact hTm hq

theorem low_outsider_want (hM : M ≤ wtstar n₁ n₂ lam u v G L) {m : Law}
    (hm : wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L m)) (hf : FreedomTest C compt (law m)) :
    OrderOfDecision C id {k | C.Justified k} compt M =
      {k | C.Justified k ∧ SufferingTest C id {k | C.Justified k} k ∧ FreedomTest C compt k ∧ Floor C M k} :=
  H.kept_of_top hm hf le_rfl hM

theorem suff_iff_no_want {m₀ : Law} (h0 : C.Justified (law m₀)) (hz : ∀ i, s (levels n₁ n₂ lam u v G L m₀ i) = 0) (m : Law) :
    SufferingTest C id {k | C.Justified k} (law m) ↔ ∀ i, s (levels n₁ n₂ lam u v G L m i) = 0 := by
  constructor
  · intro ht
    by_contra hc
    push Not at hc
    obtain ⟨i, hi⟩ := hc
    have hpos : 0 < s (levels n₁ n₂ lam u v G L m i) := lt_of_le_of_ne (H.s0 _) (Ne.symm hi)
    have hs : SuperiorP C (negS C (law m₀)) (negS C (law m)) := (superiorP_iff (H.suf m₀ m)).2
      (sup_of_le (fun i _ => (H.pos i).le) (fun j _ => by rw [hz j]; exact neg_le_neg (H.s0 _)) (mem_univ i) (H.pos i)
        (by rw [hz i]; exact neg_lt_neg hpos))
    have hw : Weak univ ![n₁, n₂] (levels n₁ n₂ lam u v G L m) (levels n₁ n₂ lam u v G L m₀) :=
      (prefersP_iff (H.gives m m₀)).1 (ht _ h0 hs)
    refine Higher.not_weak (x := levels n₁ n₂ lam u v G L m₀) (y := levels n₁ n₂ lam u v G L m)
      ⟨fun i _ => H.pos i, i, mem_univ _, fun j _ => ?_⟩ hw
    by_contra hle
    exact absurd (H.anti (not_lt.1 hle)) (not_le.2 (by rw [hz j]; exact hpos))
  · intro hzm k hk h
    exfalso
    obtain ⟨m', rfl⟩ := H.exists_law hk
    obtain ⟨-, φ, hφ, hlt⟩ := (superiorP_iff (H.suf m' m)).1 h
    refine absurd hlt (not_lt.2 (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hφ.1 ?_) (H.pos i).le))
    show -s _ ≤ -s _
    rw [hzm i]; exact neg_le_neg (H.s0 _)

theorem low_outsider {m₀ : Law} (h0 : C.Justified (law m₀)) (hz : ∀ i, s (levels n₁ n₂ lam u v G L m₀ i) = 0)
    (hf : FreedomTest C compt (law m₀)) (hm : M ≤ guar (wlev n₁ n₂ lam u v G L m₀)) :
    OrderOfDecision C id {k | C.Justified k} compt M = law '' {m | C.Justified (law m) ∧ FreedomTest C compt (law m) ∧
      (∀ i, s (levels n₁ n₂ lam u v G L m i) = 0) ∧ M ≤ guar (wlev n₁ n₂ lam u v G L m)} := by
  refine Eq.trans (undom_pass (S := {k | C.Justified k}) (P := SufferingTest C id {k | C.Justified k})
    (F := FreedomTest C compt) (R := AlikeReading.RightsTestR C id) (Q := Floor C M) H.rights_tie h0
    ((H.suff_iff_no_want h0 hz m₀).2 hz) hf ((H.floor _ _).2 ⟨le_rfl, hm⟩)) ?_
  ext k
  constructor
  · rintro ⟨hk, h1, h2, h3⟩
    obtain ⟨m, rfl⟩ := H.exists_law hk
    exact ⟨m, ⟨hk, h2, (H.suff_iff_no_want h0 hz m).1 h1, ((H.floor _ m).1 h3).2⟩, rfl⟩
  · rintro ⟨m, ⟨h1, h2, h3, h4⟩, rfl⟩
    exact ⟨h1, (H.suff_iff_no_want h0 hz m).2 h3, h2, (H.floor _ m).2 ⟨le_rfl, h4⟩⟩

end Menu

namespace Example

open Lex.Checks.TwoOffices (world)

noncomputable def w (u v G L M : ℝ) (m : Law) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (wlev 1 1 2 u v G L m).1 else if b = 1 then (wlev 1 1 2 u v G L m).2 else M

variable {u v G L M : ℝ} {free : Law → Fin 5 → Prop}

theorem menu (hf : ∀ s b, free (false, s) b) :
    Menu (SmallTable.mk (w u v G L M) free) (fun m => m) 1 1 2 u v G L (fun x => max (-x) 0) M where
  n1 := one_pos
  n2 := one_pos
  cost := one_lt_two
  feas k := iff_of_true (Set.mem_univ _) ⟨k, rfl⟩
  gives m m' := by
    refine ⟨fun _ => 3, fun _ φ => 9 * φ M, Filter.Eventually.of_forall fun T => ⟨by norm_num, fun φ => ⟨?_, ?_⟩⟩⟩
    · refine (SmallTable.valueP_eq T φ (w u v G L M m)).trans ?_
      simp [w, levels, Fin.sum_univ_five]; ring
    · refine (SmallTable.valueP_eq T φ (w u v G L M m')).trans ?_
      simp [w, levels, Fin.sum_univ_five]; ring
  suf m m' := by
    refine ⟨fun _ => 3, fun _ φ => 9 * φ (-max (-M) 0), Filter.Eventually.of_forall fun T => ⟨by norm_num, fun φ => ⟨?_, ?_⟩⟩⟩
    · refine (SmallTable.valueP_eq T φ fun s b => -max (-(w u v G L M m s b)) 0).trans ?_
      simp [w, levels, Fin.sum_univ_five]; ring
    · refine (SmallTable.valueP_eq T φ fun s b => -max (-(w u v G L M m' s b)) 0).trans ?_
      simp [w, levels, Fin.sum_univ_five]; ring
  s0 x := le_max_right _ _
  anti _ _ h := max_le_max_right _ (neg_le_neg h)
  strict x y h h0 := by
    rcases lt_max_iff.1 h0 with h1 | h1
    · show max (-y) 0 < max (-x) 0
      rw [max_eq_left h1.le]; exact max_lt (by linarith) h1
    · exact absurd h1 (lt_irrefl _)
  floor t m := by
    constructor
    · intro h
      have h0 : t ≤ w u v G L M m 0 0 := h (0 : Fin 3) (0 : Fin 5)
      have h1 : t ≤ w u v G L M m 0 1 := h (0 : Fin 3) (1 : Fin 5)
      have h2 : t ≤ w u v G L M m 0 2 := h (0 : Fin 3) (2 : Fin 5)
      simp [w] at h0 h1 h2
      exact ⟨h2, le_min h0 h1⟩
    · rintro ⟨h1, h2⟩ s b
      show t ≤ w u v G L M m s b
      unfold w; split_ifs
      exacts [h2.trans (min_le_left _ _), h2.trans (min_le_right _ _), h1]
  free s b _ := hf s b
  rights m m' := iff_of_true (SmallTable.rights m) (SmallTable.rights m')

theorem restriction_alone (compt : (SmallTable.mk (w (-1) 1 3 1 1)).State → world.Being → Prop) :
    OrderOfDecision (SmallTable.mk (w (-1) 1 3 1 1)) id {k | (SmallTable.mk (w (-1) 1 3 1 1)).Justified k} compt
      (wtstar 1 1 2 (-1) 1 3 1) = {(wRstar 1 1 2 (-1) 1 3 1 : Law)} := by
  have hF : wgF 1 1 2 (-1) 1 = -1 / 3 := by unfold wgF; rw [weqLevel_of_le (by norm_num)]; norm_num
  have hR : wgR 1 1 2 (-1) 1 3 1 = 2 / 3 := by unfold wgR; rw [weqLevel_of_lt (by norm_num)]; norm_num
  exact ((menu (free := fun _ _ => True) fun _ _ => trivial).verdict (by unfold wtstar; rw [hF, hR]; norm_num)
    (freedomTest_of_free _ fun _ _ => trivial)).1 (by rw [hF, hR]; norm_num)

theorem want_gives_way (compt : (SmallTable.mk (w (-1) 1 3 1 0)).State → world.Being → Prop) :
    ((true, 0) : Law) ∈ OrderOfDecision (SmallTable.mk (w (-1) 1 3 1 0)) id
        {k | (SmallTable.mk (w (-1) 1 3 1 0)).Justified k} compt 0 ∧
      ((false, 0) : Law) ∉ OrderOfDecision (SmallTable.mk (w (-1) 1 3 1 0)) id
        {k | (SmallTable.mk (w (-1) 1 3 1 0)).Justified k} compt 0 := by
  have H := menu (u := -1) (v := 1) (G := 3) (L := 1) (M := 0) (free := fun _ _ => True) fun _ _ => trivial
  have e1 : wlev 1 1 2 (-1) 1 3 1 ((true, 0) : Law) = (2, 0) := by
    change wshift 1 1 2 0 (-1 + 3) (1 - 1) = _
    simp [wshift]; norm_num
  have e2 : wlev 1 1 2 (-1) 1 3 1 ((false, 0) : Law) = (-1, 1) := by
    change wshift 1 1 2 0 (-1) 1 = _
    simp [wshift]
  have hj : ((true, 0) : Law) ∈ wJm 1 1 2 (-1) 1 3 1 := by
    intro m hm
    obtain ⟨-, φ, hφ, hs⟩ := id hm
    have h1 := hm.1 id chooser_id
    simp only [id] at h1
    obtain ⟨f, s⟩ := m
    cases f
    · rw [total_bound one_pos one_pos one_lt_two, total_free one_pos one_pos one_lt_two, abs_zero] at h1
      nlinarith [abs_nonneg s]
    · rw [total_bound one_pos one_pos one_lt_two, total_bound one_pos one_pos one_lt_two, abs_zero] at h1
      have : s = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg s))
      subst this; exact lt_irrefl _ hs
  have h0 : (SmallTable.mk (w (-1) 1 3 1 0)).Justified ((true, 0) : Law) := (H.justified_iff _).2 hj
  have hz : ∀ i, max (-(levels 1 1 2 (-1) 1 3 1 ((true, 0) : Law) i)) 0 = 0 := by
    intro i; unfold levels; rw [e1]; fin_cases i <;> norm_num
  have hg : (0 : ℝ) ≤ guar (wlev 1 1 2 (-1) 1 3 1 ((true, 0) : Law)) := by rw [e1]; norm_num [guar]
  have key := H.low_outsider (compt := compt) h0 hz (freedomTest_of_free _ fun _ _ => trivial) hg
  rw [key]
  refine ⟨⟨_, ⟨h0, freedomTest_of_free _ fun _ _ => trivial, hz, hg⟩, rfl⟩, ?_⟩
  rintro ⟨m, ⟨-, -, h3, -⟩, rfl⟩
  have := h3 0
  unfold levels at this
  rw [e2] at this
  norm_num at this

noncomputable abbrev cR (u v G L M : ℝ) : Contract world := SmallTable.mk (w u v G L M) fun m b => b = 1 → m.1 = false

theorem restriction_fails (hGL : G ≤ L) (compt : (cR u v G L M).State → world.Being → Prop) (s : ℝ) :
    ¬ FreedomTest (cR u v G L M) compt ((true, s) : Law) := by
  have hv : ∀ T (m : Law), (cR u v G L M).value T id m =
      3 * (1 * (wlev 1 1 2 u v G L m).1 + 1 * (wlev 1 1 2 u v G L m).2) + 9 * M := fun T m => by
    rw [SmallTable.value_eq]; simp [w, Fin.sum_univ_five]; ring
  refine GroupLift.fails_of_lift (C := cR u v G L M) (b := (1 : Fin 5)) (x := ()) (l' := ((false, s) : Law))
    (fun h => absurd (h rfl) (by simp)) ⟨fun _ => rfl, fun c z hn => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
      fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩ (Set.mem_univ _) (Filter.Eventually.of_forall fun T => ?_).frequently
  · have hc : c ≠ 1 := fun e => hn ⟨e, rfl⟩
    exact iff_of_true (fun e => absurd e hc) fun e => absurd e hc
  · unfold GroupLift.change
    rw [hv, hv, total_bound one_pos one_pos one_lt_two, total_free one_pos one_pos one_lt_two]
    linarith

theorem curtailing_kept (compt : (cR (-4) 7 4 5 1).State → world.Being → Prop) :
    ¬ FreedomTest (cR (-4) 7 4 5 1) compt (wRstar 1 1 2 (-4) 7 4 5 : Law) ∧
      (wRstar 1 1 2 (-4) 7 4 5 : Law) ∈ OrderOfDecision (cR (-4) 7 4 5 1) id {k | (cR (-4) 7 4 5 1).Justified k} compt
        (wtstar 1 1 2 (-4) 7 4 5) := by
  have hF : wgF 1 1 2 (-4) 7 = -1 / 3 := by unfold wgF; rw [weqLevel_of_le (by norm_num)]; norm_num
  have hR : wgR 1 1 2 (-4) 7 4 5 = 2 / 3 := by unfold wgR; rw [weqLevel_of_le (by norm_num)]; norm_num
  refine ⟨restriction_fails (by norm_num) compt _, ?_⟩
  rw [(menu (free := fun m b => b = 1 → m.1 = false) fun _ _ _ => rfl).verdict_fails_lt
    (by unfold wtstar; rw [hF, hR]; norm_num) (restriction_fails (by norm_num) compt) (by rw [hF, hR]; norm_num)]
  exact Or.inl rfl

end Example

end Lex.EqualizingUnderWant
