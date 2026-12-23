import Lex.AveragedConvictions
import Lex.AmountDue

namespace Lex.ConfinementLots

open Finset Contract FiniteLots
open Lex.LevelRange (lev)
open Lex.AveragedConvictions (bar bar_mem lots_shape)

section Menu

variable {u v D H q c : ℝ}

noncomputable abbrev lv (u v D H : ℝ) : ℝ → Fin 2 → ℝ := lev (fun c => u - D * c) (fun c => v - H * (1 - c))

theorem left_above (hD : 0 < D) (hH : 0 < H) (hq : 0 < q) (h : q * H < D) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (∀ c' ∈ Set.Icc (0 : ℝ) 1, ¬ Sup univ ![1, q] (lv u v D H c') (lv u v D H c)) ↔ c ≤ bar u D v H := by
  have hsh := lots_shape (S := Set.Icc 0 1) (χA := 1) (χV := 1) (wA := u) (s := D) (wV := v) (h := H) (p := q) (m := 0)
    hD hH one_pos (by linarith) subset_rfl ⟨le_rfl, zero_le_one⟩ bar_mem (Or.inl ⟨by linarith, rfl⟩)
  rw [mul_one] at hsh
  rw [LevelRange.menu_iff hsh hc, min_eq_left bar_mem.1, max_eq_right bar_mem.1]
  exact and_iff_right hc.1

theorem left_below (hD : 0 < D) (hH : 0 < H) (hq : 0 < q) (h : D < q * H) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (∀ c' ∈ Set.Icc (0 : ℝ) 1, ¬ Sup univ ![1, q] (lv u v D H c') (lv u v D H c)) ↔ bar u D v H ≤ c := by
  have hsh := lots_shape (S := Set.Icc 0 1) (χA := 1) (χV := 1) (wA := u) (s := D) (wV := v) (h := H) (p := q) (m := 1)
    hD hH one_pos (by linarith) subset_rfl ⟨zero_le_one, le_rfl⟩ bar_mem (Or.inr ⟨by linarith, rfl⟩)
  rw [mul_one] at hsh
  rw [LevelRange.menu_iff hsh hc, min_eq_right bar_mem.2, max_eq_left bar_mem.2]
  exact and_iff_left hc.2

theorem bar_right (h : bar u D v H < c) (hc : c ≤ 1) : (u - v + H) / (D + H) ≤ bar u D v H := by
  unfold bar at h ⊢
  rcases le_total 1 ((u - v + H) / (D + H)) with h1 | h1
  · rw [min_eq_left h1, max_eq_right zero_le_one] at h; exact absurd hc (not_le.2 h)
  · rw [min_eq_right h1]; exact le_max_right _ _

theorem bar_left (h : c < bar u D v H) (hc : 0 ≤ c) : bar u D v H ≤ (u - v + H) / (D + H) := by
  unfold bar at h ⊢
  rcases le_total (min 1 ((u - v + H) / (D + H))) 0 with h1 | h1
  · rw [max_eq_left h1] at h; exact absurd hc (not_le.2 h)
  · rw [max_eq_right h1]; exact min_le_right _ _

theorem left_equal (hD : 0 < D) (hH : 0 < H) (hq : 0 < q) (h : D = q * H) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (∀ c' ∈ Set.Icc (0 : ℝ) 1, ¬ Sup univ ![1, q] (lv u v D H c') (lv u v D H c)) ↔ c = bar u D v H := by
  have hDH : 0 < D + H := by linarith
  have best : ∀ c ∈ Set.Icc (0 : ℝ) 1, c ≠ bar u D v H → Sup univ ![1, q] (lv u v D H (bar u D v H)) (lv u v D H c) := by
    intro c hc hne
    have htot : ∀ a : ℝ, ∑ i, (![1, q] : Fin 2 → ℝ) i * lv u v D H a i = u + q * (v - H) := fun a => by
      rw [Fin.sum_univ_two]
      show 1 * (u - D * a) + q * (v - H * (1 - a)) = _
      rw [h]; ring
    have hw : ∀ i ∈ (univ : Finset (Fin 2)), (0 : ℝ) ≤ (![1, q] : Fin 2 → ℝ) i := fun i _ => by
      fin_cases i
      exacts [zero_le_one, hq.le]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := (le_div_iff₀ hDH).1 (bar_left hlt hc.1)
      refine AmountDue.sup_of_separated (m := v - H * (1 - bar u D v H)) hw (fun i _ hi => ?_) (fun i _ hi => ?_)
        (by rw [htot, htot]) ⟨1, mem_univ _, hq, ?_⟩
      · fin_cases i
        · show v - H * (1 - bar u D v H) ≤ u - D * bar u D v H; linarith
        · exact le_rfl
      · fin_cases i
        · exact absurd (show u - D * c < u - D * bar u D v H from hi) (not_lt.2 (by nlinarith))
        · exact le_rfl
      · show v - H * (1 - c) < v - H * (1 - bar u D v H); nlinarith
    · have h1 := (div_le_iff₀ hDH).1 (bar_right hlt hc.2)
      refine AmountDue.sup_of_separated (m := u - D * bar u D v H) hw (fun i _ hi => ?_) (fun i _ hi => ?_)
        (by rw [htot, htot]) ⟨0, mem_univ _, one_pos, ?_⟩
      · fin_cases i
        · exact le_rfl
        · show u - D * bar u D v H ≤ v - H * (1 - bar u D v H); linarith
      · fin_cases i
        · exact le_rfl
        · exact absurd (show v - H * (1 - c) < v - H * (1 - bar u D v H) from hi) (not_lt.2 (by nlinarith))
      · show u - D * c < u - D * bar u D v H; nlinarith
  constructor
  · intro hn
    by_contra hne
    exact hn _ bar_mem (best c hc hne)
  · rintro rfl c' hc' hs
    rcases eq_or_ne c' (bar u D v H) with e | e
    · rw [e] at hs; exact not_sup_self hs
    · exact (best c' hc' e).not_symm hs

theorem bar_iff (hD : 0 < D) (hH : 0 < H) : (bar u D v H = 1 ↔ v ≤ u - D) ∧ (bar u D v H = 0 ↔ u ≤ v - H) := by
  have hDH : 0 < D + H := by linarith
  constructor
  · constructor
    · intro h
      have h1 := bar_left (c := 0) (u := u) (D := D) (v := v) (H := H) (by rw [h]; exact one_pos) le_rfl
      rw [h, le_div_iff₀ hDH] at h1; linarith
    · intro h
      unfold bar
      rw [min_eq_left ((one_le_div hDH).2 (by linarith)), max_eq_right zero_le_one]
  · constructor
    · intro h
      have h1 := bar_right (c := 1) (u := u) (v := v) (D := D) (H := H) (by rw [h]; exact one_pos) le_rfl
      rw [h, div_le_iff₀ hDH] at h1; linarith
    · intro h
      unfold bar
      exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hDH.le))

end Menu

section Kept

variable {W : World} {C : Contract W} {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}
  {compt : C.State → W.Being → Prop} {law : ℝ → C.Law} {u v D H q c t o : ℝ} {J : Set ℝ}

noncomputable def low (u v D H c : ℝ) : ℝ :=
  if c = 0 then min u (v - H) else if c = 1 then min (u - D) v else min (u - D) (v - H)

structure Kept (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (compt : C.State → W.Being → Prop)
    (law : ℝ → C.Law) (J : Set ℝ) (u v D H q o t : ℝ) : Prop where
  hD : 0 < D
  hH : 0 < H
  unit : J ⊆ Set.Icc 0 1
  suff : ∀ c ∈ J, SufferingTest C A (law '' J) (law c)
  rights : ∀ c ∈ J, ∀ c' ∈ J, (AlikeReading.RightsTestR C A (law c) ↔ AlikeReading.RightsTestR C A (law c'))
  free : ∀ c ∈ J, (FreedomTest C compt (law c) ↔ c = 0 ∨ D < q * H)
  floor : ∀ c ∈ J, (Floor C t (law c) ↔ t ≤ min (low u v D H c) o)
  best : IsGreatest ((fun c => min (low u v D H c) o) '' J) t

variable (K : Kept C A compt law J u v D H q o t)
include K

theorem kept_iff_tests (hc : c ∈ J) : law c ∈ OrderOfDecision C A (law '' J) compt t ↔ ∀ c' ∈ J,
    ¬ (((FreedomTest C compt (law c) → FreedomTest C compt (law c')) ∧ (Floor C t (law c) → Floor C t (law c'))) ∧
      ((FreedomTest C compt (law c') ∧ ¬ FreedomTest C compt (law c)) ∨ (Floor C t (law c') ∧ ¬ Floor C t (law c)))) := by
  constructor
  · rintro ⟨-, h⟩ c' hc' ⟨⟨h1, h2⟩, h3⟩
    refine h _ ⟨c', hc', rfl⟩ ⟨fun P hP => ?_, ?_⟩
    · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      exacts [fun _ => K.suff c' hc', h1, (K.rights c hc c' hc').1, h2]
    · rcases h3 with h | h
      exacts [⟨_, (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)), h⟩, ⟨_, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h⟩]
  · refine fun h => ⟨⟨c, hc, rfl⟩, ?_⟩
    rintro _ ⟨c', hc', rfl⟩ ⟨h1, P, hP, h2, h3⟩
    refine h c' hc' ⟨⟨h1 _ ((PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl))),
      h1 _ ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))))⟩, ?_⟩
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    exacts [absurd (K.suff c hc) h3, Or.inl ⟨h2, h3⟩, absurd ((K.rights c hc c' hc').2 h2) h3, Or.inr ⟨h2, h3⟩]

theorem meets_of (hc : c ∈ J) (h : ∀ c' ∈ J, min (low u v D H c') o ≤ min (low u v D H c) o) : Floor C t (law c) := by
  obtain ⟨c', hc', e⟩ := K.best.1
  exact (K.floor c hc).2 (e ▸ h c' hc')

theorem fails_of (hc : c ∈ J) {c' : ℝ} (hc' : c' ∈ J) (h : low u v D H c < min (low u v D H c') o) : ¬ Floor C t (law c) := fun hf =>
  absurd (((K.best.2 ⟨c', hc', rfl⟩).trans ((K.floor c hc).1 hf)).trans (min_le_left _ _)) (not_le.2 h)

omit K in
theorem low_mid (h0 : c ≠ 0) (h1 : c ≠ 1) : low u v D H c = min (u - D) (v - H) := by unfold low; rw [ite_eq_right h0, ite_eq_right h1]
omit K in
theorem low_zero : low u v D H 0 = min u (v - H) := ite_eq_left rfl
omit K in
theorem low_one : low u v D H 1 = min (u - D) v := by unfold low; rw [ite_eq_right one_ne_zero, ite_eq_left rfl]

omit K in
theorem low_ge (hD : 0 < D) (hH : 0 < H) (c : ℝ) : min (u - D) (v - H) ≤ low u v D H c := by
  unfold low
  split_ifs
  · exact min_le_min_right _ (by linarith)
  · exact min_le_min_left _ (by linarith)
  · exact le_rfl

theorem all_meet (ho : o ≤ min (u - D) (v - H)) (hc : c ∈ J) : Floor C t (law c) :=
  meets_of K hc fun c' _ => by
    rw [min_eq_right (ho.trans (low_ge K.hD K.hH c))]; exact min_le_right _ _

theorem kept_above (hJ : J = Set.Icc 0 (bar u D v H)) (h : q * H < D) (hc : c ∈ J) :
    law c ∈ OrderOfDecision C A (law '' J) compt t ↔ c = 0 ∨ (c = 1 ∧ min (u - D) (v - H) < o) := by
  have h0 : (0 : ℝ) ∈ J := by rw [hJ]; exact ⟨le_rfl, bar_mem.1⟩
  have hF : ∀ c ∈ J, (FreedomTest C compt (law c) ↔ c = 0) := fun c hc =>
    (K.free c hc).trans (or_iff_left (not_lt.2 h.le))
  have f0 := (hF 0 h0).2 rfl
  have zero_kept : law 0 ∈ OrderOfDecision C A (law '' J) compt t := by
    refine (kept_iff_tests K h0).2 fun c' hc' => ?_
    rintro ⟨⟨h1, -⟩, h3⟩
    have := (hF c' hc').1 (h1 f0)
    subst this
    tauto

  have alone : Floor C t (law 0) → (law c ∈ OrderOfDecision C A (law '' J) compt t ↔ c = 0) := fun hf => by
    refine ⟨fun hk => ?_, fun e => e ▸ zero_kept⟩
    by_contra hne
    exact (kept_iff_tests K hc).1 hk 0 h0 ⟨⟨fun _ => f0, fun _ => hf⟩, Or.inl ⟨f0, fun h' => hne ((hF c hc).1 h')⟩⟩
  rcases le_or_gt o (min (u - D) (v - H)) with ho | ho
  · rw [alone (all_meet K ho h0)]
    exact ⟨Or.inl, fun h => h.elim id fun h' => absurd h'.2 (not_lt.2 ho)⟩
  · rcases eq_or_ne (bar u D v H) 1 with hb | hb
    · have hv := (bar_iff K.hD K.hH).1.1 hb
      have h1J : (1 : ℝ) ∈ J := by rw [hJ, hb]; exact ⟨zero_le_one, le_rfl⟩
      have hvo : v - H < o := by rwa [min_eq_right (by linarith [K.hH])] at ho
      have l1 : low u v D H 1 = v := by rw [low_one, min_eq_right hv]
      have lo : ∀ c, c ≠ 1 → low u v D H c = v - H := fun c hc1 => by
        rcases eq_or_ne c 0 with rfl | hc0
        · rw [low_zero, min_eq_right (by linarith [K.hH, K.hD])]
        · rw [low_mid hc0 hc1, min_eq_right (by linarith [K.hH])]
      have m1 : Floor C t (law 1) := meets_of K h1J fun c' _ => by
        rcases eq_or_ne c' 1 with rfl | e
        · exact le_rfl
        · rw [lo c' e, l1]; exact min_le_min_right _ (by linarith [K.hH])
      have m0 : ∀ c ∈ J, c ≠ 1 → ¬ Floor C t (law c) := fun c hc e => fails_of K hc h1J (by
        rw [lo c e, l1]; exact lt_min (by linarith [K.hH]) hvo)
      constructor
      · intro hk
        by_contra hn
        push Not at hn
        have e1 : c ≠ 1 := fun e => absurd ho (not_lt.2 (hn.2 e))
        exact (kept_iff_tests K hc).1 hk 0 h0 ⟨⟨fun _ => f0, fun h' => absurd h' (m0 c hc e1)⟩,
          Or.inl ⟨f0, fun h' => hn.1 ((hF c hc).1 h')⟩⟩
      · rintro (rfl | ⟨rfl, -⟩)
        · exact zero_kept
        · refine (kept_iff_tests K hc).2 fun c' hc' => ?_
          rintro ⟨⟨-, h2⟩, h3⟩
          have : c' = 1 := by by_contra e; exact m0 c' hc' e (h2 m1)
          subst this
          tauto
    · have hlt : bar u D v H < 1 := lt_of_le_of_ne bar_mem.2 hb
      have f : Floor C t (law 0) := meets_of K h0 fun c' hc' => by
        rcases eq_or_ne c' 0 with rfl | e
        · exact le_rfl
        · rw [hJ] at hc'
          rw [low_mid e (hc'.2.trans_lt hlt).ne, low_zero]
          exact min_le_min_right _ (min_le_min_right _ (by linarith [K.hD]))
      rw [alone f]
      refine ⟨Or.inl, fun h => h.elim id fun h' => ?_⟩
      rw [hJ] at hc
      exact absurd hc.2 (not_le.2 (h'.1 ▸ hlt))

theorem kept_below (hJ : J = Set.Icc (bar u D v H) 1) (h : D < q * H) :
    (o ≤ min (u - D) (v - H) → ∀ c ∈ J, law c ∈ OrderOfDecision C A (law '' J) compt t) ∧
    (min (u - D) (v - H) < o →
      (bar u D v H = 0 → ∀ c ∈ J, (law c ∈ OrderOfDecision C A (law '' J) compt t ↔ c = 0)) ∧
      (0 < bar u D v H → v - H < u - D → ∀ c ∈ J, (law c ∈ OrderOfDecision C A (law '' J) compt t ↔ c = 1)) ∧
      (0 < bar u D v H → u - D ≤ v - H → ∀ c ∈ J, law c ∈ OrderOfDecision C A (law '' J) compt t)) := by
  have hD := K.hD
  have hH := K.hH
  have hF : ∀ c ∈ J, FreedomTest C compt (law c) := fun c hc => (K.free c hc).2 (Or.inr h)
  have h1J : (1 : ℝ) ∈ J := by rw [hJ]; exact ⟨bar_mem.2, le_rfl⟩
  have key : ∀ c ∈ J, (law c ∈ OrderOfDecision C A (law '' J) compt t ↔ Floor C t (law c)) := fun c hc => by
    rw [kept_iff_tests K hc]
    constructor
    · intro hk
      by_contra hn
      obtain ⟨c', hc', e⟩ := K.best.1
      have hm : Floor C t (law c') := (K.floor c' hc').2 e.ge
      exact hk c' hc' ⟨⟨fun _ => hF c' hc', fun _ => hm⟩, Or.inr ⟨hm, hn⟩⟩
    · intro hf c' _
      have := hF c hc
      tauto
  refine ⟨fun ho c hc => (key c hc).2 (all_meet K ho hc), fun ho => ⟨fun hb c hc => ?_, fun hb hlt c hc => ?_, fun hb hle c hc => ?_⟩⟩
  · have hu := (bar_iff hD hH).2.1 hb
    have h0J : (0 : ℝ) ∈ J := by rw [hJ, hb]; exact ⟨le_rfl, zero_le_one⟩
    have huo : u - D < o := by rwa [min_eq_left (by linarith)] at ho
    have l0 : low u v D H 0 = u := by rw [low_zero, min_eq_left hu]
    have lo : ∀ c, c ≠ 0 → low u v D H c = u - D := fun c hc0 => by
      rcases eq_or_ne c 1 with rfl | hc1
      · rw [low_one, min_eq_left (by linarith)]
      · rw [low_mid hc0 hc1, min_eq_left (by linarith)]
    rw [key c hc]
    constructor
    · intro hf; by_contra e
      exact fails_of K hc h0J (by rw [lo c e, l0]; exact lt_min (by linarith) huo) hf
    · rintro rfl
      exact meets_of K hc fun c' _ => by
        rcases eq_or_ne c' 0 with rfl | e
        · exact le_rfl
        · rw [lo c' e, l0]; exact min_le_min_right _ (by linarith)
  · have hvo : v - H < o := by rwa [min_eq_right hlt.le] at ho
    have ne0 : ∀ c ∈ J, c ≠ 0 := fun c hc => by rw [hJ] at hc; exact (hb.trans_le hc.1).ne'
    have lo : ∀ c ∈ J, c ≠ 1 → low u v D H c = v - H := fun c hc e => by rw [low_mid (ne0 c hc) e, min_eq_right hlt.le]
    have l1 : v - H < low u v D H 1 := by rw [low_one]; exact lt_min hlt (by linarith)
    rw [key c hc]
    constructor
    · intro hf; by_contra e
      exact fails_of K hc h1J (by rw [lo c hc e]; exact lt_min l1 hvo) hf
    · rintro rfl
      exact meets_of K hc fun c' hc' => by
        rcases eq_or_ne c' 1 with rfl | e
        · exact le_rfl
        · rw [lo c' hc' e]; exact min_le_min_right _ l1.le
  · have lo : ∀ c ∈ J, low u v D H c = u - D := fun c hc => by
      have h0 : c ≠ 0 := by rw [hJ] at hc; exact (hb.trans_le hc.1).ne'
      rcases eq_or_ne c 1 with rfl | hc1
      · rw [low_one, min_eq_left (by linarith)]
      · rw [low_mid h0 hc1, min_eq_left hle]
    exact (key c hc).2 (meets_of K hc fun c' hc' => by rw [lo c hc, lo c' hc'])

end Kept

end Lex.ConfinementLots
