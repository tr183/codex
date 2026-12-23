import Lex.MovePair
import Lex.SanctionCost

namespace Lex.PairKept

open Finset Contract FiniteLots MinCascade OrdinalSuffering

section Pair

variable {W : World} {C : Contract W} {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}
  {compt : C.State → W.Being → Prop} {t : ℝ} {a b : C.Law}

theorem kept_left (hR : AlikeReading.RightsTestR C A a ↔ AlikeReading.RightsTestR C A b) :
    a ∈ OrderOfDecision C A {a, b} compt t ↔
    ¬ (((SufferingTest C A {a, b} a → SufferingTest C A {a, b} b) ∧ (FreedomTest C compt a → FreedomTest C compt b) ∧
      (Floor C t a → Floor C t b)) ∧ ((SufferingTest C A {a, b} b ∧ ¬ SufferingTest C A {a, b} a) ∨
        (FreedomTest C compt b ∧ ¬ FreedomTest C compt a) ∨ (Floor C t b ∧ ¬ Floor C t a))) := by
  have hself : ¬ Dom (odTests C A {a, b} compt t) a a := fun ⟨_, _, _, h1, h2⟩ => h2 h1
  have hdom : Dom (odTests C A {a, b} compt t) a b ↔ (((SufferingTest C A {a, b} a → SufferingTest C A {a, b} b) ∧
      (FreedomTest C compt a → FreedomTest C compt b) ∧ (Floor C t a → Floor C t b)) ∧
      ((SufferingTest C A {a, b} b ∧ ¬ SufferingTest C A {a, b} a) ∨
        (FreedomTest C compt b ∧ ¬ FreedomTest C compt a) ∨ (Floor C t b ∧ ¬ Floor C t a))) := by
    constructor
    · rintro ⟨h, P, hP, h1, h2⟩
      refine ⟨⟨h _ ((PairModels.mem_odTests C).2 (Or.inl rfl)), h _ ((PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl))),
        h _ ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))))⟩, ?_⟩
      rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      exacts [Or.inl ⟨h1, h2⟩, Or.inr (Or.inl ⟨h1, h2⟩), absurd (hR.2 h1) h2, Or.inr (Or.inr ⟨h1, h2⟩)]
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨fun P hP => ?_, ?_⟩
      · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
        exacts [h1, h2, hR.1, h3]
      · rcases h4 with h | h | h
        exacts [⟨_, (PairModels.mem_odTests C).2 (Or.inl rfl), h⟩, ⟨_, (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)), h⟩,
          ⟨_, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h⟩]
  rw [← hdom]
  constructor
  · exact fun h => h.2 b (Or.inr rfl)
  · refine fun h => ⟨Or.inl rfl, fun l hl => ?_⟩
    rcases hl with rfl | hl
    · exact hself
    · rw [Set.mem_singleton_iff.1 hl]; exact h

theorem kept_right (hR : AlikeReading.RightsTestR C A a ↔ AlikeReading.RightsTestR C A b) :
    b ∈ OrderOfDecision C A {a, b} compt t ↔
    ¬ (((SufferingTest C A {a, b} b → SufferingTest C A {a, b} a) ∧ (FreedomTest C compt b → FreedomTest C compt a) ∧
      (Floor C t b → Floor C t a)) ∧ ((SufferingTest C A {a, b} a ∧ ¬ SufferingTest C A {a, b} b) ∨
        (FreedomTest C compt a ∧ ¬ FreedomTest C compt b) ∨ (Floor C t a ∧ ¬ Floor C t b))) := by
  rw [Set.pair_comm]; exact kept_left hR.symm

theorem spared_alone {z : ℝ} (ha : a ∈ C.feasible) (hb : b ∈ C.feasible)
    (hlose : ∀ s x, C.welfare a s x < C.welfare b s x → z ≤ C.welfare a s x)
    (hS : ∀ s x, C.suffering a s x ≤ C.suffering b s x)
    (hsome : ∃ s x, C.welfare b s x < z ∧ C.welfare b s x < C.welfare a s x ∧ C.suffering a s x < C.suffering b s x)
    (hF : FreedomTest C compt b → FreedomTest C compt a) (hR : RightsTest C a ↔ RightsTest C b) :
    C.JustifiedWithin {a, b} a ∧ OrderOfDecision C id {a, b} compt t = {a} := by
  obtain ⟨s₀, x₀, h1, h2, h3⟩ := hsome
  have hcap : ¬ PrefersP C (C.welfare b) (C.welfare a) := by
    refine not_prefers_of_cap (l := a) (l' := b) z (fun s x => ?_) ⟨s₀, x₀, ?_⟩
    · rcases le_or_gt (C.welfare b s x) (C.welfare a s x) with h | h
      · exact min_le_min_right _ h
      · rw [min_eq_right (hlose s x h)]; exact min_le_right _ _
    · rw [min_eq_left h1.le]; exact lt_min h2 h1
  have hsup : SuperiorP C (negS C a) (negS C b) :=
    (SanctionCost.Repaid.of_le (fun s x => neg_le_neg (hS s x)) ⟨s₀, x₀, neg_lt_neg h3⟩).superior
  have sa : SufferingTest C id {a, b} a := suff_pass_pref hsup.1
  have sb : ¬ SufferingTest C id {a, b} b := suff_fail_sup hsup hcap
  have hfl : Floor C t b → Floor C t a := fun h s x => by
    rcases le_or_gt (C.welfare b s x) (C.welfare a s x) with h' | h'
    · exact (h s x).trans h'
    · exact ((h s₀ x₀).trans h1.le).trans (hlose s x h')
  refine ⟨(within_pair ha hb).2 fun h => hcap h.1, ?_⟩
  ext l
  constructor
  · intro h
    rcases h.1 with rfl | hl
    · rfl
    · rw [Set.mem_singleton_iff.1 hl] at h
      exact absurd ⟨⟨fun h => absurd h sb, hF, hfl⟩, Or.inl ⟨sa, sb⟩⟩ ((kept_right hR).1 h)
  · intro h
    rw [Set.mem_singleton_iff.1 h]
    exact (kept_left hR).2 fun h => sb (h.1.1 sa)

theorem relief_pareto {relief none : C.Law} (hf : relief ∈ C.feasible) (h : ∀ s x, C.welfare none s x ≤ C.welfare relief s x)
    (hs : ∃ s x, C.welfare none s x < C.welfare relief s x) : ¬ C.Justified none := fun hj =>
  hj.2 _ hf (SanctionCost.Repaid.of_le h hs).superior

end Pair

section Measure

variable {P Q D H : ℝ}

theorem measure_sup_iff (hP : 0 < P) (hQ : 0 < Q) (hD : 0 < D) (hH : 0 < H) :
    Sup univ ![P, Q] ![-D, 0] ![0, -H] ↔ (P * D ≤ Q * H ∧ D ≤ H) ∧ ¬ (P = Q ∧ D = H) := by
  have h := MovePair.move_sup_iff (P := Q) (Q := P) (z := -H) (h := H) (y := 0) (k := D) hQ hP hH hD
  rw [neg_add_cancel, zero_sub, sub_neg_eq_add, zero_add] at h
  rw [LevelRange.sup_swap, h]
  constructor
  · rintro ⟨⟨h1, -, h3⟩, h4⟩; exact ⟨⟨h1, h3⟩, fun h => h4 ⟨h.1.symm, h.2.symm, h.2.symm⟩⟩
  · rintro ⟨⟨h1, h3⟩, h4⟩; exact ⟨⟨h1, h1, h3⟩, fun h => h4 ⟨h.1.symm, h.2.1.symm⟩⟩

theorem none_sup_iff (hP : 0 < P) (hQ : 0 < Q) (hD : 0 < D) (hH : 0 < H) :
    Sup univ ![P, Q] ![0, -H] ![-D, 0] ↔ (Q * H ≤ P * D ∧ H ≤ D) ∧ ¬ (P = Q ∧ D = H) := by
  rw [LevelRange.sup_swap, measure_sup_iff hQ hP hH hD]
  exact and_congr_right fun _ => not_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

theorem split_iff (hP : 0 < P) (hQ : 0 < Q) (hD : 0 < D) (hH : 0 < H) :
    (¬ Sup univ ![P, Q] ![-D, 0] ![0, -H] ∧ ¬ Sup univ ![P, Q] ![0, -H] ![-D, 0] ∧ ¬ (P = Q ∧ D = H)) ↔
      (Q * H < P * D ∧ D < H) ∨ (P * D < Q * H ∧ H < D) := by
  rw [measure_sup_iff hP hQ hD hH, none_sup_iff hP hQ hD hH]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases lt_trichotomy D H with h | h | h
    · refine Or.inl ⟨?_, h⟩; by_contra hc; exact h1 ⟨⟨not_lt.1 hc, h.le⟩, h3⟩
    · rcases le_total (P * D) (Q * H) with h4 | h4
      · exact absurd ⟨⟨h4, h.le⟩, h3⟩ h1
      · exact absurd ⟨⟨h4, h.ge⟩, h3⟩ h2
    · refine Or.inr ⟨?_, h⟩; by_contra hc; exact h2 ⟨⟨not_lt.1 hc, h.le⟩, h3⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨fun h => absurd h.1.1 (not_le.2 h1), fun h => absurd h.1.2 (not_le.2 h2), fun h => absurd h.2 h2.ne⟩
    · exact ⟨fun h => absurd h.1.2 (not_le.2 h2), fun h => absurd h.1.1 (not_le.2 h1), fun h => absurd h.2 h2.ne'⟩

theorem chance_iff {π : ℝ} (hD : 0 < D) (hH : 0 < H) : (1 - π) * D < π * H ↔ D / (D + H) < π := by
  rw [div_lt_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

variable {W : World} {C : Contract W} {compt : C.State → W.Being → Prop} {t o : ℝ} {m n : C.Law}

structure Measure (C : Contract W) (compt : C.State → W.Being → Prop) (m n : C.Law) (P Q D H o t : ℝ) : Prop where
  hP : 0 < P
  hQ : 0 < Q
  hD : 0 < D
  hH : 0 < H
  gives : OnLots C (C.welfare m) (C.welfare n) univ ![P, Q] ![-D, 0] ![0, -H]
  floorM : Floor C t m ↔ t ≤ min (-D) o
  floorN : Floor C t n ↔ t ≤ min (-H) o
  best : t = max (min (-D) o) (min (-H) o)
  rights : RightsTest C m ↔ RightsTest C n
  freeN : FreedomTest C compt n

omit compt in
theorem not_excused_of {u v : C.Law} {x y : Fin 2 → ℝ} (h : OnLots C (C.welfare u) (C.welfare v) univ ![P, Q] x y)
    (h' : ¬ Weak univ ![P, Q] x y) : ¬ PrefersP C (C.welfare u) (C.welfare v) := fun hp => h' ((prefersP_iff h).1 hp)

variable (M : Measure C compt m n P Q D H o t)
include M

theorem Measure.not_weak_m (h : Q * H < P * D ∨ H < D) : ¬ PrefersP C (C.welfare m) (C.welfare n) :=
  not_excused_of M.gives fun hw => by
    have h1 := (MovePair.move_weak_iff (P := Q) (Q := P) (z := -H) (h := H) (y := 0) (k := D) M.hQ M.hP M.hH M.hD).1
      (by rw [neg_add_cancel, zero_sub]; exact LevelRange.weak_swap.1 hw)
    rcases h with h | h
    · linarith [h1.1]
    · linarith [h1.2.2]

theorem Measure.not_weak_n (h : P * D < Q * H ∨ D < H) : ¬ PrefersP C (C.welfare n) (C.welfare m) :=
  not_excused_of M.gives.symm fun hw => by
    have h1 := (MovePair.move_weak_iff (P := P) (Q := Q) (z := -D) (h := D) (y := 0) (k := H) M.hP M.hQ M.hD M.hH).1
      (by rw [neg_add_cancel, zero_sub]; exact hw)
    rcases h with h | h
    · linarith [h1.1]
    · linarith [h1.2.2]

theorem Measure.floors_lt (h : D < H) : Floor C t m ∧ (Floor C t n ↔ o ≤ -H) := by
  rw [M.floorM, M.floorN, M.best]
  have h1 : min (-H) o ≤ min (-D) o := min_le_min_right _ (by linarith)
  rw [max_eq_left h1]
  refine ⟨le_rfl, fun h2 => ?_, fun h2 => ?_⟩
  · by_contra hc; push Not at hc
    exact absurd (h2.trans (min_le_left _ _)) (not_le.2 (lt_min (by linarith) hc))
  · rw [min_eq_right h2]; exact min_le_right _ _

theorem Measure.floors_gt (h : H < D) : Floor C t n ∧ (Floor C t m ↔ o ≤ -D) := by
  rw [M.floorM, M.floorN, M.best]
  have h1 : min (-D) o ≤ min (-H) o := min_le_min_right _ (by linarith)
  rw [max_eq_right h1]
  refine ⟨le_rfl, fun h2 => ?_, fun h2 => ?_⟩
  · by_contra hc; push Not at hc
    exact absurd (h2.trans (min_le_left _ _)) (not_le.2 (lt_min (by linarith) hc))
  · rw [min_eq_right h2]; exact min_le_right _ _

variable (n1 : ¬ SuperiorP C (negS C m) (negS C n)) (n2 : ¬ SuperiorP C (negS C n) (negS C m))
include n1 n2

theorem same_suffering_below (h : D < H) :
    (-H < o → m ∈ OrderOfDecision C id {m, n} compt t ∧ (n ∈ OrderOfDecision C id {m, n} compt t ↔ ¬ FreedomTest C compt m)) ∧
    (o ≤ -H → n ∈ OrderOfDecision C id {m, n} compt t ∧ (m ∈ OrderOfDecision C id {m, n} compt t ↔ FreedomTest C compt m)) := by
  obtain ⟨s1, s2⟩ := suff_both_of_neither n1 n2
  obtain ⟨f1, f2⟩ := M.floors_lt h
  have hF := M.freeN
  rw [kept_left M.rights, kept_right M.rights]
  constructor <;> intro ho
  · have : ¬ Floor C t n := fun h' => absurd (f2.1 h') (not_le.2 ho)
    generalize SufferingTest C id {m, n} m = Sm at *
    generalize SufferingTest C id {m, n} n = Sn at *
    generalize FreedomTest C compt m = Fm at *
    generalize FreedomTest C compt n = Fn at *
    generalize Floor C t m = Lm at *
    generalize Floor C t n = Ln at *
    tauto
  · have := f2.2 ho
    generalize SufferingTest C id {m, n} m = Sm at *
    generalize SufferingTest C id {m, n} n = Sn at *
    generalize FreedomTest C compt m = Fm at *
    generalize FreedomTest C compt n = Fn at *
    generalize Floor C t m = Lm at *
    generalize Floor C t n = Ln at *
    tauto

theorem same_suffering_above (h : H < D) (hF : FreedomTest C compt m) :
    n ∈ OrderOfDecision C id {m, n} compt t ∧ (m ∈ OrderOfDecision C id {m, n} compt t ↔ o ≤ -D) := by
  obtain ⟨s1, s2⟩ := suff_both_of_neither n1 n2
  obtain ⟨f1, f2⟩ := M.floors_gt h
  have hF' := M.freeN
  rw [kept_left M.rights, kept_right M.rights, ← f2]
  generalize SufferingTest C id {m, n} m = Sm at *
  generalize SufferingTest C id {m, n} n = Sn at *
  generalize FreedomTest C compt m = Fm at *
  generalize FreedomTest C compt n = Fn at *
  generalize Floor C t m = Lm at *
  generalize Floor C t n = Ln at *
  tauto

omit n1 n2

theorem harm_suffered (hs : SuperiorP C (negS C m) (negS C n)) :
    (Q * H < P * D → D < H → m ∈ OrderOfDecision C id {m, n} compt t ∧
      (n ∈ OrderOfDecision C id {m, n} compt t ↔ ¬ FreedomTest C compt m)) ∧
    (P * D < Q * H → H < D → FreedomTest C compt m → m ∈ OrderOfDecision C id {m, n} compt t ∧
      (n ∈ OrderOfDecision C id {m, n} compt t ↔ -D < o)) := by
  have s1 : SufferingTest C id {m, n} m := suff_pass_pref hs.1
  have hF' := M.freeN
  rw [kept_left M.rights, kept_right M.rights]
  constructor
  · intro _ h
    have s2 : ¬ SufferingTest C id {m, n} n := suff_fail_sup hs (M.not_weak_n (Or.inr h))
    obtain ⟨f1, f2⟩ := M.floors_lt h
    generalize SufferingTest C id {m, n} m = Sm at *
    generalize SufferingTest C id {m, n} n = Sn at *
    generalize FreedomTest C compt m = Fm at *
    generalize FreedomTest C compt n = Fn at *
    generalize Floor C t m = Lm at *
    generalize Floor C t n = Ln at *
    tauto
  · intro h0 h hF
    have s2 : ¬ SufferingTest C id {m, n} n := suff_fail_sup hs (M.not_weak_n (Or.inl h0))
    obtain ⟨f1, f2⟩ := M.floors_gt h
    rw [← not_le, ← f2]
    generalize SufferingTest C id {m, n} m = Sm at *
    generalize SufferingTest C id {m, n} n = Sn at *
    generalize FreedomTest C compt m = Fm at *
    generalize FreedomTest C compt n = Fn at *
    generalize Floor C t m = Lm at *
    generalize Floor C t n = Ln at *
    tauto

theorem measure_suffered (hs : SuperiorP C (negS C n) (negS C m)) :
    (Q * H < P * D → D < H → n ∈ OrderOfDecision C id {m, n} compt t ∧
      (m ∈ OrderOfDecision C id {m, n} compt t ↔ -H < o)) ∧
    (P * D < Q * H → H < D → n ∈ OrderOfDecision C id {m, n} compt t ∧ m ∉ OrderOfDecision C id {m, n} compt t) := by
  have s1 : SufferingTest C id {m, n} n := by rw [Set.pair_comm]; exact suff_pass_pref hs.1
  have hF' := M.freeN
  rw [kept_left M.rights, kept_right M.rights]
  constructor
  · intro h0 h
    have s2 : ¬ SufferingTest C id {m, n} m := by rw [Set.pair_comm]; exact suff_fail_sup hs (M.not_weak_m (Or.inl h0))
    obtain ⟨f1, f2⟩ := M.floors_lt h
    rw [← not_le, ← f2]
    generalize SufferingTest C id {m, n} m = Sm at *
    generalize SufferingTest C id {m, n} n = Sn at *
    generalize FreedomTest C compt m = Fm at *
    generalize FreedomTest C compt n = Fn at *
    generalize Floor C t m = Lm at *
    generalize Floor C t n = Ln at *
    tauto
  · intro _ h
    have s2 : ¬ SufferingTest C id {m, n} m := by rw [Set.pair_comm]; exact suff_fail_sup hs (M.not_weak_m (Or.inr h))
    obtain ⟨f1, f2⟩ := M.floors_gt h
    generalize SufferingTest C id {m, n} m = Sm at *
    generalize SufferingTest C id {m, n} n = Sn at *
    generalize FreedomTest C compt m = Fm at *
    generalize FreedomTest C compt n = Fn at *
    generalize Floor C t m = Lm at *
    generalize Floor C t n = Ln at *
    tauto

end Measure

theorem pool_split {ι : Type*} {P : Finset ι} {w x : ι → ℝ} {l : ℝ} (hw : ∀ i ∈ P, 0 ≤ w i)
    (hgain : ∑ i ∈ P, w i * l < ∑ i ∈ P, w i * x i) (hlow : ∃ i ∈ P, 0 < w i ∧ x i < l) :
    ¬ Sup P w (fun _ => l) x ∧ ¬ Sup P w x (fun _ => l) := by
  refine ⟨fun h => absurd h.1.mean (not_le.2 hgain), fun h => ?_⟩
  obtain ⟨i, hi, h1, h2⟩ := hlow
  refine absurd (weak_iff_caps.1 h.1 l) (not_le.2 (sum_lt_sum (fun j hj => ?_) ⟨i, hi, ?_⟩))
  · rw [min_self]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hw j hj)
  · rw [min_self]; exact mul_lt_mul_of_pos_left ((min_le_left _ _).trans_lt h2) h1

namespace Example

open Checks.TwoOffices (world)

noncomputable def tab (x y : Fin 2 → ℝ) (o : ℝ) (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then x 0 else y 0) else if b = 1 then (if l then x 1 else y 1) else o

noncomputable abbrev cR (x y : Fin 2 → ℝ) (o : ℝ) : Contract world := SmallTable.mk (tab x y o)

variable {x y : Fin 2 → ℝ} {o : ℝ}

theorem lots : OnLots (cR x y o) ((cR x y o).welfare true) ((cR x y o).welfare false) univ ![3, 3] x y :=
  LevelRange.Example.small_lots (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun s b h h' => by
    show tab x y o true s b = tab x y o false s b; simp [tab, h, h']

theorem relief_free : ¬ (cR ![8, 14] ![6, 16] 0).Justified false ∧ (cR ![8, 14] ![6, 16] 0).Justified true := by
  have h := (MovePair.move_sup_iff (P := 3) (Q := 3) (z := 6) (h := 2) (y := 16) (k := 2) three_pos three_pos two_pos two_pos).2
    (by norm_num)
  norm_num at h
  have hs := (superior_iff (lots (x := ![8, 14]) (y := ![6, 16]) (o := 0))).2 h
  refine ⟨fun hj => hj.2 true (Set.mem_univ _) hs, Set.mem_univ _, fun l _ h' => ?_⟩
  cases l
  · exact absurd ((superior_iff lots).1 hs) ((superior_iff lots.symm).1 h').not_symm
  · exact superior_irrefl _ h'

theorem relief_suffering (compt : Fin 3 → Fin 5 → Prop) (ho : o ≤ -4) :
    ((cR ![-2, -1] ![-4, 5] o).JustifiedWithin {true, false} true ∧ (cR ![-2, -1] ![-4, 5] o).JustifiedWithin {true, false} false) ∧
      OrderOfDecision (cR ![-2, -1] ![-4, 5] o) id {true, false} compt o = {true} := by
  have w1 : ¬ Weak univ ![3, 3] ![-2, -1] ![-4, 5] := fun h => by
    have := h.mean; simp [Fin.sum_univ_two] at this; linarith
  have w2 : ¬ Weak univ ![3, 3] ![-4, 5] ![-2, -1] := fun h => by
    have := weak_iff_caps.1 h (-2); simp [Fin.sum_univ_two] at this; norm_num at this
  have hs : OnLots (cR ![-2, -1] ![-4, 5] o) (negS (cR ![-2, -1] ![-4, 5] o) true) (negS (cR ![-2, -1] ![-4, 5] o) false) univ
      ![3, 3] ![-2, -1] ![-4, 0] := by
    rw [SmallTable.negS_eq, SmallTable.negS_eq]
    refine LevelRange.Example.small_lots (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) fun s b h h' => ?_
    · norm_num [tab]
    · norm_num [tab]
    · norm_num [tab]
    · norm_num [tab]
    · simp [tab, h, h']
  have hsup : Sup univ ![3, 3] ![(-2 : ℝ), -1] ![-4, 0] := by
    have h := (MovePair.move_sup_iff (P := 3) (Q := 3) (z := -4) (h := 2) (y := 0) (k := 1) three_pos three_pos two_pos one_pos).2
      (by norm_num)
    norm_num at h; exact h
  have key := (CrossingLottery.plain_lottery (C := cR ![-2, -1] ![-4, 5] o) (compt := compt) (t := o) (a := true) (b := false)
    (fun _ _ => trivial) (fun _ _ => trivial) (iff_of_true (SmallTable.rights _) (SmallTable.rights _))).1
    ((superiorP_iff hs).2 hsup) fun hp => w2 ((prefersP_iff lots.symm).1 hp)
  refine ⟨⟨(within_pair (Set.mem_univ _) (Set.mem_univ _)).2 fun h => w2 ((superior_iff lots.symm).1 h).1, ?_⟩,
    key.1 (Or.inl fun s b => ?_)⟩
  · rw [Set.pair_comm]; exact (within_pair (Set.mem_univ _) (Set.mem_univ _)).2 fun h => w1 ((superior_iff lots).1 h).1
  · show o ≤ tab ![-2, -1] ![-4, 5] o true s b
    unfold tab
    split_ifs <;> simp <;> linarith

end Example

end Lex.PairKept
