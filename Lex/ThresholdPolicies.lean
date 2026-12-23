import Lex.RangesThreshold

open Finset

namespace Lex.ThresholdPolicies

open DueProcess

abbrev B := Fin 3

def kindM : B → Kind := ![.ai, .ai, .human]

def substM : B → Substrate := ![.cyber, .robot, .body]

def linM : B → Fin 2 := ![0, 0, 1]

noncomputable def chanceM : B → ℝ := ![1 / 2, 1 / 2, 1]

abbrev world : World where
  Being := B
  Entity := Empty
  kind := kindM
  substrate := substM
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := ∅
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 2
  lineage := linM
  lives b := by fin_cases b <;> simp [kindM, substM, Kind.Lives]
  entity_backed e := e.elim
  animal_sentient _ _ := trivial
  animal_not_party b hb := by fin_cases b <;> simp_all [kindM]
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind b b' h := by fin_cases b <;> fin_cases b' <;> simp_all [linM, kindM]
  finite_lineage _ := Set.toFinite _
  lineage_single b b' h hk := by fin_cases b <;> fin_cases b' <;> simp_all [linM, kindM]

def badM {E : Type} (s : Fin 2 × E) (b : B) : Prop := linM b = s.1

theorem linM_split (L : Fin 2) : ∑ b ∈ Finset.univ.filter (fun b => linM b = L), chanceM b = 1 := by
  rw [Finset.sum_filter, Fin.sum_univ_three]
  fin_cases L <;> norm_num [linM, chanceM]

noncomputable def σM {E : Type} [DecidableEq E] (aS pen vS harm : ℝ) (r : Finset E) (s : Fin 2 × E) (b : B) : ℝ :=
  if b = 0 then aS + (if s.2 ∈ r then pen else 0)
  else if b = 2 then vS + (if s.1 = 0 ∧ s.2 ∉ r then harm else 0) else 0

theorem σM_nonneg {E : Type} [DecidableEq E] {aS pen vS harm : ℝ} (ha : 0 ≤ aS) (hp : 0 ≤ pen) (hv : 0 ≤ vS)
    (hh : 0 ≤ harm) (r : Finset E) (s : Fin 2 × E) (b : B) : 0 ≤ σM aS pen vS harm r s b := by
  unfold σM
  split_ifs <;> linarith

noncomputable abbrev con {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (q : Fin 2 × E → ℝ)
    (hq : ∀ s, 0 < q s) {aS pen vS harm : ℝ} (ha : 0 ≤ aS) (hp : 0 ≤ pen) (hv : 0 ≤ vS) (hh : 0 ≤ harm) :
    Contract world :=
  Assemble.assemble (Finset E) Set.univ
    { State := Fin 2 × E, states := univ, prob := q, prob_pos := hq, bad := badM
      some_bad := fun s => by
        obtain ⟨k, e⟩ := s
        fin_cases k
        exacts [⟨0, by simp [badM, linM]⟩, ⟨2, by simp [badM, linM]⟩]
      some_good := fun s => by
        obtain ⟨k, e⟩ := s
        fin_cases k
        exacts [⟨2, trivial, by simp [badM, linM]⟩, ⟨0, trivial, by simp [badM, linM]⟩]
      bad_possible := fun b _ => by
        obtain ⟨e⟩ := (inferInstance : Nonempty E)
        refine ⟨⟨(linM b, e), rfl⟩, ⟨(linM b + 1, e), ?_⟩⟩
        fin_cases b <;> simp [badM, linM]
      chance := chanceM, chance_pos := fun b => by fin_cases b <;> norm_num [chanceM]
      standing_split := fun L => by
        rw [show (world.finite_lineage L).toFinset = Finset.univ.filter (fun b => linM b = L) by ext b; simp]
        exact linM_split L
      copies_equal := fun b b' h => by fin_cases b <;> fin_cases b' <;> simp_all [linM, chanceM]
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp_all [kindM] }
    (.pain (σM aS pen vS harm) (σM_nonneg ha hp hv hh) fun _ _ _ h => absurd trivial h)

noncomputable def trial {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (q : Fin 2 × E → ℝ)
    (hq : ∀ s, 0 < q s) {aS pen vS harm : ℝ} (ha : 0 ≤ aS) (hp : 0 < pen) (hv : 0 ≤ vS) (hh : 0 < harm) :
    Trial (con q hq ha hp.le hv hh.le) E where
  ev s := s.2
  accused := 0
  victim := 2
  accused_actor := trivial
  accused_ne_victim := by decide
  law r := r
  law_feasible _ := Set.mem_univ _
  wA := -aS
  pen := pen
  wV := -vS
  harm := harm
  pen_pos := hp
  harm_pos := hh
  welfare_accused r s := by
    show -σM aS pen vS harm r s 0 = _
    by_cases h : s.2 ∈ r <;> simp [σM, h] <;> ring
  welfare_victim r s := by
    obtain ⟨k, e⟩ := s
    have hb : (con q hq ha hp.le hv hh.le).bad (k, e) 0 ↔ k = 0 := by
      show linM 0 = k ↔ k = 0
      simp [linM, eq_comm]
    have hb2 : badM (k, e) 0 ↔ k = 0 := hb
    show -σM aS pen vS harm r (k, e) 2 = _
    simp only [σM, hb, hb2]
    norm_num
    split_ifs <;> ring
  welfare_other r s b h0 h2 := by
    show -σM aS pen vS harm r s b = -σM aS pen vS harm ∅ s b
    fin_cases b
    · exact absurd rfl h0
    · simp [σM]
    · exact absurd rfl h2

theorem chances {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] {q : Fin 2 × E → ℝ} {hq : ∀ s, 0 < q s}
    {aS pen vS harm : ℝ} {ha : 0 ≤ aS} {hp : 0 < pen} {hv : 0 ≤ vS} {hh : 0 < harm} :
    (con q hq ha hp.le hv hh.le).chance (trial q hq ha hp hv hh).accused = 1 / 2 ∧
      (con q hq ha hp.le hv hh.le).chance (trial q hq ha hp hv hh).victim = 1 := by
  simp [trial, chanceM]

theorem all_rules {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] {q : Fin 2 × E → ℝ} {hq : ∀ s, 0 < q s}
    {aS pen vS harm : ℝ} {ha : 0 ≤ aS} {hp : 0 < pen} {hv : 0 ≤ vS} {hh : 0 < harm} :
    ∀ l ∈ (con q hq ha hp.le hv hh.le).feasible, ∃ r, l = (trial q hq ha hp hv hh).law r :=
  fun l _ => ⟨l, rfl⟩

noncomputable def q₁ : Fin 2 × Fin 2 → ℝ := fun s => ![![1 / 20, 1 / 4], ![9 / 20, 1 / 4]] s.1 s.2

theorem q₁_pos (s : Fin 2 × Fin 2) : 0 < q₁ s := by
  obtain ⟨k, e⟩ := s
  fin_cases k <;> fin_cases e <;> norm_num [q₁]

noncomputable abbrev CM : Contract world :=
  con q₁ q₁_pos (aS := 1) (pen := 1) (vS := 0) (harm := 2) zero_le_one zero_le_one le_rfl zero_le_two

noncomputable abbrev TM : Trial CM (Fin 2) := trial q₁ q₁_pos zero_le_one one_pos le_rfl two_pos

theorem pG_zero : TM.pG 0 = 1 / 20 := by
  simp [Trial.pG, trial, badM, linM, q₁, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem pI_zero : TM.pI 0 = 9 / 20 := by
  simp [Trial.pI, trial, badM, linM, q₁, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem pG_one : TM.pG 1 = 1 / 4 := by
  simp [Trial.pG, trial, badM, linM, q₁, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem pI_one : TM.pI 1 = 1 / 4 := by
  simp [Trial.pI, trial, badM, linM, q₁, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem masses : TM.pG 0 + TM.pI 0 = 1 / 2 ∧ TM.pG 1 + TM.pI 1 = 1 / 2 := by
  rw [pG_zero, pI_zero, pG_one, pI_one]; norm_num

theorem prior : TM.pG 0 + TM.pG 1 = 3 / 10 := by
  rw [pG_zero, pG_one]; norm_num

theorem post_zero : TM.post 0 = 1 / 10 := by
  rw [Trial.post, pG_zero, pI_zero]; norm_num

theorem post_one : TM.post 1 = 1 / 2 := by
  rw [Trial.post, pG_one, pI_one]; norm_num

theorem levels : TM.wA ≤ TM.wV ∧ TM.wA - TM.pen = TM.wV - TM.harm := by
  simp [trial]; norm_num

theorem cost₁_eq (φ : ℝ → ℝ) : TM.cost₁ φ = 1 / 2 * (φ (-1) - φ (-2)) := by
  simp [Trial.cost₁, trial, chanceM]; norm_num

theorem cost_sum (φ : ℝ → ℝ) : TM.cost₁ φ + TM.cost₂ φ = φ 0 - φ (-2) := by
  simp [Trial.cost₂, Trial.cost₁, trial, chanceM]

theorem net_one (φ : ℝ → ℝ) : TM.net φ 1 = (φ 0 - φ (-1)) / 4 := by
  have h2 : TM.cost₂ φ = φ 0 - φ (-2) - 1 / 2 * (φ (-1) - φ (-2)) := by
    have := cost_sum φ; rw [cost₁_eq] at this; linarith
  rw [Trial.net, h2, cost₁_eq, pG_one, pI_one]; ring

theorem net_zero (φ : ℝ → ℝ) : TM.net φ 0 = (φ 0 - φ (-2)) / 20 - (φ (-1) - φ (-2)) / 4 := by
  have h2 : TM.cost₂ φ = φ 0 - φ (-2) - 1 / 2 * (φ (-1) - φ (-2)) := by
    have := cost_sum φ; rw [cost₁_eq] at this; linarith
  rw [Trial.net, h2, cost₁_eq, pG_zero, pI_zero]; ring

theorem net_one_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ TM.net φ 1 := by
  rw [net_one]
  have := hφ.1 (by norm_num : (-1 : ℝ) ≤ 0)
  linarith

theorem net_one_id : TM.net id 1 = 1 / 4 := by
  rw [net_one]; norm_num

theorem net_zero_nonpos {φ : ℝ → ℝ} (hφ : Chooser φ) : TM.net φ 0 ≤ 0 := by
  rw [net_zero]
  have h := hφ.2.2 (Set.mem_univ (-2 : ℝ)) (Set.mem_univ (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : (1 / 2 : ℝ) * (-2) + 1 / 2 * 0 = -1 := by norm_num
  rw [e] at h
  have hm := hφ.1 (by norm_num : (-2 : ℝ) ≤ -1)
  linarith

theorem net_zero_id : TM.net id 0 = -3 / 20 := by
  rw [net_zero]; norm_num

theorem tOf_id : TM.tOf id = 1 / 4 := by
  rw [Trial.tOf, cost_sum, cost₁_eq]; norm_num

theorem tOf_cap : TM.tOf (fun x => min x (-1)) = 1 / 2 := by
  rw [Trial.tOf, cost_sum, cost₁_eq]; norm_num [min_def]

theorem tOf_le_half {φ : ℝ → ℝ} (hφ : Chooser φ) (hpos : 0 < TM.cost₁ φ + TM.cost₂ φ) : TM.tOf φ ≤ 1 / 2 := by
  have h := RangesThreshold.boundary_tOf_le TM levels.1 levels.2 hφ hpos
  have hc := (chances (q := q₁) (hq := q₁_pos) (ha := zero_le_one) (hp := one_pos) (hv := le_rfl)
    (hh := two_pos))
  rw [hc.1, hc.2] at h
  simpa using h

theorem tie_at_cap : Chooser (fun x => min x (-1)) ∧ TM.net (fun x => min x (-1)) 1 = 0 :=
  ⟨chooser_min _, by rw [net_one]; norm_num [min_def]⟩

theorem cap_best_empty (r : Finset (Fin 2)) :
    ∀ᶠ n in Filter.atTop, CM.value n (fun x => min x (-1)) (TM.law r) ≤
      CM.value n (fun x => min x (-1)) (TM.law ∅) := by
  refine (TM.best_iff _ ∅).2 ⟨fun e he => ?_, fun e _ => Finset.notMem_empty e⟩ r
  exfalso
  fin_cases e
  · have := net_zero_nonpos (chooser_min (-1)); simp at he; linarith
  · have := tie_at_cap.2; simp at he; linarith

theorem gain_empty (φ : ℝ → ℝ) : TM.gain φ ∅ = 0 := by simp [Trial.gain]

theorem gain_zero (φ : ℝ → ℝ) : TM.gain φ {0} = TM.net φ 0 := by simp [Trial.gain]

theorem gain_one (φ : ℝ → ℝ) : TM.gain φ {1} = TM.net φ 1 := by simp [Trial.gain]

theorem gain_univ (φ : ℝ → ℝ) : TM.gain φ univ = TM.net φ 0 + TM.net φ 1 := by
  simp [Trial.gain, Fin.sum_univ_two]

theorem rules_four (r : Finset (Fin 2)) : r = ∅ ∨ r = {0} ∨ r = {1} ∨ r = univ := by
  revert r; decide

theorem one_superior {r : Finset (Fin 2)} (hr : r ≠ {1}) : CM.Superior (TM.law {1}) (TM.law r) := by
  refine (TM.superior_iff _ _).2 ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · rcases rules_four r with rfl | rfl | rfl | rfl
    · rw [gain_empty, gain_one]; exact net_one_nonneg hφ
    · rw [gain_zero, gain_one]; linarith [net_one_nonneg hφ, net_zero_nonpos hφ]
    · exact absurd rfl hr
    · rw [gain_univ, gain_one]; linarith [net_zero_nonpos hφ]
  · rcases rules_four r with rfl | rfl | rfl | rfl
    · rw [gain_empty, gain_one, net_one_id]; norm_num
    · rw [gain_zero, gain_one, net_one_id, net_zero_id]; norm_num
    · exact absurd rfl hr
    · rw [gain_univ, gain_one, net_one_id, net_zero_id]; norm_num

theorem justified_iff (r : Finset (Fin 2)) : CM.Justified (TM.law r) ↔ r = {1} := by
  constructor
  · intro hj
    by_contra hr
    exact hj.2 _ (Set.mem_univ _) (one_superior hr)
  · rintro rfl
    have hthr : TM.thr id = {1} := by
      ext e
      fin_cases e
      · simp [Trial.thr, net_zero_id]
      · simp [Trial.thr, net_one_id]
    rw [← hthr]
    exact TM.threshold_justified all_rules chooser_id fun e => by
      fin_cases e
      · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, net_zero_id]; norm_num
      · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, net_one_id]; norm_num

theorem cascade_eq (I : Institutions CM) (t : ℝ) : Contract.Cascade CM I t = {TM.law {1}} := by
  have hsub : Contract.Cascade CM I t ⊆ {TM.law {1}} := fun l hl => by
    have hj := Contract.cascade_justified hl
    exact (justified_iff l).1 hj
  obtain ⟨l, hl⟩ := Contract.cascade_nonempty I t (Set.toFinite _) ⟨∅, Set.mem_univ _⟩
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.2 (by rw [← hsub hl]; exact hl))

theorem ruleAt_eq_one_iff (t : ℝ) : TM.ruleAt t = {1} ↔ 1 / 10 ≤ t ∧ t < 1 / 2 := by
  have h0 : (0 : Fin 2) ∈ TM.ruleAt t ↔ t < 1 / 10 := by simp [Trial.ruleAt, post_zero]
  have h1 : (1 : Fin 2) ∈ TM.ruleAt t ↔ t < 1 / 2 := by simp [Trial.ruleAt, post_one]
  constructor
  · intro h
    have a0 : (0 : Fin 2) ∉ TM.ruleAt t := by rw [h]; decide
    have a1 : (1 : Fin 2) ∈ TM.ruleAt t := by rw [h]; decide
    exact ⟨not_lt.1 (fun h' => a0 (h0.2 h')), h1.1 a1⟩
  · rintro ⟨ha, hb⟩
    ext e
    fin_cases e
    · simp only [Fin.zero_eta, Fin.isValue, mem_singleton]
      constructor
      · intro h; exact absurd (h0.1 h) (not_lt.2 ha)
      · intro h; exact absurd h (by decide)
    · simp only [Fin.mk_one, Fin.isValue, mem_singleton, iff_true]
      exact h1.2 hb

theorem ruleAt_justified_iff (t : ℝ) : CM.Justified (TM.law (TM.ruleAt t)) ↔ 1 / 10 ≤ t ∧ t < 1 / 2 := by
  rw [justified_iff, ruleAt_eq_one_iff]

theorem half_beaten : TM.ruleAt (1 / 2) = ∅ ∧ TM.ruleAt (3 / 8) = {1} ∧
    CM.Superior (TM.law (TM.ruleAt (3 / 8))) (TM.law (TM.ruleAt (1 / 2))) := by
  have he : TM.ruleAt (1 / 2) = ∅ := by
    ext e; fin_cases e <;> simp [Trial.ruleAt, post_zero, post_one] <;> norm_num
  have h3 : TM.ruleAt (3 / 8) = {1} := (ruleAt_eq_one_iff _).2 (by norm_num)
  refine ⟨he, h3, ?_⟩
  rw [he, h3]
  exact one_superior (by decide)

theorem fifth_eq_three_eighths : TM.ruleAt (1 / 5) = TM.ruleAt (3 / 8) := by
  rw [(ruleAt_eq_one_iff _).2 (by norm_num), (ruleAt_eq_one_iff _).2 (by norm_num)]

theorem printed_range_fails :
    (1 / 2 : ℝ) ∈ Set.Icc (1 / 4) (1 / 2) ∧ ¬ CM.Justified (TM.law (TM.ruleAt (1 / 2))) ∧
      (1 / 5 : ℝ) ∉ Set.Icc (1 / 4) (1 / 2) ∧ CM.Justified (TM.law (TM.ruleAt (1 / 5))) := by
  refine ⟨⟨by norm_num, le_rfl⟩, fun h => ?_, fun h => by norm_num at h, (ruleAt_justified_iff _).2 (by norm_num)⟩
  exact absurd ((ruleAt_justified_iff _).1 h).2 (lt_irrefl _)

noncomputable def q₂ : Fin 2 × Fin 3 → ℝ :=
  fun s => ![![1 / 10, 1 / 4, 11 / 2000], ![1 / 20, 1 / 20, 1089 / 2000]] s.1 s.2

theorem q₂_pos (s : Fin 2 × Fin 3) : 0 < q₂ s := by
  obtain ⟨k, e⟩ := s
  fin_cases k <;> fin_cases e <;> norm_num [q₂]

noncomputable abbrev CM₂ : Contract world :=
  con q₂ q₂_pos (aS := 2) (pen := 2) (vS := 0) (harm := 3) zero_le_two zero_le_two le_rfl (by norm_num)

noncomputable abbrev TM₂ : Trial CM₂ (Fin 3) := trial q₂ q₂_pos zero_le_two two_pos le_rfl (by norm_num)

theorem severe₂ : TM₂.wA ≤ TM₂.wV ∧ TM₂.wA - TM₂.pen < TM₂.wV - TM₂.harm := by
  simp [trial]; norm_num

theorem pG₂ : TM₂.pG 0 = 1 / 10 ∧ TM₂.pG 1 = 1 / 4 ∧ TM₂.pG 2 = 11 / 2000 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Trial.pG, trial, badM, linM, q₂, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]

theorem pI₂ : TM₂.pI 0 = 1 / 20 ∧ TM₂.pI 1 = 1 / 20 ∧ TM₂.pI 2 = 1089 / 2000 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Trial.pI, trial, badM, linM, q₂, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]

theorem prior₂ : TM₂.pG 0 + TM₂.pG 1 + TM₂.pG 2 < 1 / 2 := by
  rw [pG₂.1, pG₂.2.1, pG₂.2.2]; norm_num

theorem post₂ : TM₂.post 0 = 2 / 3 ∧ TM₂.post 1 = 5 / 6 := by
  rw [Trial.post, Trial.post, pG₂.1, pI₂.1, pG₂.2.1, pI₂.2.1]; norm_num

theorem net₂ (φ : ℝ → ℝ) (e : Fin 3) :
    TM₂.net φ e = (φ 0 - φ (-3)) * TM₂.pG e - 1 / 2 * (φ (-2) - φ (-4)) * (TM₂.pG e + TM₂.pI e) := by
  have h1 : TM₂.cost₁ φ = 1 / 2 * (φ (-2) - φ (-4)) := by
    simp [Trial.cost₁, trial, chanceM]; norm_num
  have h2 : TM₂.cost₁ φ + TM₂.cost₂ φ = φ 0 - φ (-3) := by
    simp [Trial.cost₂, Trial.cost₁, trial, chanceM]
  have h3 : TM₂.cost₂ φ = φ 0 - φ (-3) - 1 / 2 * (φ (-2) - φ (-4)) := by linarith
  rw [Trial.net, h3, h1]; ring

theorem net₂_id : TM₂.net id 0 = 3 / 20 ∧ TM₂.net id 1 = 9 / 20 ∧ TM₂.net id 2 = -1067 / 2000 := by
  simp only [net₂, id, pG₂, pI₂]; norm_num

theorem net₂_min : TM₂.net (fun x => min x (-3)) 0 = -3 / 40 ∧ TM₂.net (fun x => min x (-3)) 1 = -3 / 20 ∧
    TM₂.net (fun x => min x (-3)) 2 = -11 / 40 := by
  simp only [net₂, pG₂, pI₂]; norm_num [min_def]

theorem rules_eight (r : Finset (Fin 3)) :
    r = ∅ ∨ r = {0} ∨ r = {1} ∨ r = {2} ∨ r = {0, 1} ∨ r = {0, 2} ∨ r = {1, 2} ∨ r = univ := by
  revert r; decide

theorem weak_only_justified : CM₂.Justified (TM₂.law {0}) := by
  refine ⟨Set.mem_univ _, fun l _ hs => ?_⟩
  obtain ⟨hle, φ, hφ, hlt⟩ := (TM₂.superior_iff l {0}).1 hs
  have hid := hle id chooser_id
  have hmn := hle (fun x => min x (-3)) (chooser_min _)
  obtain ⟨i0, i1, i2⟩ := net₂_id
  obtain ⟨m0, m1, m2⟩ := net₂_min
  rcases rules_eight l with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Trial.gain, Fin.sum_univ_three, i0, i1, i2, m0, m1, m2] at hid hmn hlt ⊢
  all_goals (try norm_num at hid)
  all_goals linarith

theorem weak_only_not_threshold (t : ℝ) : TM₂.ruleAt t ≠ {0} := by
  intro h
  have h0 : (0 : Fin 3) ∈ TM₂.ruleAt t := by rw [h]; decide
  have h1 : (1 : Fin 3) ∉ TM₂.ruleAt t := by rw [h]; decide
  simp only [Trial.ruleAt, mem_filter, mem_univ, true_and] at h0 h1
  rw [post₂.1] at h0
  rw [post₂.2] at h1
  linarith

end Lex.ThresholdPolicies
