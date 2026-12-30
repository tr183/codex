import Lex.AmountDue

namespace Lex.DirectSuffering

open Finset Contract FiniteLots AmountDue

variable {W : World} {C : Contract W} {ι : Type*} [Fintype ι] {S : Set ℝ} {w : ι → ℝ} {x : ℝ → ι → ℝ} {i₀ : ι}
  {l v M t : ℝ} {law : ℝ → C.Law} {σ : ℝ → ι → ℝ} {compt : C.State → W.Being → Prop}

structure Sides (C : Contract W) (law : ℝ → C.Law) (S : Set ℝ) (w : ι → ℝ) (x : ℝ → ι → ℝ) (i₀ : ι) (l M : ℝ)
    (σ : ℝ → ι → ℝ) : Prop extends Menu C law S w x i₀ l where
  suf : ∀ v ∈ S, ∀ v' ∈ S, OnLots C (negS C (law v)) (negS C (law v')) univ w (fun i => -σ v i) (fun i => -σ v' i)
  free : ∀ v ∈ S, ∀ b z, C.free (law v) b z
  rights : ∀ v ∈ S, ∀ v' ∈ S, RightsTest C (law v) → RightsTest C (law v')
  floor : ∀ v ∈ S, ∀ t, Floor C t (law v) ↔ t ≤ M ∧ ∀ i, t ≤ x v i

variable (R : Sides C law S w x i₀ l M σ)
include R

theorem floor_up (hv : v ∈ S) (h : v ≤ l) (hf : Floor C t (law v)) : Floor C t (law l) := by
  rcases eq_or_lt_of_le h with e | e
  · rwa [← e]
  obtain ⟨h1, h2⟩ := (R.floor v hv t).1 hf
  refine (R.floor l R.mem t).2 ⟨h1, fun i => ?_⟩
  have h0 := (h2 i₀).trans (R.harmed v hv l R.mem e).le
  rcases eq_or_ne i i₀ with rfl | hne
  · exact h0
  · rcases eq_or_lt_of_le (R.others v hv l R.mem e i hne) with e' | e'
    · rw [e']; exact h2 i
    · exact h0.trans (R.level v hv l R.mem e le_rfl i hne e')

theorem not_sup_of_least (hv : v ∈ S) {v' : ℝ} (hv' : v' ∈ S) (h : ∀ i, σ v i ≤ σ v' i) : ¬ SuperiorP C (negS C (law v')) (negS C (law v)) := by
  rw [superiorP_iff (R.suf v' hv' v hv)]
  rintro ⟨-, φ, hφ, hlt⟩
  exact absurd hlt (not_lt.2 (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hφ.1 (neg_le_neg (h i))) (R.pos i).le))

theorem kept_of_least (h : ∀ v ∈ S, v < l → ∀ i, σ l i ≤ σ v i) : law l ∈ OrderOfDecision C id (left C law S) compt t := by
  refine ⟨due_justified R.toMenu, ?_⟩
  rintro a ha ⟨-, P, hP, h1, h2⟩
  obtain ⟨v, hv, rfl⟩ := ha.2.1
  have hvl := ((justified_iff R.toMenu hv).1 ha).1
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · refine h2 fun a' ha' hs => absurd hs ?_
    obtain ⟨v', hv', rfl⟩ := ha'.2.1
    rcases eq_or_lt_of_le ((justified_iff R.toMenu hv').1 ha').1 with e | e
    · exact not_sup_of_least R R.mem hv' fun i => by rw [e]
    · exact not_sup_of_least R R.mem hv' (h v' hv' e)
  · exact h2 (freedomTest_of_free C (R.free l R.mem))
  · exact h2 (R.rights v hv l R.mem h1)
  · exact h2 (floor_up R hv hvl h1)

theorem kept_without_want {a : ι → ℝ} {y : ℝ → ι → ℝ} {d : ι → ℝ} (hσ : ∀ v ∈ S, ∀ i, σ v i = a i + max (d i - y v i) 0) (hd : ∀ i, d i ≤ y l i) :
    law l ∈ OrderOfDecision C id (left C law S) compt t := by
  refine kept_of_least R fun v hv _ i => ?_
  rw [hσ l R.mem, hσ v hv, max_eq_right (by linarith [hd i])]
  linarith [le_max_right (d i - y v i) 0]

theorem dropped (hv : v ∈ S) (hlt : v < l) (hj : C.JustifiedWithin (law '' S) (law v)) (least : ∀ v' ∈ S, ∀ i, σ v i ≤ σ v' i) (less : ∃ i, σ v i < σ l i)
    (hf : Floor C t (law l) → Floor C t (law v)) : law l ∉ OrderOfDecision C id (left C law S) compt t := by
  have sv : SufferingTest C id (left C law S) (law v) := fun a ha hs => by
    obtain ⟨v', hv', rfl⟩ := ha.2.1
    exact absurd hs (not_sup_of_least R hv hv' (least v' hv'))
  have sl : ¬ SufferingTest C id (left C law S) (law l) := fun h => by
    obtain ⟨j, hj'⟩ := less
    have hs : SuperiorP C (negS C (law v)) (negS C (law l)) := (superiorP_iff (R.suf v hv l R.mem)).2
      (sup_of_le (fun i _ => (R.pos i).le) (fun i _ => neg_le_neg (least l R.mem i)) (mem_univ j) (R.pos j) (neg_lt_neg hj'))
    have hw : PrefersP C (C.welfare (law l)) (C.welfare (law v)) := h _ hj hs
    exact absurd ((prefersP_iff (R.gives l R.mem v hv)).1 hw).mean (not_le.2 (((justified_iff R.toMenu hv).1 hj).2 l R.mem hlt le_rfl))
  rintro ⟨-, hn⟩
  refine hn _ hj ⟨fun P hP h => ?_, _, (PairModels.mem_odTests C).2 (Or.inl rfl), sv, sl⟩
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact sv
  · exact freedomTest_of_free C (R.free v hv)
  · exact R.rights l R.mem v hv h
  · exact hf h

omit R

namespace Example

open Checks.TwoOffices (world)

noncomputable def goods (k : ℝ) (b : Fin 5) : ℝ := if b = 0 then 10 + k else if b = 1 then 10 - 3 / 2 * k else 3

noncomputable def pain (k : ℝ) (b : Fin 5) : ℝ := if b = 0 then 6 else if b = 1 then max (8 - (10 - 3 / 2 * k)) 0 else 0

theorem pain_nonneg (k : ℝ) (b : Fin 5) : 0 ≤ pain k b := by unfold pain; split_ifs; exacts [by norm_num, le_max_right _ _, le_rfl]

abbrev Am : Type := Set.Icc (0 : ℝ) 2

theorem goods_nonneg (k : Am) (b : Fin 5) : 0 ≤ goods k b := by
  have h1 := k.2.1; have h2 := k.2.2
  unfold goods; split_ifs <;> linarith

noncomputable abbrev cD : Contract world :=
  Assemble.assemble Am Set.univ
    { State := Fin 3, states := Finset.univ, bad := GroupLift.Example.badE
      some_bad := fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩
      some_good := fun s => ⟨if s = 0 then 1 else 0, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [Checks.TwoOffices.kindT] at hb }
    { welfare := fun k _ b => goods k b - pain k b
      suffering := fun k _ b => pain k b
      share := fun k _ b => goods k b
      good := fun _ g _ => g
      env := fun k _ _ _ => ∑ c : Fin 5, goods k c
      use := fun k _ _ _ => ∑ c : Fin 5, goods k c
      regen := fun _ g => 2 * g
      suffering_nonneg := fun k _ b => pain_nonneg k b
      suffering_sentient := fun _ _ _ h => absurd trivial h
      consents := fun _ _ _ => False
      welfare_eq := fun _ _ _ => rfl
      good_mono_share := fun _ _ _ _ h => h
      use_nonneg := fun k _ _ _ => sum_nonneg fun b _ => goods_nonneg k b
      env_nonneg := fun k _ _ _ => sum_nonneg fun b _ => goods_nonneg k b
      env_step := fun _ _ _ _ => by ring
      regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
      share_nonneg := fun k _ b => goods_nonneg k b
      budget := fun k _ _ _ g _ => sum_le_sum_of_subset_of_nonneg (subset_univ g) fun b _ _ => goods_nonneg k b }

noncomputable def lawOf (k : ℝ) : cD.Law := (Set.projIcc (0 : ℝ) 2 (by norm_num) k : Am)

theorem lawOf_val {k : ℝ} (h : k ∈ Set.Icc (0 : ℝ) 2) : ((lawOf k : Am) : ℝ) = k := by
  unfold lawOf; rw [Set.projIcc_of_mem _ h]

theorem value (T : ℕ) (φ : ℝ → ℝ) (u : Fin 3 → Fin 5 → ℝ) : valueP cD T φ u = ∑ s : Fin 3, ∑ b : Fin 5, φ (u s b) := by
  unfold Contract.valueP
  rw [Checks.TwoOffices.upto_eq T]
  exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by
    show (1 : ℝ) * 1 * φ _ = _
    rw [one_mul, one_mul]

theorem lots {u u' : Fin 3 → Fin 5 → ℝ} {y y' : Fin 2 → ℝ} (h0 : ∀ s, u s 0 = y 0) (h1 : ∀ s, u s 1 = y 1) (h0' : ∀ s, u' s 0 = y' 0)
    (h1' : ∀ s, u' s 1 = y' 1) (ho : ∀ s b, b ≠ 0 → b ≠ 1 → u s b = u' s b) : OnLots cD u u' univ ![3, 3] y y' := by
  refine ⟨fun _ => 1, fun _ φ => ∑ s : Fin 3, (φ (u' s 2) + φ (u' s 3) + φ (u' s 4)), Filter.Eventually.of_forall fun T =>
    ⟨one_pos, fun φ => ⟨?_, ?_⟩⟩⟩
  · rw [value]
    simp only [Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_two, h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ho 0 2 (by decide) (by decide), ho 0 3 (by decide) (by decide), ho 0 4 (by decide) (by decide),
      ho 1 2 (by decide) (by decide), ho 1 3 (by decide) (by decide), ho 1 4 (by decide) (by decide),
      ho 2 2 (by decide) (by decide), ho 2 3 (by decide) (by decide), ho 2 4 (by decide) (by decide)]
    ring
  · rw [value]
    simp only [Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_two, h0', h1', Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

noncomputable def X (k : ℝ) : Fin 2 → ℝ := ![4 + k, 10 - 3 / 2 * k - max (8 - (10 - 3 / 2 * k)) 0]
noncomputable def sufs (k : ℝ) : Fin 2 → ℝ := ![6, max (8 - (10 - 3 / 2 * k)) 0]

theorem amounts : Amounts (Set.Icc 0 2) ![3, 3] X 0 2 := by
  have h1 : ∀ i : Fin 2, i ≠ 0 → i = 1 := by decide
  have m : ∀ a b : ℝ, a ≤ b → max (8 - (10 - 3 / 2 * a)) 0 ≤ max (8 - (10 - 3 / 2 * b)) 0 := fun a b h => max_le_max_right _ (by linarith)
  refine ⟨fun i => by fin_cases i <;> norm_num, by norm_num, fun v _ v' _ h => ?_, fun v _ v' _ h i hi => ?_, fun v _ v' _ h h' i hi _ => ?_, fun v hv h => ?_, fun v hv h => ?_⟩
  · show 4 + v < 4 + v'; linarith
  · rw [h1 i hi]
    show 10 - 3 / 2 * v' - _ ≤ 10 - 3 / 2 * v - _
    linarith [m v v' h.le]
  · rw [h1 i hi]
    show 4 + v' ≤ 10 - 3 / 2 * v' - max (8 - (10 - 3 / 2 * v')) 0
    have : max (8 - (10 - 3 / 2 * v')) 0 ≤ 6 - 5 / 2 * v' := max_le (by linarith) (by linarith)
    linarith
  · exact absurd h (not_lt.2 hv.2)
  · exact absurd h (not_lt.2 hv.2)

theorem sides : Sides cD lawOf (Set.Icc 0 2) ![3, 3] X 0 2 3 sufs := by
  have w0 : ∀ k ∈ Set.Icc (0 : ℝ) 2, ∀ s, cD.welfare (lawOf k) s (0 : Fin 5) = X k 0 := fun k hk s => by
    show goods (lawOf k : Am) 0 - pain (lawOf k : Am) 0 = 4 + k
    rw [lawOf_val hk]; simp only [goods, pain, ite_true]; ring
  have w1 : ∀ k ∈ Set.Icc (0 : ℝ) 2, ∀ s, cD.welfare (lawOf k) s (1 : Fin 5) = X k 1 := fun k hk s => by
    show goods (lawOf k : Am) 1 - pain (lawOf k : Am) 1 = _
    rw [lawOf_val hk]; simp [goods, pain, X]
  have w2 : ∀ k s (b : Fin 5), b ≠ 0 → b ≠ 1 → cD.welfare (lawOf k) s b = 3 := fun k s b h h' => by
    show goods (lawOf k : Am) b - pain (lawOf k : Am) b = 3
    simp [goods, pain, h, h']
  have s0 : ∀ k s, negS cD (lawOf k) s (0 : Fin 5) = -sufs k 0 := fun k s => by
    show -pain (lawOf k : Am) 0 = -6
    simp [pain]
  have s1 : ∀ k ∈ Set.Icc (0 : ℝ) 2, ∀ s, negS cD (lawOf k) s (1 : Fin 5) = -sufs k 1 := fun k hk s => by
    show -pain (lawOf k : Am) 1 = _
    rw [lawOf_val hk]; simp [pain, sufs]
  have s2 : ∀ k s (b : Fin 5), b ≠ 0 → b ≠ 1 → negS cD (lawOf k) s b = 0 := fun k s b h h' => by
    show -pain (lawOf k : Am) b = 0
    simp [pain, h, h']
  refine { amounts with
    feasible := fun _ _ => Set.mem_univ _
    gives := fun v hv v' hv' => lots (w0 v hv) (w1 v hv) (w0 v' hv') (w1 v' hv') fun s b h h' => by rw [w2 v s b h h', w2 v' s b h h']
    suf := fun v hv v' hv' => lots (s0 v) (s1 v hv) (s0 v') (s1 v' hv') fun s b h h' => by rw [s2 v s b h h', s2 v' s b h h']
    free := fun _ _ _ _ => trivial
    rights := fun _ _ v' _ _ => rightsTest_of_same_holds _ fun _ _ _ _ _ => Iff.rfl
    floor := fun v hv t => ⟨fun h => ⟨?_, fun i => ?_⟩, ?_⟩ }
  · have := h (0 : Fin 3) (2 : Fin 5); rwa [w2 v _ 2 (by decide) (by decide)] at this
  · fin_cases i
    · have := h (0 : Fin 3) (0 : Fin 5); rwa [w0 v hv] at this
    · have := h (0 : Fin 3) (1 : Fin 5); rwa [w1 v hv] at this
  · rintro ⟨h3, h4⟩ s b
    change Fin 5 at b
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [w0 v hv]; exact h4 0
    rcases eq_or_ne b 1 with rfl | hb1
    · rw [w1 v hv]; exact h4 1
    · rw [w2 v s b hb0 hb1]; exact h3

theorem due_not_kept {compt : Fin 3 → Fin 5 → Prop} (t : ℝ) : cD.JustifiedWithin (lawOf '' Set.Icc 0 2) (lawOf 2) ∧ X 2 = ![6, 6] ∧
    lawOf 2 ∉ OrderOfDecision cD id (left cD lawOf (Set.Icc 0 2)) compt t := by
  have hv : (4 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by norm_num
  have m : ∀ a b : ℝ, a ≤ b → max (8 - (10 - 3 / 2 * a)) 0 ≤ max (8 - (10 - 3 / 2 * b)) 0 := fun a b h => max_le_max_right _ (by linarith)
  refine ⟨due_justified sides.toMenu, by unfold X; norm_num, dropped sides hv (by norm_num) ((justified_iff sides.toMenu hv).2 ⟨by norm_num, fun v' _ h _ => ?_⟩)
    (fun v' _ i => ?_) ⟨1, by show max _ _ < max _ _; norm_num⟩ fun h => ?_⟩
  · simp only [Fin.sum_univ_two, X, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [m _ _ h.le]
  · fin_cases i
    · exact le_rfl
    · show max (8 - (10 - 3 / 2 * (4 / 3 : ℝ))) 0 ≤ max _ 0
      norm_num
  · have h3 := ((sides.floor 2 (by norm_num) t).1 h).1
    refine (sides.floor _ hv t).2 ⟨h3, fun i => h3.trans ?_⟩
    fin_cases i
    · show (3 : ℝ) ≤ 4 + 4 / 3; norm_num
    · show (3 : ℝ) ≤ 10 - 3 / 2 * (4 / 3) - max (8 - (10 - 3 / 2 * (4 / 3))) 0; norm_num

end Example

end Lex.DirectSuffering
