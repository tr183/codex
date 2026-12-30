import Lex.LifeRules

namespace Lex.LifeRulesModels

open Finset Filter Contract FiniteLots LifeRules

example : (∀ φ, Chooser φ → ∑ _i : Fin 1, (1 : ℝ) * φ 3 + ∑ _j : Fin 1, (1 : ℝ) * φ (2 - 2) ≤
      ∑ _i : Fin 1, (1 : ℝ) * φ (3 - 1) + ∑ _j : Fin 1, (1 : ℝ) * φ 2) ∧
    ∃ φ, Chooser φ ∧ ∑ _i : Fin 1, (1 : ℝ) * φ 3 + ∑ _j : Fin 1, (1 : ℝ) * φ (2 - 2) <
      ∑ _i : Fin 1, (1 : ℝ) * φ (3 - 1) + ∑ _j : Fin 1, (1 : ℝ) * φ 2 := by
  refine (trade_sup_iff (v := fun _ => 1) (a := fun _ => 3) (L := fun _ => 1) (w := fun _ => 1) (b := fun _ => 2)
    (H := fun _ => 2)).2 ⟨fun k => ?_, 2, ?_⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, lossBelow]
    rcases max_cases (k - ((3 : ℝ) - 1)) 0 with h | h <;> rcases max_cases (k - (3 : ℝ)) 0 with h1 | h1 <;>
      rcases max_cases (k - ((2 : ℝ) - 2)) 0 with h2 | h2 <;> rcases max_cases (k - (2 : ℝ)) 0 with h3 | h3 <;> linarith
  · simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, lossBelow]
    norm_num

example : (∀ φ, Chooser φ → ∑ _i : Fin 2, (1 : ℝ) * φ 0 + ∑ j : Fin 2, (1 : ℝ) * φ (0 - (![3, 1] : Fin 2 → ℝ) j) ≤
      ∑ _i : Fin 2, (1 : ℝ) * φ (0 - 2) + ∑ _j : Fin 2, (1 : ℝ) * φ 0) ∧
    ¬ ∀ φ, Chooser φ → ∑ _i : Fin 2, (1 : ℝ) * φ 0 + ∑ _j : Fin 3, (1 : ℝ) * φ (0 - 2) ≤
      ∑ i : Fin 2, (1 : ℝ) * φ (0 - (![5, 1] : Fin 2 → ℝ) i) + ∑ _j : Fin 3, (1 : ℝ) * φ 0 := by
  constructor
  · refine (one_level_iff (v := fun _ => 1) (L := fun _ => 2) (w := fun _ => 1) (H := ![3, 1]) (fun _ _ => by norm_num)
      (fun j _ => by fin_cases j <;> norm_num)).2 fun d hd => ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rcases max_cases ((2 : ℝ) - d) 0 with h | h <;> rcases max_cases ((3 : ℝ) - d) 0 with h1 | h1 <;>
      rcases max_cases ((1 : ℝ) - d) 0 with h2 | h2 <;> linarith
  · rw [one_level_iff (v := fun _ => 1) (L := ![5, 1]) (w := fun _ => 1) (H := fun _ => 2)
      (fun j _ => by fin_cases j <;> norm_num) (fun _ _ => by norm_num)]
    intro h
    have := h 2 (by norm_num)
    norm_num [Fin.sum_univ_two] at this

example : (∀ t : ℝ, 0 ≤ t → ∑ i ∈ ({2} : Finset (Fin 3)), (1 : ℝ) * min ((![20, 20, 30] : Fin 3 → ℝ) i) t ≤
      ∑ i ∈ ({0, 1} : Finset (Fin 3)), (1 : ℝ) * min ((![20, 20, 30] : Fin 3 → ℝ) i) t) ∧
    ((∀ φ, Chooser φ → ∑ _i ∈ ({0, 1} : Finset (Fin 3)), (1 : ℝ) * φ 0 +
        ∑ i ∈ ({2} : Finset (Fin 3)), (1 : ℝ) * φ (0 + (![20, 20, 30] : Fin 3 → ℝ) i) ≤
        ∑ i ∈ ({0, 1} : Finset (Fin 3)), (1 : ℝ) * φ (0 + (![20, 20, 30] : Fin 3 → ℝ) i) +
          ∑ _i ∈ ({2} : Finset (Fin 3)), (1 : ℝ) * φ 0) ∧
      ∃ φ, Chooser φ ∧ ∑ _i ∈ ({0, 1} : Finset (Fin 3)), (1 : ℝ) * φ 0 +
        ∑ i ∈ ({2} : Finset (Fin 3)), (1 : ℝ) * φ (0 + (![20, 20, 30] : Fin 3 → ℝ) i) <
        ∑ i ∈ ({0, 1} : Finset (Fin 3)), (1 : ℝ) * φ (0 + (![20, 20, 30] : Fin 3 → ℝ) i) +
          ∑ _i ∈ ({2} : Finset (Fin 3)), (1 : ℝ) * φ 0) := by
  have pos : ∀ i : Fin 3, (0 : ℝ) ≤ (![20, 20, 30] : Fin 3 → ℝ) i := fun i => by fin_cases i <;> norm_num
  have h1 : ∀ t : ℝ, 0 ≤ t → ∑ i ∈ ({2} : Finset (Fin 3)), (1 : ℝ) * min ((![20, 20, 30] : Fin 3 → ℝ) i) t ≤
      ∑ i ∈ ({0, 1} : Finset (Fin 3)), (1 : ℝ) * min ((![20, 20, 30] : Fin 3 → ℝ) i) t := fun t ht => by
    rw [Finset.sum_singleton, Finset.sum_pair (by decide)]
    change (1 : ℝ) * min 30 t ≤ 1 * min 20 t + 1 * min 20 t
    rcases min_cases (30 : ℝ) t with h | h <;> rcases min_cases (20 : ℝ) t with h' | h' <;> linarith
  refine ⟨h1, (killing_saves_iff (w := fun _ => 1) (x := ![20, 20, 30]) (z := 0) (fun i _ => pos i)
    (fun i _ => pos i)).2.2 ⟨h1, 30, by norm_num, ?_⟩⟩
  rw [Finset.sum_singleton, Finset.sum_pair (by decide)]
  change (1 : ℝ) * min 30 30 < 1 * min 20 30 + 1 * min 20 30
  norm_num

example : ∀ φ, Chooser φ → φ 2 + ∑ _i : Fin 4, (1 / 2 : ℝ) * φ (10 - 10) ≤ φ (2 - 2) + ∑ _i : Fin 4, (1 / 2 : ℝ) * φ 10 :=
  (status_attack_low_iff (I := (univ : Finset (Fin 4))) (π := fun _ => 1 / 2) (b := fun _ => 10) (H := fun _ => 10)
    (a := 2) (L := 2) (fun _ _ => by norm_num) (by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num)).2
    (by norm_num [Finset.sum_const])

example : ∀ φ, Chooser φ → φ (2 - 2) + ∑ _i : Fin 1, (1 / 4 : ℝ) * φ 10 ≤ φ 2 + ∑ _i : Fin 1, (1 / 4 : ℝ) * φ (10 - 6) :=
  (status_attack_narrow (I := (univ : Finset (Fin 1))) (π := fun _ => 1 / 4) (b := fun _ => 10) (H := fun _ => 6)
    (a := 2) (L := 2) (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) (by norm_num)).1

example : ∀ φ, Chooser φ → KillingRegime.bv 10 1 3 φ ≤ Unverifiable.glv 10 2 0 1 3 0 φ :=
  nongrave_permission (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def wWard (l : Bool) (s b : Fin 3) : ℝ :=
  if l then (if b = 1 then 1 else 0) else if b = 0 then 5 else if b = 1 then (if s = 0 then -2 else 1) else 0

example (compt : Fin 3 → Fin 3 → Prop) :
    ¬ (Worlds.Gen3.econS Bool Set.univ wWard).Superior false true ∧
      OrderOfDecision (Worlds.Gen3.econS Bool Set.univ wWard) id {true, false} compt 0 = {true} := by
  have hm : ∀ s : Fin 3, wWard false s 1 ≤ wWard true s 1 := fun s => by
    fin_cases s <;> simp +decide [wWard]
    norm_num
  have ha : ∀ s : Fin 3, (0 : ℝ) ≤ wWard true s 0 := fun s => by simp +decide [wWard]
  have ho : ∀ s b : Fin 3, b ≠ 1 → b ≠ 0 → wWard false s b = wWard true s b := fun s b h1 h0 => by
    simp [wWard, h1, h0]
  have hlow : ∃ s : Fin 3, wWard false s 1 < wWard true s 1 ∧ wWard false s 1 < 0 :=
    ⟨0, by simp +decide [wWard]; norm_num⟩
  refine ⟨ward_bar (C := Worlds.Gen3.econS Bool Set.univ wWard) (m := (1 : Fin 3)) (n := (0 : Fin 3)) hm ha ho hlow,
    ward_bar_alone (C := Worlds.Gen3.econS Bool Set.univ wWard) (m := (1 : Fin 3)) (n := (0 : Fin 3)) hm ha ho hlow
      (fun s b => ?_) (freedomTest_of_free _ fun _ _ => trivial)
      (rightsTest_of_same_holds _ fun _ _ _ _ _ => Iff.rfl) (Or.inl ⟨(0 : Fin 3), (1 : Fin 3), ?_⟩)⟩
  · change max (-(wWard true s b)) 0 ≤ max (-(wWard false s b)) 0
    have : 0 ≤ wWard true s b := by unfold wWard; simp only [ite_true]; split_ifs <;> norm_num
    rw [max_eq_right (by linarith)]
    exact le_max_right _ _
  · change max (-(wWard true 0 1)) 0 < max (-(wWard false 0 1)) 0
    simp +decide [wWard]

noncomputable def goodsT (l : Bool) (b : Fin 4) : ℝ := if l then ![7/8, 1/4, 1/4, 1] b else ![1, 1/2, 1/2, 1] b

noncomputable def suffT (l : Bool) (b : Fin 4) : ℝ := if l then ![3/4, 0, 0, 0] b else ![0, 1/2, 1/2, 0] b

theorem goodsT_nonneg (l : Bool) (b : Fin 4) : 0 ≤ goodsT l b := by
  cases l <;> fin_cases b <;> norm_num [goodsT]

theorem goodsT_le (l : Bool) (b : Fin 4) : goodsT l b ≤ 1 := by
  cases l <;> fin_cases b <;> norm_num [goodsT]

theorem suffT_nonneg (l : Bool) (b : Fin 4) : 0 ≤ suffT l b := by
  cases l <;> fin_cases b <;> norm_num [suffT]

noncomputable abbrev CT : Contract Worlds.Animal3.world :=
  Worlds.Animal3.sl Bool (1/2) (by norm_num) (by norm_num) goodsT goodsT_nonneg goodsT_le suffT suffT_nonneg

theorem CT_welfare (l : Bool) (s : Fin 3) (b : Fin 4) : CT.welfare l s b = goodsT l b - suffT l b :=
  Worlds.Animal3.sl_welfare l s b

theorem torture_ban_dropped (compt : Fin 3 → Fin 4 → Prop) :
    (∀ s b, CT.suffering false s b < CT.suffering true (0 : Fin 3) (0 : Fin 4)) ∧ CT.Justified false ∧
      CT.Justified true ∧ false ∉ OrderOfDecision CT id {false, true} compt (1/8) ∧
      false ∈ OrderOfDecision CT id {false, true} compt 0 := by
  have hg : ∀ s b, CT.suffering false s b < CT.suffering true (0 : Fin 3) (0 : Fin 4) := fun s b => by
    change suffT false b < suffT true 0
    fin_cases b <;> norm_num [suffT]
  have hf : ∀ l, FreedomTest CT compt l := fun l => freedomTest_of_free _ fun _ _ => trivial
  have hR : ∀ l, RightsTest CT l := fun l => rightsTest_of_same_holds _ fun _ _ _ _ _ => Iff.rfl
  have key := fun t => torture_ban_kept_iff (t := t) hg (hf false) (hf true) (iff_of_true (hR _) (hR _))
  refine ⟨hg, ?_, ?_, fun h => (key _).1 h ⟨?_, fun s b => ?_, fun h' => ?_⟩, (key _).2 fun h => h.2.2 fun s b => ?_⟩
  · refine Worlds.Animal3.sl_justified fun l' hl' => ⟨id, chooser_id, ?_⟩
    have : l' = true := by cases l' <;> simp_all
    subst this
    norm_num [Worlds.Animal3.val, goodsT, suffT]
  · refine Worlds.Animal3.sl_justified fun l' hl' => ⟨_, chooser_min (1/8), ?_⟩
    have : l' = false := by cases l' <;> simp_all
    subst this
    norm_num [Worlds.Animal3.val, goodsT, suffT]
  · rw [Set.pair_comm]
    refine OrdinalSuffering.suff_pass_not fun hS => ?_
    obtain ⟨T, hT⟩ := (hS.1.apply id chooser_id).exists
    unfold valueP at hT
    rw [Worlds.Animal3.upto_all] at hT
    change ∑ _s : Fin 3, ∑ b : Fin 4, (1 : ℝ) * Worlds.Animal3.chanceM (1/2) b * -(suffT true b) ≤
      ∑ _s : Fin 3, ∑ b : Fin 4, (1 : ℝ) * Worlds.Animal3.chanceM (1/2) b * -(suffT false b) at hT
    simp only [Fin.sum_univ_four, Fin.sum_univ_three] at hT
    norm_num [Worlds.Animal3.chanceM, suffT] at hT
  · rw [CT_welfare]
    fin_cases b <;> norm_num [goodsT, suffT]
  · have := h' (0 : Fin 3) (1 : Fin 4)
    rw [CT_welfare] at this
    norm_num [goodsT, suffT] at this
  · rw [CT_welfare]
    fin_cases b <;> norm_num [goodsT, suffT]

def wTort (l : Bool) (_ b : Fin 3) : ℝ := if l then (if b = 0 then -2 else 0) else if b = 0 then 0 else -1

example (compt : Fin 3 → Fin 3 → Prop) (t : ℝ) :
    false ∈ OrderOfDecision (Worlds.Gen3.econS Bool Set.univ wTort) id {false, true} compt t :=
  torture_ban_kept (C := Worlds.Gen3.econS Bool Set.univ wTort) (s₀ := (0 : Fin 3)) (s₁ := (0 : Fin 3))
    (b₀ := (0 : Fin 3)) (b₁ := (0 : Fin 3))
    (fun s b => by
      change max (-(wTort false s b)) 0 < max (-(wTort true 0 0)) 0
      fin_cases b <;> norm_num [wTort])
    (fun s b => by
      change wTort true 0 0 ≤ wTort false s b
      fin_cases b <;> norm_num [wTort])
    (freedomTest_of_free _ fun _ _ => trivial) (freedomTest_of_free _ fun _ _ => trivial)
    (iff_of_true (rightsTest_of_same_holds _ fun _ _ _ _ _ => Iff.rfl)
      (rightsTest_of_same_holds _ fun _ _ _ _ _ => Iff.rfl))

example : ∀ φ, Chooser φ → ∀ᶠ T in atTop,
    ∑ k : Fin 2, (1 : ℝ) * lotValue φ (fun _ => 1) (fun n => 1 - (9/10) ^ (n + 1)) ((![0, 5] : Fin 2 → ℝ) k) (1/2) 1 3 T ≤
      ∑ k : Fin 2, (1 : ℝ) * VeilChoices.annValue φ (fun _ => 1) ((![0, 5] : Fin 2 → ℝ) k) T :=
  (entrenching_lot (K := (univ : Finset (Fin 2))) (v := fun _ => 1) (β := ![0, 5]) (c := fun _ => 1) (p := 1/5)
    (fun _ _ => by norm_num) ⟨0, Finset.mem_univ _, by norm_num⟩ (fun _ => by norm_num) (by
      have : Catastrophe.mass (fun _ => 1) = fun T : ℕ => (T : ℝ) + 1 := by
        funext T; simp [Catastrophe.mass]
      rw [this]
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun n => sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))) (fun n => sub_le_self _ (by positivity))
    (fun n => by norm_num) (by norm_num) (by norm_num)).1

noncomputable def wConf (l : Fin 3) (_ b : Fin 3) : ℝ := (![![1, 2, 0], ![2, -1, 0], ![3/2, 1/2, 0]] : Fin 3 → Fin 3 → ℝ) l b

example (compt : Fin 3 → Fin 3 → Prop) :
    (0 : Fin 3) ∈ OrderOfDecision (Worlds.Gen3.econS (Fin 3) Set.univ wConf) id Set.univ compt 0 := by
  have hval : ∀ T, 1 ≤ T → ∀ u : Fin 3 → Fin 3 → ℝ, valueP (Worlds.Gen3.econS (Fin 3) Set.univ wConf) T id u =
      ∑ s : Fin 3, ∑ b : Fin 3, u s b := fun T hT u => by
    unfold valueP
    rw [Worlds.Gen3.upto_univ hT]
    change ∑ s : Fin 3, ∑ b : Fin 3, (1 : ℝ) * 1 * u s b = _
    simp only [one_mul]
  refine (kept_of_totals (C := Worlds.Gen3.econS (Fin 3) Set.univ wConf) (A := id) (l₁ := (0 : Fin 3)) (Set.mem_univ _)
    (fun l _ hl => ?_) (fun l _ hl => ?_) (freedomTest_of_free _ fun _ _ => trivial)
    (fun l _ _ => rightsTest_of_same_holds _ fun _ _ _ _ _ => Iff.rfl) (fun l _ _ s b => ?_)).2
  · filter_upwards [eventually_ge_atTop 1] with T hT
    rw [hval T hT, hval T hT]
    change ∑ s : Fin 3, ∑ b : Fin 3, wConf l s b < ∑ s : Fin 3, ∑ b : Fin 3, wConf 0 s b
    fin_cases l
    · exact absurd rfl hl
    all_goals norm_num [Fin.sum_univ_three, wConf]
  · fin_cases l
    · exact absurd rfl hl
    · left
      filter_upwards [eventually_ge_atTop 1] with T hT
      rw [hval T hT, hval T hT]
      change ∑ s : Fin 3, ∑ b : Fin 3, -(max (-(wConf 1 s b)) 0) < ∑ s : Fin 3, ∑ b : Fin 3, -(max (-(wConf 0 s b)) 0)
      norm_num [Fin.sum_univ_three, wConf]
    · right
      funext s b
      change -(max (-(wConf 2 s b)) 0) = -(max (-(wConf 0 s b)) 0)
      fin_cases b <;> norm_num [wConf]
  · change (0 : ℝ) ≤ wConf 0 s b
    fin_cases b <;> norm_num [wConf]

end Lex.LifeRulesModels
