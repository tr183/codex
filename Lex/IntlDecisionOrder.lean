import Lex.Checks
import Lex.Sustainable
import Lex.OrdinalSuffering
import Lex.Step1VeiledVerdicts

namespace Lex.IntlDecisionOrder

open Contract MinCascade

section Regressive

open Checks.TwoOffices

variable {H c : ℝ}

theorem suff_FF_le (hH : 0 ≤ H) (s : S) (b : B) : sufferingT H c true (false, false) s b ≤ H := by
  rcases s with ⟨_ | _, _ | _⟩ <;> fin_cases b <;>
    simp [sufferingT, payT, harmed0, harmed1, hH]

theorem suff_TT_worst : sufferingT H c true (true, true) (true, true) 2 = H + c := by
  simp [sufferingT, payT, harmed0, harmed1]

theorem welfare_both_bad_le (hc : 0 ≤ c) (l : S) : shareT 2 + 1 - sufferingT H c true l (true, true) 2 ≤ 1 - H := by
  rcases l with ⟨_ | _, _ | _⟩ <;> simp [sufferingT, shareT, payT, harmed0, harmed1] <;> linarith

theorem valueP_cm (hH : 0 ≤ H) (hc : 0 ≤ c) (T : ℕ) (φ : ℝ → ℝ) (w : S → B → ℝ) :
    valueP (cm H c hH hc true) T φ w = ∑ s : S, ∑ b : B, φ (w s b) := by
  unfold valueP
  rw [upto_eq]
  simp

theorem total_FF : ∑ s : S, ∑ b : B, sufferingT H c true (false, false) s b = 4 * H := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_five, sufferingT, payT, harmed0, harmed1]
  ring

theorem total_TT : ∑ s : S, ∑ b : B, sufferingT H c true (true, true) s b = 2 * H + 8 * c := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_five, sufferingT, payT, harmed0, harmed1]
  ring

theorem util_prefers_TT (hH : 0 ≤ H) (hc : 0 ≤ c) (h : 4 * c < H) (T : ℕ) :
    valueP (cm H c hH hc true) T id (negS (cm H c hH hc true) (false, false)) <
      valueP (cm H c hH hc true) T id (negS (cm H c hH hc true) (true, true)) := by
  rw [valueP_cm hH hc, valueP_cm hH hc]
  have e : ∀ l : S, ∑ s : S, ∑ b : B, id (negS (cm H c hH hc true) l s b) =
      - ∑ s : S, ∑ b : B, sufferingT H c true l s b := by
    intro l
    simp only [id, negS, Finset.sum_neg_distrib]
  rw [e, e, total_FF, total_TT]
  linarith

theorem min_prefers_FF (hH : 0 ≤ H) (hc : 0 ≤ c) (hc0 : 0 < c) (T : ℕ) :
    valueP (cm H c hH hc true) T (fun x => min x (-H)) (negS (cm H c hH hc true) (true, true)) <
      valueP (cm H c hH hc true) T (fun x => min x (-H)) (negS (cm H c hH hc true) (false, false)) := by
  rw [valueP_cm hH hc, valueP_cm hH hc]
  have hFF : ∀ s b, min (negS (cm H c hH hc true) (false, false) s b) (-H) = -H := fun s b =>
    min_eq_right (by show -H ≤ -sufferingT H c true (false, false) s b; linarith [suff_FF_le hH (c := c) s b])
  simp only [hFF]
  apply Finset.sum_lt_sum
  · intro s _
    exact Finset.sum_le_sum fun b _ => min_le_right _ _
  · refine ⟨(true, true), Finset.mem_univ _,
      Finset.sum_lt_sum (fun b _ => min_le_right _ _) ⟨2, Finset.mem_univ _, ?_⟩⟩
    have : negS (cm H c hH hc true) (true, true) (true, true) 2 = -(H + c) := by
      show -sufferingT H c true (true, true) (true, true) 2 = -(H + c)
      rw [suff_TT_worst]
    rw [this]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

theorem not_sup_FF (hH : 0 ≤ H) (hc : 0 ≤ c) (h : 4 * c < H) :
    ¬ SuperiorP (cm H c hH hc true) (negS (cm H c hH hc true) (false, false))
      (negS (cm H c hH hc true) (true, true)) := by
  rintro ⟨hp, -⟩
  obtain ⟨T, hT⟩ := hp.exists
  exact absurd (hT id chooser_id) (not_le.2 (util_prefers_TT hH hc h T))

theorem not_sup_TT (hH : 0 ≤ H) (hc : 0 ≤ c) (hc0 : 0 < c) :
    ¬ SuperiorP (cm H c hH hc true) (negS (cm H c hH hc true) (true, true))
      (negS (cm H c hH hc true) (false, false)) := by
  rintro ⟨hp, -⟩
  obtain ⟨T, hT⟩ := hp.exists
  exact absurd (hT _ (chooser_min (-H))) (not_le.2 (min_prefers_FF hH hc hc0 T))

theorem regressive_suff_TT (hH : 0 ≤ H) (hc : 0 ≤ c) (h : 4 * c < H) :
    SufferingTest (cm H c hH hc true) id {(false, false), (true, true)} (true, true) := by
  rw [Set.pair_comm]
  exact OrdinalSuffering.suff_pass_not (not_sup_FF hH hc h)

theorem regressive_suff_FF (hH : 0 ≤ H) (hc : 0 ≤ c) (hc0 : 0 < c) :
    SufferingTest (cm H c hH hc true) id {(false, false), (true, true)} (false, false) :=
  OrdinalSuffering.suff_pass_not (not_sup_TT hH hc hc0)

theorem regressive_floor_FF (hH : 0 ≤ H) (hc : 0 ≤ c) : Floor (cm H c hH hc true) (1 - H) (false, false) :=
  fun s b => welfare_unchecked_ge (c := c) (r := true) hH s b

theorem regressive_floor_TT (hH : 0 ≤ H) (hc : 0 ≤ c) (hc0 : 0 < c) :
    ¬ Floor (cm H c hH hc true) (1 - H) (true, true) := by
  intro hf
  have h := hf (true, true) 2
  change 1 - H ≤ shareT 2 + 1 - sufferingT H c true (true, true) (true, true) 2 at h
  rw [suff_TT_worst] at h
  simp [shareT] at h
  linarith

theorem regressive_sustainable (hH : 0 ≤ H) (hc : 0 ≤ c) :
    Sustainable.SustainableLevel (cm H c hH hc true) (1 - H) := by
  refine ⟨⟨(false, false), Set.mem_univ _, regressive_floor_FF hH hc⟩, fun l _ t' hf => ?_⟩
  have h := hf (true, true) 2
  change t' ≤ shareT 2 + 1 - sufferingT H c true l (true, true) 2 at h
  exact h.trans (welfare_both_bad_le hc l)

theorem regressive_od (hH : 0 ≤ H) (hc : 0 ≤ c)
    {compt : (cm H c hH hc true).State → world.Being → Prop}
    {lift : (cm H c hH hc true).Law → world.Being → world.Liberty → (cm H c hH hc true).Law} (hc0 : 0 < c) :
    OrderOfDecision (cm H c hH hc true) id {(false, false), (true, true)} compt lift (1 - H) = {(false, false)} := by
  refine PairModels.od_left ⟨fun P hP _ => ?_, Floor (cm H c hH hc true) (1 - H),
    (PairModels.mem_odTests _).2 (Or.inr (Or.inr (Or.inr rfl))), regressive_floor_FF hH hc,
    regressive_floor_TT hH hc hc0⟩
  rcases (PairModels.mem_odTests _).1 hP with rfl | rfl | rfl | rfl
  · exact regressive_suff_FF hH hc hc0
  · exact PairModels.freedom_free compt lift fun _ _ => trivial
  · exact PairModels.rights_all fun _ _ => trivial
  · exact regressive_floor_FF hH hc

theorem regressive_od_above (hH : 0 ≤ H) (hc : 0 ≤ c)
    {compt : (cm H c hH hc true).State → world.Being → Prop}
    {lift : (cm H c hH hc true).Law → world.Being → world.Liberty → (cm H c hH hc true).Law}
    (h : 4 * c < H) (hc0 : 0 < c) {t : ℝ} (ht : 1 - H < t) :
    OrderOfDecision (cm H c hH hc true) id {(false, false), (true, true)} compt lift t =
      {(false, false), (true, true)} := by
  have nf : ∀ l, ¬ Floor (cm H c hH hc true) t l := fun l hf =>
    absurd ((regressive_sustainable hH hc).2 l (Set.mem_univ _) t hf) (not_le.2 ht)
  refine PairModels.od_tie fun P hP => ?_
  rcases (PairModels.mem_odTests _).1 hP with rfl | rfl | rfl | rfl
  · exact iff_of_true (regressive_suff_FF hH hc hc0) (regressive_suff_TT hH hc h)
  · exact iff_of_true (PairModels.freedom_free compt lift fun _ _ => trivial)
      (PairModels.freedom_free compt lift fun _ _ => trivial)
  · exact iff_of_true (PairModels.rights_all fun _ _ => trivial) (PairModels.rights_all fun _ _ => trivial)
  · exact iff_of_false (nf _) (nf _)

theorem regressive_verdict (hH : 0 ≤ H) (hc : 0 ≤ c)
    {compt : (cm H c hH hc true).State → world.Being → Prop}
    {lift : (cm H c hH hc true).Law → world.Being → world.Liberty → (cm H c hH hc true).Law}
    (h : 4 * c < H) (hc0 : 0 < c) :
    (cm H c hH hc true).Justified (true, true) ∧ (cm H c hH hc true).Justified (false, false) ∧
      Sustainable.SustainableLevel (cm H c hH hc true) (1 - H) ∧
      OrderOfDecision (cm H c hH hc true) id {(false, false), (true, true)} compt lift (1 - H) = {(false, false)} :=
  ⟨(regressive_both_justified h hc0).1, (regressive_both_justified h hc0).2, regressive_sustainable hH hc,
    regressive_od hH hc hc0⟩

end Regressive

section Pair

theorem dom_irrefl' {α : Type*} (Ps : List (α → Prop)) (a : α) : ¬ Dom Ps a a :=
  fun ⟨_, _, _, h1, h2⟩ => h2 h1

variable {W : World} {C : Contract W} {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}
  {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ}

theorem od_pair_cases (a b : C.Law) :
    (Dom (odTests C A {a, b} compt lift t) b a → OrderOfDecision C A {a, b} compt lift t = {a}) ∧
      (Dom (odTests C A {a, b} compt lift t) a b → OrderOfDecision C A {a, b} compt lift t = {b}) ∧
      (¬ Dom (odTests C A {a, b} compt lift t) a b → ¬ Dom (odTests C A {a, b} compt lift t) b a →
        OrderOfDecision C A {a, b} compt lift t = {a, b}) := by
  refine ⟨PairModels.od_left, fun hd => ?_, fun h1 h2 => ?_⟩
  · have hS : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
    rw [hS] at hd ⊢
    exact PairModels.od_left hd
  · ext l
    simp only [OrderOfDecision, undom, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.1
    · intro hl
      refine ⟨hl, fun m hm hd => ?_⟩
      rcases hl with rfl | hl <;> rcases hm with rfl | hm
      · exact dom_irrefl' _ _ hd
      · rw [Set.mem_singleton_iff.1 hm] at hd; exact h1 hd
      · rw [Set.mem_singleton_iff.1 hl] at hd; exact h2 hd
      · rw [Set.mem_singleton_iff.1 hl, Set.mem_singleton_iff.1 hm] at hd; exact dom_irrefl' _ _ hd

theorem od_pair_both_iff (a b : C.Law) (hab : a ≠ b) :
    OrderOfDecision C A {a, b} compt lift t = {a, b} ↔
      ¬ Dom (odTests C A {a, b} compt lift t) a b ∧ ¬ Dom (odTests C A {a, b} compt lift t) b a := by
  obtain ⟨h1, h2, h3⟩ := od_pair_cases (C := C) (A := A) (compt := compt) (lift := lift) (t := t) a b
  refine ⟨fun h => ⟨fun hd => ?_, fun hd => ?_⟩, fun h => h3 h.1 h.2⟩
  · rw [h2 hd] at h
    have : a ∈ ({b} : Set C.Law) := by rw [h]; exact Or.inl rfl
    exact hab (Set.mem_singleton_iff.1 this)
  · rw [h1 hd] at h
    have : b ∈ ({a} : Set C.Law) := by rw [h]; exact Or.inr rfl
    exact hab (Set.mem_singleton_iff.1 this).symm

theorem rights_floor {a b : C.Law} (hs : SufferingTest C A {a, b} a ↔ SufferingTest C A {a, b} b)
    (hf : WeighedFreedomStrict C compt lift a ↔ WeighedFreedomStrict C compt lift b)
    (ha : RightsTest C a) (hb : ¬ RightsTest C b) :
    ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C A {a, b} compt lift t = {a}) ∧
      (Floor C t b → ¬ Floor C t a → OrderOfDecision C A {a, b} compt lift t = {a, b}) := by
  have rT : RightsTest C ∈ odTests C A {a, b} compt lift t :=
    (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inl rfl)))
  have flT : Floor C t ∈ odTests C A {a, b} compt lift t :=
    (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl)))
  refine ⟨fun hfl => PairModels.od_left ⟨fun P hP hPb => ?_, _, rT, ha, hb⟩,
    fun h1 h2 => PairModels.od_conflict rT flT ha hb h1 h2⟩
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact hs.2 hPb
  · exact hf.2 hPb
  · exact ha
  · rcases hfl with h | h
    · exact h
    · exact absurd hPb h

end Pair

section Weighing

variable {W : World} {C : Contract W} {compt : C.State → W.Being → Prop}
  {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ} {a b : C.Law}

theorem curb_neither_W (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hab : ¬ SuperiorP C (negS C a) (negS C b)) (hba : ¬ SuperiorP C (negS C b) (negS C a)) :
    (WeighedFreedomStrict C compt lift a →
      ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
      (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {b})) ∧
    (¬ WeighedFreedomStrict C compt lift a →
      ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b})) := by
  obtain ⟨sa, sb⟩ := OrdinalSuffering.suff_both_of_neither hab hba
  have fb := PairModels.freedom_free compt lift hfb
  have hS : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
  have flT : Floor C t ∈ odTests C id {a, b} compt lift t :=
    (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl)))
  have frT : WeighedFreedomStrict C compt lift ∈ odTests C id {a, b} compt lift t :=
    (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl))
  refine ⟨fun fa => ⟨fun hfl => PairModels.od_tie fun P hP => ?_, fun h1 h2 => PairModels.od_left
    ⟨fun P hP hPb => ?_, _, flT, h1, h2⟩, fun h1 h2 => ?_⟩, fun fa => ⟨fun hfl => ?_, fun h1 h2 =>
      PairModels.od_conflict flT frT h1 h2 fb fa⟩⟩
  · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact iff_of_true sa sb
    · exact iff_of_true fa fb
    · exact hR
    · exact hfl
  · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact sa
    · exact fa
    · exact hR.2 hPb
    · exact h1
  · have key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt lift t, P a → P b := by
      intro P hP hPa
      rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      · exact sb
      · exact fb
      · exact hR.1 hPa
      · exact absurd hPa h2
    rw [hS] at key ⊢
    exact PairModels.od_left ⟨key, Floor C t, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, h2⟩
  · have key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt lift t, P a → P b := by
      intro P hP hPa
      rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      · exact sb
      · exact absurd hPa fa
      · exact hR.1 hPa
      · rcases hfl with h | h
        · exact h
        · exact absurd hPa h
    rw [hS] at key ⊢
    exact PairModels.od_left ⟨key, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)), fb, fa⟩

theorem curb_protect_W (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hS : SuperiorP C (negS C a) (negS C b)) (hnx : ¬ PrefersP C (C.welfare b) (C.welfare a)) :
    (WeighedFreedomStrict C compt lift a →
      ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
      (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {a, b})) ∧
    (¬ WeighedFreedomStrict C compt lift a → OrderOfDecision C id {a, b} compt lift t = {a, b}) := by
  have sa : SufferingTest C id {a, b} a := OrdinalSuffering.suff_pass_pref hS.1
  have sb : ¬ SufferingTest C id {a, b} b := OrdinalSuffering.suff_fail_sup hS hnx
  have fb := PairModels.freedom_free compt lift hfb
  refine ⟨fun fa => ⟨fun hfl => PairModels.od_left ⟨fun P hP hPb => ?_, _,
      (PairModels.mem_odTests C).2 (Or.inl rfl), sa, sb⟩,
    fun h1 h2 => PairModels.od_conflict ((PairModels.mem_odTests C).2 (Or.inl rfl))
      ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl)))) sa sb h1 h2⟩,
    fun fa => PairModels.od_conflict ((PairModels.mem_odTests C).2 (Or.inl rfl))
      ((PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl))) sa sb fb fa⟩
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact absurd hPb sb
  · exact fa
  · exact hR.2 hPb
  · rcases hfl with h | h
    · exact h
    · exact absurd hPb h

end Weighing

section Highest

variable {W : World} {C : Contract W} {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}
  {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ}

theorem od_highest_guarantee (hfin : C.feasible.Finite) (ht : Sustainable.SustainableLevel C t)
    (hs : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k},
      (SufferingTest C A {k | C.Justified k} a ↔ SufferingTest C A {k | C.Justified k} b))
    (hf : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k},
      (WeighedFreedomStrict C compt lift a ↔ WeighedFreedomStrict C compt lift b))
    (hr : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k}, (RightsTest C a ↔ RightsTest C b)) :
    OrderOfDecision C A {k | C.Justified k} compt lift t = {l | C.Justified l ∧ Floor C t l} := by
  rw [MenuModels.menu_floor_only hs hf hr]
  obtain ⟨l₀, hj₀, hf₀⟩ := Sustainable.exists_justified_floor hfin ht.1
  ext l
  simp only [step, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hl, h | h⟩
    · exact ⟨hl, h⟩
    · exact absurd hf₀ (h l₀ hj₀)
  · rintro ⟨hl, h⟩
    exact ⟨hl, Or.inl h⟩

theorem od_all_kept (hfin : C.feasible.Finite) (ht : Sustainable.SustainableLevel C t)
    (hs : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k},
      (SufferingTest C A {k | C.Justified k} a ↔ SufferingTest C A {k | C.Justified k} b))
    (hf : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k},
      (WeighedFreedomStrict C compt lift a ↔ WeighedFreedomStrict C compt lift b))
    (hr : ∀ a ∈ {k | C.Justified k}, ∀ b ∈ {k | C.Justified k}, (RightsTest C a ↔ RightsTest C b))
    (hall : ∀ l, C.Justified l → Floor C t l) :
    OrderOfDecision C A {k | C.Justified k} compt lift t = {k | C.Justified k} := by
  rw [od_highest_guarantee hfin ht hs hf hr]
  ext l
  exact ⟨fun h => h.1, fun h => ⟨h, hall l h⟩⟩

end Highest

section Shares

variable {G k M : ℝ}

theorem min_share_le (hk : 0 < k) (y : ℝ) : min (G - k * y) y ≤ G / (k + 1) := by
  have hk1 : 0 < k + 1 := by linarith
  rcases le_or_gt y (G / (k + 1)) with h | h
  · exact (min_le_right _ _).trans h
  · refine (min_le_left _ _).trans ?_
    rw [le_div_iff₀ hk1]
    rw [div_lt_iff₀ hk1] at h
    nlinarith

theorem share_guarantee_le (hk : 0 < k) (y : ℝ) : min (min (G - k * y) y) M ≤ min M (G / (k + 1)) :=
  le_min (min_le_right _ _) ((min_le_left _ _).trans (min_share_le hk y))

theorem share_guarantee_attained (hk : 0 < k) :
    min (min (G - k * (G / (k + 1))) (G / (k + 1))) M = min M (G / (k + 1)) := by
  have hk1 : (k + 1) ≠ 0 := by linarith
  have e : G - k * (G / (k + 1)) = G / (k + 1) := by field_simp; ring
  rw [e, min_self, min_comm]

theorem share_meets_iff (hk : 0 < k) {y : ℝ} (hy : y ≤ G / (k + 1)) :
    min M (G / (k + 1)) ≤ min (min (G - k * y) y) M ↔ min M (G / (k + 1)) ≤ y := by
  have hk1 : 0 < k + 1 := by linarith
  have hx : G / (k + 1) ≤ G - k * y := by
    rw [div_le_iff₀ hk1]
    rw [le_div_iff₀ hk1] at hy
    nlinarith
  constructor
  · intro h; exact h.trans ((min_le_left _ _).trans (min_le_right _ _))
  · intro h
    refine le_min (le_min ((min_le_right _ _).trans hx) h) (min_le_left _ _)

theorem share_meets_iff_worst (hk : 0 < k) (hM : G / (k + 1) ≤ M) {y : ℝ} (hy : y ≤ G / (k + 1)) :
    G / (k + 1) ≤ min (min (G - k * y) y) M ↔ y = G / (k + 1) := by
  have := share_meets_iff (M := M) hk hy
  rw [min_eq_right hM] at this
  rw [this]
  exact ⟨fun h => le_antisymm hy h, fun h => h.ge⟩

theorem share_meets_all (hk : 0 < k) (hM : M ≤ 0) (hG : 0 ≤ G) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ G / (k + 1)) :
    min M (G / (k + 1)) ≤ min (min (G - k * y) y) M := by
  have hk1 : 0 < k + 1 := by linarith
  have : 0 ≤ G / (k + 1) := div_nonneg hG hk1.le
  rw [share_meets_iff hk hy, min_eq_left (hM.trans this)]
  linarith

end Shares

section Posterior

open Step1VeiledVerdicts

variable {W : World} {C : Contract W} {lA lN : C.Law} {a v : W.Being} {s₀ s₁ : C.State} {D H : ℝ}
  {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ}

theorem vpost_tie_neither (P : VPost C lA lN a v s₀ s₁ D H) (hDH : D = H) (hp : C.prob s₀ = C.prob s₁) :
    ¬ SuperiorP C (negS C lA) (negS C lN) ∧ ¬ SuperiorP C (negS C lN) (negS C lA) := by
  constructor
  · intro h
    obtain ⟨-, -, h3⟩ := (act_superior_iff P).1 h
    rw [hDH, hp] at h3
    rcases h3 with h3 | h3 <;> exact lt_irrefl _ h3
  · intro h
    obtain ⟨-, -, h3⟩ := (omit_superior_iff P).1 h
    rw [hDH, hp] at h3
    rcases h3 with h3 | h3 <;> exact lt_irrefl _ h3

theorem vpost_tie_od (P : VPost C lA lN a v s₀ s₁ D H) (hDH : D = H) (hp : C.prob s₀ = C.prob s₁)
    {p : W.Being} {x : W.Liberty} (hx : ¬ C.free lA p x) (hl : lift lA p x = lN)
    (hfN : ∀ x y, C.free lN x y) (hR : RightsTest C lA ↔ RightsTest C lN)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id lA ≤ C.value T id lN) :
    ((Floor C t lN ∨ ¬ Floor C t lA) → OrderOfDecision C id {lA, lN} compt lift t = {lN}) ∧
      (Floor C t lA → ¬ Floor C t lN → OrderOfDecision C id {lA, lN} compt lift t = {lA, lN}) :=
  OrdinalSuffering.curb_neither_free hx hl P.feasN hfN hR (vpost_tie_neither P hDH hp).1
    (vpost_tie_neither P hDH hp).2 hu

theorem vpost_tie_plain (P : VPost C lA lN a v s₀ s₁ D H) (hDH : D = H) (hp : C.prob s₀ = C.prob s₁)
    (hfA : ∀ x y, C.free lA x y) (hfN : ∀ x y, C.free lN x y) (hR : RightsTest C lA ↔ RightsTest C lN) :
    ((Floor C t lA ↔ Floor C t lN) → OrderOfDecision C id {lA, lN} compt lift t = {lA, lN}) ∧
      (Floor C t lA → ¬ Floor C t lN → OrderOfDecision C id {lA, lN} compt lift t = {lA}) :=
  OrdinalSuffering.plain_neither hfA hfN hR (vpost_tie_neither P hDH hp).1 (vpost_tie_neither P hDH hp).2

end Posterior

end Lex.IntlDecisionOrder
