import Lex.TraitExchange
import Lex.CrossingLottery
import Lex.Sustainable

namespace Lex

open Contract MinCascade Finset

namespace TraitThreshold

variable {W : World} {C : Contract W}

section TwoLaws

variable {compt : C.State → W.Being → Prop} {t : ℝ} {lT lB : C.Law}

theorem not_prefersP_of_split {K : Case} (hR : Reduces C lT lB K) (hS : K.Split) :
    ¬ PrefersP C (C.welfare lT) (C.welfare lB) ∧ ¬ PrefersP C (C.welfare lB) (C.welfare lT) := by
  obtain ⟨κ, -, hpos, hv⟩ := hR
  obtain ⟨⟨φ, hφ, h⟩, ψ, hψ, h'⟩ := hS
  constructor
  · intro hp
    obtain ⟨T, h1, h2⟩ := ((hp.apply ψ hψ).and hpos).exists
    have e := hv T ψ hψ
    have h1 : C.value T ψ lB ≤ C.value T ψ lT := h1
    have : κ T * (K.measured ψ - K.unmeasured ψ) < 0 := mul_neg_of_pos_of_neg h2 (by linarith)
    linarith
  · intro hp
    obtain ⟨T, h1, h2⟩ := ((hp.apply φ hφ).and hpos).exists
    have e := hv T φ hφ
    have h1 : C.value T φ lT ≤ C.value T φ lB := h1
    have : 0 < κ T * (K.measured φ - K.unmeasured φ) := mul_pos h2 (by linarith)
    linarith

theorem kept_of_failed (hfree : ∀ b x, C.free lB b x) (hRB : RightsTest C lB) (hfl : Floor C t lT → Floor C t lB)
    (hfail : ¬ FreedomTest C compt lT ∨ ¬ RightsTest C lT ∨ (Floor C t lB ∧ ¬ Floor C t lT))
    (hn : ¬ PrefersP C (C.welfare lB) (C.welfare lT)) :
    (¬ SuperiorP C (negS C lT) (negS C lB) → OrderOfDecision C id {lB, lT} compt t = {lB}) ∧
      (SuperiorP C (negS C lT) (negS C lB) → OrderOfDecision C id {lB, lT} compt t = {lB, lT}) := by
  have fB := freedomTest_of_free (compt := compt) C hfree
  obtain ⟨Q, hQ, hQB, hQT⟩ : ∃ Q ∈ odTests C id ({lB, lT} : Set C.Law) compt t, Q lB ∧ ¬ Q lT := by
    rcases hfail with h | h | h
    · exact ⟨_, (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)), fB, h⟩
    · exact ⟨_, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inl rfl))), hRB, h⟩
    · exact ⟨_, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h.1, h.2⟩
  constructor
  · intro hs
    refine PairModels.od_left ⟨fun P hP h => ?_, Q, hQ, hQB, hQT⟩
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    exacts [OrdinalSuffering.suff_pass_not hs, fB, hRB, hfl h]
  · intro hs
    have hS : ({lB, lT} : Set C.Law) = {lT, lB} := Set.pair_comm _ _
    refine PairModels.od_conflict hQ ((PairModels.mem_odTests C).2 (Or.inl rfl)) hQB hQT ?_ ?_
    · rw [hS]; exact OrdinalSuffering.suff_pass_pref hs.1
    · rw [hS]; exact OrdinalSuffering.suff_fail_sup hs hn

theorem costly_kept {K : Case} (hR : Reduces C lT lB K) (hS : K.Split) (hfree : ∀ b x, C.free lB b x)
    (hRB : RightsTest C lB) {mT mB : ℝ} (hfT : ∀ t, Floor C t lT ↔ t ≤ mT) (hfB : ∀ t, Floor C t lB ↔ t ≤ mB)
    (hlt : mT < mB) (ht : Sustainable.SustainableOn C {lT, lB} t) :
    (¬ SuperiorP C (negS C lT) (negS C lB) → OrderOfDecision C id {lB, lT} compt t = {lB}) ∧
      (SuperiorP C (negS C lT) (negS C lB) → OrderOfDecision C id {lB, lT} compt t = {lB, lT}) := by
  have e : t = mB := ht.unique (Sustainable.sustainableOn_pair hfT hfB hlt.le)
  subst e
  have h1 : ¬ Floor C t lT := fun h => absurd ((hfT t).1 h) (not_le.2 hlt)
  exact kept_of_failed hfree hRB (fun h => absurd h h1) (Or.inr (Or.inr ⟨(hfB t).2 le_rfl, h1⟩))
    (not_prefersP_of_split hR hS).2

theorem split_costly_needs_majority (K : Case) (h : K.H < K.c) (h' : (1 - K.p) * K.c < K.p * K.d * K.H) :
    1 / 2 < K.p := by
  by_contra hn
  have := K.every_prefers_unmeasured_of_G3 (not_lt.1 hn) h.le id chooser_id
  exact absurd (K.utilitarian_gt_iff.2 h') (not_lt.2 this)

theorem cheap_curtailing_kept {K : Case} (hR : Reduces C lT lB K) (hS : K.Split) (hfree : ∀ b x, C.free lB b x)
    (hRB : RightsTest C lB) (hfl : Floor C t lT ↔ Floor C t lB) {lL : C.Law} {b : W.Being} {x : W.Liberty}
    (hx : ¬ C.free lT b x) (hl : ExactLift C lT b x lL) (hf : lL ∈ C.feasible) (hRL : Reduces C lT lL K)
    (hG3 : K.p ≤ 1 / 2) :
    (¬ SuperiorP C (negS C lT) (negS C lB) → OrderOfDecision C id {lB, lT} compt t = {lB}) ∧
      (SuperiorP C (negS C lT) (negS C lB) → OrderOfDecision C id {lB, lT} compt t = {lB, lT}) :=
  kept_of_failed hfree hRB hfl.1 (Or.inl (split_fails_freedom_G3 hRL hx hl hf hG3 hS)) (not_prefersP_of_split hR hS).2

theorem cheap_unequal_kept {K : Case} (hR : Reduces C lT lB K) (hS : K.Split) (hfree : ∀ b x, C.free lB b x)
    (hRB : RightsTest C lB) (hfl : Floor C t lT ↔ Floor C t lB) (hRT : ¬ RightsTest C lT) :
    (¬ SuperiorP C (negS C lT) (negS C lB) → OrderOfDecision C id {lB, lT} compt t = {lB}) ∧
      (SuperiorP C (negS C lT) (negS C lB) → OrderOfDecision C id {lB, lT} compt t = {lB, lT}) :=
  kept_of_failed hfree hRB hfl.1 (Or.inr (Or.inl hRT)) (not_prefersP_of_split hR hS).2

theorem cheap_open_kept {K : Case} (hR : Reduces C lT lB K) (hS : K.Split) (hfree : ∀ b x, C.free lB b x)
    (hRB : RightsTest C lB) (hfl : Floor C t lT ↔ Floor C t lB) (hFT : FreedomTest C compt lT) (hRT : RightsTest C lT) :
    (SuperiorP C (negS C lT) (negS C lB) → OrderOfDecision C id {lT, lB} compt t = {lT}) ∧
      (SuperiorP C (negS C lB) (negS C lT) → OrderOfDecision C id {lT, lB} compt t = {lB}) ∧
      (¬ SuperiorP C (negS C lT) (negS C lB) → ¬ SuperiorP C (negS C lB) (negS C lT) →
        OrderOfDecision C id {lT, lB} compt t = {lT, lB}) := by
  obtain ⟨n1, n2⟩ := not_prefersP_of_split hR hS
  obtain ⟨h1, h2, h3⟩ := CrossingLottery.curb_freedom_passes (t := t) hFT hfree (iff_of_true hRT hRB)
  exact ⟨fun h => (h1 h n2).1 (or_iff_not_imp_right.2 fun e => hfl.2 (not_not.1 e)),
    fun h => (h2 h n1).1 (or_iff_not_imp_right.2 fun e => hfl.1 (not_not.1 e)), fun h h' => (h3 h h').1 hfl⟩

end TwoLaws

namespace Example

open Profiling
open Lex.Checks.TwoOffices (world)

theorem floorT (t : ℝ) : Floor cp t Profiling.lT ↔ t ≤ -3 :=
  CascadePlain.floor_iff_of_min (C := cp) (l := Profiling.lT)
    (fun s b => by show (-3 : ℝ) ≤ 0 - loss Profiling.lT s b; unfold loss; split_ifs <;> norm_num) (0 : Fin 3)
    (1 : Fin 5) (by show 0 - loss Profiling.lT 0 1 = -3; simp [loss]) t

theorem floorB (t : ℝ) : Floor cp t Profiling.lB ↔ t ≤ -2 :=
  CascadePlain.floor_iff_of_min (C := cp) (l := Profiling.lB)
    (fun s b => by show (-2 : ℝ) ≤ 0 - loss Profiling.lB s b; unfold loss; split_ifs <;> simp_all) (0 : Fin 3)
    (4 : Fin 5) (by show 0 - loss Profiling.lB 0 4 = -2; simp [loss]) t

theorem negS_eq (l : PLaw) : negS cp l = cp.welfare l := by
  funext s b; show -loss l s b = 0 - loss l s b; ring

theorem no_preference : ¬ PrefersP cp (cp.welfare Profiling.lT) (cp.welfare Profiling.lB) ∧
    ¬ PrefersP cp (cp.welfare Profiling.lB) (cp.welfare Profiling.lT) := by
  constructor
  · intro h
    obtain ⟨T, hT⟩ := (h.apply _ (split 0).2.1).exists
    have hT : cp.value T (fun x : ℝ => min x (-2)) Profiling.lB ≤ cp.value T (fun x : ℝ => min x (-2)) Profiling.lT := hT
    exact absurd hT (not_le.2 (split T).2.2)
  · intro h
    obtain ⟨T, hT⟩ := (h.apply _ chooser_id).exists
    have hT : cp.value T id Profiling.lT ≤ cp.value T id Profiling.lB := hT
    exact absurd hT (not_le.2 (split T).1)

theorem blind_free (b : world.Being) (x : world.Liberty) : cp.free Profiling.lB b x := trivial

theorem od_blind {compt : cp.State → world.Being → Prop} {t : ℝ}
    (ht : Sustainable.SustainableOn cp {Profiling.lT, Profiling.lB} t) :
    OrderOfDecision cp id {Profiling.lB, Profiling.lT} compt t = {Profiling.lB} := by
  have e : t = -2 := ht.unique (Sustainable.sustainableOn_pair floorT floorB (by norm_num))
  have hB : Floor cp t Profiling.lB := (floorB t).2 e.le
  have hf : ¬ Floor cp t Profiling.lT := fun h => by have := (floorT t).1 h; rw [e] at this; norm_num at this
  have hs : ¬ SuperiorP cp (negS cp Profiling.lT) (negS cp Profiling.lB) := fun h => by
    rw [negS_eq, negS_eq] at h; exact no_preference.1 h.1
  have hr : RightsTest cp Profiling.lB := rights_test_silent.1.1 rightsTest_targeting
  exact (kept_of_failed blind_free hr (fun h => absurd h hf) (Or.inr (Or.inr ⟨hB, hf⟩)) no_preference.2).1 hs

end Example

namespace Lot

variable (K : Case)

noncomputable def lot (t : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (1 - K.p) * φ (K.w - t * K.c) + K.p * φ (K.w - (1 - t * K.d) * K.H) + φ K.w

noncomputable def even : ℝ := K.H / (K.c + K.d * K.H)

noncomputable def evenLoss : ℝ := K.H * K.c / (K.c + K.d * K.H)

variable {K}

theorem den_pos (h : (1 - K.d) * K.H < K.c) : K.H < K.c + K.d * K.H := by nlinarith

theorem even_mem (hH : 0 < K.H) (h : (1 - K.d) * K.H < K.c) : 0 < even K ∧ even K < 1 := by
  have hD := den_pos h
  have h0 : 0 < K.c + K.d * K.H := hH.trans hD
  exact ⟨div_pos hH h0, (div_lt_one h0).2 hD⟩

theorem lot_even (h0 : 0 < K.c + K.d * K.H) (φ : ℝ → ℝ) :
    lot K (even K) φ = φ (K.w - evenLoss K) + φ K.w := by
  have e1 : even K * K.c = evenLoss K := by unfold even evenLoss; ring
  have e2 : (1 - even K * K.d) * K.H = evenLoss K := by
    have e : even K * (K.c + K.d * K.H) = K.H := div_mul_cancel₀ _ h0.ne'
    unfold evenLoss
    rw [eq_div_iff h0.ne']
    linear_combination (-K.d * K.H) * e
  unfold lot
  rw [e1, e2]; ring

theorem mix_le {φ : ℝ → ℝ} (hφ : Chooser φ) (x y : ℝ) :
    (1 - K.p) * φ x + K.p * φ y ≤ φ ((1 - K.p) * x + K.p * y) := by
  have hc := hφ.2.2
  have := hc (Set.mem_univ x) (Set.mem_univ y) K.one_sub_p_nonneg K.p_nonneg (by ring)
  simpa only [smul_eq_mul] using this

theorem lot_beats_certain_iff (hH : 0 < K.H) (h : (1 - K.d) * K.H < K.c) :
    (∀ φ : ℝ → ℝ, Chooser φ → lot K 1 φ ≤ lot K (even K) φ) ↔ K.p * K.d * K.H ≤ (1 - K.p) * K.c := by
  have h0 : 0 < K.c + K.d * K.H := hH.trans (den_pos h)
  have key : ((1 - K.p) * K.c + K.p * ((1 - K.d) * K.H) - evenLoss K) * (K.c + K.d * K.H) =
      (K.c - (1 - K.d) * K.H) * ((1 - K.p) * K.c - K.p * K.d * K.H) := by
    have e : evenLoss K * (K.c + K.d * K.H) = K.H * K.c := div_mul_cancel₀ _ h0.ne'
    linear_combination -e
  constructor
  · intro H
    have := H id chooser_id
    rw [lot_even h0] at this
    simp only [lot, id] at this
    have h1 : 0 ≤ ((1 - K.p) * K.c + K.p * ((1 - K.d) * K.H) - evenLoss K) * (K.c + K.d * K.H) :=
      mul_nonneg (by linarith) h0.le
    rw [key] at h1
    have := (mul_nonneg_iff_of_pos_left (by linarith : 0 < K.c - (1 - K.d) * K.H)).1 h1
    linarith
  · intro H φ hφ
    have h1 : 0 ≤ (K.c - (1 - K.d) * K.H) * ((1 - K.p) * K.c - K.p * K.d * K.H) :=
      mul_nonneg (by linarith) (by linarith)
    rw [← key] at h1
    have h2 := (mul_nonneg_iff_of_pos_right h0).1 h1
    have h3 := mix_le (K := K) hφ (K.w - 1 * K.c) (K.w - (1 - 1 * K.d) * K.H)
    have h4 : φ ((1 - K.p) * (K.w - 1 * K.c) + K.p * (K.w - (1 - 1 * K.d) * K.H)) ≤ φ (K.w - evenLoss K) :=
      hφ.1 (by linarith)
    rw [lot_even h0]
    unfold lot
    linarith

theorem lot_strict (hH : 0 < K.H) (h : (1 - K.d) * K.H < K.c) (hp : K.p < 1) :
    Chooser (fun x => min x (K.w - evenLoss K)) ∧
      lot K 1 (fun x => min x (K.w - evenLoss K)) < lot K (even K) (fun x => min x (K.w - evenLoss K)) := by
  have hD := den_pos h
  have h0 : 0 < K.c + K.d * K.H := hH.trans hD
  have hc : 0 < K.c := lt_of_le_of_lt (mul_nonneg (sub_nonneg.2 K.d_le_one) hH.le) h
  have hv : evenLoss K < K.c := by unfold evenLoss; rw [div_lt_iff₀ h0]; nlinarith
  refine ⟨chooser_min _, ?_⟩
  rw [lot_even h0]
  unfold lot
  simp only [min_self]
  have h1 : min (K.w - 1 * K.c) (K.w - evenLoss K) = K.w - K.c := by rw [one_mul]; exact min_eq_left (by linarith)
  have h2 : K.p * min (K.w - (1 - 1 * K.d) * K.H) (K.w - evenLoss K) ≤ K.p * (K.w - evenLoss K) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) K.p_nonneg
  have h3 : (1 - K.p) * (K.w - K.c) < (1 - K.p) * (K.w - evenLoss K) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  rw [h1]; linarith

theorem lot_superior {W : World} {C : Contract W} {X Y : C.State → W.Being → ℝ} {κ : ℕ → ℝ} (hκ : ∀ T, 0 ≤ κ T)
    (hpos : ∀ᶠ T in Filter.atTop, 0 < κ T)
    (hv : ∀ T φ, Chooser φ → valueP C T φ X - valueP C T φ Y = κ T * (lot K (even K) φ - lot K 1 φ)) (hH : 0 < K.H)
    (h : (1 - K.d) * K.H < K.c) (hp : K.p < 1) (hle : K.p * K.d * K.H ≤ (1 - K.p) * K.c) : SuperiorP C X Y := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, _, (lot_strict hH h hp).1, ?_⟩
  · have := hv T φ hφ
    have h1 := mul_nonneg (hκ T) (sub_nonneg.2 ((lot_beats_certain_iff hH h).2 hle φ hφ))
    linarith
  · filter_upwards [hpos] with T hT
    have := hv T _ (lot_strict hH h hp).1
    have h1 := mul_pos hT (sub_pos.2 (lot_strict hH h hp).2)
    linarith

theorem lot_beats_none (hH : 0 < K.H) (h : (1 - K.d) * K.H < K.c) :
    (∀ φ : ℝ → ℝ, Chooser φ → lot K 0 φ ≤ lot K (even K) φ) ↔ (1 - K.p) * K.c ≤ K.p * K.d * K.H := by
  have h0 : 0 < K.c + K.d * K.H := hH.trans (den_pos h)
  have key : (K.p * K.H - evenLoss K) * (K.c + K.d * K.H) = K.H * (K.p * K.d * K.H - (1 - K.p) * K.c) := by
    have e : evenLoss K * (K.c + K.d * K.H) = K.H * K.c := div_mul_cancel₀ _ h0.ne'
    linear_combination -e
  constructor
  · intro H
    have := H id chooser_id
    rw [lot_even h0] at this
    simp only [lot, id] at this
    have h1 : 0 ≤ (K.p * K.H - evenLoss K) * (K.c + K.d * K.H) := mul_nonneg (by linarith) h0.le
    rw [key] at h1
    have := (mul_nonneg_iff_of_pos_left hH).1 h1
    linarith
  · intro H φ hφ
    have h1 : 0 ≤ K.H * (K.p * K.d * K.H - (1 - K.p) * K.c) := mul_nonneg hH.le (by linarith)
    rw [← key] at h1
    have h2 := (mul_nonneg_iff_of_pos_right h0).1 h1
    have h3 := mix_le (K := K) hφ (K.w - 0 * K.c) (K.w - (1 - 0 * K.d) * K.H)
    have h4 : φ ((1 - K.p) * (K.w - 0 * K.c) + K.p * (K.w - (1 - 0 * K.d) * K.H)) ≤ φ (K.w - evenLoss K) :=
      hφ.1 (by linarith)
    rw [lot_even h0]
    unfold lot
    linarith

end Lot

end TraitThreshold

end Lex
