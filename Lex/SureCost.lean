import Lex.JointIrrelevance

namespace Lex.SureCost

open Finset Contract

variable {W : World} {C : Contract W}

noncomputable def riskMass (C : Contract W) (risk : C.State → Prop) [DecidablePred risk] : ℝ :=
  ∑ s ∈ C.states, if risk s then C.prob s else 0

theorem mean_risk (risk : C.State → Prop) [DecidablePred risk] (a H : ℝ) :
    ∑ s ∈ C.states, C.prob s * (a - if risk s then H else 0) = a * mass C - H * riskMass C risk := by
  unfold mass riskMass
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

section Two

variable {act none : C.Law} {t v : W.Being} {a D H : ℝ} {risk : C.State → Prop} [DecidablePred risk]

structure Pair (act none : C.Law) (t v : W.Being) (a D H : ℝ) (risk : C.State → Prop) [DecidablePred risk] : Prop where
  ne : t ≠ v
  alike : C.chance t = C.chance v
  act_t : ∀ s, C.welfare act s t = a - D
  act_v : ∀ s, C.welfare act s v = a
  none_t : ∀ s, C.welfare none s t = a
  none_v : ∀ s, C.welfare none s v = a - if risk s then H else 0
  rest : ∀ s b, b ≠ t → b ≠ v → C.welfare act s b = C.welfare none s b

theorem value_act (h : Pair act none t v a D H risk) {T : ℕ} (hT : W.gen t ≤ T) (hv : W.gen v ≤ T) (φ : ℝ → ℝ) :
    C.value T φ act - C.value T φ none = C.chance v *
      (∑ s ∈ C.states, C.prob s * φ (a - D) - ∑ s ∈ C.states, C.prob s * φ (a - if risk s then H else 0)) := by
  classical
  rw [value_eq, value_eq, ← sum_sub_distrib]
  rw [← sum_subset (s₁ := {t, v}) (fun b hb => by
    rcases mem_insert.1 hb with rfl | hb
    · exact W.mem_upto.2 hT
    · rw [mem_singleton.1 hb]; exact W.mem_upto.2 hv) (fun b _ hb => by
      simp only [mem_insert, mem_singleton, not_or] at hb
      unfold Contract.expect
      rw [sum_congr rfl fun s _ => by rw [h.rest s b hb.1 hb.2], sub_self]), sum_pair h.ne, h.alike]
  unfold Contract.expect
  simp only [h.act_t, h.act_v, h.none_t, h.none_v]
  ring

theorem measure_preferred (h : Pair act none t v a D H risk) (worth : D * mass C ≤ H * riskMass C risk) :
    C.Prefers act none := by
  filter_upwards [Filter.eventually_ge_atTop (W.gen t), Filter.eventually_ge_atTop (W.gen v)] with T hT hv φ hφ
  have hJ := jensen_states (C := C) hφ.2 fun s => a - if risk s then H else 0
  rw [mean_risk] at hJ
  have h1 : ∑ s ∈ C.states, C.prob s * φ (a - D) = mass C * φ (a - D) := by unfold mass; rw [sum_mul]
  have h2 : mass C * φ ((a * mass C - H * riskMass C risk) / mass C) ≤ mass C * φ (a - D) := by
    have hm : 0 ≤ mass C := sum_nonneg fun s _ => (C.prob_pos s).le
    rcases hm.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left (hφ.1 ?_) hm
      rw [div_le_iff₀ h0]; linarith
  have := value_act h hT hv φ
  have h3 := mul_nonneg (C.chance_pos v).le (sub_nonneg.2 (hJ.trans (h2.trans h1.ge)))
  linarith

theorem none_preferred (h : Pair act none t v a D H risk) (hH : 0 ≤ H) (hD : H ≤ D) : C.Prefers none act := by
  filter_upwards [Filter.eventually_ge_atTop (W.gen t), Filter.eventually_ge_atTop (W.gen v)] with T hT hv φ hφ
  have := value_act h hT hv φ
  have h3 : ∑ s ∈ C.states, C.prob s * φ (a - D) ≤ ∑ s ∈ C.states, C.prob s * φ (a - if risk s then H else 0) :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (by split_ifs <;> linarith)) (C.prob_pos s).le
  have h4 := mul_nonneg (C.chance_pos v).le (sub_nonneg.2 h3)
  linarith

theorem measure_split (h : Pair act none t v a D H risk) (low : H * riskMass C risk < D * mass C) (high : D < H)
    {s₀ : C.State} (h0 : risk s₀) : ¬ C.Prefers act none ∧ ¬ C.Prefers none act := by
  constructor
  · intro hp
    obtain ⟨T, h1, hT, hv⟩ := (hp.and ((Filter.eventually_ge_atTop (W.gen t)).and (Filter.eventually_ge_atTop (W.gen v)))).exists
    have h2 := value_act h hT hv id
    have h3 := h1 id chooser_id
    simp only [id] at h2
    rw [mean_risk, ← sum_mul] at h2
    have h4 : (∑ s ∈ C.states, C.prob s) * (a - D) - (a * mass C - H * riskMass C risk) < 0 := by
      change mass C * (a - D) - _ < 0; linarith
    have := mul_neg_of_pos_of_neg (C.chance_pos v) h4
    linarith
  · intro hp
    obtain ⟨T, h1, hT, hv⟩ := (hp.and ((Filter.eventually_ge_atTop (W.gen t)).and (Filter.eventually_ge_atTop (W.gen v)))).exists
    have h2 := value_act h hT hv fun x => min x (a - D)
    have h3 := h1 _ (chooser_min (a - D))
    have h4 : ∑ s ∈ C.states, C.prob s * min (a - if risk s then H else 0) (a - D) <
        ∑ s ∈ C.states, C.prob s * min (a - D) (a - D) :=
      sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (by rw [min_self]; exact min_le_right _ _) (C.prob_pos s).le)
        ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left (by rw [min_self, ite_eq_left h0]; exact min_lt_of_left_lt (by linarith))
          (C.prob_pos s₀)⟩
    have := mul_pos (C.chance_pos v) (sub_pos.2 h4)
    linarith

end Two

section One

variable {lc lu : C.Law} {N : W.Being → Prop} {a c H : W.Being → ℝ} {bad : C.State → W.Being → Prop}
  [∀ b, DecidablePred fun s => bad s b]

theorem never_both_superior (hc : ∀ s b, N b → C.welfare lc s b = a b - c b)
    (hu : ∀ s b, N b → C.welfare lu s b = a b - if bad s b then H b else 0)
    (rest : ∀ s b, ¬ N b → C.welfare lc s b = C.welfare lu s b)
    (worth : ∀ b, N b → c b * mass C ≤ H b * riskMass C fun s => bad s b) {b₀ : W.Being} (h0 : N b₀)
    (strict : c b₀ * mass C < H b₀ * riskMass C fun s => bad s b₀) : C.Superior lc lu := by
  have hm : ∀ b, N b → ∑ s ∈ C.states, C.prob s * C.welfare lu s b = a b * mass C - H b * riskMass C fun s => bad s b :=
    fun b hb => by simp only [hu _ b hb]; exact mean_risk _ _ _
  refine superior_of_expect (fun φ hφ b => ?_) ⟨b₀, ?_⟩
  · by_cases hb : N b
    · refine expect_le_of_floor (x := a b - c b) (fun s => (hc s b hb).ge) ?_ hφ
      rw [hm b hb]; linarith [worth b hb]
    · unfold Contract.expect
      exact (sum_congr rfl fun s _ => by rw [rest s b hb]).le
  · unfold Contract.expect
    simp only [id]
    rw [hm b₀ h0]
    simp only [hc _ b₀ h0]
    rw [← sum_mul]
    change _ < mass C * _
    linarith

theorem never_both_alone (hc : ∀ s b, N b → C.welfare lc s b = a b - c b)
    (hu : ∀ s b, N b → C.welfare lu s b = a b - if bad s b then H b else 0)
    (rest : ∀ s b, ¬ N b → C.welfare lc s b = C.welfare lu s b)
    (worth : ∀ b, N b → c b * mass C ≤ H b * riskMass C fun s => bad s b) {b₀ : W.Being} (h0 : N b₀)
    (strict : c b₀ * mass C < H b₀ * riskMass C fun s => bad s b₀) (menu : C.feasible = {lc, lu}) (l : C.Law) :
    C.Justified l ↔ l = lc := by
  have hs := never_both_superior hc hu rest worth h0 strict
  have hcf : lc ∈ C.feasible := by rw [menu]; exact Set.mem_insert _ _
  have irr : ∀ l, ¬ C.Superior l l := fun l => by
    rintro ⟨-, φ, -, hlt⟩
    obtain ⟨T, hT⟩ := hlt.exists
    exact lt_irrefl _ hT
  constructor
  · rintro ⟨hf, hno⟩
    rw [menu] at hf
    rcases hf with h | h
    · exact h
    · rw [Set.mem_singleton_iff.1 h] at hno; exact absurd hs (hno _ hcf)
  · rintro rfl
    refine ⟨hcf, fun l' hl' h' => ?_⟩
    rw [menu] at hl'
    rcases hl' with h | h
    · rw [h] at h'; exact irr _ h'
    · rw [Set.mem_singleton_iff.1 h] at h'
      obtain ⟨φ, hφ, hlt⟩ := hs.2
      obtain ⟨T, h1, h2⟩ := (h'.1.and hlt).exists
      exact absurd (h1 φ hφ) (not_le.2 h2)

end One

section Numbers

noncomputable def twoTab (D H : ℝ) (l : Bool) (s : Bool × Bool) (b : Fin 5) : ℝ :=
  if l = true then (if b = 3 then 0 - D else 0) else if b = 4 then 0 - (if s = (true, true) then H else 0) else 0

theorem mass_con {Law : Type} (tab : Law → Bool × Bool → Fin 5 → ℝ) : mass (JointIrrelevance.con tab) = 4 := by
  show ∑ _s : Bool × Bool, (1 : ℝ) = 4
  simp

theorem risk_con {Law : Type} (tab : Law → Bool × Bool → Fin 5 → ℝ) :
    riskMass (JointIrrelevance.con tab) (fun s : Bool × Bool => s = (true, true)) = 1 := by
  show ∑ s : Bool × Bool, (if s = (true, true) then (1 : ℝ) else 0) = 1
  simp

theorem pair_con (D H : ℝ) : Pair (C := JointIrrelevance.con (twoTab D H)) true false (3 : Fin 5) (4 : Fin 5) 0 D H
    fun s : Bool × Bool => s = (true, true) where
  ne := by decide
  alike := rfl
  act_t s := by change twoTab D H true s 3 = _; simp [twoTab]
  act_v s := by change twoTab D H true s 4 = _; simp [twoTab]
  none_t s := by change twoTab D H false s 3 = _; simp [twoTab]
  none_v s := by change twoTab D H false s 4 = _; simp [twoTab]
  rest s b h1 h2 := by show twoTab D H true s b = twoTab D H false s b; simp [twoTab, h1, h2]

example : (JointIrrelevance.con (twoTab 1 4)).Prefers true false :=
  measure_preferred (pair_con 1 4) (by rw [mass_con, risk_con]; norm_num)

example : (JointIrrelevance.con (twoTab 1 1)).Prefers false true := none_preferred (pair_con 1 1) zero_le_one le_rfl

example : ¬ (JointIrrelevance.con (twoTab 1 2)).Prefers true false ∧ ¬ (JointIrrelevance.con (twoTab 1 2)).Prefers false true :=
  measure_split (pair_con 1 2) (by rw [mass_con, risk_con]; norm_num) (by norm_num) (s₀ := (true, true)) rfl

noncomputable def oneTab (l : Bool) (s : Bool × Bool) (b : Fin 5) : ℝ :=
  if b = 4 then (if l = true then 10 - 1 else 10 - if s = (true, true) then 8 else 0) else 10

example (l : Bool) : (JointIrrelevance.con oneTab).Justified l ↔ l = true := by
  refine never_both_alone (C := JointIrrelevance.con oneTab) (lc := true) (lu := false) (N := fun b : Fin 5 => b = 4)
    (a := fun _ => 10) (c := fun _ => 1) (H := fun _ => 8) (bad := fun (s : Bool × Bool) _ => s = (true, true)) (b₀ := (4 : Fin 5))
    ?_ ?_ ?_ ?_ rfl ?_ ?_ l
  · intro s b hb; show oneTab true s b = _; simp [oneTab, hb]
  · intro s b hb; show oneTab false s b = _; simp [oneTab, hb]
  · intro s b hb; show oneTab true s b = oneTab false s b; simp [oneTab, hb]
  · intro b _; rw [mass_con, risk_con]; norm_num
  · rw [mass_con, risk_con]; norm_num
  · ext l; cases l <;> simp

end Numbers

end Lex.SureCost
