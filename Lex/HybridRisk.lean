import Lex.VeilRobust

open Finset Filter

namespace Lex
namespace HybridRisk

open Classical

variable {W : World}

noncomputable def ex (C : Contract W) (w : C.State → W.Being → ℝ) (b : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * w s b

def OwnPair (C : Contract W) (b : W.Being) (w w' : C.State → W.Being → ℝ) : Prop :=
  ∀ s a, a ≠ b → w s a = w' s a

def SureAt (C : Contract W) (cap : W.Being → Prop) (w : C.State → W.Being → ℝ) : Prop :=
  ∀ b, cap b → ∀ s s', w s b = w s' b

def RiskyIn (C : Contract W) (cap : W.Being → Prop) (F : Finset W.Being) (w : C.State → W.Being → ℝ) : Prop :=
  ∀ b, cap b → b ∉ F → ∀ s s', w s b = w s' b

variable {C : Contract W}

theorem OwnPair.symm {b : W.Being} {w w' : C.State → W.Being → ℝ} (h : OwnPair C b w w') : OwnPair C b w' w :=
  fun s a ha => (h s a ha).symm

theorem col_eq_ex (hP : ∑ s ∈ C.states, C.prob s = 1) {w : C.State → W.Being → ℝ} {b : W.Being}
    (h : ∀ s s', w s b = w s' b) (s : C.State) : w s b = ex C w b := by
  unfold ex
  rw [show ∑ s' ∈ C.states, C.prob s' * w s' b = ∑ s' ∈ C.states, C.prob s' * w s b from
    Finset.sum_congr rfl fun s' _ => by rw [h s' s], ← Finset.sum_mul, hP, one_mul]

theorem ex_const (hP : ∑ s ∈ C.states, C.prob s = 1) (v : ℝ) {w : C.State → W.Being → ℝ} {b : W.Being}
    (h : ∀ s, w s b = v) : ex C w b = v := by
  unfold ex
  rw [show ∑ s ∈ C.states, C.prob s * w s b = ∑ s ∈ C.states, C.prob s * v from
    Finset.sum_congr rfl fun s _ => by rw [h s], ← Finset.sum_mul, hP, one_mul]

def HybridPrefers (C : Contract W) (cap : W.Being → Prop) (w w' : C.State → W.Being → ℝ) : Prop :=
  (∃ b, cap b ∧ OwnPair C b w w' ∧ ex C w' b ≤ ex C w b) ∨
    ((¬ ∃ b, cap b ∧ OwnPair C b w w') ∧ Contract.PrefersP C w w')

theorem eq_of_two_own {b b' : W.Being} (hne : b ≠ b') {w w' : C.State → W.Being → ℝ} (h : OwnPair C b w w')
    (h' : OwnPair C b' w w') : w = w' := by
  funext s a
  by_cases ha : a = b
  · exact h' s a (by rw [ha]; exact hne)
  · exact h s a ha

theorem hybrid_own_iff {cap : W.Being → Prop} {b : W.Being} (hb : cap b) {w w' : C.State → W.Being → ℝ}
    (h : OwnPair C b w w') : HybridPrefers C cap w w' ↔ ex C w' b ≤ ex C w b := by
  constructor
  · rintro (⟨b', _, h', hle⟩ | ⟨hn, _⟩)
    · by_cases hbb : b' = b
      · rw [← hbb]; exact hle
      · rw [eq_of_two_own hbb h' h]
    · exact absurd ⟨b, hb, h⟩ hn
  · intro hle
    exact Or.inl ⟨b, hb, h, hle⟩

theorem hybrid_off_own {cap : W.Being → Prop} {w w' : C.State → W.Being → ℝ}
    (hn : ¬ ∃ b, cap b ∧ OwnPair C b w w') : HybridPrefers C cap w w' ↔ Contract.PrefersP C w w' := by
  constructor
  · rintro (⟨b, hb, h, _⟩ | ⟨_, hp⟩)
    · exact absurd ⟨b, hb, h⟩ hn
    · exact hp
  · intro hp; exact Or.inr ⟨hn, hp⟩

theorem hybrid_refl (cap : W.Being → Prop) (w : C.State → W.Being → ℝ) : HybridPrefers C cap w w := by
  by_cases h : ∃ b, cap b ∧ OwnPair C b w w
  · obtain ⟨b, hb, h⟩ := h
    exact Or.inl ⟨b, hb, h, le_rfl⟩
  · exact Or.inr ⟨h, Filter.Eventually.of_forall fun _ _ _ => le_rfl⟩

theorem hybrid_cycle (hP : ∑ s ∈ C.states, C.prob s = 1) {cap : W.Being → Prop} {b c : W.Being} (hb : cap b)
    (hc : cap c) (hbc : b ≠ c) {s₀ s₁ : C.State} (hs : s₀ ≠ s₁) :
    ∃ w₁ w₂ w₃ : C.State → W.Being → ℝ,
      HybridPrefers C cap w₁ w₂ ∧ HybridPrefers C cap w₂ w₁ ∧
      HybridPrefers C cap w₂ w₃ ∧ HybridPrefers C cap w₃ w₂ ∧
      HybridPrefers C cap w₃ w₁ ∧ ¬ HybridPrefers C cap w₁ w₃ ∧ Contract.SuperiorP C w₃ w₁ := by
  set p := C.prob s₀ with hp
  have hp0 : 0 < p := C.prob_pos s₀
  have hp1 : p < 1 := by
    have h2 : C.prob s₀ + C.prob s₁ ≤ ∑ s ∈ C.states, C.prob s := by
      rw [← Finset.sum_pair hs]
      exact Finset.sum_le_sum_of_subset_of_nonneg (by intro x hx; exact C.mem_states x)
        fun s _ _ => (C.prob_pos s).le
    have := C.prob_pos s₁
    linarith
  set r : C.State → ℝ := fun s => (if s = s₀ then 1 else 0) - p with hr
  have hrmean : ∑ s ∈ C.states, C.prob s * r s = 0 := by
    simp only [hr, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      C.mem_states, ite_true, ← Finset.sum_mul, hP, one_mul]
    rw [hp]; ring
  have hr0 : r s₀ ≠ 0 := by simp only [hr, ite_true]; linarith
  set w₁ : C.State → W.Being → ℝ := fun s a => if a = b ∨ a = c then r s else 0 with hw₁
  set w₂ : C.State → W.Being → ℝ := fun s a => if a = c then r s else 0 with hw₂
  set w₃ : C.State → W.Being → ℝ := fun _ _ => 0 with hw₃
  have hcb : c ≠ b := fun h => hbc h.symm
  have o12 : OwnPair C b w₁ w₂ := by
    intro s a ha
    simp only [hw₁, hw₂, ha, false_or]
  have o23 : OwnPair C c w₂ w₃ := by
    intro s a ha
    simp only [hw₂, hw₃, ha, ite_false]
  have e1b : ex C w₁ b = 0 := by simp only [ex, hw₁, true_or, ite_true]; exact hrmean
  have e2b : ex C w₂ b = 0 := by simp [ex, hw₂, hbc]
  have e2c : ex C w₂ c = 0 := by simp only [ex, hw₂, ite_true]; exact hrmean
  have e3c : ex C w₃ c = 0 := by simp [ex, hw₃]

  have hnot : ¬ ∃ a, cap a ∧ OwnPair C a w₁ w₃ := by
    rintro ⟨a, -, h⟩
    by_cases ha : a = b
    · have := h s₀ c (by rw [ha]; exact hcb)
      simp only [hw₁, hw₃, or_true, ite_true] at this
      exact hr0 this
    · have := h s₀ b (fun e => ha e.symm)
      simp only [hw₁, hw₃, true_or, ite_true] at this
      exact hr0 this
  have hnot' : ¬ ∃ a, cap a ∧ OwnPair C a w₃ w₁ := by
    rintro ⟨a, ha, h⟩; exact hnot ⟨a, ha, h.symm⟩

  have jensen : ∀ φ, Chooser φ → ∑ s ∈ C.states, C.prob s * φ (r s) ≤ φ 0 := by
    intro φ hφ
    have := hφ.2.le_map_sum (t := C.states) (w := C.prob) (p := r) (fun s _ => (C.prob_pos s).le) hP
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at this
    rw [hrmean] at this
    exact this
  have hval : ∀ T φ, Contract.valueP C T φ w₁ =
      ∑ a ∈ W.upto T, C.chance a * (if a = b ∨ a = c then ∑ s ∈ C.states, C.prob s * φ (r s) else φ 0) := by
    intro T φ
    rw [VeilRobust.valueP_eq_beings]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    by_cases h : a = b ∨ a = c
    · simp only [hw₁, h, ite_true]
    · simp only [hw₁, h, ite_false, ← Finset.sum_mul, hP, one_mul]
  have hval3 : ∀ T φ, Contract.valueP C T φ w₃ = ∑ a ∈ W.upto T, C.chance a * φ 0 := by
    intro T φ
    rw [VeilRobust.valueP_eq_beings]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hw₃, ← Finset.sum_mul, hP, one_mul]
  have pref31 : Contract.PrefersP C w₃ w₁ := Contract.PrefersP.of_forall fun T φ hφ => by
    rw [hval, hval3]
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos a).le
    split_ifs
    · exact jensen φ hφ
    · exact le_rfl
  have hneg : ∑ s ∈ C.states, C.prob s * min (r s) 0 < 0 := by
    have hle : ∀ s ∈ C.states, C.prob s * min (r s) 0 ≤ 0 := fun s _ =>
      mul_nonpos_of_nonneg_of_nonpos (C.prob_pos s).le (min_le_right _ _)
    have h1 : C.prob s₁ * min (r s₁) 0 < 0 := by
      have : r s₁ = -p := by simp only [hr, Ne.symm hs, ite_false]; ring
      rw [this, min_eq_left (by linarith)]
      exact mul_neg_of_pos_of_neg (C.prob_pos s₁) (by linarith)
    calc ∑ s ∈ C.states, C.prob s * min (r s) 0 < ∑ s ∈ C.states, (0 : ℝ) :=
          Finset.sum_lt_sum hle ⟨s₁, C.mem_states s₁, h1⟩
      _ = 0 := by simp
  have strict31 : ∀ᶠ T in atTop, Contract.valueP C T (fun x => min x 0) w₁ <
      Contract.valueP C T (fun x => min x 0) w₃ := by
    refine (eventually_ge_atTop (W.gen b)).mono fun T hT => ?_
    rw [hval, hval3]
    refine Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos a).le)
      ⟨b, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.chance_pos b)⟩
    · split_ifs
      · exact jensen _ (chooser_min 0)
      · exact le_rfl
    · simp only [true_or, ite_true, min_self]; exact hneg
  have sup31 : Contract.SuperiorP C w₃ w₁ := ⟨pref31, _, chooser_min 0, strict31⟩
  refine ⟨w₁, w₂, w₃, ?_, ?_, ?_, ?_, ?_, ?_, sup31⟩
  · exact (hybrid_own_iff hb o12).2 (by rw [e1b, e2b])
  · exact (hybrid_own_iff hb o12.symm).2 (by rw [e1b, e2b])
  · exact (hybrid_own_iff hc o23).2 (by rw [e2c, e3c])
  · exact (hybrid_own_iff hc o23.symm).2 (by rw [e2c, e3c])
  · exact (hybrid_off_own hnot').2 pref31
  · rw [hybrid_off_own hnot]
    intro hp13
    obtain ⟨T, h1, h2⟩ := ((hp13.apply _ (chooser_min 0)).and strict31).exists
    linarith

noncomputable def pos (C : Contract W) (cap : W.Being → Prop) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ)
    (b : W.Being) : ℝ :=
  if cap b then φ (ex C w b) else ∑ s ∈ C.states, C.prob s * φ (w s b)

noncomputable def valueH (C : Contract W) (cap : W.Being → Prop) (T : ℕ) (φ : ℝ → ℝ)
    (w : C.State → W.Being → ℝ) : ℝ :=
  ∑ b ∈ W.upto T, C.chance b * pos C cap φ w b

def PrefersH (C : Contract W) (cap : W.Being → Prop) (w w' : C.State → W.Being → ℝ) : Prop :=
  ∀ᶠ T in atTop, ∀ φ, Chooser φ → valueH C cap T φ w' ≤ valueH C cap T φ w

def SuperiorH (C : Contract W) (cap : W.Being → Prop) (w w' : C.State → W.Being → ℝ) : Prop :=
  PrefersH C cap w w' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, valueH C cap T φ w' < valueH C cap T φ w

noncomputable def flat (C : Contract W) (cap : W.Being → Prop) (w : C.State → W.Being → ℝ) :
    C.State → W.Being → ℝ :=
  fun s b => if cap b then ex C w b else w s b

variable {cap : W.Being → Prop}

theorem prefersH_refl (w : C.State → W.Being → ℝ) : PrefersH C cap w w :=
  Filter.Eventually.of_forall fun _ _ _ => le_rfl

theorem prefersH_trans {w₁ w₂ w₃ : C.State → W.Being → ℝ} (h₁ : PrefersH C cap w₁ w₂)
    (h₂ : PrefersH C cap w₂ w₃) : PrefersH C cap w₁ w₃ :=
  (h₁.and h₂).mono fun _ hT φ hφ => (hT.2 φ hφ).trans (hT.1 φ hφ)

theorem superiorH_irrefl (w : C.State → W.Being → ℝ) : ¬ SuperiorH C cap w w := by
  rintro ⟨-, φ, -, h⟩
  obtain ⟨T, hT⟩ := h.exists
  exact lt_irrefl _ hT

theorem valueH_all (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) :
    valueH C (fun _ => True) T φ w = VeilRobust.valueA C T φ w := by
  unfold valueH VeilRobust.valueA pos ex
  simp only [ite_true]

theorem prefersH_all_iff {w w' : C.State → W.Being → ℝ} :
    PrefersH C (fun _ => True) w w' ↔ VeilRobust.PrefersA C w w' := by
  unfold PrefersH VeilRobust.PrefersA
  simp only [valueH_all]

theorem valueH_none (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) :
    valueH C (fun _ => False) T φ w = Contract.valueP C T φ w := by
  rw [VeilRobust.valueP_eq_beings]
  unfold valueH pos
  simp only [ite_false]

theorem pos_of_sure (hP : ∑ s ∈ C.states, C.prob s = 1) {φ : ℝ → ℝ} {w : C.State → W.Being → ℝ} {b : W.Being}
    (h : cap b → ∀ s s', w s b = w s' b) : pos C cap φ w b = ∑ s ∈ C.states, C.prob s * φ (w s b) := by
  unfold pos
  split_ifs with hb
  · rw [show ∑ s ∈ C.states, C.prob s * φ (w s b) = ∑ s ∈ C.states, C.prob s * φ (ex C w b) from
      Finset.sum_congr rfl fun s _ => by rw [← col_eq_ex hP (h hb) s], ← Finset.sum_mul, hP, one_mul]
  · rfl

theorem valueH_sure (hP : ∑ s ∈ C.states, C.prob s = 1) {w : C.State → W.Being → ℝ} (h : SureAt C cap w)
    (T : ℕ) (φ : ℝ → ℝ) : valueH C cap T φ w = Contract.valueP C T φ w := by
  rw [VeilRobust.valueP_eq_beings]
  exact Finset.sum_congr rfl fun b _ => by rw [pos_of_sure hP (h b)]

theorem ex_flat (hP : ∑ s ∈ C.states, C.prob s = 1) (w : C.State → W.Being → ℝ) (b : W.Being) :
    ex C (flat C cap w) b = ex C w b := by
  by_cases hb : cap b
  · exact ex_const hP _ fun s => by simp only [flat, hb, ite_true]
  · simp only [ex, flat, hb, ite_false]

theorem flat_sure (w : C.State → W.Being → ℝ) : SureAt C cap (flat C cap w) := by
  intro b hb s s'
  simp only [flat, hb, ite_true]

theorem valueH_flat (hP : ∑ s ∈ C.states, C.prob s = 1) (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) :
    valueH C cap T φ (flat C cap w) = valueH C cap T φ w := by
  unfold valueH
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  unfold pos
  split_ifs with hb
  · rw [ex_flat hP]
  · simp only [flat, hb, ite_false]

theorem valueH_eq_flat (hP : ∑ s ∈ C.states, C.prob s = 1) (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) :
    valueH C cap T φ w = Contract.valueP C T φ (flat C cap w) := by
  rw [← valueH_flat hP, valueH_sure hP (flat_sure w)]

theorem prefersH_iff_flat (hP : ∑ s ∈ C.states, C.prob s = 1) {w w' : C.State → W.Being → ℝ} :
    PrefersH C cap w w' ↔ Contract.PrefersP C (flat C cap w) (flat C cap w') := by
  unfold PrefersH Contract.PrefersP
  simp only [valueH_eq_flat hP]

theorem prefersH_iff_of_sure (hP : ∑ s ∈ C.states, C.prob s = 1) {w w' : C.State → W.Being → ℝ}
    (hw : SureAt C cap w) (hw' : SureAt C cap w') : PrefersH C cap w w' ↔ Contract.PrefersP C w w' := by
  unfold PrefersH Contract.PrefersP
  simp only [valueH_sure hP hw, valueH_sure hP hw']

theorem valueH_sub_own {b : W.Being} {w w' : C.State → W.Being → ℝ} (h : OwnPair C b w w') {T : ℕ}
    (hT : W.gen b ≤ T) (φ : ℝ → ℝ) :
    valueH C cap T φ w - valueH C cap T φ w' = C.chance b * (pos C cap φ w b - pos C cap φ w' b) := by
  unfold valueH
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem b (W.mem_upto.2 hT)]
  · ring
  · intro a _ ha
    have : pos C cap φ w a = pos C cap φ w' a := by
      unfold pos ex
      simp only [h _ a ha]
    rw [this]; ring

theorem prefersH_own_iff {b : W.Being} (hb : cap b) {w w' : C.State → W.Being → ℝ} (h : OwnPair C b w w') :
    PrefersH C cap w w' ↔ ex C w' b ≤ ex C w b := by
  constructor
  · intro hp
    obtain ⟨T, hT, hge⟩ := ((hp.mono fun T hT => hT id chooser_id).and (eventually_ge_atTop (W.gen b))).exists
    have e := valueH_sub_own (cap := cap) h hge id
    simp only [pos, hb, ite_true, id] at e
    by_contra hn
    push Not at hn
    have : C.chance b * (ex C w b - ex C w' b) < 0 := mul_neg_of_pos_of_neg (C.chance_pos b) (by linarith)
    linarith
  · intro hle
    refine (eventually_ge_atTop (W.gen b)).mono fun T hT φ hφ => ?_
    have e := valueH_sub_own (cap := cap) h hT φ
    simp only [pos, hb, ite_true] at e
    have : 0 ≤ C.chance b * (φ (ex C w b) - φ (ex C w' b)) :=
      mul_nonneg (C.chance_pos b).le (sub_nonneg.2 (hφ.1 hle))
    linarith

theorem incapable_iff {b : W.Being} (hb : ¬ cap b) {w w' : C.State → W.Being → ℝ} (h : OwnPair C b w w') :
    PrefersH C cap w w' ↔ ∀ φ, Chooser φ →
      ∑ s ∈ C.states, C.prob s * φ (w' s b) ≤ ∑ s ∈ C.states, C.prob s * φ (w s b) := by
  constructor
  · intro hp φ hφ
    obtain ⟨T, hT, hge⟩ := ((hp.mono fun T hT => hT φ hφ).and (eventually_ge_atTop (W.gen b))).exists
    have e := valueH_sub_own (cap := cap) h hge φ
    simp only [pos, hb, ite_false] at e
    by_contra hn
    push Not at hn
    have : C.chance b * (∑ s ∈ C.states, C.prob s * φ (w s b) - ∑ s ∈ C.states, C.prob s * φ (w' s b)) < 0 :=
      mul_neg_of_pos_of_neg (C.chance_pos b) (by linarith)
    linarith
  · intro hd
    refine (eventually_ge_atTop (W.gen b)).mono fun T hT φ hφ => ?_
    have e := valueH_sub_own (cap := cap) h hT φ
    simp only [pos, hb, ite_false] at e
    have : 0 ≤ C.chance b * (∑ s ∈ C.states, C.prob s * φ (w s b) - ∑ s ∈ C.states, C.prob s * φ (w' s b)) :=
      mul_nonneg (C.chance_pos b).le (sub_nonneg.2 (hd φ hφ))
    linarith

theorem prefersH_tie {b : W.Being} (hb : cap b) {w w' : C.State → W.Being → ℝ} (h : OwnPair C b w w')
    (he : ex C w b = ex C w' b) : PrefersH C cap w w' ∧ PrefersH C cap w' w :=
  ⟨(prefersH_own_iff hb h).2 he.ge, (prefersH_own_iff hb h.symm).2 he.le⟩

noncomputable def part (C : Contract W) (cap : W.Being → Prop) (F : Finset W.Being) (w : C.State → W.Being → ℝ) :
    C.State → W.Being → ℝ :=
  fun s a => if cap a ∧ a ∈ F then ex C w a else w s a

theorem part_empty (w : C.State → W.Being → ℝ) : part C cap ∅ w = w := by
  funext s a; simp [part]

theorem part_eq_flat (hP : ∑ s ∈ C.states, C.prob s = 1) {F : Finset W.Being} {w : C.State → W.Being → ℝ}
    (hw : RiskyIn C cap F w) : part C cap F w = flat C cap w := by
  funext s a
  unfold part flat
  by_cases ha : cap a
  · by_cases hF : a ∈ F
    · simp only [ha, hF, and_self, ite_true]
    · simp only [ha, hF, and_false, ite_false, ite_true]
      exact col_eq_ex hP (hw a ha hF) s
  · simp only [ha, false_and, ite_false]

theorem tie_flat (hP : ∑ s ∈ C.states, C.prob s = 1)
    (R : (C.State → W.Being → ℝ) → (C.State → W.Being → ℝ) → Prop) (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (h1 : ∀ b, cap b → ∀ w w', OwnPair C b w w' → ex C w b = ex C w' b → R w w')
    {F : Finset W.Being} {w : C.State → W.Being → ℝ} (hw : RiskyIn C cap F w) :
    R w (flat C cap w) ∧ R (flat C cap w) w := by
  rw [← part_eq_flat hP hw]
  clear hw
  induction F using Finset.induction_on with
  | empty => rw [part_empty]; exact ⟨hrefl w, hrefl w⟩
  | insert a F haF ih =>
    by_cases ha : cap a
    · have own : OwnPair C a (part C cap F w) (part C cap (insert a F) w) := by
        intro s x hx
        simp only [part, Finset.mem_insert, hx, false_or]
      have hm : ex C (part C cap F w) a = ex C (part C cap (insert a F) w) a := by
        rw [ex_const hP (ex C w a) (w := part C cap (insert a F) w) (fun s => by simp [part, ha])]
        simp only [ex, part, haF, and_false, ite_false]
      exact ⟨htrans _ _ _ ih.1 (h1 a ha _ _ own hm), htrans _ _ _ (h1 a ha _ _ own.symm hm.symm) ih.2⟩
    · have e : part C cap (insert a F) w = part C cap F w := by
        funext s x
        by_cases hx : x = a
        · subst hx; simp only [part, ha, false_and, ite_false]
        · simp only [part, Finset.mem_insert, hx, false_or]
      rw [e]; exact ih

theorem unique (hP : ∑ s ∈ C.states, C.prob s = 1)
    (R : (C.State → W.Being → ℝ) → (C.State → W.Being → ℝ) → Prop) (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (h1 : ∀ b, cap b → ∀ w w', OwnPair C b w w' → ex C w b = ex C w' b → R w w')
    (h2 : ∀ w w', SureAt C cap w → SureAt C cap w' → (R w w' ↔ Contract.PrefersP C w w'))
    {w w' : C.State → W.Being → ℝ} {F F' : Finset W.Being} (hw : RiskyIn C cap F w) (hw' : RiskyIn C cap F' w') :
    R w w' ↔ PrefersH C cap w w' := by
  obtain ⟨a1, a2⟩ := tie_flat hP R hrefl htrans h1 hw
  obtain ⟨b1, b2⟩ := tie_flat hP R hrefl htrans h1 hw'
  rw [prefersH_iff_flat hP, ← h2 _ _ (flat_sure w) (flat_sure w')]
  exact ⟨fun h => htrans _ _ _ a2 (htrans _ _ _ h b1), fun h => htrans _ _ _ a1 (htrans _ _ _ h b2)⟩

theorem prefersH_isHybrid (hP : ∑ s ∈ C.states, C.prob s = 1) :
    (∀ x, PrefersH C cap x x) ∧
    (∀ x y z, PrefersH C cap x y → PrefersH C cap y z → PrefersH C cap x z) ∧
    (∀ b, cap b → ∀ w w', OwnPair C b w w' → ex C w b = ex C w' b → PrefersH C cap w w') ∧
    (∀ w w', SureAt C cap w → SureAt C cap w' → (PrefersH C cap w w' ↔ Contract.PrefersP C w w')) :=
  ⟨prefersH_refl, fun _ _ _ => prefersH_trans, fun _ hb _ _ h he => (prefersH_tie hb h he).1,
    fun _ _ hw hw' => prefersH_iff_of_sure hP hw hw'⟩

theorem unique_exante (hP : ∑ s ∈ C.states, C.prob s = 1)
    (R : (C.State → W.Being → ℝ) → (C.State → W.Being → ℝ) → Prop) (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (h1 : ∀ b w w', OwnPair C b w w' → ex C w b = ex C w' b → R w w')
    (h2 : ∀ w w', SureAt C (fun _ => True) w → SureAt C (fun _ => True) w' → (R w w' ↔ Contract.PrefersP C w w'))
    {w w' : C.State → W.Being → ℝ} {F F' : Finset W.Being} (hw : RiskyIn C (fun _ => True) F w)
    (hw' : RiskyIn C (fun _ => True) F' w') : R w w' ↔ VeilRobust.PrefersA C w w' := by
  rw [← prefersH_all_iff]
  exact unique hP R hrefl htrans (fun b _ => h1 b) h2 hw hw'

theorem post_le_hybrid (hP : ∑ s ∈ C.states, C.prob s = 1) {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ)
    (w : C.State → W.Being → ℝ) : Contract.valueP C T φ w ≤ valueH C cap T φ w := by
  rw [VeilRobust.valueP_eq_beings]
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
  unfold pos
  split_ifs
  · have := hφ.2.le_map_sum (t := C.states) (w := C.prob) (p := fun s => w s b)
      (fun s _ => (C.prob_pos s).le) hP (fun _ _ => Set.mem_univ _)
    simpa [smul_eq_mul, ex] using this
  · exact le_rfl

theorem prefersH_of_prefersP_sure (hP : ∑ s ∈ C.states, C.prob s = 1) {w w' : C.State → W.Being → ℝ}
    (hw' : SureAt C cap w') (h : Contract.PrefersP C w w') : PrefersH C cap w w' :=
  h.mono fun T hT φ hφ => by
    rw [valueH_sure hP hw']; exact (hT φ hφ).trans (post_le_hybrid hP hφ T w)

theorem superiorH_of_superiorP_sure (hP : ∑ s ∈ C.states, C.prob s = 1) {w w' : C.State → W.Being → ℝ}
    (hw' : SureAt C cap w') (h : Contract.SuperiorP C w w') : SuperiorH C cap w w' := by
  obtain ⟨h1, φ, hφ, h2⟩ := h
  refine ⟨prefersH_of_prefersP_sure hP hw' h1, φ, hφ, h2.mono fun T hT => ?_⟩
  rw [valueH_sure hP hw']; exact lt_of_lt_of_le hT (post_le_hybrid hP hφ T w)

theorem superiorH_of_pareto {w w' : C.State → W.Being → ℝ} (h1 : ∀ s b, w' s b ≤ w s b)
    (h2 : ∃ s b, w' s b < w s b) : SuperiorH C cap w w' := by
  have hpos : ∀ φ, Chooser φ → ∀ b, pos C cap φ w' b ≤ pos C cap φ w b := by
    intro φ hφ b
    unfold pos ex
    split_ifs
    · exact hφ.1 (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h1 s b) (C.prob_pos s).le)
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h1 s b)) (C.prob_pos s).le
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hpos φ hφ b) (C.chance_pos b).le, id, chooser_id, ?_⟩
  obtain ⟨s₀, b₀, hlt⟩ := h2
  refine (eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hpos id chooser_id b) (C.chance_pos b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.chance_pos b₀)⟩
  have hs : ∑ s ∈ C.states, C.prob s * w' s b₀ < ∑ s ∈ C.states, C.prob s * w s b₀ :=
    Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (h1 s b₀) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left hlt (C.prob_pos s₀)⟩
  unfold pos ex
  split_ifs
  · exact hs
  · exact hs

section Common

variable {K : Type*}

noncomputable def cmean (C : Contract W) (κ : W.Being → C.State → K) (w : C.State → W.Being → ℝ) (s : C.State)
    (b : W.Being) : ℝ :=
  (∑ s' ∈ C.states.filter (fun s' => κ b s' = κ b s), C.prob s' * w s' b) /
    ∑ s' ∈ C.states.filter (fun s' => κ b s' = κ b s), C.prob s'

noncomputable def valueK (C : Contract W) (κ : W.Being → C.State → K) (T : ℕ) (φ : ℝ → ℝ)
    (w : C.State → W.Being → ℝ) : ℝ :=
  Contract.valueP C T φ (cmean C κ w)

def PrefersK (C : Contract W) (κ : W.Being → C.State → K) (w w' : C.State → W.Being → ℝ) : Prop :=
  ∀ᶠ T in atTop, ∀ φ, Chooser φ → valueK C κ T φ w' ≤ valueK C κ T φ w

theorem prefersK_refl (κ : W.Being → C.State → K) (w : C.State → W.Being → ℝ) : PrefersK C κ w w :=
  Filter.Eventually.of_forall fun _ _ _ => le_rfl

theorem prefersK_trans {κ : W.Being → C.State → K} {w₁ w₂ w₃ : C.State → W.Being → ℝ}
    (h₁ : PrefersK C κ w₁ w₂) (h₂ : PrefersK C κ w₂ w₃) : PrefersK C κ w₁ w₃ :=
  (h₁.and h₂).mono fun _ hT φ hφ => (hT.2 φ hφ).trans (hT.1 φ hφ)

theorem valueK_idio {κ : W.Being → C.State → K} {b : W.Being} {w w' : C.State → W.Being → ℝ}
    (h : OwnPair C b w w') (hm : ∀ s, cmean C κ w s b = cmean C κ w' s b) (T : ℕ) (φ : ℝ → ℝ) :
    valueK C κ T φ w = valueK C κ T φ w' := by
  unfold valueK Contract.valueP
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a = b
  · rw [ha, hm s]
  · unfold cmean
    simp only [h _ a ha]

theorem valueK_inj {κ : W.Being → C.State → K} (hκ : ∀ b, Function.Injective (κ b)) (T : ℕ) (φ : ℝ → ℝ)
    (w : C.State → W.Being → ℝ) : valueK C κ T φ w = Contract.valueP C T φ w := by
  have : cmean C κ w = w := by
    funext s b
    unfold cmean
    have hf : C.states.filter (fun s' => κ b s' = κ b s) = {s} := by
      ext s'
      simp only [Finset.mem_filter, Finset.mem_singleton, C.mem_states, true_and]
      exact ⟨fun h => hκ b h, fun h => h ▸ rfl⟩
    rw [hf, Finset.sum_singleton, Finset.sum_singleton]
    exact mul_div_cancel_left₀ _ (C.prob_pos s).ne'
  unfold valueK; rw [this]

theorem valueK_const (hP : ∑ s ∈ C.states, C.prob s = 1) {κ : W.Being → C.State → K}
    (hκ : ∀ b s s', κ b s = κ b s') (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) :
    valueK C κ T φ w = VeilRobust.valueA C T φ w := by
  have : cmean C κ w = fun _ b => ex C w b := by
    funext s b
    unfold cmean
    have hf : C.states.filter (fun s' => κ b s' = κ b s) = C.states :=
      Finset.filter_true_of_mem fun s' _ => hκ b s' s
    rw [hf, hP, div_one]; rfl
  unfold valueK; rw [this, VeilRobust.valueP_eq_beings]
  unfold VeilRobust.valueA ex
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, hP, one_mul]

end Common

theorem exante_of_acceptance (hP : ∑ s ∈ C.states, C.prob s = 1)
    (own : W.Being → (C.State → ℝ) → (C.State → ℝ) → Prop)
    (hvnm : ∀ b, cap b → ∀ x y : C.State → ℝ,
      own b x y ↔ ∑ s ∈ C.states, C.prob s * y s ≤ ∑ s ∈ C.states, C.prob s * x s)
    (R : (C.State → W.Being → ℝ) → (C.State → W.Being → ℝ) → Prop) (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (haccept : ∀ b, cap b → ∀ w w', OwnPair C b w w' → (R w w' ↔ own b (fun s => w s b) (fun s => w' s b)))
    (h2 : ∀ w w', SureAt C cap w → SureAt C cap w' → (R w w' ↔ Contract.PrefersP C w w'))
    {w w' : C.State → W.Being → ℝ} {F F' : Finset W.Being} (hw : RiskyIn C cap F w) (hw' : RiskyIn C cap F' w') :
    R w w' ↔ PrefersH C cap w w' := by
  refine unique hP R hrefl htrans (fun b hb x y hxy he => ?_) h2 hw hw'
  rw [haccept b hb x y hxy, hvnm b hb]
  exact he.ge

section Attitudes

variable {Θ S X Y A : Type*} [Fintype Θ] [Fintype S]

noncomputable def ownVal (q : S → ℝ) (u : A → S → ℝ) (σ : S → X) (ψ : ℝ → ℝ) (r : X → A) : ℝ :=
  ∑ s, q s * ψ (u (r (σ s)) s)

def OwnBest (q : S → ℝ) (u : A → S → ℝ) (σ : S → X) (ψ : ℝ → ℝ) (r : X → A) : Prop :=
  ∀ r' : X → A, ownVal q u σ ψ r' ≤ ownVal q u σ ψ r

theorem liberty_beats_official (q : S → ℝ) (u : A → S → ℝ) (σ : S → X) (ψ : Θ → ℝ → ℝ) (rs : Θ → X → A)
    (hbest : ∀ θ, OwnBest q u σ (ψ θ) (rs θ)) (g : X → Y) (d : Y → A) (π : Θ → ℝ) (hπ : ∀ θ, 0 ≤ π θ)
    (Φ : ℝ → ℝ) (hΦ : Monotone Φ) :
    ∑ θ, π θ * Φ (ownVal q u σ (ψ θ) (fun x => d (g x))) ≤ ∑ θ, π θ * Φ (ownVal q u σ (ψ θ) (rs θ)) :=
  Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hΦ (hbest θ _)) (hπ θ)

theorem liberty_strict (q : S → ℝ) (u : A → S → ℝ) (σ : S → X) (ψ : Θ → ℝ → ℝ) (rs : Θ → X → A)
    (hbest : ∀ θ, OwnBest q u σ (ψ θ) (rs θ)) (g : X → Y) (d : Y → A) (π : Θ → ℝ) (hπ : ∀ θ, 0 ≤ π θ) {θ₀ : Θ}
    (hπ₀ : 0 < π θ₀) (hlt : ownVal q u σ (ψ θ₀) (fun x => d (g x)) < ownVal q u σ (ψ θ₀) (rs θ₀)) :
    ∑ θ, π θ * ownVal q u σ (ψ θ) (fun x => d (g x)) < ∑ θ, π θ * ownVal q u σ (ψ θ) (rs θ) :=
  Finset.sum_lt_sum (fun θ _ => mul_le_mul_of_nonneg_left (hbest θ _) (hπ θ))
    ⟨θ₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt hπ₀⟩

theorem contractor_prefers_fixed :
    let u : Bool → Bool → ℝ := fun a s => if a then (if s then 3 else -1) else 0
    let q : Bool → ℝ := fun _ => 1 / 2
    let σ : Bool → Unit := fun _ => ()
    OwnBest q u σ id (fun _ => true) ∧
      ownVal q u σ (fun x => min x 0) (fun _ => true) < ownVal q u σ (fun x => min x 0) (fun _ => false) := by
  intro u q σ
  refine ⟨fun r' => ?_, ?_⟩
  · simp only [ownVal, u, q, σ, id, Fintype.sum_bool]
    cases r' () <;> norm_num
  · simp only [ownVal, u, q, Fintype.sum_bool]
    norm_num

end Attitudes

def HExcused (C : Contract W) (cap : W.Being → Prop) (l l' : C.Law) : Prop :=
  PrefersH C cap (C.welfare l) (C.welfare l')

def HybridProtects (C : Contract W) (cap : W.Being → Prop) (l : C.Law) : Prop :=
  ∀ l' ∈ C.feasible, Contract.VSuperior C l' l → HExcused C cap l l'

structure ValidChoice (C : Contract W) (lC lL : C.Law) (b : W.Being) where
  X : Type
  Y : Type
  A : Type
  u : A → C.State → ℝ
  sigA : C.State → X
  sigO : C.State → Y
  official : Y → A
  own : X → A
  welfC : ∀ s, C.welfare lC s b = u (official (sigO s)) s
  welfL : ∀ s, C.welfare lL s b = u (own (sigA s)) s
  others : ∀ s c, c ≠ b → C.welfare lC s c = C.welfare lL s c
  garbled : ∃ g : X → Y, ∀ s, sigO s = g (sigA s)

  ownOptimal : ∀ r : X → A, ∑ s ∈ C.states, C.prob s * u (r (sigA s)) s ≤
    ∑ s ∈ C.states, C.prob s * u (own (sigA s)) s

theorem ValidChoice.ex_le {lC lL : C.Law} {b : W.Being} (D : ValidChoice C lC lL b) :
    ex C (C.welfare lC) b ≤ ex C (C.welfare lL) b := by
  obtain ⟨g, hg⟩ := D.garbled
  have h := D.ownOptimal (fun x => D.official (g x))
  unfold ex
  simp only [D.welfC, D.welfL, hg]
  exact h

theorem ValidChoice.ownPair {lC lL : C.Law} {b : W.Being} (D : ValidChoice C lC lL b) :
    OwnPair C b (C.welfare lL) (C.welfare lC) :=
  fun s c hc => (D.others s c hc).symm

theorem consent_excused {lC lL : C.Law} {b : W.Being} (hb : cap b) (D : ValidChoice C lC lL b) :
    HExcused C cap lL lC :=
  (prefersH_own_iff hb D.ownPair).2 D.ex_le

theorem hybridProtects_of_valid {lL : C.Law}
    (h : ∀ l' ∈ C.feasible, Contract.VSuperior C l' lL → ∃ b, cap b ∧ Nonempty (ValidChoice C l' lL b)) :
    HybridProtects C cap lL := by
  intro l' hl' hs
  obtain ⟨b, hb, ⟨D⟩⟩ := h l' hl' hs
  exact consent_excused hb D

theorem not_excused_of_own_lt {b : W.Being} (hb : cap b) {w w' : C.State → W.Being → ℝ} (h : OwnPair C b w w')
    (hlt : ex C w b < ex C w' b) : ¬ PrefersH C cap w w' := fun hp =>
  absurd ((prefersH_own_iff hb h).1 hp) (not_le.2 hlt)

theorem post_not_prefers_of_downside {b : W.Being} {w w' : C.State → W.Being → ℝ} (h : OwnPair C b w w') {w₀ : ℝ}
    (hsure : ∀ s, w' s b = w₀) {s₀ : C.State} (hdown : w s₀ b < w₀) : ¬ Contract.PrefersP C w w' := by
  intro hp
  obtain ⟨T, hT, hge⟩ := ((hp.apply _ (chooser_min w₀)).and (eventually_ge_atTop (W.gen b))).exists
  rw [VeilRobust.valueP_eq_beings, VeilRobust.valueP_eq_beings] at hT
  have hsplit : ∀ v : C.State → W.Being → ℝ, ∑ a ∈ W.upto T, C.chance a *
      ∑ s ∈ C.states, C.prob s * min (v s a) w₀ = C.chance b * ∑ s ∈ C.states, C.prob s * min (v s b) w₀ +
      ∑ a ∈ (W.upto T).erase b, C.chance a * ∑ s ∈ C.states, C.prob s * min (v s a) w₀ := fun v =>
    (Finset.add_sum_erase _ _ (W.mem_upto.2 hge)).symm
  rw [hsplit, hsplit] at hT
  have hrest : ∑ a ∈ (W.upto T).erase b, C.chance a * ∑ s ∈ C.states, C.prob s * min (w s a) w₀ =
      ∑ a ∈ (W.upto T).erase b, C.chance a * ∑ s ∈ C.states, C.prob s * min (w' s a) w₀ :=
    Finset.sum_congr rfl fun a ha => by
      simp only [h _ a (Finset.ne_of_mem_erase ha)]
  have h1 : ∑ s ∈ C.states, C.prob s * min (w' s b) w₀ = ∑ s ∈ C.states, C.prob s * w₀ :=
    Finset.sum_congr rfl fun s _ => by rw [hsure s, min_self]
  have h2 : ∑ s ∈ C.states, C.prob s * min (w s b) w₀ < ∑ s ∈ C.states, C.prob s * w₀ := by
    refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
    rw [min_eq_left hdown.le]; exact hdown
  have := mul_lt_mul_of_pos_left h2 (C.chance_pos b)
  rw [hrest, h1] at hT
  linarith

theorem freeSolo_derived {b : W.Being} (hb : cap b) {w w' : C.State → W.Being → ℝ} (h : OwnPair C b w w')
    {w₀ : ℝ} (hsure : ∀ s, w' s b = w₀) (hP : ∑ s ∈ C.states, C.prob s = 1) (hmean : w₀ ≤ ex C w b)
    {s₀ : C.State} (hdown : w s₀ b < w₀) : PrefersH C cap w w' ∧ ¬ Contract.PrefersP C w w' :=
  ⟨(prefersH_own_iff hb h).2 (by rw [ex_const hP w₀ hsure]; exact hmean),
    post_not_prefers_of_downside h hsure hdown⟩

theorem slope_compare {φ : ℝ → ℝ} (hφ : Chooser φ) {t y d g : ℝ} (hy : y ≤ t) (hd : 0 < d) (hg : 0 < g) :
    g * (φ (t + d) - φ t) ≤ d * (φ y - φ (y - g)) := by
  have := Chooser.secant_le hφ (x₁ := y - g) (y₁ := y) (x₂ := t) (y₂ := t + d) (by linarith) (by linarith)
    (by linarith) (by linarith)
  linarith

theorem valueH_diff {wM wU : C.State → W.Being → ℝ} {b : W.Being} {F : Finset W.Being} (hbF : b ∉ F)
    (hrest : ∀ a, a ≠ b → a ∉ F → ∀ φ : ℝ → ℝ, pos C cap φ wM a = pos C cap φ wU a) {T : ℕ}
    (hT : ∀ a ∈ insert b F, W.gen a ≤ T) (φ : ℝ → ℝ) :
    valueH C cap T φ wM - valueH C cap T φ wU =
      C.chance b * (pos C cap φ wM b - pos C cap φ wU b) +
        ∑ f ∈ F, C.chance f * (pos C cap φ wM f - pos C cap φ wU f) := by
  unfold valueH
  rw [← Finset.sum_sub_distrib]
  have hsub : insert b F ⊆ W.upto T := fun a ha => W.mem_upto.2 (hT a ha)
  rw [← Finset.sum_subset hsub (fun a _ ha => by
    have hab : a ≠ b := fun e => ha (e ▸ Finset.mem_insert_self _ _)
    have haF : a ∉ F := fun e => ha (Finset.mem_insert_of_mem e)
    rw [hrest a hab haF φ]; ring)]
  rw [Finset.sum_insert hbF]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun f _ => by ring

theorem mandate_prefersH {wM wU : C.State → W.Being → ℝ} {b : W.Being} {F : Finset W.Being} (hbF : b ∉ F)
    (hcb : cap b) (hcF : ∀ f ∈ F, cap f) {d : ℝ} {g : W.Being → ℝ} (hd : 0 ≤ d) (hg : ∀ f ∈ F, 0 ≤ g f)
    (hb : ex C wU b = ex C wM b + d) (hf : ∀ f ∈ F, ex C wU f = ex C wM f - g f)
    (hord : ∀ f ∈ F, ex C wM f ≤ ex C wM b)
    (hrest : ∀ a, a ≠ b → a ∉ F → ∀ φ : ℝ → ℝ, pos C cap φ wM a = pos C cap φ wU a)
    (hbud : C.chance b * d ≤ ∑ f ∈ F, C.chance f * g f) : PrefersH C cap wM wU := by
  have hev : ∀ᶠ T in atTop, ∀ a ∈ insert b F, W.gen a ≤ T :=
    (Filter.eventually_all_finset _).2 fun a _ => eventually_ge_atTop _
  refine hev.mono fun T hT φ hφ => ?_
  have hB : pos C cap φ wM b - pos C cap φ wU b = φ (ex C wM b) - φ (ex C wM b + d) := by
    simp only [pos, hcb, ite_true, hb]
  have hF : ∀ f ∈ F, pos C cap φ wM f - pos C cap φ wU f = φ (ex C wM f) - φ (ex C wM f - g f) := by
    intro f hfF; simp only [pos, hcF f hfF, ite_true, hf f hfF]
  have e : valueH C cap T φ wM - valueH C cap T φ wU = C.chance b * (φ (ex C wM b) - φ (ex C wM b + d)) +
      ∑ f ∈ F, C.chance f * (φ (ex C wM f) - φ (ex C wM f - g f)) := by
    rw [valueH_diff (cap := cap) hbF hrest hT φ, hB]
    congr 1
    exact Finset.sum_congr rfl fun f hfF => by rw [hF f hfF]
  suffices 0 ≤ C.chance b * (φ (ex C wM b) - φ (ex C wM b + d)) +
      ∑ f ∈ F, C.chance f * (φ (ex C wM f) - φ (ex C wM f - g f)) by linarith
  rcases hd.lt_or_eq with hd' | hd'
  · set σ := (φ (ex C wM b + d) - φ (ex C wM b)) / d with hσ
    have hσd : σ * d = φ (ex C wM b + d) - φ (ex C wM b) := by rw [hσ]; field_simp
    have hσ0 : 0 ≤ σ := div_nonneg (sub_nonneg.2 (hφ.1 (by linarith))) hd'.le
    have hterm : ∀ f ∈ F, C.chance f * (σ * g f) ≤ C.chance f * (φ (ex C wM f) - φ (ex C wM f - g f)) := by
      intro f hfF
      refine mul_le_mul_of_nonneg_left ?_ (C.chance_pos f).le
      rcases (hg f hfF).lt_or_eq with hgf | hgf
      · have := slope_compare hφ (hord f hfF) hd' hgf
        have : σ * g f * d ≤ (φ (ex C wM f) - φ (ex C wM f - g f)) * d := by
          rw [mul_comm σ, mul_assoc, hσd]; linarith
        exact le_of_mul_le_mul_right this hd'
      · rw [← hgf, mul_zero, sub_zero, sub_self]
    have hsum := Finset.sum_le_sum hterm
    have hs2 : ∑ f ∈ F, C.chance f * (σ * g f) = σ * ∑ f ∈ F, C.chance f * g f := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
    have hb2 : σ * (C.chance b * d) ≤ σ * ∑ f ∈ F, C.chance f * g f := mul_le_mul_of_nonneg_left hbud hσ0
    have : C.chance b * (φ (ex C wM b) - φ (ex C wM b + d)) = - (σ * (C.chance b * d)) := by
      rw [show σ * (C.chance b * d) = C.chance b * (σ * d) by ring, hσd]; ring
    linarith
  · subst hd'
    rw [add_zero, sub_self, mul_zero, zero_add]
    exact Finset.sum_nonneg fun f hfF => mul_nonneg (C.chance_pos f).le
      (sub_nonneg.2 (hφ.1 (by linarith [hg f hfF])))

theorem mandate_superiorH {wM wU : C.State → W.Being → ℝ} {b : W.Being} {F : Finset W.Being} (hbF : b ∉ F)
    (hcb : cap b) (hcF : ∀ f ∈ F, cap f) {d : ℝ} {g : W.Being → ℝ} (hd : 0 ≤ d) (hg : ∀ f ∈ F, 0 ≤ g f)
    (hb : ex C wU b = ex C wM b + d) (hf : ∀ f ∈ F, ex C wU f = ex C wM f - g f)
    (hord : ∀ f ∈ F, ex C wM f ≤ ex C wM b)
    (hrest : ∀ a, a ≠ b → a ∉ F → ∀ φ : ℝ → ℝ, pos C cap φ wM a = pos C cap φ wU a)
    (hbud : C.chance b * d < ∑ f ∈ F, C.chance f * g f) : SuperiorH C cap wM wU := by
  refine ⟨mandate_prefersH hbF hcb hcF hd hg hb hf hord hrest hbud.le, id, chooser_id, ?_⟩
  have hev : ∀ᶠ T in atTop, ∀ a ∈ insert b F, W.gen a ≤ T :=
    (Filter.eventually_all_finset _).2 fun a _ => eventually_ge_atTop _
  refine hev.mono fun T hT => ?_
  have hB : pos C cap id wM b - pos C cap id wU b = -d := by
    simp only [pos, hcb, ite_true, hb, id]; ring
  have hF : ∀ f ∈ F, pos C cap id wM f - pos C cap id wU f = g f := by
    intro f hfF; simp only [pos, hcF f hfF, ite_true, hf f hfF, id]; ring
  have e : valueH C cap T id wM - valueH C cap T id wU = C.chance b * (-d) + ∑ f ∈ F, C.chance f * g f := by
    rw [valueH_diff (cap := cap) hbF hrest hT id, hB]
    congr 1
    exact Finset.sum_congr rfl fun f hfF => by rw [hF f hfF]
  linarith

theorem mandate_tie {b : W.Being} (hb : cap b) {wM wU wL : C.State → W.Being → ℝ} (hMU : OwnPair C b wM wU)
    (hfair : ex C wM b = ex C wU b) (hML : OwnPair C b wL wM) (hown : ex C wM b ≤ ex C wL b) :
    PrefersH C cap wM wU ∧ PrefersH C cap wU wM ∧ PrefersH C cap wL wM :=
  ⟨(prefersH_tie hb hMU hfair).1, (prefersH_tie hb hMU hfair).2, (prefersH_own_iff hb hML).2 hown⟩

theorem floor_transfer (p W₀ L f : ℝ) :
    (1 - p) * W₀ + p * max (W₀ - L) f = (W₀ - p * L) + p * (max (W₀ - L) f - (W₀ - L)) ∧
      0 ≤ max (W₀ - L) f - (W₀ - L) ∧ (max (W₀ - L) f - (W₀ - L) = 0 ↔ f ≤ W₀ - L) := by
  refine ⟨by ring, sub_nonneg.2 (le_max_left _ _), ?_⟩
  rw [sub_eq_zero]
  constructor
  · intro h; rw [← h]; exact le_max_right _ _
  · intro h; exact max_eq_left h

theorem poor_split {m n d g : ℝ} (hd : 0 < d) (hdg : d < g) (hord : m + d < n - g) :
    (m + d) + (n - g) < m + n ∧
      min m (m + d) + min n (m + d) < min (m + d) (m + d) + min (n - g) (m + d) := by
  refine ⟨by linarith, ?_⟩
  rw [min_eq_left (by linarith), min_eq_right (by linarith), min_self, min_eq_right (by linarith)]
  linarith

noncomputable def qD : Fin 2 → ℝ := fun s => if s = 0 then 99 / 100 else 1 / 100

noncomputable def anteD (φ : ℝ → ℝ) (v : Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ b, (1 / 2 : ℝ) * φ (∑ s, qD s * v s b)

noncomputable def postD (φ : ℝ → ℝ) (v : Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ s, ∑ b, qD s * (1 / 2) * φ (v s b)

theorem compelled_donation :
    let N : Fin 2 → Fin 2 → ℝ := fun _ b => if b = 0 then 1 else 0
    let D : Fin 2 → Fin 2 → ℝ := fun s b => if b = 0 then (if s = 0 then 9 / 10 else -10) else 1 / 2
    (∀ φ, Chooser φ → anteD φ N ≤ anteD φ D) ∧ anteD id N < anteD id D ∧
      postD id N < postD id D ∧ postD (fun x => min x 0) D < postD (fun x => min x 0) N := by
  intro N D
  have hN : ∀ φ : ℝ → ℝ, anteD φ N = 1 / 2 * φ 1 + 1 / 2 * φ 0 := fun φ => by
    simp [anteD, N, qD, Fin.sum_univ_two]; norm_num
  have hD : ∀ φ : ℝ → ℝ, anteD φ D = 1 / 2 * φ (1 - 209 / 1000) + 1 / 2 * φ (0 + 1 / 2) := fun φ => by
    simp [anteD, D, qD, Fin.sum_univ_two]; norm_num
  refine ⟨fun φ hφ => ?_, ?_, ?_, ?_⟩
  · rw [hN, hD]
    have := (VeilRobust.pd_band_iff (c₁ := 1 / 2) (c₂ := 1 / 2) (h := 1) (l := 0) (d := 209 / 1000) (g := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num) φ hφ
    linarith
  · rw [hN, hD]; simp only [id]; norm_num
  · simp [postD, N, D, qD, Fin.sum_univ_two]; norm_num
  · simp [postD, N, D, qD, Fin.sum_univ_two]; norm_num

end HybridRisk
end Lex
