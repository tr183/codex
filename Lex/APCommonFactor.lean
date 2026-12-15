import Lex.APBridgeII

open Finset Filter

namespace Lex
namespace APCommonFactor

open Classical HybridRisk APBridge APBridgeII

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

section Fixed

variable {K : Type*}

noncomputable def clsW (C : Contract W) (κ : W.Being → C.State → K) (b : W.Being) (s : C.State) : ℝ :=
  ∑ s' ∈ C.states.filter (fun s' => κ b s' = κ b s), C.prob s'

noncomputable def clsS (C : Contract W) (κ : W.Being → C.State → K) (b : W.Being) (f : C.State → ℝ) (s : C.State) :
    ℝ :=
  ∑ s' ∈ C.states.filter (fun s' => κ b s' = κ b s), C.prob s' * f s'

theorem cmean_eq_cls (κ : W.Being → C.State → K) (w : C.State → W.Being → ℝ) (s : C.State) (b : W.Being) :
    cmean C κ w s b = clsS C κ b (fun x => w x b) s / clsW C κ b s := rfl

theorem clsW_pos (κ : W.Being → C.State → K) (b : W.Being) (s : C.State) : 0 < clsW C κ b s :=
  Finset.sum_pos (fun i _ => C.prob_pos i) ⟨s, Finset.mem_filter.2 ⟨C.mem_states s, rfl⟩⟩

theorem cls_congr {κ : W.Being → C.State → K} {b : W.Being} {s s' : C.State} (h : κ b s' = κ b s) :
    C.states.filter (fun x => κ b x = κ b s') = C.states.filter (fun x => κ b x = κ b s) := by
  ext x; simp only [Finset.mem_filter, h]

theorem clsW_congr {κ : W.Being → C.State → K} {b : W.Being} {s s' : C.State} (h : κ b s' = κ b s) :
    clsW C κ b s' = clsW C κ b s := by
  unfold clsW; rw [cls_congr h]

theorem cmean_congr {κ : W.Being → C.State → K} {w : C.State → W.Being → ℝ} {b : W.Being} {s s' : C.State}
    (h : κ b s' = κ b s) : cmean C κ w s' b = cmean C κ w s b := by
  unfold cmean; rw [cls_congr h]

theorem cmean_col {κ : W.Being → C.State → K} {w v : C.State → W.Being → ℝ} {b : W.Being} (h : ∀ s, w s b = v s b)
    (s : C.State) : cmean C κ w s b = cmean C κ v s b := by
  unfold cmean; simp only [h]

theorem cmean_cmean (κ : W.Being → C.State → K) (w : C.State → W.Being → ℝ) (s : C.State) (b : W.Being) :
    cmean C κ (fun s a => cmean C κ w s a) s b = cmean C κ w s b :=
  cmean_of_const_on fun _ hs' => cmean_congr hs'

theorem tower (κ : W.Being → C.State → K) (b : W.Being) (f : C.State → ℝ) :
    ∑ s ∈ C.states, C.prob s * (clsS C κ b f s / clsW C κ b s) = ∑ s ∈ C.states, C.prob s * f s := by
  calc ∑ s ∈ C.states, C.prob s * (clsS C κ b f s / clsW C κ b s)
      = ∑ s ∈ C.states, ∑ s' ∈ C.states,
          (if κ b s' = κ b s then C.prob s * (C.prob s' * f s') / clsW C κ b s' else 0) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        unfold clsS
        rw [Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        split_ifs with h
        · rw [clsW_congr h]; ring
        · simp
    _ = ∑ s' ∈ C.states, ∑ s ∈ C.states,
          (if κ b s' = κ b s then C.prob s * (C.prob s' * f s') / clsW C κ b s' else 0) := Finset.sum_comm
    _ = ∑ s' ∈ C.states, (∑ s ∈ C.states, if κ b s = κ b s' then C.prob s else 0) *
          (C.prob s' * f s' / clsW C κ b s') := by
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases h : κ b s' = κ b s
        · simp only [h, ite_true]; ring
        · have h' : ¬ κ b s = κ b s' := fun e => h e.symm
          simp only [h, h', ite_false]; ring
    _ = ∑ s' ∈ C.states, C.prob s' * f s' := by
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [← Finset.sum_filter]
        change clsW C κ b s' * _ = _
        have := (clsW_pos (C := C) κ b s').ne'
        field_simp

theorem jensen_cls {φ : ℝ → ℝ} (hφ : Chooser φ) (κ : W.Being → C.State → K) (b : W.Being) (f : C.State → ℝ)
    (s : C.State) : clsS C κ b (fun x => φ (f x)) s / clsW C κ b s ≤ φ (clsS C κ b f s / clsW C κ b s) := by
  have hD := clsW_pos (C := C) κ b s
  have hw1 : ∑ i ∈ C.states.filter (fun s' => κ b s' = κ b s), C.prob i / clsW C κ b s = 1 := by
    rw [← Finset.sum_div]; exact div_self hD.ne'
  have key := hφ.2.le_map_sum (t := C.states.filter (fun s' => κ b s' = κ b s))
    (w := fun i => C.prob i / clsW C κ b s) (p := f) (fun i _ => div_nonneg (C.prob_pos i).le hD.le) hw1
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at key
  have e1 : ∑ i ∈ C.states.filter (fun s' => κ b s' = κ b s), C.prob i / clsW C κ b s * φ (f i) =
      clsS C κ b (fun x => φ (f x)) s / clsW C κ b s := by
    unfold clsS; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ C.states.filter (fun s' => κ b s' = κ b s), C.prob i / clsW C κ b s * f i =
      clsS C κ b f s / clsW C κ b s := by
    unfold clsS; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [← e1, ← e2]; exact key

noncomputable def posF (C : Contract W) (cap : W.Being → Prop) (κ : W.Being → C.State → K) (φ : ℝ → ℝ)
    (w : C.State → W.Being → ℝ) (b : W.Being) : ℝ :=
  if cap b then ∑ s ∈ C.states, C.prob s * φ (cmean C κ w s b) else ∑ s ∈ C.states, C.prob s * φ (w s b)

noncomputable def valueF (C : Contract W) (cap : W.Being → Prop) (κ : W.Being → C.State → K) (T : ℕ) (φ : ℝ → ℝ)
    (w : C.State → W.Being → ℝ) : ℝ :=
  ∑ b ∈ W.upto T, C.chance b * posF C cap κ φ w b

def PrefersF (C : Contract W) (cap : W.Being → Prop) (κ : W.Being → C.State → K) (w w' : C.State → W.Being → ℝ) :
    Prop :=
  ∀ᶠ T in atTop, ∀ φ, Chooser φ → valueF C cap κ T φ w' ≤ valueF C cap κ T φ w

def SuperiorF (C : Contract W) (cap : W.Being → Prop) (κ : W.Being → C.State → K) (w w' : C.State → W.Being → ℝ) :
    Prop :=
  PrefersF C cap κ w w' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, valueF C cap κ T φ w' < valueF C cap κ T φ w

variable {κ : W.Being → C.State → K}

theorem prefersF_refl (w : C.State → W.Being → ℝ) : PrefersF C cap κ w w :=
  Filter.Eventually.of_forall fun _ _ _ => le_rfl

theorem prefersF_trans {w₁ w₂ w₃ : C.State → W.Being → ℝ} (h₁ : PrefersF C cap κ w₁ w₂)
    (h₂ : PrefersF C cap κ w₂ w₃) : PrefersF C cap κ w₁ w₃ :=
  (h₁.and h₂).mono fun _ hT φ hφ => (hT.2 φ hφ).trans (hT.1 φ hφ)

def OnFactor (C : Contract W) (κ : W.Being → C.State → K) (w : C.State → W.Being → ℝ) (b : W.Being) : Prop :=
  ∀ s s', κ b s = κ b s' → w s b = w s' b

def AllOnFactor (C : Contract W) (cap : W.Being → Prop) (κ : W.Being → C.State → K) (w : C.State → W.Being → ℝ) :
    Prop :=
  ∀ b, cap b → OnFactor C κ w b

theorem onFactor_of_sure {w : C.State → W.Being → ℝ} {b : W.Being} (h : ∀ s s', w s b = w s' b) :
    OnFactor C κ w b := fun s s' _ => h s s'

theorem cmean_of_onFactor {w : C.State → W.Being → ℝ} {b : W.Being} (h : OnFactor C κ w b) (s : C.State) :
    cmean C κ w s b = w s b :=
  cmean_of_const_on fun s' hs' => h s' s hs'

theorem posF_of_onFactor {φ : ℝ → ℝ} {w : C.State → W.Being → ℝ} {b : W.Being} (h : cap b → OnFactor C κ w b) :
    posF C cap κ φ w b = ∑ s ∈ C.states, C.prob s * φ (w s b) := by
  unfold posF
  split_ifs with hb
  · simp only [cmean_of_onFactor (h hb)]
  · rfl

theorem valueF_of_onFactor {w : C.State → W.Being → ℝ} (h : AllOnFactor C cap κ w) (T : ℕ) (φ : ℝ → ℝ) :
    valueF C cap κ T φ w = Contract.valueP C T φ w := by
  rw [VeilRobust.valueP_eq_beings]
  unfold valueF
  exact Finset.sum_congr rfl fun b _ => by rw [posF_of_onFactor (h b)]

theorem prefersF_iff_of_onFactor {w w' : C.State → W.Being → ℝ} (hw : AllOnFactor C cap κ w)
    (hw' : AllOnFactor C cap κ w') : PrefersF C cap κ w w' ↔ Contract.PrefersP C w w' := by
  unfold PrefersF Contract.PrefersP
  simp only [valueF_of_onFactor hw, valueF_of_onFactor hw']

theorem superiorF_iff_of_onFactor {w w' : C.State → W.Being → ℝ} (hw : AllOnFactor C cap κ w)
    (hw' : AllOnFactor C cap κ w') : SuperiorF C cap κ w w' ↔ Contract.SuperiorP C w w' := by
  unfold SuperiorF Contract.SuperiorP
  rw [prefersF_iff_of_onFactor hw hw']
  simp only [valueF_of_onFactor hw, valueF_of_onFactor hw']

theorem posF_id (w : C.State → W.Being → ℝ) (b : W.Being) :
    posF C cap κ id w b = ∑ s ∈ C.states, C.prob s * w s b := by
  unfold posF
  split_ifs
  · simp only [id, cmean_eq_cls]
    exact tower κ b (fun x => w x b)
  · rfl

theorem valueF_id (T : ℕ) (w : C.State → W.Being → ℝ) : valueF C cap κ T id w = Contract.valueP C T id w := by
  rw [VeilRobust.valueP_eq_beings]
  unfold valueF
  exact Finset.sum_congr rfl fun b _ => by rw [posF_id]; rfl

theorem post_le_posF {φ : ℝ → ℝ} (hφ : Chooser φ) (w : C.State → W.Being → ℝ) (b : W.Being) :
    ∑ s ∈ C.states, C.prob s * φ (w s b) ≤ posF C cap κ φ w b := by
  unfold posF
  split_ifs
  · rw [← tower κ b (fun x => φ (w x b))]
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
    rw [cmean_eq_cls]
    exact jensen_cls hφ κ b (fun x => w x b) s
  · exact le_rfl

theorem post_le_valueF {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ) (w : C.State → W.Being → ℝ) :
    Contract.valueP C T φ w ≤ valueF C cap κ T φ w := by
  rw [VeilRobust.valueP_eq_beings]
  exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (post_le_posF hφ w b) (C.chance_pos b).le

theorem prefersF_of_prefersP_onFactor {w w' : C.State → W.Being → ℝ} (hw' : AllOnFactor C cap κ w')
    (h : Contract.PrefersP C w w') : PrefersF C cap κ w w' :=
  h.mono fun T hT φ hφ => by
    rw [valueF_of_onFactor hw']; exact (hT φ hφ).trans (post_le_valueF hφ T w)

theorem superiorF_of_superiorP_onFactor {w w' : C.State → W.Being → ℝ} (hw' : AllOnFactor C cap κ w')
    (h : Contract.SuperiorP C w w') : SuperiorF C cap κ w w' := by
  obtain ⟨h1, φ, hφ, h2⟩ := h
  refine ⟨prefersF_of_prefersP_onFactor hw' h1, φ, hφ, h2.mono fun T hT => ?_⟩
  rw [valueF_of_onFactor hw']; exact lt_of_lt_of_le hT (post_le_valueF hφ T w)

theorem superiorF_of_pareto {w w' : C.State → W.Being → ℝ} (h1 : ∀ s b, w' s b ≤ w s b)
    (h2 : ∃ s b, w' s b < w s b) : SuperiorF C cap κ w w' := by
  have hle : ∀ φ, Chooser φ → ∀ b, posF C cap κ φ w' b ≤ posF C cap κ φ w b := by
    intro φ hφ b
    unfold posF
    split_ifs
    · exact Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (hφ.1 (cmean_le (fun s => h1 s b) s)) (C.prob_pos s).le
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h1 s b)) (C.prob_pos s).le
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hle φ hφ b) (C.chance_pos b).le, id, chooser_id, ?_⟩
  obtain ⟨s₀, b₀, hlt⟩ := h2
  refine (eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle id chooser_id b) (C.chance_pos b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.chance_pos b₀)⟩
  unfold posF
  split_ifs
  · exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (cmean_le (fun s => h1 s b₀) s) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left (cmean_lt (fun s => h1 s b₀) hlt) (C.prob_pos s₀)⟩
  · exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (h1 s b₀) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left hlt (C.prob_pos s₀)⟩

def NoOwnRiskF (C : Contract W) (cap : W.Being → Prop) (κ : W.Being → C.State → K) (w w' : C.State → W.Being → ℝ) :
    Prop :=
  ∀ b, cap b → (∀ s, w s b = w' s b) ∨ (OnFactor C κ w b ∧ OnFactor C κ w' b)

theorem noOwnRiskF_of_noOwnRisk {w w' : C.State → W.Being → ℝ} (h : NoOwnRisk C cap w w') :
    NoOwnRiskF C cap κ w w' :=
  fun b hb => (h b hb).imp id fun ⟨h1, h2⟩ => ⟨onFactor_of_sure h1, onFactor_of_sure h2⟩

theorem posF_sub {w w' : C.State → W.Being → ℝ} (h : NoOwnRiskF C cap κ w w') (φ : ℝ → ℝ) (b : W.Being) :
    posF C cap κ φ w b - posF C cap κ φ w' b =
      ∑ s ∈ C.states, C.prob s * φ (w s b) - ∑ s ∈ C.states, C.prob s * φ (w' s b) := by
  by_cases hb : cap b
  · rcases h b hb with e | ⟨h1, h2⟩
    · simp only [posF, hb, ite_true, cmean_col (κ := κ) e, e, sub_self]
    · rw [posF_of_onFactor (fun _ => h1), posF_of_onFactor (fun _ => h2)]
  · simp only [posF, hb, ite_false]

theorem valueF_sub {w w' : C.State → W.Being → ℝ} (h : NoOwnRiskF C cap κ w w') (T : ℕ) (φ : ℝ → ℝ) :
    valueF C cap κ T φ w - valueF C cap κ T φ w' = Contract.valueP C T φ w - Contract.valueP C T φ w' := by
  rw [VeilRobust.valueP_eq_beings, VeilRobust.valueP_eq_beings]
  unfold valueF
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_sub, ← mul_sub, posF_sub h]

theorem prefersF_iff {w w' : C.State → W.Being → ℝ} (h : NoOwnRiskF C cap κ w w') :
    PrefersF C cap κ w w' ↔ Contract.PrefersP C w w' := by
  unfold PrefersF Contract.PrefersP
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)
  refine forall_congr' fun φ => imp_congr_right fun _ => ?_
  have e := valueF_sub h T φ
  constructor <;> intro hle <;> linarith

theorem superiorF_iff {w w' : C.State → W.Being → ℝ} (h : NoOwnRiskF C cap κ w w') :
    SuperiorF C cap κ w w' ↔ Contract.SuperiorP C w w' := by
  unfold SuperiorF Contract.SuperiorP
  refine and_congr (prefersF_iff h) (exists_congr fun φ => and_congr Iff.rfl
    (Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)))
  have e := valueF_sub h T φ
  constructor <;> intro hlt <;> linarith

def PrefersFL (C : Contract W) (cap : W.Being → Prop) (κ : W.Being → C.State → K) (l l' : C.Law) : Prop :=
  PrefersF C cap κ (C.welfare l) (C.welfare l')

def SuperiorFL (C : Contract W) (cap : W.Being → Prop) (κ : W.Being → C.State → K) (l l' : C.Law) : Prop :=
  SuperiorF C cap κ (C.welfare l) (C.welfare l')

def JustifiedF (C : Contract W) (cap : W.Being → Prop) (κ : W.Being → C.State → K) (l : C.Law) : Prop :=
  l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ¬ SuperiorFL C cap κ l' l

theorem prefers_iff_prefersFL {l l' : C.Law} (h : NoOwnRiskF C cap κ (C.welfare l) (C.welfare l')) :
    C.Prefers l l' ↔ PrefersFL C cap κ l l' :=
  (prefersF_iff h).symm

theorem superior_iff_superiorFL {l l' : C.Law} (h : NoOwnRiskF C cap κ (C.welfare l) (C.welfare l')) :
    C.Superior l l' ↔ SuperiorFL C cap κ l l' :=
  (superiorF_iff h).symm

theorem justified_iff_justifiedF {l : C.Law}
    (h : ∀ l' ∈ C.feasible, NoOwnRiskF C cap κ (C.welfare l') (C.welfare l)) : C.Justified l ↔ JustifiedF C cap κ l :=
  and_congr Iff.rfl (forall₂_congr fun l' hl' => not_congr (superior_iff_superiorFL (h l' hl')))

noncomputable def flatF (C : Contract W) (cap : W.Being → Prop) (κ : W.Being → C.State → K)
    (w : C.State → W.Being → ℝ) : C.State → W.Being → ℝ :=
  fun s b => if cap b then cmean C κ w s b else w s b

theorem allOnFactor_flatF (w : C.State → W.Being → ℝ) : AllOnFactor C cap κ (flatF C cap κ w) := by
  intro b hb s s' h
  simp only [flatF, hb, ite_true]
  exact (cmean_congr h.symm).symm

theorem valueF_eq_flat (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) :
    valueF C cap κ T φ w = Contract.valueP C T φ (flatF C cap κ w) := by
  rw [VeilRobust.valueP_eq_beings]
  unfold valueF posF
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : cap b
  · simp only [flatF, hb, ite_true]
  · simp only [flatF, hb, ite_false]

theorem prefersF_iff_flat {w w' : C.State → W.Being → ℝ} :
    PrefersF C cap κ w w' ↔ Contract.PrefersP C (flatF C cap κ w) (flatF C cap κ w') := by
  unfold PrefersF Contract.PrefersP
  simp only [valueF_eq_flat]

def RiskyInF (C : Contract W) (cap : W.Being → Prop) (κ : W.Being → C.State → K) (F : Finset W.Being)
    (w : C.State → W.Being → ℝ) : Prop :=
  ∀ b, cap b → b ∉ F → OnFactor C κ w b

noncomputable def partF (C : Contract W) (cap : W.Being → Prop) (κ : W.Being → C.State → K) (F : Finset W.Being)
    (w : C.State → W.Being → ℝ) : C.State → W.Being → ℝ :=
  fun s a => if cap a ∧ a ∈ F then cmean C κ w s a else w s a

theorem partF_empty (w : C.State → W.Being → ℝ) : partF C cap κ ∅ w = w := by
  funext s a; simp [partF]

theorem partF_eq_flat {F : Finset W.Being} {w : C.State → W.Being → ℝ} (hw : RiskyInF C cap κ F w) :
    partF C cap κ F w = flatF C cap κ w := by
  funext s a
  unfold partF flatF
  by_cases ha : cap a
  · by_cases hF : a ∈ F
    · simp only [ha, hF, and_self, ite_true]
    · simp only [ha, hF, and_false, ite_false, ite_true]
      exact (cmean_of_onFactor (hw a ha hF) s).symm
  · simp only [ha, false_and, ite_false]

theorem tie_flatF (R : (C.State → W.Being → ℝ) → (C.State → W.Being → ℝ) → Prop) (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (h1 : ∀ b, cap b → ∀ w w', OwnPair C b w w' → (∀ s, cmean C κ w s b = cmean C κ w' s b) → R w w')
    {F : Finset W.Being} {w : C.State → W.Being → ℝ} (hw : RiskyInF C cap κ F w) :
    R w (flatF C cap κ w) ∧ R (flatF C cap κ w) w := by
  rw [← partF_eq_flat hw]
  clear hw
  induction F using Finset.induction_on with
  | empty => rw [partF_empty]; exact ⟨hrefl w, hrefl w⟩
  | insert a F haF ih =>
    by_cases ha : cap a
    · have own : OwnPair C a (partF C cap κ F w) (partF C cap κ (insert a F) w) := by
        intro s x hx
        simp only [partF, Finset.mem_insert, hx, false_or]
      have hm : ∀ s, cmean C κ (partF C cap κ F w) s a = cmean C κ (partF C cap κ (insert a F) w) s a := by
        intro s
        rw [cmean_col (w := partF C cap κ F w) (v := w) (fun s => by simp [partF, haF]),
          cmean_col (w := partF C cap κ (insert a F) w) (v := fun s a => cmean C κ w s a)
            (fun s => by simp [partF, ha]), cmean_cmean]
      exact ⟨htrans _ _ _ ih.1 (h1 a ha _ _ own hm),
        htrans _ _ _ (h1 a ha _ _ own.symm fun s => (hm s).symm) ih.2⟩
    · have e : partF C cap κ (insert a F) w = partF C cap κ F w := by
        funext s x
        by_cases hx : x = a
        · subst hx; simp only [partF, ha, false_and, ite_false]
        · simp only [partF, Finset.mem_insert, hx, false_or]
      rw [e]; exact ih

theorem uniqueF (R : (C.State → W.Being → ℝ) → (C.State → W.Being → ℝ) → Prop) (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (h1 : ∀ b, cap b → ∀ w w', OwnPair C b w w' → (∀ s, cmean C κ w s b = cmean C κ w' s b) → R w w')
    (h2 : ∀ w w', AllOnFactor C cap κ w → AllOnFactor C cap κ w' → (R w w' ↔ Contract.PrefersP C w w'))
    {w w' : C.State → W.Being → ℝ} {F F' : Finset W.Being} (hw : RiskyInF C cap κ F w)
    (hw' : RiskyInF C cap κ F' w') : R w w' ↔ PrefersF C cap κ w w' := by
  obtain ⟨a1, a2⟩ := tie_flatF R hrefl htrans h1 hw
  obtain ⟨b1, b2⟩ := tie_flatF R hrefl htrans h1 hw'
  rw [prefersF_iff_flat, ← h2 _ _ (allOnFactor_flatF w) (allOnFactor_flatF w')]
  exact ⟨fun h => htrans _ _ _ a2 (htrans _ _ _ h b1), fun h => htrans _ _ _ a1 (htrans _ _ _ h b2)⟩

theorem prefersF_isF :
    (∀ x, PrefersF C cap κ x x) ∧
    (∀ x y z, PrefersF C cap κ x y → PrefersF C cap κ y z → PrefersF C cap κ x z) ∧
    (∀ b, cap b → ∀ w w', OwnPair C b w w' → (∀ s, cmean C κ w s b = cmean C κ w' s b) → PrefersF C cap κ w w') ∧
    (∀ w w', AllOnFactor C cap κ w → AllOnFactor C cap κ w' → (PrefersF C cap κ w w' ↔ Contract.PrefersP C w w')) := by
  refine ⟨prefersF_refl, fun _ _ _ => prefersF_trans, fun b hb w w' h hm => ?_,
    fun _ _ hw hw' => prefersF_iff_of_onFactor hw hw'⟩
  refine Filter.Eventually.of_forall fun T φ _ => le_of_eq ?_
  unfold valueF
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  by_cases ha : a = b
  · subst ha; simp only [posF, hb, ite_true, hm]
  · have hc : ∀ s, w' s a = w s a := fun s => (h s a ha).symm
    simp only [posF, cmean_col (κ := κ) hc, hc]

theorem valueF_sub_own {b : W.Being} {w w' : C.State → W.Being → ℝ} (h : OwnPair C b w w') {T : ℕ}
    (hT : W.gen b ≤ T) (φ : ℝ → ℝ) :
    valueF C cap κ T φ w - valueF C cap κ T φ w' = C.chance b * (posF C cap κ φ w b - posF C cap κ φ w' b) := by
  unfold valueF
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem b (W.mem_upto.2 hT)]
  · ring
  · intro a _ ha
    have hc : ∀ s, w s a = w' s a := fun s => h s a ha
    have : posF C cap κ φ w a = posF C cap κ φ w' a := by
      simp only [posF, cmean_col (κ := κ) hc, hc]
    rw [this]; ring

theorem posF_of_indep (hP : ∑ s ∈ C.states, C.prob s = 1) {φ : ℝ → ℝ} {w : C.State → W.Being → ℝ} {b : W.Being}
    (hb : cap b) (h : ∀ s, cmean C κ w s b = ex C w b) : posF C cap κ φ w b = pos C cap φ w b := by
  simp only [posF, pos, hb, ite_true, h]
  rw [← Finset.sum_mul, hP, one_mul]

theorem prefersF_own_iff_indep (hP : ∑ s ∈ C.states, C.prob s = 1) {b : W.Being} (hb : cap b)
    {w w' : C.State → W.Being → ℝ} (h : OwnPair C b w w') (hi : ∀ s, cmean C κ w s b = ex C w b)
    (hi' : ∀ s, cmean C κ w' s b = ex C w' b) : PrefersF C cap κ w w' ↔ ex C w' b ≤ ex C w b := by
  have e : ∀ T, W.gen b ≤ T → ∀ φ, valueF C cap κ T φ w - valueF C cap κ T φ w' =
      C.chance b * (φ (ex C w b) - φ (ex C w' b)) := fun T hT φ => by
    rw [valueF_sub_own h hT φ, posF_of_indep hP hb hi, posF_of_indep hP hb hi']
    simp only [pos, hb, ite_true]
  constructor
  · intro hp
    obtain ⟨T, hT, hge⟩ := ((hp.mono fun T hT => hT id chooser_id).and (eventually_ge_atTop (W.gen b))).exists
    have e' := e T hge id
    simp only [id] at e'
    by_contra hn
    push Not at hn
    have : C.chance b * (ex C w b - ex C w' b) < 0 := mul_neg_of_pos_of_neg (C.chance_pos b) (by linarith)
    linarith
  · intro hle
    refine (eventually_ge_atTop (W.gen b)).mono fun T hT φ hφ => ?_
    have e' := e T hT φ
    have : 0 ≤ C.chance b * (φ (ex C w b) - φ (ex C w' b)) :=
      mul_nonneg (C.chance_pos b).le (sub_nonneg.2 (hφ.1 hle))
    linarith

end Fixed

theorem indep_of_sure (hP : ∑ s ∈ C.states, C.prob s = 1) {K : Type*} {κ : W.Being → C.State → K}
    {w : C.State → W.Being → ℝ} {b : W.Being} (h : ∀ s s', w s b = w s' b) (s : C.State) :
    cmean C κ w s b = ex C w b := by
  rw [cmean_of_onFactor (onFactor_of_sure h)]; exact col_eq_ex hP h s

theorem valueF_eq_valueH_of_indep (hP : ∑ s ∈ C.states, C.prob s = 1) {K : Type*} {κ : W.Being → C.State → K}
    {w : C.State → W.Being → ℝ} (h : ∀ b, cap b → ∀ s, cmean C κ w s b = ex C w b) (T : ℕ) (φ : ℝ → ℝ) :
    valueF C cap κ T φ w = valueH C cap T φ w := by
  unfold valueF valueH
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  by_cases hb : cap b
  · exact posF_of_indep hP hb (h b hb)
  · simp only [posF, pos, hb, ite_false]

theorem prefersF_iff_prefersH_of_indep (hP : ∑ s ∈ C.states, C.prob s = 1) {K : Type*}
    {κ : W.Being → C.State → K} {w w' : C.State → W.Being → ℝ} (hw : ∀ b, cap b → ∀ s, cmean C κ w s b = ex C w b)
    (hw' : ∀ b, cap b → ∀ s, cmean C κ w' s b = ex C w' b) : PrefersF C cap κ w w' ↔ PrefersH C cap w w' := by
  unfold PrefersF PrefersH
  simp only [valueF_eq_valueH_of_indep hP hw, valueF_eq_valueH_of_indep hP hw']

theorem superiorFL_of_bad_harm {K : Type*} {κ : W.Being → C.State → K} {l l' : C.Law} {k t : W.Being}
    (hk : W.actor k) (ht : ∀ s, C.welfare l s t ≤ C.welfare l' s t)
    (hbad : ∀ s, C.bad s k → C.welfare l s t < C.welfare l' s t)
    (hothers : ∀ s c, c ≠ t → C.welfare l s c ≤ C.welfare l' s c) : SuperiorFL C cap κ l' l := by
  refine superiorF_of_pareto (fun s c => ?_) ?_
  · by_cases hc : c = t
    · subst hc; exact ht s
    · exact hothers s c hc
  · obtain ⟨s₀, hs₀⟩ := (C.bad_possible k hk).1
    exact ⟨s₀, t, hbad s₀ hs₀⟩

noncomputable def kG (C : Contract W) : W.Being → C.State → (W.Being → Bool) := fun _ s a => decide (C.bad s a)

def ConductOnly (C : Contract W) (w : C.State → W.Being → ℝ) (b : W.Being) : Prop :=
  ∀ s s', (∀ a, C.bad s a ↔ C.bad s' a) → w s b = w s' b

theorem onFactorG_of_conduct {w : C.State → W.Being → ℝ} {b : W.Being} (h : ConductOnly C w b) :
    OnFactor C (kG C) w b := by
  intro s s' hk
  refine h s s' fun a => ?_
  have := congrFun hk a
  simp only [kG] at this
  exact decide_eq_decide.1 this

theorem onFactorG_of_typeOnly {w : C.State → W.Being → ℝ} {b : W.Being} (h : TypeOnly C w b) :
    OnFactor C (kG C) w b :=
  onFactorG_of_conduct fun s s' hs => h s s' (hs b)

theorem noOwnRiskG_of_noOwnRiskT {w w' : C.State → W.Being → ℝ} (h : NoOwnRiskT C cap w w') :
    NoOwnRiskF C cap (kG C) w w' :=
  fun b hb => (h b hb).imp id fun ⟨h1, h2⟩ => ⟨onFactorG_of_typeOnly h1, onFactorG_of_typeOnly h2⟩

theorem conduct_iff_G {l l' : C.Law} (h : ∀ b, cap b → ConductOnly C (C.welfare l) b)
    (h' : ∀ b, cap b → ConductOnly C (C.welfare l') b) :
    (PrefersFL C cap (kG C) l l' ↔ C.Prefers l l') ∧ (SuperiorFL C cap (kG C) l l' ↔ C.Superior l l') :=
  ⟨prefersF_iff_of_onFactor (fun b hb => onFactorG_of_conduct (h b hb)) (fun b hb => onFactorG_of_conduct (h' b hb)),
    superiorF_iff_of_onFactor (fun b hb => onFactorG_of_conduct (h b hb))
      (fun b hb => onFactorG_of_conduct (h' b hb))⟩

theorem victim_post_G {b : W.Being} {w w' : C.State → W.Being → ℝ} (h : OwnPair C b w w') {w₀ : ℝ}
    (hsure : ∀ s, w' s b = w₀) (hc : ∀ a, cap a → ConductOnly C w a) {s₀ : C.State} (hdown : w s₀ b < w₀) :
    ¬ PrefersF C cap (kG C) w w' := by
  have hw : AllOnFactor C cap (kG C) w := fun a ha => onFactorG_of_conduct (hc a ha)
  have hw' : AllOnFactor C cap (kG C) w' := by
    intro a ha
    by_cases hab : a = b
    · subst hab; exact onFactor_of_sure fun s s' => by rw [hsure s, hsure s']
    · intro s s' hk; rw [← h s a hab, ← h s' a hab]; exact hw a ha s s' hk
  rw [prefersF_iff_of_onFactor hw hw']
  exact post_not_prefers_of_downside h hsure hdown

theorem pool_G {ι : Type*} {U : Finset ι} {hu : ι → W.Being} {ch : W.Being} {lcen lpool : C.Law}
    {w h : W.Being → ℝ} (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0)
    (hwp : ∀ s b, C.welfare lpool s b = ∑ u ∈ U, (U.card : ℝ)⁻¹ * (w b - if C.bad s (hu u) then h b else 0)) :
    (PrefersFL C cap (kG C) lpool lcen ↔ C.Prefers lpool lcen) ∧
      (SuperiorFL C cap (kG C) lpool lcen ↔ C.Superior lpool lcen) := by
  refine conduct_iff_G (fun b _ s s' hs => ?_) (fun b _ s s' hs => ?_)
  · rw [hwp, hwp]; simp only [hs]
  · rw [hwc, hwc]; simp only [hs ch]

theorem freeSolo_G (hP : ∑ s ∈ C.states, C.prob s = 1) {b : W.Being} (hb : cap b) {w w' : C.State → W.Being → ℝ}
    (h : OwnPair C b w w') {w₀ : ℝ} (hsure : ∀ s, w' s b = w₀) (hi : ∀ s, cmean C (kG C) w s b = ex C w b)
    (hmean : w₀ ≤ ex C w b) {s₀ : C.State} (hdown : w s₀ b < w₀) :
    PrefersF C cap (kG C) w w' ∧ ¬ Contract.PrefersP C w w' := by
  have hs : ∀ s s', w' s b = w' s' b := fun s s' => by rw [hsure s, hsure s']
  refine ⟨(prefersF_own_iff_indep hP hb h hi (indep_of_sure hP hs)).2 ?_, post_not_prefers_of_downside h hsure hdown⟩
  rw [ex_const hP w₀ hsure]; exact hmean

noncomputable def others (C : Contract W) (w : C.State → W.Being → ℝ) : W.Being → C.State → (W.Being → ℝ) :=
  fun b s a => if a = b then 0 else w s a

noncomputable def valueD (C : Contract W) (cap : W.Being → Prop) (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) :
    ℝ :=
  valueF C cap (others C w) T φ w

def PrefersD (C : Contract W) (cap : W.Being → Prop) (w w' : C.State → W.Being → ℝ) : Prop :=
  ∀ᶠ T in atTop, ∀ φ, Chooser φ → valueD C cap T φ w' ≤ valueD C cap T φ w

def SuperiorD (C : Contract W) (cap : W.Being → Prop) (w w' : C.State → W.Being → ℝ) : Prop :=
  PrefersD C cap w w' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, valueD C cap T φ w' < valueD C cap T φ w

theorem prefersD_refl (w : C.State → W.Being → ℝ) : PrefersD C cap w w :=
  Filter.Eventually.of_forall fun _ _ _ => le_rfl

theorem prefersD_trans {w₁ w₂ w₃ : C.State → W.Being → ℝ} (h₁ : PrefersD C cap w₁ w₂) (h₂ : PrefersD C cap w₂ w₃) :
    PrefersD C cap w₁ w₃ :=
  (h₁.and h₂).mono fun _ hT φ hφ => (hT.2 φ hφ).trans (hT.1 φ hφ)

def SharedD (C : Contract W) (cap : W.Being → Prop) (w : C.State → W.Being → ℝ) : Prop :=
  AllOnFactor C cap (others C w) w

theorem valueD_of_shared {w : C.State → W.Being → ℝ} (h : SharedD C cap w) (T : ℕ) (φ : ℝ → ℝ) :
    valueD C cap T φ w = Contract.valueP C T φ w :=
  valueF_of_onFactor h T φ

theorem prefersD_iff_of_shared {w w' : C.State → W.Being → ℝ} (hw : SharedD C cap w) (hw' : SharedD C cap w') :
    PrefersD C cap w w' ↔ Contract.PrefersP C w w' := by
  unfold PrefersD Contract.PrefersP
  simp only [valueD_of_shared hw, valueD_of_shared hw']

theorem superiorD_iff_of_shared {w w' : C.State → W.Being → ℝ} (hw : SharedD C cap w) (hw' : SharedD C cap w') :
    SuperiorD C cap w w' ↔ Contract.SuperiorP C w w' := by
  unfold SuperiorD Contract.SuperiorP
  rw [prefersD_iff_of_shared hw hw']
  simp only [valueD_of_shared hw, valueD_of_shared hw']

theorem sharedD_of_sure {w : C.State → W.Being → ℝ} (h : SureAt C cap w) : SharedD C cap w :=
  fun b hb => onFactor_of_sure (h b hb)

theorem sharedD_of_partner {w : C.State → W.Being → ℝ}
    (h : ∀ b, cap b → ∃ c, c ≠ b ∧ ∀ s s', w s c = w s' c → w s b = w s' b) : SharedD C cap w := by
  intro b hb s s' hk
  obtain ⟨c, hcb, hc⟩ := h b hb
  refine hc s s' ?_
  have := congrFun hk c
  simpa only [others, hcb, ite_false] using this

theorem sharedD_of_common {v : C.State → W.Being → ℝ} {α hh : W.Being → ℝ} {M : C.State → ℝ}
    (hv : ∀ s z, v s z = α z - hh z * M s) (hpart : ∀ b, cap b → ∃ c, c ≠ b ∧ hh c ≠ 0) : SharedD C cap v :=
  sharedD_of_partner fun b hb => by
    obtain ⟨c, hcb, hc⟩ := hpart b hb
    refine ⟨c, hcb, fun s s' he => ?_⟩
    rw [hv, hv] at he ⊢
    have hm : hh c * M s = hh c * M s' := by linarith
    rw [mul_left_cancel₀ hc hm]

def LoneAt (C : Contract W) (w : C.State → W.Being → ℝ) (b : W.Being) : Prop :=
  ∀ a, a ≠ b → ∀ s s', w s a = w s' a

theorem loneAt_of_own {w w' : C.State → W.Being → ℝ} {b : W.Being} (h : OwnPair C b w w') (hw : LoneAt C w b) :
    LoneAt C w' b := fun a ha s s' => by rw [← h s a ha, ← h s' a ha]; exact hw a ha s s'

theorem posF_lone (hP : ∑ s ∈ C.states, C.prob s = 1) {w : C.State → W.Being → ℝ} {b : W.Being} (h : LoneAt C w b)
    (φ : ℝ → ℝ) (a : W.Being) : posF C cap (others C w) φ w a = pos C cap φ w a := by
  unfold posF pos
  split_ifs with ha
  · have hc : ∀ s, cmean C (others C w) w s a = ex C w a := by
      intro s
      by_cases hab : a = b
      · subst hab
        refine cmean_of_const_class hP fun s' => ?_
        funext x
        by_cases hx : x = a
        · simp only [others, hx, ite_true]
        · simp only [others, hx, ite_false]; exact h x hx s' s
      · exact indep_of_sure hP (h a hab) s
    simp only [hc]
    rw [← Finset.sum_mul, hP, one_mul]
  · rfl

theorem valueD_lone (hP : ∑ s ∈ C.states, C.prob s = 1) {w : C.State → W.Being → ℝ} {b : W.Being}
    (h : LoneAt C w b) (T : ℕ) (φ : ℝ → ℝ) : valueD C cap T φ w = valueH C cap T φ w := by
  unfold valueD valueF valueH
  exact Finset.sum_congr rfl fun a _ => by rw [posF_lone hP h]

theorem prefersD_iff_lone (hP : ∑ s ∈ C.states, C.prob s = 1) {w w' : C.State → W.Being → ℝ} {b c : W.Being}
    (hw : LoneAt C w b) (hw' : LoneAt C w' c) : PrefersD C cap w w' ↔ PrefersH C cap w w' := by
  unfold PrefersD PrefersH
  simp only [valueD_lone hP hw, valueD_lone hP hw']

theorem prefersD_own_iff_lone (hP : ∑ s ∈ C.states, C.prob s = 1) {b : W.Being} (hb : cap b)
    {w w' : C.State → W.Being → ℝ} (h : OwnPair C b w w') (hw : LoneAt C w b) :
    PrefersD C cap w w' ↔ ex C w' b ≤ ex C w b :=
  (prefersD_iff_lone hP hw (loneAt_of_own h hw)).trans (prefersH_own_iff hb h)

theorem freeSolo_D (hP : ∑ s ∈ C.states, C.prob s = 1) {b : W.Being} (hb : cap b) {w w' : C.State → W.Being → ℝ}
    (h : OwnPair C b w w') (hw : LoneAt C w b) {w₀ : ℝ} (hsure : ∀ s, w' s b = w₀) (hmean : w₀ ≤ ex C w b)
    {s₀ : C.State} (hdown : w s₀ b < w₀) : PrefersD C cap w w' ∧ ¬ Contract.PrefersP C w w' :=
  ⟨(prefersD_own_iff_lone hP hb h hw).2 (by rw [ex_const hP w₀ hsure]; exact hmean),
    post_not_prefers_of_downside h hsure hdown⟩

theorem consent_D (hP : ∑ s ∈ C.states, C.prob s = 1) {lC lL : C.Law} {b : W.Being} (hb : cap b)
    (D : ValidChoice C lC lL b) (hl : LoneAt C (C.welfare lL) b) :
    PrefersD C cap (C.welfare lL) (C.welfare lC) :=
  (prefersD_own_iff_lone hP hb D.ownPair hl).2 D.ex_le

noncomputable def pF (C : Contract W) (a : W.Being) (s₀ : C.State) : C.State → W.Being → ℝ :=
  fun _ x => if x = a then C.prob s₀ else 0

noncomputable def pA (C : Contract W) (a : W.Being) (s₀ : C.State) : C.State → W.Being → ℝ :=
  fun s x => if x = a then (if s = s₀ then 1 else 0) else 0

noncomputable def pAB (C : Contract W) (a b : W.Being) (s₀ : C.State) (ε : ℝ) : C.State → W.Being → ℝ :=
  fun s x => if x = a then (if s = s₀ then 1 else 0) else if x = b then (if s = s₀ then ε else 0) else 0

theorem prob_bounds (hP : ∑ s ∈ C.states, C.prob s = 1) {s₀ s₁ : C.State} (hs : s₀ ≠ s₁) :
    0 < C.prob s₀ ∧ C.prob s₀ < 1 := by
  refine ⟨C.prob_pos s₀, ?_⟩
  have h2 : C.prob s₀ + C.prob s₁ ≤ ∑ s ∈ C.states, C.prob s := by
    rw [← Finset.sum_pair hs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by intro x _; exact C.mem_states x)
      fun s _ _ => (C.prob_pos s).le
  have := C.prob_pos s₁
  linarith

theorem pA_le_pAB {a b : W.Being} {s₀ : C.State} {ε : ℝ} (hε : 0 ≤ ε) (s : C.State) (x : W.Being) :
    pA C a s₀ s x ≤ pAB C a b s₀ ε s x := by
  unfold pA pAB
  split_ifs <;> linarith

theorem sum_ind (f : C.State → ℝ) (s₀ : C.State) (v : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if s = s₀ then v else f s * 0) = C.prob s₀ * v := by
  simp only [mul_zero, mul_ite, Finset.sum_ite_eq', C.mem_states, ite_true]

theorem ex_pA (a : W.Being) (s₀ : C.State) : ex C (pA C a s₀) a = C.prob s₀ := by
  unfold ex pA
  simp only [ite_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', C.mem_states]

theorem ex_pF (hP : ∑ s ∈ C.states, C.prob s = 1) (a : W.Being) (s₀ : C.State) :
    ex C (pF C a s₀) a = C.prob s₀ :=
  ex_const hP _ fun s => by simp [pF]

theorem own_pA_pF (a : W.Being) (s₀ : C.State) : OwnPair C a (pA C a s₀) (pF C a s₀) := by
  intro s x hx; simp [pA, pF, hx]

theorem lone_pA (a : W.Being) (s₀ : C.State) : LoneAt C (pA C a s₀) a := by
  intro x hx s s'; simp [pA, hx]

theorem sharedD_pF (a : W.Being) (s₀ : C.State) : SharedD C cap (pF C a s₀) :=
  sharedD_of_sure fun _ _ _ _ => rfl

theorem sharedD_pAB {a b : W.Being} (hab : a ≠ b) (s₀ : C.State) {ε : ℝ} (hε : ε ≠ 0) :
    SharedD C cap (pAB C a b s₀ ε) := by
  have hba : b ≠ a := fun e => hab e.symm
  have ea : ∀ s, pAB C a b s₀ ε s a = if s = s₀ then 1 else 0 := fun s => by simp [pAB]
  have eb : ∀ s, pAB C a b s₀ ε s b = if s = s₀ then ε else 0 := fun s => by simp [pAB, hba]
  have key : ∀ s s', (if s = s₀ then (1 : ℝ) else 0) = (if s' = s₀ then 1 else 0) ↔
      (if s = s₀ then ε else 0) = (if s' = s₀ then ε else 0) := by
    intro s s'
    by_cases h1 : s = s₀ <;> by_cases h2 : s' = s₀ <;> simp [h1, h2, hε, Ne.symm hε]
  refine sharedD_of_partner fun x _ => ?_
  by_cases hxa : x = a
  · subst hxa
    exact ⟨b, hba, fun s s' h => by rw [ea, ea]; rw [eb, eb] at h; exact (key s s').2 h⟩
  · by_cases hxb : x = b
    · subst hxb
      exact ⟨a, hab, fun s s' h => by rw [eb, eb]; rw [ea, ea] at h; exact (key s s').1 h⟩
    · exact ⟨a, fun e => hxa e.symm, fun s s' _ => by simp [pAB, hxa, hxb]⟩

theorem termA_pAB (hP : ∑ s ∈ C.states, C.prob s = 1) {a b : W.Being} {s₀ s₁ : C.State} (hs : s₀ ≠ s₁) (ε : ℝ) :
    ∑ s ∈ C.states, C.prob s * min (pAB C a b s₀ ε s a) (C.prob s₀) = C.prob s₀ * C.prob s₀ := by
  obtain ⟨hp0, hp1⟩ := prob_bounds hP hs
  have e : ∀ s, C.prob s * min (pAB C a b s₀ ε s a) (C.prob s₀) =
      if s = s₀ then C.prob s₀ * C.prob s₀ else 0 := by
    intro s
    by_cases h : s = s₀
    · rw [h]; simp only [pAB, ite_true, min_eq_right hp1.le]
    · simp only [pAB, ite_true, h, ite_false, min_eq_left hp0.le, mul_zero]
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_ite_eq']
  simp only [C.mem_states, ite_true]

theorem not_post_AB_F (hP : ∑ s ∈ C.states, C.prob s = 1) {a b : W.Being} (hab : a ≠ b) {s₀ s₁ : C.State}
    (hs : s₀ ≠ s₁) :
    ¬ Contract.PrefersP C (pAB C a b s₀ (C.chance a * (1 - C.prob s₀) / (2 * C.chance b))) (pF C a s₀) := by
  obtain ⟨hp0, hp1⟩ := prob_bounds hP hs
  set p := C.prob s₀ with hp
  set ε := C.chance a * (1 - p) / (2 * C.chance b) with hεdef
  have hca := C.chance_pos a
  have hcb := C.chance_pos b
  have hε : 0 < ε := by rw [hεdef]; exact div_pos (mul_pos hca (by linarith)) (by linarith)
  have hba : b ≠ a := fun e => hab e.symm
  intro hpre
  obtain ⟨T, hT, ha, hb⟩ := ((hpre.apply _ (chooser_min p)).and
    ((eventually_ge_atTop (W.gen a)).and (eventually_ge_atTop (W.gen b)))).exists
  rw [VeilRobust.valueP_eq_beings, VeilRobust.valueP_eq_beings] at hT
  have split : ∀ v : C.State → W.Being → ℝ, (∀ x, x ≠ a → x ≠ b → ∀ s, v s x = 0) →
      ∑ x ∈ W.upto T, C.chance x * ∑ s ∈ C.states, C.prob s * min (v s x) p =
        C.chance a * ∑ s ∈ C.states, C.prob s * min (v s a) p +
          C.chance b * ∑ s ∈ C.states, C.prob s * min (v s b) p := by
    intro v hv
    rw [Finset.sum_eq_add_of_mem a b (W.mem_upto.2 ha) (W.mem_upto.2 hb) hab]
    intro x _ hx
    simp only [hv x hx.1 hx.2, min_eq_left hp0.le, mul_zero, Finset.sum_const_zero]
  rw [split _ (fun x hxa _ s => by simp [pF, hxa]), split _ (fun x hxa hxb s => by simp [pAB, hxa, hxb])] at hT
  have aF : ∑ s ∈ C.states, C.prob s * min (pF C a s₀ s a) p = p := by
    have e : ∀ s, pF C a s₀ s a = p := fun s => by simp [pF, hp]
    simp only [e, min_self]; rw [← Finset.sum_mul, hP, one_mul]
  have bF : ∑ s ∈ C.states, C.prob s * min (pF C a s₀ s b) p = 0 := by
    simp only [pF, hba, ite_false, min_eq_left hp0.le, mul_zero, Finset.sum_const_zero]
  have aAB : ∑ s ∈ C.states, C.prob s * min (pAB C a b s₀ ε s a) p = p * p := termA_pAB hP hs ε
  have bAB : ∑ s ∈ C.states, C.prob s * min (pAB C a b s₀ ε s b) p ≤ p * ε := by
    calc ∑ s ∈ C.states, C.prob s * min (pAB C a b s₀ ε s b) p
        ≤ ∑ s ∈ C.states, C.prob s * (if s = s₀ then ε else 0) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
            (by simp [pAB, hba]) (C.prob_pos s).le
      _ = p * ε := by simp only [mul_ite, mul_zero, Finset.sum_ite_eq', C.mem_states, ite_true, ← hp]
  rw [aF, bF, aAB] at hT
  have h1 : C.chance b * ∑ s ∈ C.states, C.prob s * min (pAB C a b s₀ ε s b) p ≤ C.chance b * (p * ε) :=
    mul_le_mul_of_nonneg_left bAB hcb.le
  have h2 : C.chance b * (p * ε) = p * (C.chance a * (1 - p)) / 2 := by
    rw [hεdef]; field_simp
  have key : 0 < C.chance a * p * (1 - p) := mul_pos (mul_pos hca hp0) (by linarith)
  nlinarith

theorem no_paretian_commonFactor (hP : ∑ s ∈ C.states, C.prob s = 1) {a b : W.Being} (hab : a ≠ b) (ha : cap a)
    {s₀ s₁ : C.State} (hs : s₀ ≠ s₁) (R : (C.State → W.Being → ℝ) → (C.State → W.Being → ℝ) → Prop)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (hpar : ∀ w w', (∀ s x, w' s x ≤ w s x) → R w w')
    (hK1 : ∀ c, cap c → ∀ w w', OwnPair C c w w' → LoneAt C w c → ex C w c = ex C w' c → R w w')
    (hK2 : ∀ w w', SharedD C cap w → SharedD C cap w' → R w w' → Contract.PrefersP C w w') : False := by
  obtain ⟨hp0, hp1⟩ := prob_bounds hP hs
  have hε : 0 < C.chance a * (1 - C.prob s₀) / (2 * C.chance b) :=
    div_pos (mul_pos (C.chance_pos a) (by linarith)) (by linarith [C.chance_pos b])
  have r1 := hpar _ (pA C a s₀) (pA_le_pAB (b := b) hε.le)
  have r2 := hK1 a ha _ _ (own_pA_pF a s₀) (lone_pA a s₀) (by rw [ex_pA, ex_pF hP])
  exact not_post_AB_F hP hab hs (hK2 _ _ (sharedD_pAB hab s₀ hε.ne') (sharedD_pF a s₀) (htrans _ _ _ r1 r2))

theorem prefersD_not_pareto (hP : ∑ s ∈ C.states, C.prob s = 1) {a b : W.Being} (hab : a ≠ b) (ha : cap a)
    {s₀ s₁ : C.State} (hs : s₀ ≠ s₁) :
    ∃ w w' : C.State → W.Being → ℝ, (∀ s x, w' s x ≤ w s x) ∧ (∃ s x, w' s x < w s x) ∧ ¬ PrefersD C cap w w' := by
  obtain ⟨hp0, hp1⟩ := prob_bounds hP hs
  set ε := C.chance a * (1 - C.prob s₀) / (2 * C.chance b) with hεdef
  have hε : 0 < ε := div_pos (mul_pos (C.chance_pos a) (by linarith)) (by linarith [C.chance_pos b])
  have hba : b ≠ a := fun e => hab e.symm
  refine ⟨pAB C a b s₀ ε, pA C a s₀, pA_le_pAB hε.le, ⟨s₀, b, by simp [pA, pAB, hba, hε]⟩, fun hd => ?_⟩
  have h2 : PrefersD C cap (pA C a s₀) (pF C a s₀) :=
    (prefersD_own_iff_lone hP ha (own_pA_pF a s₀) (lone_pA a s₀)).2 (by rw [ex_pA, ex_pF hP])
  have h3 := prefersD_trans hd h2
  rw [prefersD_iff_of_shared (sharedD_pAB hab s₀ hε.ne') (sharedD_pF a s₀)] at h3
  exact not_post_AB_F hP hab hs h3

theorem own_value_moves (hP : ∑ s ∈ C.states, C.prob s = 1) {a b : W.Being} (hab : a ≠ b) (ha : cap a)
    {s₀ s₁ : C.State} (hs : s₀ ≠ s₁) {ε : ℝ} (hε : ε ≠ 0) :
    (∀ s, pA C a s₀ s a = pAB C a b s₀ ε s a) ∧
      posF C cap (others C (pAB C a b s₀ ε)) (fun x => min x (C.prob s₀)) (pAB C a b s₀ ε) a <
        posF C cap (others C (pA C a s₀)) (fun x => min x (C.prob s₀)) (pA C a s₀) a := by
  obtain ⟨hp0, hp1⟩ := prob_bounds hP hs
  refine ⟨fun s => by simp [pA, pAB], ?_⟩
  rw [posF_lone hP (lone_pA a s₀), posF_of_onFactor (fun _ => sharedD_pAB (cap := cap) hab s₀ hε a ha),
    termA_pAB hP hs ε]
  simp only [pos, ha, ite_true, ex_pA, min_self]
  nlinarith

noncomputable def pB (C : Contract W) (x y : W.Being) (S : C.State → Prop) (u v : ℝ) : C.State → W.Being → ℝ :=
  fun s z => if z = x then (if S s then u else v) else if z = y then (if S s then v else u) else 0

theorem sharedD_pB {x y : W.Being} (hxy : x ≠ y) (S : C.State → Prop) {u v : ℝ} (huv : u ≠ v) :
    SharedD C cap (pB C x y S u v) := by
  have hyx : y ≠ x := fun e => hxy e.symm
  have ex' : ∀ s, pB C x y S u v s x = if S s then u else v := fun s => by simp [pB]
  have ey : ∀ s, pB C x y S u v s y = if S s then v else u := fun s => by simp [pB, hyx]
  have key : ∀ s s', ((if S s then u else v) = (if S s' then u else v) ↔
      (if S s then v else u) = (if S s' then v else u)) := by
    intro s s'
    by_cases h1 : S s <;> by_cases h2 : S s' <;> simp [h1, h2, huv, Ne.symm huv]
  refine sharedD_of_partner fun z _ => ?_
  by_cases hzx : z = x
  · subst hzx
    exact ⟨y, hyx, fun s s' h => by rw [ex', ex']; rw [ey, ey] at h; exact (key s s').2 h⟩
  · by_cases hzy : z = y
    · subst hzy
      exact ⟨x, hxy, fun s s' h => by rw [ey, ey]; rw [ex', ex'] at h; exact (key s s').1 h⟩
    · exact ⟨x, fun e => hzx e.symm, fun s s' _ => by simp [pB, hzx, hzy]⟩

theorem ab_kept_D {A : C.State → W.Being → ℝ} (hA : SureAt C cap A) {x y : W.Being} (hxy : x ≠ y)
    (S : C.State → Prop) {u v : ℝ} (huv : u ≠ v) :
    (PrefersD C cap A (pB C x y S u v) ↔ Contract.PrefersP C A (pB C x y S u v)) ∧
      (SuperiorD C cap A (pB C x y S u v) ↔ Contract.SuperiorP C A (pB C x y S u v)) :=
  ⟨prefersD_iff_of_shared (sharedD_of_sure hA) (sharedD_pB hxy S huv),
    superiorD_iff_of_shared (sharedD_of_sure hA) (sharedD_pB hxy S huv)⟩

theorem pool_D {ι : Type*} {U : Finset ι} (hU : U.Nonempty) {hu : ι → W.Being} {ch : W.Being} {lcen lpool : C.Law}
    {w h : W.Being → ℝ} (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0)
    (hwp : ∀ s b, C.welfare lpool s b = ∑ u ∈ U, (U.card : ℝ)⁻¹ * (w b - if C.bad s (hu u) then h b else 0))
    (hpart : ∀ b, cap b → ∃ c, c ≠ b ∧ h c ≠ 0) :
    (PrefersD C cap (C.welfare lpool) (C.welfare lcen) ↔ C.Prefers lpool lcen) ∧
      (SuperiorD C cap (C.welfare lpool) (C.welfare lcen) ↔ C.Superior lpool lcen) := by
  have hc : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
  have hcen : SharedD C cap (C.welfare lcen) := sharedD_of_common (M := fun s => if C.bad s ch then 1 else 0)
    (fun s z => by rw [hwc]; split_ifs <;> ring) hpart
  have hpool : SharedD C cap (C.welfare lpool) :=
    sharedD_of_common (M := fun s => ∑ u ∈ U, (U.card : ℝ)⁻¹ * (if C.bad s (hu u) then 1 else 0))
      (fun s z => by
        have e1 : ∀ u, (U.card : ℝ)⁻¹ * (w z - if C.bad s (hu u) then h z else 0) =
            (U.card : ℝ)⁻¹ * w z - h z * ((U.card : ℝ)⁻¹ * (if C.bad s (hu u) then 1 else 0)) := fun u => by
          split_ifs <;> ring
        rw [hwp, Finset.sum_congr rfl fun u _ => e1 u, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]) hpart
  exact ⟨prefersD_iff_of_shared hpool hcen, superiorD_iff_of_shared hpool hcen⟩

theorem cycle_D (hP : ∑ s ∈ C.states, C.prob s = 1) {b c : W.Being} (hc : cap c) (hbc : b ≠ c)
    {s₀ s₁ : C.State} (hs : s₀ ≠ s₁) :
    let r : C.State → ℝ := fun s => (if s = s₀ then 1 else 0) - C.prob s₀
    let w₁ : C.State → W.Being → ℝ := fun s a => if a = b ∨ a = c then r s else 0
    let w₂ : C.State → W.Being → ℝ := fun s a => if a = c then r s else 0
    let w₃ : C.State → W.Being → ℝ := fun _ _ => 0
    PrefersD C cap w₂ w₃ ∧ PrefersD C cap w₃ w₂ ∧ PrefersD C cap w₃ w₁ ∧ ¬ PrefersD C cap w₁ w₃ ∧
      PrefersD C cap w₂ w₁ ∧ ¬ PrefersD C cap w₁ w₂ := by
  intro r w₁ w₂ w₃
  obtain ⟨hp0, hp1⟩ := prob_bounds hP hs
  set p := C.prob s₀ with hp
  have hcb : c ≠ b := fun h => hbc h.symm
  have hrmean : ∑ s ∈ C.states, C.prob s * r s = 0 := by
    simp only [r, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      C.mem_states, ite_true, ← Finset.sum_mul, hP, one_mul]
    ring

  have e1b : ∀ s, w₁ s b = r s := fun s => by simp [w₁]
  have e1c : ∀ s, w₁ s c = r s := fun s => by simp [w₁]
  have hcol : ∀ x s s', r s = r s' → w₁ s x = w₁ s' x := by
    intro x s s' h; simp only [w₁]; split_ifs <;> simp [h]
  have sh1 : SharedD C cap w₁ := sharedD_of_partner fun x _ => by
    by_cases hx : x = b
    · exact ⟨c, by rw [hx]; exact hcb, fun s s' h => hcol x s s' (by rw [e1c, e1c] at h; exact h)⟩
    · exact ⟨b, fun e => hx e.symm, fun s s' h => hcol x s s' (by rw [e1b, e1b] at h; exact h)⟩
  have sh3 : SharedD C cap w₃ := sharedD_of_sure fun _ _ _ _ => rfl
  have l2 : LoneAt C w₂ c := fun x hx s s' => by simp [w₂, hx]
  have l3 : LoneAt C w₃ c := fun _ _ _ _ => rfl
  have o23 : OwnPair C c w₂ w₃ := fun s x hx => by simp [w₂, w₃, hx]
  have e2c : ex C w₂ c = 0 := by simp only [ex, w₂, ite_true]; exact hrmean
  have e3c : ex C w₃ c = 0 := by simp [ex, w₃]
  have tie := prefersH_tie hc o23 (by rw [e2c, e3c])
  have p23 : PrefersD C cap w₂ w₃ := (prefersD_iff_lone hP l2 l3).2 tie.1
  have p32 : PrefersD C cap w₃ w₂ := (prefersD_iff_lone hP l3 l2).2 tie.2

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
    · simp only [w₁, h, ite_true]
    · simp only [w₁, h, ite_false, ← Finset.sum_mul, hP, one_mul]
  have hval3 : ∀ T φ, Contract.valueP C T φ w₃ = ∑ a ∈ W.upto T, C.chance a * φ 0 := by
    intro T φ
    rw [VeilRobust.valueP_eq_beings]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [w₃, ← Finset.sum_mul, hP, one_mul]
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
      have : r s₁ = -p := by simp only [r, Ne.symm hs, ite_false]; ring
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
  have p31 : PrefersD C cap w₃ w₁ := (prefersD_iff_of_shared sh3 sh1).2 pref31
  have n13 : ¬ PrefersD C cap w₁ w₃ := by
    rw [prefersD_iff_of_shared sh1 sh3]
    intro hp13
    obtain ⟨T, h1, h2⟩ := ((hp13.apply _ (chooser_min 0)).and strict31).exists
    linarith
  exact ⟨p23, p32, p31, n13, prefersD_trans p23 p31, fun h12 => n13 (prefersD_trans h12 p23)⟩

theorem others_eq_iff {w : C.State → W.Being → ℝ} {b : W.Being} {s s' : C.State} :
    others C w b s = others C w b s' ↔ ∀ x, x ≠ b → w s x = w s' x := by
  constructor
  · intro hk x hx
    have := congrFun hk x
    simpa only [others, hx, ite_false] using this
  · intro h
    funext x
    by_cases hx : x = b
    · simp only [others, hx, ite_true]
    · simp only [others, hx, ite_false]; exact h x hx

def NoOwnRiskD (C : Contract W) (cap : W.Being → Prop) (w w' : C.State → W.Being → ℝ) : Prop :=
  ∀ b, cap b → ((∀ s, w s b = w' s b) ∧
      ∀ s s', (others C w b s = others C w b s' ↔ others C w' b s = others C w' b s')) ∨
    (OnFactor C (others C w) w b ∧ OnFactor C (others C w') w' b)

theorem posD_sub {w w' : C.State → W.Being → ℝ} (h : NoOwnRiskD C cap w w') (φ : ℝ → ℝ) (b : W.Being) :
    posF C cap (others C w) φ w b - posF C cap (others C w') φ w' b =
      ∑ s ∈ C.states, C.prob s * φ (w s b) - ∑ s ∈ C.states, C.prob s * φ (w' s b) := by
  by_cases hb : cap b
  · rcases h b hb with ⟨e, hiff⟩ | ⟨h1, h2⟩
    · have hcm : ∀ s, cmean C (others C w) w s b = cmean C (others C w') w' s b := by
        intro s
        unfold cmean
        rw [Finset.filter_congr (fun s' _ => hiff s' s)]
        simp only [e]
      simp only [posF, hb, ite_true, hcm, e, sub_self]
    · rw [posF_of_onFactor (fun _ => h1), posF_of_onFactor (fun _ => h2)]
  · simp only [posF, hb, ite_false]

theorem valueD_sub {w w' : C.State → W.Being → ℝ} (h : NoOwnRiskD C cap w w') (T : ℕ) (φ : ℝ → ℝ) :
    valueD C cap T φ w - valueD C cap T φ w' = Contract.valueP C T φ w - Contract.valueP C T φ w' := by
  rw [VeilRobust.valueP_eq_beings, VeilRobust.valueP_eq_beings]
  unfold valueD valueF
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_sub, ← mul_sub, posD_sub h]

theorem prefersD_iff_post {w w' : C.State → W.Being → ℝ} (h : NoOwnRiskD C cap w w') :
    PrefersD C cap w w' ↔ Contract.PrefersP C w w' := by
  unfold PrefersD Contract.PrefersP
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)
  refine forall_congr' fun φ => imp_congr_right fun _ => ?_
  have e := valueD_sub h T φ
  constructor <;> intro hle <;> linarith

theorem superiorD_iff_post {w w' : C.State → W.Being → ℝ} (h : NoOwnRiskD C cap w w') :
    SuperiorD C cap w w' ↔ Contract.SuperiorP C w w' := by
  unfold SuperiorD Contract.SuperiorP
  refine and_congr (prefersD_iff_post h) (exists_congr fun φ => and_congr Iff.rfl
    (Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)))
  have e := valueD_sub h T φ
  constructor <;> intro hlt <;> linarith

theorem noOwnRiskD_of_noOwnRisk_all {w w' : C.State → W.Being → ℝ} (h : NoOwnRisk C (fun _ => True) w w') :
    NoOwnRiskD C (fun _ => True) w w' := by
  intro b _
  rcases h b trivial with e | ⟨h1, h2⟩
  · refine Or.inl ⟨e, fun s s' => ?_⟩
    rw [others_eq_iff, others_eq_iff]
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    rcases h x trivial with ex | ⟨hx1, hx2⟩
    · rw [ex s, ex s']
    · exact ⟨fun _ => hx2 s s', fun _ => hx1 s s'⟩
  · exact Or.inr ⟨onFactor_of_sure h1, onFactor_of_sure h2⟩

theorem prefersD_of_prefersP_shared {w w' : C.State → W.Being → ℝ} (hw' : SharedD C cap w')
    (h : Contract.PrefersP C w w') : PrefersD C cap w w' :=
  h.mono fun T hT φ hφ => by
    unfold valueD
    rw [valueF_of_onFactor hw']; exact (hT φ hφ).trans (post_le_valueF hφ T w)

theorem superiorD_of_superiorP_shared {w w' : C.State → W.Being → ℝ} (hw' : SharedD C cap w')
    (h : Contract.SuperiorP C w w') : SuperiorD C cap w w' := by
  obtain ⟨h1, φ, hφ, h2⟩ := h
  refine ⟨prefersD_of_prefersP_shared hw' h1, φ, hφ, h2.mono fun T hT => ?_⟩
  unfold valueD
  rw [valueF_of_onFactor hw']; exact lt_of_lt_of_le hT (post_le_valueF hφ T w)

theorem valueD_id (T : ℕ) (w : C.State → W.Being → ℝ) : valueD C cap T id w = Contract.valueP C T id w :=
  valueF_id T w

def ExcusedF {K : Type*} (C : Contract W) (cap : W.Being → Prop) (κ : W.Being → C.State → K) (l l' : C.Law) :
    Prop :=
  PrefersF C cap κ (C.welfare l) (C.welfare l')

def VeiledProtectsF {K : Type*} (C : Contract W) (cap : W.Being → Prop) (κ : W.Being → C.State → K) (l : C.Law) :
    Prop :=
  ∀ l' ∈ C.feasible, SuperiorF C cap κ (Contract.negS C l') (Contract.negS C l) → ExcusedF C cap κ l l'

theorem excusedG_of_valid (hP : ∑ s ∈ C.states, C.prob s = 1) {lC lL : C.Law} {b : W.Being} (hb : cap b)
    (D : ValidChoice C lC lL b) (hi : ∀ s, cmean C (kG C) (C.welfare lL) s b = ex C (C.welfare lL) b)
    (hi' : ∀ s, cmean C (kG C) (C.welfare lC) s b = ex C (C.welfare lC) b) : ExcusedF C cap (kG C) lL lC :=
  (prefersF_own_iff_indep hP hb D.ownPair hi hi').2 D.ex_le

theorem veiledProtectsG_of_valid (hP : ∑ s ∈ C.states, C.prob s = 1) {l : C.Law}
    (h : ∀ l' ∈ C.feasible, SuperiorF C cap (kG C) (Contract.negS C l') (Contract.negS C l) →
      ∃ b, cap b ∧ Nonempty (ValidChoice C l' l b) ∧
        (∀ s, cmean C (kG C) (C.welfare l) s b = ex C (C.welfare l) b) ∧
        (∀ s, cmean C (kG C) (C.welfare l') s b = ex C (C.welfare l') b)) :
    VeiledProtectsF C cap (kG C) l := by
  intro l' hl' hs
  obtain ⟨b, hb, ⟨D⟩, hi, hi'⟩ := h l' hl' hs
  exact excusedG_of_valid hP hb D hi hi'

theorem not_excusedG_of_own_lt (hP : ∑ s ∈ C.states, C.prob s = 1) {b : W.Being} (hb : cap b)
    {w w' : C.State → W.Being → ℝ} (h : OwnPair C b w w') (hi : ∀ s, cmean C (kG C) w s b = ex C w b)
    (hi' : ∀ s, cmean C (kG C) w' s b = ex C w' b) (hlt : ex C w b < ex C w' b) : ¬ PrefersF C cap (kG C) w w' :=
  fun hp => absurd ((prefersF_own_iff_indep hP hb h hi hi').1 hp) (not_le.2 hlt)

theorem not_prefersD_of_own_lt (hP : ∑ s ∈ C.states, C.prob s = 1) {b : W.Being} (hb : cap b)
    {w w' : C.State → W.Being → ℝ} (h : OwnPair C b w w') (hw : LoneAt C w b) (hlt : ex C w b < ex C w' b) :
    ¬ PrefersD C cap w w' :=
  fun hp => absurd ((prefersD_own_iff_lone hP hb h hw).1 hp) (not_le.2 hlt)

section ClassWise

variable {K : Type*} {κ : W.Being → C.State → K}

theorem posF_le_pos (hP : ∑ s ∈ C.states, C.prob s = 1) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (w : C.State → W.Being → ℝ) {b : W.Being} (hb : cap b) : posF C cap κ φ w b ≤ φ (ex C w b) := by
  simp only [posF, hb, ite_true]
  have hJ := hφ.2.le_map_sum (t := C.states) (w := C.prob) (p := fun s => cmean C κ w s b)
    (fun s _ => (C.prob_pos s).le) hP (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  have ht : ∑ s ∈ C.states, C.prob s * cmean C κ w s b = ex C w b := by
    simp only [cmean_eq_cls]; exact tower κ b (fun x => w x b)
  rw [ht] at hJ; exact hJ

theorem posF_sandwich (hP : ∑ s ∈ C.states, C.prob s = 1) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (w : C.State → W.Being → ℝ) {b : W.Being} (hb : cap b) :
    ∑ s ∈ C.states, C.prob s * φ (w s b) ≤ posF C cap κ φ w b ∧ posF C cap κ φ w b ≤ φ (ex C w b) :=
  ⟨post_le_posF hφ w b, posF_le_pos hP hφ w hb⟩

def Carries (C : Contract W) (κ : W.Being → C.State → K) (w w' : C.State → W.Being → ℝ) (b : W.Being) : Prop :=
  OnFactor C κ w' b ∨ (∀ s, cmean C κ w s b = ex C w b)

theorem posF_le_of_lottery (hP : ∑ s ∈ C.states, C.prob s = 1) {φ : ℝ → ℝ} (hφ : Chooser φ)
    {w w' : C.State → W.Being → ℝ} {b : W.Being} (hk : cap b → Carries C κ w w' b)
    (h : ∀ φ, Chooser φ → ∑ s ∈ C.states, C.prob s * φ (w' s b) ≤ ∑ s ∈ C.states, C.prob s * φ (w s b)) :
    posF C cap κ φ w' b ≤ posF C cap κ φ w b := by
  by_cases hb : cap b
  · rcases hk hb with h1 | h1
    · rw [posF_of_onFactor (fun _ => h1)]; exact (h φ hφ).trans (post_le_posF hφ w b)
    · rw [posF_of_indep hP hb h1]
      simp only [pos, hb, ite_true]
      exact (posF_le_pos hP hφ w' hb).trans (hφ.1 (h id chooser_id))
  · simp only [posF, hb, ite_false]; exact h φ hφ

theorem prefersFL_of_expect_carries (hP : ∑ s ∈ C.states, C.prob s = 1) {l l' : C.Law}
    (hk : ∀ b, cap b → Carries C κ (C.welfare l) (C.welfare l') b)
    (h : ∀ φ, Chooser φ → ∀ b, C.expect φ l' b ≤ C.expect φ l b) : PrefersFL C cap κ l l' :=
  Filter.Eventually.of_forall fun _ _ hφ => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (posF_le_of_lottery hP hφ (hk b) fun φ hφ => h φ hφ b) (C.chance_pos b).le

theorem superiorFL_of_expect_carries (hP : ∑ s ∈ C.states, C.prob s = 1) {l l' : C.Law}
    (hk : ∀ b, cap b → Carries C κ (C.welfare l) (C.welfare l') b)
    (h : ∀ φ, Chooser φ → ∀ b, C.expect φ l' b ≤ C.expect φ l b) (hs : ∃ b, C.expect id l' b < C.expect id l b) :
    SuperiorFL C cap κ l l' := by
  refine ⟨prefersFL_of_expect_carries hP hk h, id, chooser_id, ?_⟩
  obtain ⟨b₀, hb₀⟩ := hs
  refine (eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left
      (posF_le_of_lottery hP chooser_id (hk b) fun φ hφ => h φ hφ b) (C.chance_pos b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.chance_pos b₀)⟩
  rw [posF_id, posF_id]; exact hb₀

theorem superiorFL_of_expect'_carries (hP : ∑ s ∈ C.states, C.prob s = 1) {l l' : C.Law}
    (hk : ∀ b, cap b → Carries C κ (C.welfare l) (C.welfare l') b)
    (h : ∀ φ, Chooser φ → ∀ b, C.expect φ l' b ≤ C.expect φ l b) {φ0 : ℝ → ℝ} (hφ0 : Chooser φ0) {b0 : W.Being}
    (hb0 : cap b0 → OnFactor C κ (C.welfare l) b0 ∧ OnFactor C κ (C.welfare l') b0)
    (h0 : C.expect φ0 l' b0 < C.expect φ0 l b0) : SuperiorFL C cap κ l l' := by
  refine ⟨prefersFL_of_expect_carries hP hk h, φ0, hφ0, ?_⟩
  refine (eventually_ge_atTop (W.gen b0)).mono fun T hT => ?_
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left
      (posF_le_of_lottery hP hφ0 (hk b) fun φ hφ => h φ hφ b) (C.chance_pos b).le)
    ⟨b0, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.chance_pos b0)⟩
  have e : ∀ l'' : C.Law, OnFactor C κ (C.welfare l'') b0 → posF C cap κ φ0 (C.welfare l'') b0 = C.expect φ0 l'' b0 :=
    fun l'' hl => posF_of_onFactor fun _ => hl
  by_cases hb : cap b0
  · rw [e l (hb0 hb).1, e l' (hb0 hb).2]; exact h0
  · simp only [posF, hb, ite_false]; exact h0

theorem posF_mono {φ : ℝ → ℝ} (hφ : Chooser φ) {w w' : C.State → W.Being → ℝ} {b : W.Being}
    (h : ∀ s, w' s b ≤ w s b) : posF C cap κ φ w' b ≤ posF C cap κ φ w b := by
  unfold posF
  split_ifs
  · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (cmean_le h s)) (C.prob_pos s).le
  · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h s)) (C.prob_pos s).le

theorem posF_le_of_floor (hP : ∑ s ∈ C.states, C.prob s = 1) {φ : ℝ → ℝ} (hφ : Chooser φ)
    {w w' : C.State → W.Being → ℝ} {b : W.Being} {t : ℝ} (hfl : ∀ s, t ≤ w s b) (hm : ex C w' b ≤ t) :
    posF C cap κ φ w' b ≤ posF C cap κ φ w b := by
  by_cases hb : cap b
  · refine (posF_le_pos hP hφ w' hb).trans ?_
    refine le_trans ?_ (post_le_posF hφ w b)
    calc φ (ex C w' b) ≤ φ t := hφ.1 hm
      _ = ∑ s ∈ C.states, C.prob s * φ t := by rw [← Finset.sum_mul, hP, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hfl s)) (C.prob_pos s).le
  · simp only [posF, hb, ite_false]
    have hJ := hφ.2.le_map_sum (t := C.states) (w := C.prob) (p := fun s => w' s b)
      (fun s _ => (C.prob_pos s).le) hP (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hJ
    calc ∑ s ∈ C.states, C.prob s * φ (w' s b) ≤ φ (ex C w' b) := hJ
      _ ≤ φ t := hφ.1 hm
      _ = ∑ s ∈ C.states, C.prob s * φ t := by rw [← Finset.sum_mul, hP, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hfl s)) (C.prob_pos s).le

def Kept (C : Contract W) (cap : W.Being → Prop) (κ : W.Being → C.State → K) (w w' : C.State → W.Being → ℝ)
    (b : W.Being) : Prop :=
  (∀ s, w' s b ≤ w s b) ∨ (∃ t, (∀ s, t ≤ w s b) ∧ ex C w' b ≤ t) ∨
    ((cap b → Carries C κ w w' b) ∧
      ∀ φ, Chooser φ → ∑ s ∈ C.states, C.prob s * φ (w' s b) ≤ ∑ s ∈ C.states, C.prob s * φ (w s b))

theorem posF_le_of_kept (hP : ∑ s ∈ C.states, C.prob s = 1) {φ : ℝ → ℝ} (hφ : Chooser φ)
    {w w' : C.State → W.Being → ℝ} {b : W.Being} (h : Kept C cap κ w w' b) :
    posF C cap κ φ w' b ≤ posF C cap κ φ w b := by
  rcases h with h | ⟨t, hfl, hm⟩ | ⟨hk, hl⟩
  · exact posF_mono hφ h
  · exact posF_le_of_floor hP hφ hfl hm
  · exact posF_le_of_lottery hP hφ hk hl

theorem superiorFL_of_kept (hP : ∑ s ∈ C.states, C.prob s = 1) {l l' : C.Law}
    (hk : ∀ b, Kept C cap κ (C.welfare l) (C.welfare l') b) (hs : ∃ b, C.expect id l' b < C.expect id l b) :
    SuperiorFL C cap κ l l' := by
  refine ⟨Filter.Eventually.of_forall fun _ _ hφ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (posF_le_of_kept hP hφ (hk b)) (C.chance_pos b).le, id, chooser_id, ?_⟩
  obtain ⟨b₀, hb₀⟩ := hs
  refine (eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (posF_le_of_kept hP chooser_id (hk b))
      (C.chance_pos b).le) ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.chance_pos b₀)⟩
  rw [posF_id, posF_id]; exact hb₀

theorem conductOnly_of_sep (hsep : ∀ s s', (∀ a, C.bad s a ↔ C.bad s' a) → s = s') (w : C.State → W.Being → ℝ)
    (b : W.Being) : ConductOnly C w b :=
  fun s s' h => by rw [hsep s s' h]

theorem iff_core_of_sep (hsep : ∀ s s', (∀ a, C.bad s a ↔ C.bad s' a) → s = s') (l l' : C.Law) :
    (PrefersFL C cap (kG C) l l' ↔ C.Prefers l l') ∧ (SuperiorFL C cap (kG C) l l' ↔ C.Superior l l') :=
  conduct_iff_G (fun b _ => conductOnly_of_sep hsep _ b) (fun b _ => conductOnly_of_sep hsep _ b)

theorem nature_over_conduct (hP : ∑ s ∈ C.states, C.prob s = 1) {φ : ℝ → ℝ} (hφ : Chooser φ)
    {w w' : C.State → W.Being → ℝ} {b : W.Being} (hb : cap b) (hi : ∀ s, cmean C κ w s b = ex C w b)
    (ho : OnFactor C κ w' b) (hm : ex C w' b = ex C w b) :
    posF C cap κ φ w' b ≤ posF C cap κ φ w b := by
  rw [posF_of_indep hP hb hi, posF_of_onFactor (fun _ => ho)]
  simp only [pos, hb, ite_true]
  rw [← hm]
  have := hφ.2.le_map_sum (t := C.states) (w := C.prob) (p := fun s => w' s b) (fun s _ => (C.prob_pos s).le) hP
    (fun _ _ => Set.mem_univ _)
  simpa [smul_eq_mul, ex] using this

end ClassWise

end APCommonFactor
end Lex
