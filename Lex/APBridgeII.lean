import Lex.APBridge

open Finset Filter

namespace Lex
namespace APBridgeII

open Classical Contract HybridRisk APBridge

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

noncomputable def ty (C : Contract W) (b : W.Being) (s : C.State) : Bool := decide (C.bad s b)

noncomputable def cm (C : Contract W) (w : C.State → W.Being → ℝ) (s : C.State) (b : W.Being) : ℝ :=
  cmean C (ty C) w s b

noncomputable def posT (C : Contract W) (cap : W.Being → Prop) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ)
    (b : W.Being) : ℝ :=
  if cap b then ∑ s ∈ C.states, C.prob s * φ (cm C w s b) else ∑ s ∈ C.states, C.prob s * φ (w s b)

noncomputable def valueT (C : Contract W) (cap : W.Being → Prop) (T : ℕ) (φ : ℝ → ℝ)
    (w : C.State → W.Being → ℝ) : ℝ :=
  ∑ b ∈ W.upto T, C.chance b * posT C cap φ w b

def PrefersT (C : Contract W) (cap : W.Being → Prop) (w w' : C.State → W.Being → ℝ) : Prop :=
  ∀ᶠ T in atTop, ∀ φ, Chooser φ → valueT C cap T φ w' ≤ valueT C cap T φ w

def SuperiorT (C : Contract W) (cap : W.Being → Prop) (w w' : C.State → W.Being → ℝ) : Prop :=
  PrefersT C cap w w' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, valueT C cap T φ w' < valueT C cap T φ w

def TypeOnly (C : Contract W) (w : C.State → W.Being → ℝ) (b : W.Being) : Prop :=
  ∀ s s', (C.bad s b ↔ C.bad s' b) → w s b = w s' b

theorem ty_eq_iff {b : W.Being} {s s' : C.State} : ty C b s' = ty C b s ↔ (C.bad s' b ↔ C.bad s b) := by
  unfold ty; exact decide_eq_decide

section Generic

variable {K : Type*}

theorem cmean_of_const_on {κ : W.Being → C.State → K} {w : C.State → W.Being → ℝ} {b : W.Being} {s : C.State}
    (h : ∀ s', κ b s' = κ b s → w s' b = w s b) : cmean C κ w s b = w s b := by
  have hpos : 0 < ∑ s' ∈ C.states.filter (fun s' => κ b s' = κ b s), C.prob s' :=
    Finset.sum_pos (fun i _ => C.prob_pos i)
      ⟨s, Finset.mem_filter.2 ⟨C.mem_states s, (rfl : κ b s = κ b s)⟩⟩
  unfold cmean
  rw [Finset.sum_congr rfl fun s' hs' => by rw [h s' (Finset.mem_filter.1 hs').2], ← Finset.sum_mul]
  exact mul_div_cancel_left₀ _ hpos.ne'

theorem cmean_of_const_class (hP : ∑ s ∈ C.states, C.prob s = 1) {κ : W.Being → C.State → K}
    {w : C.State → W.Being → ℝ} {b : W.Being} {s : C.State} (hκ : ∀ s', κ b s' = κ b s) :
    cmean C κ w s b = ex C w b := by
  unfold cmean
  rw [Finset.filter_true_of_mem fun s' _ => hκ s', hP, div_one]; rfl

theorem cmean_le {κ : W.Being → C.State → K} {w w' : C.State → W.Being → ℝ} {b : W.Being}
    (h : ∀ s, w' s b ≤ w s b) (s : C.State) : cmean C κ w' s b ≤ cmean C κ w s b := by
  have hpos : 0 < ∑ s' ∈ C.states.filter (fun s' => κ b s' = κ b s), C.prob s' :=
    Finset.sum_pos (fun i _ => C.prob_pos i)
      ⟨s, Finset.mem_filter.2 ⟨C.mem_states s, (rfl : κ b s = κ b s)⟩⟩
  unfold cmean
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (h s') (C.prob_pos s').le) hpos.le

theorem cmean_lt {κ : W.Being → C.State → K} {w w' : C.State → W.Being → ℝ} {b : W.Being}
    (h : ∀ s, w' s b ≤ w s b) {s₀ : C.State} (h₀ : w' s₀ b < w s₀ b) : cmean C κ w' s₀ b < cmean C κ w s₀ b := by
  have hpos : 0 < ∑ s' ∈ C.states.filter (fun s' => κ b s' = κ b s₀), C.prob s' :=
    Finset.sum_pos (fun i _ => C.prob_pos i)
      ⟨s₀, Finset.mem_filter.2 ⟨C.mem_states s₀, (rfl : κ b s₀ = κ b s₀)⟩⟩
  unfold cmean
  exact div_lt_div_of_pos_right
    (Finset.sum_lt_sum (fun s' _ => mul_le_mul_of_nonneg_left (h s') (C.prob_pos s').le)
      ⟨s₀, Finset.mem_filter.2 ⟨C.mem_states s₀, (rfl : κ b s₀ = κ b s₀)⟩,
        mul_lt_mul_of_pos_left h₀ (C.prob_pos s₀)⟩) hpos

end Generic

theorem cm_of_typeOnly {w : C.State → W.Being → ℝ} {b : W.Being} (h : TypeOnly C w b) (s : C.State) :
    cm C w s b = w s b :=
  cmean_of_const_on fun s' hs' => h s' s (ty_eq_iff.1 hs')

theorem typeOnly_of_sure {w : C.State → W.Being → ℝ} {b : W.Being} (h : ∀ s s', w s b = w s' b) : TypeOnly C w b :=
  fun s s' _ => h s s'

theorem typeOnly_of_conduct {w : C.State → W.Being → ℝ} {b : W.Being} {vBad vGood : ℝ}
    (h : ∀ s, w s b = if C.bad s b then vBad else vGood) : TypeOnly C w b := by
  intro s s' hss
  rw [h s, h s']
  by_cases hb : C.bad s b
  · simp only [hb, hss.1 hb, ite_true]
  · have hb' : ¬ C.bad s' b := fun h' => hb (hss.2 h')
    simp only [hb, hb', ite_false]

theorem posT_eq_pos_of_constType (hP : ∑ s ∈ C.states, C.prob s = 1) {b : W.Being} (hb : ∀ s, ¬ C.bad s b)
    (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) : posT C cap φ w b = pos C cap φ w b := by
  unfold posT pos
  split_ifs
  · have hc : ∀ s, cm C w s b = ex C w b := fun s =>
      cmean_of_const_class hP fun s' => ty_eq_iff.2 ⟨fun h => (hb s' h).elim, fun h => (hb s h).elim⟩
    simp only [hc]
    rw [← Finset.sum_mul, hP, one_mul]
  · rfl

theorem not_bad_of_not_actor {b : W.Being} (hb : ¬ W.actor b) (s : C.State) : ¬ C.bad s b :=
  fun h => hb (C.bad_actor s b h)

def NoOwnRiskT (C : Contract W) (cap : W.Being → Prop) (w w' : C.State → W.Being → ℝ) : Prop :=
  ∀ b, cap b → (∀ s, w s b = w' s b) ∨ (TypeOnly C w b ∧ TypeOnly C w' b)

theorem noOwnRiskT_of_noOwnRisk {w w' : C.State → W.Being → ℝ} (h : NoOwnRisk C cap w w') :
    NoOwnRiskT C cap w w' :=
  fun b hb => (h b hb).imp id fun ⟨h1, h2⟩ => ⟨typeOnly_of_sure h1, typeOnly_of_sure h2⟩

theorem posT_sub {w w' : C.State → W.Being → ℝ} (h : NoOwnRiskT C cap w w') (φ : ℝ → ℝ) (b : W.Being) :
    posT C cap φ w b - posT C cap φ w' b =
      ∑ s ∈ C.states, C.prob s * φ (w s b) - ∑ s ∈ C.states, C.prob s * φ (w' s b) := by
  by_cases hb : cap b
  · rcases h b hb with e | ⟨h1, h2⟩
    · simp only [posT, hb, ite_true, cm, cmean, e, sub_self]
    · simp only [posT, hb, ite_true, cm_of_typeOnly h1, cm_of_typeOnly h2]
  · simp only [posT, hb, ite_false]

theorem valueT_sub {w w' : C.State → W.Being → ℝ} (h : NoOwnRiskT C cap w w') (T : ℕ) (φ : ℝ → ℝ) :
    valueT C cap T φ w - valueT C cap T φ w' = Contract.valueP C T φ w - Contract.valueP C T φ w' := by
  rw [VeilRobust.valueP_eq_beings, VeilRobust.valueP_eq_beings]
  unfold valueT
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_sub, ← mul_sub, posT_sub h]

theorem prefersT_iff {w w' : C.State → W.Being → ℝ} (h : NoOwnRiskT C cap w w') :
    PrefersT C cap w w' ↔ Contract.PrefersP C w w' := by
  unfold PrefersT Contract.PrefersP
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)
  refine forall_congr' fun φ => imp_congr_right fun _ => ?_
  have e := valueT_sub h T φ
  constructor <;> intro hle <;> linarith

theorem superiorT_iff {w w' : C.State → W.Being → ℝ} (h : NoOwnRiskT C cap w w') :
    SuperiorT C cap w w' ↔ Contract.SuperiorP C w w' := by
  unfold SuperiorT Contract.SuperiorP
  refine and_congr (prefersT_iff h) (exists_congr fun φ => and_congr Iff.rfl
    (Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)))
  have e := valueT_sub h T φ
  constructor <;> intro hlt <;> linarith

def JustifiedT (C : Contract W) (cap : W.Being → Prop) (l : C.Law) : Prop :=
  l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ¬ SuperiorT C cap (C.welfare l') (C.welfare l)

theorem prefers_iff_prefersTL {l l' : C.Law} (h : NoOwnRiskT C cap (C.welfare l) (C.welfare l')) :
    C.Prefers l l' ↔ PrefersT C cap (C.welfare l) (C.welfare l') :=
  (prefersT_iff h).symm

theorem superior_iff_superiorTL {l l' : C.Law} (h : NoOwnRiskT C cap (C.welfare l) (C.welfare l')) :
    C.Superior l l' ↔ SuperiorT C cap (C.welfare l) (C.welfare l') :=
  (superiorT_iff h).symm

theorem justified_iff_justifiedT {l : C.Law}
    (h : ∀ l' ∈ C.feasible, NoOwnRiskT C cap (C.welfare l') (C.welfare l)) : C.Justified l ↔ JustifiedT C cap l :=
  and_congr Iff.rfl (forall₂_congr fun l' hl' => not_congr (superior_iff_superiorTL (h l' hl')))

theorem victim_tie_not_post {b : W.Being} (hb : cap b) {w w' : C.State → W.Being → ℝ} (h : OwnPair C b w w')
    {w₀ : ℝ} (hsure : ∀ s, w' s b = w₀) (hm : ∀ s, cm C w s b = w₀) {s₀ : C.State} (hdown : w s₀ b < w₀) :
    PrefersT C cap w w' ∧ PrefersT C cap w' w ∧ ¬ Contract.PrefersP C w w' := by
  have hm' : ∀ s, cm C w' s b = w₀ := fun s => by
    rw [cm_of_typeOnly (typeOnly_of_sure fun s s' => by rw [hsure s, hsure s']) s, hsure s]
  have e : ∀ T φ, valueT C cap T φ w = valueT C cap T φ w' := fun T φ => by
    unfold valueT
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a = b
    · subst ha; simp only [posT, hb, ite_true, hm, hm']
    · have hc : ∀ s, w s a = w' s a := fun s => h s a ha
      simp only [posT, cm, cmean, hc]
  exact ⟨Filter.Eventually.of_forall fun T φ _ => (e T φ).ge, Filter.Eventually.of_forall fun T φ _ => (e T φ).le,
    post_not_prefers_of_downside h hsure hdown⟩

theorem superiorT_of_pareto {w w' : C.State → W.Being → ℝ} (h1 : ∀ s b, w' s b ≤ w s b)
    (h2 : ∃ s b, w' s b < w s b) : SuperiorT C cap w w' := by
  have hle : ∀ φ, Chooser φ → ∀ b, posT C cap φ w' b ≤ posT C cap φ w b := by
    intro φ hφ b
    unfold posT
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
  unfold posT
  split_ifs
  · exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (cmean_le (fun s => h1 s b₀) s) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left (cmean_lt (fun s => h1 s b₀) hlt) (C.prob_pos s₀)⟩
  · exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (h1 s b₀) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left hlt (C.prob_pos s₀)⟩

theorem superiorT_of_bad_harm {l l' : C.Law} {k t : W.Being} (hk : W.actor k)
    (ht : ∀ s, C.welfare l s t ≤ C.welfare l' s t) (hbad : ∀ s, C.bad s k → C.welfare l s t < C.welfare l' s t)
    (hothers : ∀ s c, c ≠ t → C.welfare l s c ≤ C.welfare l' s c) :
    SuperiorT C cap (C.welfare l') (C.welfare l) := by
  refine superiorT_of_pareto (fun s c => ?_) ?_
  · by_cases hc : c = t
    · subst hc; exact ht s
    · exact hothers s c hc
  · obtain ⟨s₀, hs₀⟩ := (C.bad_possible k hk).1
    exact ⟨s₀, t, hbad s₀ hs₀⟩

theorem superiorHL_of_bad_harm {l l' : C.Law} {k t : W.Being} (hk : W.actor k)
    (ht : ∀ s, C.welfare l s t ≤ C.welfare l' s t) (hbad : ∀ s, C.bad s k → C.welfare l s t < C.welfare l' s t)
    (hothers : ∀ φ, Chooser φ → ∀ c, c ≠ t → C.expect φ l c ≤ C.expect φ l' c) : SuperiorHL C cap l' l := by
  refine superiorHL_of_expect (fun φ hφ c => ?_) ⟨t, ?_⟩
  · by_cases hc : c = t
    · subst hc
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (ht s)) (C.prob_pos s).le
    · exact hothers φ hφ c hc
  · obtain ⟨s₀, hs₀⟩ := (C.bad_possible k hk).1
    exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (ht s) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left (hbad s₀ hs₀) (C.prob_pos s₀)⟩

theorem pool_tieH (hE : C.EqualBadChance) (hall : ∀ b, cap b) {ι : Type*} {U : Finset ι} (hU : U.Nonempty) {hu : ι → W.Being}
    {ch : W.Being} {lcen lpool : C.Law} {w h : W.Being → ℝ} (hact : ∀ u, W.actor (hu u)) (hch : W.actor ch)
    (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0)
    (hwp : ∀ s b, C.welfare lpool s b = ∑ u ∈ U, (U.card : ℝ)⁻¹ * (w b - if C.bad s (hu u) then h b else 0)) :
    PrefersHL C cap lcen lpool ∧ PrefersHL C cap lpool lcen ∧ ¬ SuperiorHL C cap lpool lcen := by
  have e : ∀ b (x : W.Being), ∑ s ∈ C.states, C.prob s * (w b - if C.bad s x then h b else 0) =
      ∑ s ∈ C.states, C.prob s * (if C.bad s x then w b - h b else w b) := fun b x =>
    Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
  have hc : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hmean : ∀ b, ex C (C.welfare lpool) b = ex C (C.welfare lcen) b := by
    intro b
    have step : ∀ s, C.prob s * C.welfare lpool s b =
        ∑ u ∈ U, (U.card : ℝ)⁻¹ * (C.prob s * (w b - if C.bad s (hu u) then h b else 0)) := fun s => by
      rw [hwp, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
    have hu' : ∀ u ∈ U, ∑ s ∈ C.states, (U.card : ℝ)⁻¹ * (C.prob s * (w b - if C.bad s (hu u) then h b else 0)) =
        (U.card : ℝ)⁻¹ * ex C (C.welfare lcen) b := fun u _ => by
      rw [← Finset.mul_sum, e b (hu u), Contract.same_chance hE (hact u) hch, ← e b ch]
      unfold ex; simp only [hwc]
    unfold ex
    rw [Finset.sum_congr rfl fun s _ => step s, Finset.sum_comm, Finset.sum_congr rfl hu', Finset.sum_const,
      nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    rfl
  obtain ⟨a, b, -, d⟩ := tieH_of_means (cap := cap) (fun b _ => (hmean b).symm) (fun b hb => (hb (hall b)).elim)
  exact ⟨a, b, d⟩

def VeiledProtectsD (C : Contract W) (cap : W.Being → Prop) (l : C.Law) : Prop :=
  ∀ l' ∈ C.feasible, SuperiorH C cap (Contract.negS C l') (Contract.negS C l) → HExcused C cap l l'

def CascadeD (C : Contract W) (cap : W.Being → Prop) (I : Institutions C) (t : ℝ) : Set C.Law :=
  stepsAfterH C cap I t (filterOr C {l | JustifiedH C cap l} (VeiledProtectsD C cap))

theorem veiledProtectsD_of_valid {l : C.Law}
    (h : ∀ l' ∈ C.feasible, SuperiorH C cap (Contract.negS C l') (Contract.negS C l) →
      ∃ b, cap b ∧ Nonempty (ValidChoice C l' l b)) : VeiledProtectsD C cap l := by
  intro l' hl' hs
  obtain ⟨b, hb, ⟨D⟩⟩ := h l' hl' hs
  exact consent_excused hb D

theorem not_veiledProtectsD_of_own_lt {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hs : SuperiorH C cap (Contract.negS C l') (Contract.negS C l)) {b : W.Being} (hb : cap b)
    (h : OwnPair C b (C.welfare l) (C.welfare l')) (hlt : ex C (C.welfare l) b < ex C (C.welfare l') b) :
    ¬ VeiledProtectsD C cap l :=
  fun hp => not_excused_of_own_lt hb h hlt (hp l' hl' hs)

theorem not_veiledProtectsD {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hs : SuperiorH C cap (Contract.negS C l') (Contract.negS C l)) (hn : ¬ HExcused C cap l l') :
    ¬ VeiledProtectsD C cap l :=
  fun hp => hn (hp l' hl' hs)

theorem veiledProtectsD_of_prefers {l : C.Law} (h : ∀ l' ∈ C.feasible, HExcused C cap l l') :
    VeiledProtectsD C cap l :=
  fun l' hl' _ => h l' hl'

theorem protectsOrH_of_D {l : C.Law} (h : VeiledProtectsD C cap l) : ProtectsOrH C cap l :=
  fun l' hl' hs => Or.inr (h l' hl' hs)

theorem veiledProtectsD_iff {l : C.Law}
    (h : ∀ l' ∈ C.feasible, SuperiorH C cap (Contract.negS C l') (Contract.negS C l) →
      (HExcused C cap l l' ↔ ConsentExcused C l l')) :
    VeiledProtectsD C cap l ↔ VeiledProtectsH C cap l :=
  forall₂_congr fun l' hl' => ⟨fun h1 hs => (h l' hl' hs).1 (h1 hs), fun h1 hs => (h l' hl' hs).2 (h1 hs)⟩

theorem cascadeD_eq_cascadeV (I : Institutions C) (t : ℝ)
    (h : ∀ l, JustifiedH C cap l → ∀ l' ∈ C.feasible,
      SuperiorH C cap (Contract.negS C l') (Contract.negS C l) → (HExcused C cap l l' ↔ ConsentExcused C l l')) :
    CascadeD C cap I t = CascadeV C cap I t := by
  unfold CascadeD CascadeV
  rw [filterOr_congr fun l hl => veiledProtectsD_iff (h l hl)]

end APBridgeII
end Lex
