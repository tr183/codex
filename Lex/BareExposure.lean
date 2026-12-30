import Lex.BareAnyTwo
import Lex.PremiseFacts

namespace Lex.BareExposure

open Finset Contract Filter Classical Concentration

variable {W : World} {C : Contract W} {l l' : C.Law} {X X' : C.State → W.Being → Prop} {g w g' w' : ℝ}

def Two (l : C.Law) (X : C.State → W.Being → Prop) (g w : ℝ) : Prop :=
  ∀ s b, C.welfare l s b = if X s b then w else g

noncomputable def wt (C : Contract W) (T : ℕ) : ℝ := ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b

noncomputable def mean (C : Contract W) (X : C.State → W.Being → Prop) (T : ℕ) : ℝ :=
  (∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * if X s b then 1 else 0) / wt C T

theorem wt_pos (hS : Nonempty C.State) : ∀ᶠ T in atTop, 0 < wt C T := by
  obtain ⟨s⟩ := hS
  obtain ⟨b, -⟩ := C.some_bad s
  refine eventually_atTop.2 ⟨W.gen b, fun T hT => ?_⟩
  exact Finset.sum_pos (fun s _ => Finset.sum_pos (fun c _ => Contract.weight_pos s c) ⟨b, W.mem_upto.2 hT⟩)
    ⟨s, C.mem_states s⟩

theorem mean_mul {T : ℕ} (h : 0 < wt C T) :
    wt C T * mean C X T = ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * if X s b then (1 : ℝ) else 0 := by
  unfold mean
  exact mul_div_cancel₀ _ h.ne'

theorem mean_mem {T : ℕ} (h : 0 < wt C T) : 0 ≤ mean C X T ∧ mean C X T ≤ 1 := by
  constructor
  · refine div_nonneg (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun b _ => ?_) h.le
    split_ifs
    · linarith [Contract.weight_pos (C := C) s b]
    · simp
  · refine (div_le_one h).2 (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => ?_)
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]
      exact (Contract.weight_pos s b).le

theorem value_two (hl : Two l X g w) {T : ℕ} (h : 0 < wt C T) (φ : ℝ → ℝ) :
    C.value T φ l = wt C T * lv φ (mean C X T) g w := by
  have e : wt C T * lv φ (mean C X T) g w = wt C T * φ g + wt C T * mean C X T * (φ w - φ g) := by
    unfold lv
    ring
  rw [e, mean_mul h]
  unfold Contract.value wt
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hl s b]
  split_ifs <;> ring

theorem value_sure {d : ℝ} (hd : ∀ s b, C.welfare l s b = d) (T : ℕ) (φ : ℝ → ℝ) : C.value T φ l = wt C T * φ d := by
  unfold Contract.value wt
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by rw [hd]

theorem mean_eq_own (hm : 0 < Contract.mass C) (T : ℕ) : mean C X T =
    (∑ b ∈ W.upto T, C.chance b * PremiseFacts.expChance X b) / ∑ b ∈ W.upto T, C.chance b := by
  have h1 : wt C T = Contract.mass C * ∑ b ∈ W.upto T, C.chance b := by
    unfold wt Contract.mass
    rw [Finset.sum_mul_sum]
  have h2 : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (if X s b then (1 : ℝ) else 0) =
      Contract.mass C * ∑ b ∈ W.upto T, C.chance b * PremiseFacts.expChance X b := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold PremiseFacts.expChance
    rw [mul_left_comm, mul_div_cancel₀ _ hm.ne', Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  unfold mean
  rw [h1, h2, mul_div_mul_left _ _ hm.ne']

theorem le_mean (hm : 0 < Contract.mass C) {a : ℝ} (ha : ∀ b, a ≤ PremiseFacts.expChance X b) {T : ℕ}
    (hT : 0 < ∑ b ∈ W.upto T, C.chance b) : a ≤ mean C X T := by
  rw [mean_eq_own hm, le_div_iff₀ hT, Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (ha b) (C.chance_pos b).le

theorem mean_le (hm : 0 < Contract.mass C) {a : ℝ} (ha : ∀ b, PremiseFacts.expChance X b ≤ a) {T : ℕ}
    (hT : 0 < ∑ b ∈ W.upto T, C.chance b) : mean C X T ≤ a := by
  rw [mean_eq_own hm, div_le_iff₀ hT, Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => by
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (ha b) (C.chance_pos b).le

theorem mean_of_exposure (E : Exposure C) : ∀ᶠ T in atTop, mean C E.exposed T = E.p := by
  obtain ⟨s⟩ := E.inhabited
  obtain ⟨b, -⟩ := C.some_bad s
  refine eventually_atTop.2 ⟨W.gen b, fun T hT => ?_⟩
  have h0 : 0 < ∑ b ∈ W.upto T, C.chance b :=
    Finset.sum_pos (fun c _ => C.chance_pos c) ⟨b, W.mem_upto.2 hT⟩
  exact le_antisymm (mean_le E.mass_pos (fun b => (PremiseFacts.expChance_of_exposure E b).le) h0)
    (le_mean E.mass_pos (fun b => (PremiseFacts.expChance_of_exposure E b).ge) h0)

theorem exists_exposure_of_common (hS : Nonempty C.State) (P : C.State → Prop) :
    ∃ E : Exposure C, ∀ s b, E.exposed s b ↔ P s := by
  have hm : (∑ s ∈ C.states, C.prob s) ≠ 0 := by
    obtain ⟨s⟩ := hS
    exact (Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, C.mem_states s⟩).ne'
  exact ⟨⟨fun s _ => P s, (∑ s ∈ C.states.filter P, C.prob s) / ∑ s ∈ C.states, C.prob s,
    fun _ => (div_mul_cancel₀ _ hm).symm, hS⟩, fun _ _ => Iff.rfl⟩

theorem superior_of_within (hl' : Two l' X' g' w') (hr : ∀ s b, w' ≤ C.welfare l s b ∧ C.welfare l s b ≤ g')
    (h : ∀ᶠ T in atTop, C.value T id l' < C.value T id l) : C.Superior l l' := by
  refine ⟨h.mono fun T hT φ hφ => ?_, id, chooser_id, h⟩
  rcases isEmpty_or_nonempty C.State with hE | ⟨⟨s₀⟩⟩
  · unfold Contract.value
    rw [Finset.eq_empty_of_forall_notMem (s := C.states) fun s _ => hE.elim s, Finset.sum_empty, Finset.sum_empty]
  obtain ⟨b₀, -⟩ := C.some_bad s₀
  have hle : w' ≤ g' := (hr s₀ b₀).1.trans (hr s₀ b₀).2
  rcases hle.eq_or_lt with he | hlt
  · refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hφ.1 ?_) (Contract.weight_pos s b).le
    rw [hl' s b]
    split_ifs
    · exact (hr s b).1
    · exact he ▸ (hr s b).1
  · set m := (φ g' - φ w') / (g' - w') with hm
    have hm0 : 0 ≤ m := div_nonneg (sub_nonneg.2 (hφ.1 hle)) (sub_nonneg.2 hle)
    have hmg : m * (g' - w') = φ g' - φ w' := div_mul_cancel₀ _ (sub_pos.2 hlt).ne'
    have chord : ∀ x, w' ≤ x → x ≤ g' → φ w' + m * (x - w') ≤ φ x := by
      intro x h1 h2
      have hc := hφ.2.2 (Set.mem_univ w') (Set.mem_univ g')
        (div_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hle)) (div_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hle))
        (by rw [← add_div]; rw [div_eq_one_iff_eq (sub_pos.2 hlt).ne']; ring)
      simp only [smul_eq_mul] at hc
      have e1 : (g' - x) / (g' - w') * w' + (x - w') / (g' - w') * g' = x := by
        field_simp [(sub_pos.2 hlt).ne']
        ring
      rw [e1] at hc
      refine le_trans (le_of_eq ?_) hc
      rw [hm]
      field_simp [(sub_pos.2 hlt).ne']
      ring
    have key : ∀ (ψ : C.Law), C.value T (fun x => φ w' + m * (x - w')) ψ =
        (∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (φ w' - m * w')) + m * C.value T id ψ := by
      intro ψ
      unfold Contract.value
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [id]
      ring
    calc C.value T φ l' = C.value T (fun x => φ w' + m * (x - w')) l' := by
          unfold Contract.value
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hl' s b]
          show _ * φ _ = _ * (φ w' + m * (_ - w'))
          split_ifs
          · rw [sub_self, mul_zero, add_zero]
          · rw [hmg]
            ring
      _ ≤ C.value T (fun x => φ w' + m * (x - w')) l := by
          rw [key, key]
          have := mul_le_mul_of_nonneg_left hT.le hm0
          linarith
      _ ≤ C.value T φ l := Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (chord _ (hr s b).1 (hr s b).2) (Contract.weight_pos s b).le

theorem total_lt (hl : Two l X g w) (hl' : Two l' X' g' w') (hS : Nonempty C.State)
    (h : ∀ᶠ T in atTop, g' - mean C X' T * (g' - w') < g - mean C X T * (g - w)) :
    ∀ᶠ T in atTop, C.value T id l' < C.value T id l := by
  filter_upwards [h, wt_pos hS] with T hT hw
  rw [value_two hl hw, value_two hl' hw]
  refine mul_lt_mul_of_pos_left ?_ hw
  simp only [lv, id]
  linarith

theorem safer_superior (hl : Two l X g w) (hl' : Two l' X' g' w') (hS : Nonempty C.State) (hg : w' ≤ g ∧ g ≤ g')
    (hw : w' ≤ w ∧ w ≤ g')
    (h : ∀ᶠ T in atTop, (g' - g) + mean C X T * (g - w) < mean C X' T * (g' - w')) : C.Superior l l' := by
  refine superior_of_within hl' (fun s b => ?_) (total_lt hl hl' hS (h.mono fun T hT => by linarith))
  rw [hl s b]
  split_ifs
  · exact hw
  · exact hg

theorem split_rejects {G D Ds κ : ℝ} (hC : Two l' X G (G - D)) (hP : Two l X (G - κ) (G - κ - Ds))
    (hS : Nonempty C.State) (hf : l ∈ C.feasible) (hDs : 0 ≤ Ds) (hκ0 : 0 ≤ κ) (hκD : κ + Ds ≤ D)
    (h : ∀ᶠ T in atTop, κ < mean C X T * (D - Ds)) : ¬ C.Justified l' := fun hj =>
  hj.2 l hf (safer_superior hP hC hS ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (h.mono fun T hT => by nlinarith))

theorem sure_iff {v H c : ℝ} (hL : Two l' X v (v - H)) (hK : ∀ s b, C.welfare l s b = v - c) (hS : Nonempty C.State) :
    C.Prefers l l' ↔ ∀ᶠ T in atTop, c ≤ mean C X T * H := by
  constructor
  · intro h
    filter_upwards [h, wt_pos hS] with T hT hw
    have := hT id chooser_id
    rw [value_two hL hw, value_sure hK] at this
    have := le_of_mul_le_mul_left this hw
    simp only [lv, id] at this
    linarith
  · intro h
    filter_upwards [h, wt_pos hS] with T hT hw φ hφ
    rw [value_two hL hw, value_sure hK]
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    obtain ⟨h0, h1⟩ := mean_mem (X := X) hw
    have hc' := hφ.2.2 (Set.mem_univ v) (Set.mem_univ (v - H)) (sub_nonneg.2 h1) h0 (by ring)
    simp only [smul_eq_mul] at hc'
    unfold lv
    exact hc'.trans (hφ.1 (by linarith))

theorem own_chance_superior {gb wb : W.Being → ℝ} {gb' wb' : W.Being → ℝ}
    (hl : ∀ s b, C.welfare l s b = if X s b then wb b else gb b)
    (hl' : ∀ s b, C.welfare l' s b = if X' s b then wb' b else gb' b)
    (hcmp : ∀ b φ, Chooser φ → lv φ (PremiseFacts.expChance X' b) (gb' b) (wb' b) ≤
      lv φ (PremiseFacts.expChance X b) (gb b) (wb b)) (hm : 0 < Contract.mass C)
    (hlt : ∃ b, lv id (PremiseFacts.expChance X' b) (gb' b) (wb' b) < lv id (PremiseFacts.expChance X b) (gb b) (wb b)) :
    C.Superior l l' := by
  refine superior_of_expect (fun φ hφ b => ?_) ?_
  · rw [PremiseFacts.expect_eq_exposure hl hm, PremiseFacts.expect_eq_exposure hl' hm]
    exact mul_le_mul_of_nonneg_left (hcmp b φ hφ) hm.le
  · obtain ⟨b, hb⟩ := hlt
    refine ⟨b, ?_⟩
    rw [PremiseFacts.expect_eq_exposure hl hm, PremiseFacts.expect_eq_exposure hl' hm]
    exact mul_lt_mul_of_pos_left hb hm

theorem superior_of_fewer (hl : Two l X g w) (hl' : Two l' X' g' w') (hS : Nonempty C.State) (hwg : w ≤ g)
    (hg : g' ≤ g) (hw : w' ≤ w) (hp : ∀ᶠ T in atTop, mean C X T ≤ mean C X' T)
    (h : ∀ᶠ T in atTop, g' - mean C X' T * (g' - w') < g - mean C X T * (g - w)) : C.Superior l l' := by
  refine ⟨?_, id, chooser_id, total_lt hl hl' hS h⟩
  filter_upwards [hp, wt_pos hS] with T hT hw' φ hφ
  rw [value_two hl hw', value_two hl' hw']
  exact mul_le_mul_of_nonneg_left (lv_dominance hφ.1 (mean_mem hw').1 hT (mean_mem hw').2 hwg hg hw) hw'.le

theorem superior_of_fewer_errors (hl : Two l X g w) (hl' : Two l' X' g w) (hS : Nonempty C.State) (hwg : w < g)
    (hp : ∀ᶠ T in atTop, mean C X T < mean C X' T) : C.Superior l l' :=
  superior_of_fewer hl hl' hS hwg.le le_rfl le_rfl (hp.mono fun _ h => h.le)
    (hp.mono fun T h => by nlinarith [mul_lt_mul_of_pos_right h (sub_pos.2 hwg)])

theorem not_superior_of_less (hl : Two l X g w) (hl' : Two l' X' g' w') (hS : Nonempty C.State)
    (h : ∃ᶠ T in atTop, g - mean C X T * (g - w) < g' - mean C X' T * (g' - w')) : ¬ C.Superior l l' := by
  rintro ⟨hp, -⟩
  obtain ⟨T, h1, h2, h3⟩ := (h.and_eventually (hp.and (wt_pos hS))).exists
  have := h2 id chooser_id
  rw [value_two hl h3, value_two hl' h3] at this
  have := le_of_mul_le_mul_left this h3
  simp only [lv, id] at this
  linarith

theorem not_superior_of_struck (hl : Two l X g w) (hl' : Two l' X' g' w') (hwg : w' ≤ g') (hw : w < w')
    (hstruck : ∃ s b, X s b) : ¬ C.Superior l l' := by
  refine Contract.not_superior_of_floor (t := w') (fun s b => ?_) ?_
  · rw [hl' s b]
    split_ifs
    · exact le_rfl
    · exact hwg
  · obtain ⟨s, b, h⟩ := hstruck
    exact ⟨s, b, by rw [hl s b, ite_eq_left h]; exact hw⟩

theorem floor_end_justified {t : ℝ} (hf : l ∈ C.feasible) (hfl : ∀ s b, t ≤ C.welfare l s b)
    (hmenu : ∀ m ∈ C.feasible, (∃ s b, C.welfare m s b < t) ∨ ∀ s b, C.welfare m s b ≤ C.welfare l s b) :
    C.Justified l := by
  refine ⟨hf, fun m hm hs => ?_⟩
  rcases hmenu m hm with h | h
  · exact Contract.not_superior_of_floor hfl h hs
  · obtain ⟨-, φ, hφ, hev⟩ := hs
    obtain ⟨T, hT⟩ := hev.exists
    exact absurd (Contract.value_le_of_le h hφ T) (not_le.2 hT)

theorem mean_end_justified {φ : ℝ → ℝ} (hφ : Chooser φ) (hf : l ∈ C.feasible)
    (hmenu : ∀ m ∈ C.feasible, m ≠ l → ∃ᶠ T in atTop, C.value T φ m < C.value T φ l) : C.Justified l := by
  refine ⟨hf, fun m hm hs => ?_⟩
  by_cases e : m = l
  · exact Contract.superior_irrefl l (e ▸ hs)
  · obtain ⟨T, h1, h2⟩ := ((hmenu m hm e).and_eventually (hs.1.apply φ hφ)).exists
    exact absurd h2 (not_le.2 h1)

theorem both_ends_justified {t : ℝ} (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible)
    (hfl : ∀ s b, t ≤ C.welfare l' s b) (hlow : ∃ s b, C.welfare l s b < t)
    (hu : ∃ᶠ T in atTop, C.value T id l' < C.value T id l) (only : ∀ m ∈ C.feasible, m = l ∨ m = l') :
    C.Justified l ∧ C.Justified l' := by
  refine ⟨mean_end_justified chooser_id hf fun m hm hne => ?_, floor_end_justified hf' hfl fun m hm => ?_⟩
  · rcases only m hm with e | e
    · exact absurd e hne
    · exact e ▸ hu
  · rcases only m hm with e | e
    · exact Or.inl (e ▸ hlow)
    · exact Or.inr fun s b => by rw [e]

section Caps

variable {law : ℝ → C.Law} {gain harm : ℝ → ℝ} {grid : Finset ℝ}

theorem higher_cap_rejected (hS : Nonempty C.State) {x y : ℝ} (hx : Two (law x) X (gain x) (gain x - harm x))
    (hy : Two (law y) X (gain y) (gain y - harm y)) (hf : law y ∈ C.feasible) (hg : gain y ≤ gain x) (hh : 0 ≤ harm y)
    (h : ∀ᶠ T in atTop, gain x - mean C X T * harm x < gain y - mean C X T * harm y) : ¬ C.Justified (law x) := by
  intro hj
  obtain ⟨T, hT, hw⟩ := (h.and (wt_pos hS)).exists
  obtain ⟨h0, h1⟩ := mean_mem (X := X) hw
  have hL : gain x - harm x ≤ gain y - harm y := by
    by_contra hn
    push Not at hn
    nlinarith [mul_le_mul_of_nonneg_left hn.le h0, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hg)]
  refine hj.2 (law y) hf (safer_superior hy hx hS ⟨by linarith, hg⟩ ⟨hL, by linarith⟩ (h.mono fun T hT => ?_))
  have e1 : gain x - (gain x - harm x) = harm x := by ring
  have e2 : gain y - (gain y - harm y) = harm y := by ring
  rw [e1, e2]
  linarith

theorem lowest_cap_justified (hne : grid.Nonempty) (hgv : ∀ x ∈ grid, Two (law x) X (gain x) (gain x - harm x))
    (hf : ∀ x ∈ grid, law x ∈ C.feasible) (hh : 0 ≤ harm (grid.min' hne)) (hstruck : ∃ s b, X s b)
    (hL : ∀ x ∈ grid, x ≠ grid.min' hne → gain x - harm x < gain (grid.min' hne) - harm (grid.min' hne))
    (only : ∀ m ∈ C.feasible, ∃ x ∈ grid, m = law x) : C.Justified (law (grid.min' hne)) := by
  have hm := grid.min'_mem hne
  refine floor_end_justified (t := gain (grid.min' hne) - harm (grid.min' hne)) (hf _ hm) (fun s b => ?_) fun m hmf => ?_
  · rw [hgv _ hm s b]
    split_ifs
    · exact le_rfl
    · linarith
  · obtain ⟨x, hx, rfl⟩ := only m hmf
    by_cases e : x = grid.min' hne
    · exact Or.inr fun s b => by rw [e]
    · obtain ⟨s, b, hs⟩ := hstruck
      exact Or.inl ⟨s, b, by rw [hgv x hx s b, ite_eq_left hs]; exact hL x hx e⟩

theorem greatest_justified_cap (hS : Nonempty C.State) {u : ℝ} (hu : u ∈ grid)
    (hgv : ∀ x ∈ grid, Two (law x) X (gain x) (gain x - harm x)) (hf : ∀ x ∈ grid, law x ∈ C.feasible)
    (hh : 0 ≤ harm u) (hg : ∀ x ∈ grid, u < x → gain u ≤ gain x)
    (hbest : ∀ x ∈ grid, x ≠ u → ∀ᶠ T in atTop, gain x - mean C X T * harm x < gain u - mean C X T * harm u)
    (only : ∀ m ∈ C.feasible, ∃ x ∈ grid, m = law x) :
    IsGreatest {x | x ∈ grid ∧ C.Justified (law x)} u := by
  refine ⟨⟨hu, mean_end_justified chooser_id (hf u hu) fun m hm hne => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := only m hm
    have hxu : x ≠ u := fun e => hne (by rw [e])
    refine (total_lt (hgv u hu) (hgv x hx) hS ((hbest x hx hxu).mono fun T hT => ?_)).frequently
    have e1 : gain x - (gain x - harm x) = harm x := by ring
    have e2 : gain u - (gain u - harm u) = harm u := by ring
    rw [e1, e2]
    exact hT
  · by_contra hn
    push Not at hn
    exact higher_cap_rejected hS (hgv x hx.1) (hgv u hu) (hf u hu) (hg x hx.1 hn) hh (hbest x hx.1 hn.ne') hx.2

end Caps

section Example

open SmallTable

def hit (s : Fin 3) (b : Fin 5) : Prop := (b = 0 ∧ s = 0) ∨ (b = 1 ∧ s ≠ 0)

noncomputable def tab (l : Fin 2) (s : Fin 3) (b : Fin 5) : ℝ := if l = 0 then (if hit s b then 40 else 100) else 95

theorem hit_sum (s : Fin 3) : ∑ b : Fin 5, (1 : ℝ) * 1 * (if hit s b then (1 : ℝ) else 0) = 1 := by
  fin_cases s <;> simp [hit]

theorem mean_tab (T : ℕ) : mean (mk tab) hit T = 1 / 5 := by
  have h1 : wt (mk tab) T = 15 := by
    unfold wt
    rw [Checks.TwoOffices.upto_eq T]
    show ∑ _s : Fin 3, ∑ _b : Fin 5, (1 : ℝ) * 1 = 15
    norm_num
  unfold mean
  rw [h1, Checks.TwoOffices.upto_eq T]
  have h2 : ∑ s : Fin 3, ∑ b : Fin 5, (1 : ℝ) * 1 * (if hit s b then (1 : ℝ) else 0) = 3 := by
    rw [Fin.sum_univ_three, hit_sum, hit_sum, hit_sum]
    norm_num
  refine Eq.trans (congrArg (· / 15) (Eq.trans ?_ h2)) (by norm_num)
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by congr

example : (mk tab).Superior (1 : Fin 2) (0 : Fin 2) ∧ ¬ (mk tab).Justified (0 : Fin 2) := by
  have h : (mk tab).Superior (1 : Fin 2) (0 : Fin 2) := by
    refine safer_superior (C := mk tab) (X := hit) (X' := hit) (g := 95) (w := 95) (g' := 100) (w' := 40) (fun s b => ?_)
      (fun s b => ?_) ⟨(0 : Fin 3)⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (Eventually.of_forall fun T => ?_)
    · show tab 1 s b = _
      simp [tab]
    · show tab 0 s b = _
      simp only [tab, ite_true]
    · rw [mean_tab]
      norm_num
  exact ⟨h, fun hj => hj.2 _ trivial h⟩

end Example

end Lex.BareExposure
