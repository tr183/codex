import Lex.BareAnyTwo
import Lex.APGRowsII
import Lex.GoodsAgainstSuffering
import Lex.BareStepOneMore
import Lex.BareDeals

namespace Lex.TotalAsChooser

open Finset Filter Contract

variable {W : World} {C : Contract W} {S : Finset W.Being} {u v : C.State → W.Being → ℝ} {l l' : C.Law} {cap : W.Being → Prop}

theorem not_prefersP (h : ∃ᶠ T in atTop, valueP C T id v < valueP C T id u) : ¬ PrefersP C v u := fun hp => by
  obtain ⟨T, h1, h2⟩ := (h.and_eventually hp).exists
  exact absurd (h2 id chooser_id) (not_le.2 h1)

theorem not_prefers (h : ∃ᶠ T in atTop, C.value T id l' < C.value T id l) : ¬ C.Prefers l' l ∧ ¬ C.Superior l' l :=
  have k : ¬ C.Prefers l' l := not_prefersP h
  ⟨k, fun hs => k hs.1⟩

theorem not_prefersAPG (cap : W.Being → Prop) (h : ∃ᶠ T in atTop, C.value T id l' < C.value T id l) :
    ¬ C.PrefersAPG cap l' l ∧ ¬ C.SuperiorAPG cap l' l := by
  have k : ¬ C.PrefersAPG cap l' l := not_prefersP (h.mono fun T hT => by
    change C.valueAPG cap T id l' < C.valueAPG cap T id l
    rwa [valueAPG_id, valueAPG_id])
  exact ⟨k, fun hs => k hs.1⟩

theorem not_prefersFL (cap : W.Being → Prop) (h : ∃ᶠ T in atTop, C.value T id l' < C.value T id l) :
    ¬ APCommonFactor.PrefersFL C cap (APCommonFactor.kG C) l' l ∧
      ¬ APCommonFactor.SuperiorFL C cap (APCommonFactor.kG C) l' l :=
  ⟨fun hp => (not_prefersAPG cap h).1 (CoreAPGBridge.prefersAPG_iff_prefersFL.2 hp),
    fun hs => (not_prefersAPG cap h).2 (CoreAPGBridge.superiorAPG_iff_superiorFL.2 hs)⟩

theorem not_prefersF {K : Type*} (κ : W.Being → C.State → K) (h : ∃ᶠ T in atTop, valueP C T id v < valueP C T id u) :
    ¬ APCommonFactor.PrefersF C cap κ v u := fun hp => by
  obtain ⟨T, h1, h2⟩ := (h.and_eventually hp).exists
  have := h2 id chooser_id
  rw [APCommonFactor.valueF_id, APCommonFactor.valueF_id] at this
  exact absurd this (not_le.2 h1)

theorem frequently_of_limit {x x' : ℝ} (h : Tendsto (fun T => C.value T id l) atTop (nhds x))
    (h' : Tendsto (fun T => C.value T id l') atTop (nhds x')) (hx : x' < x) :
    ∃ᶠ T in atTop, C.value T id l' < C.value T id l :=
  (h'.eventually_lt h hx).frequently

noncomputable def total (C : Contract W) (S : Finset W.Being) (w : C.State → W.Being → ℝ) : ℝ :=
  ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * w i.1 i.2

theorem total_apg (cap : W.Being → Prop) (w : C.State → W.Being → ℝ) : total C S (C.apgProfile cap w) = total C S w := by
  unfold total
  rw [Finset.sum_product_right, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ∀ z : C.State → W.Being → ℝ, ∑ s ∈ C.states, C.prob s * C.chance b * z s b =
      C.chance b * ∑ s ∈ C.states, C.prob s * z s b := fun z => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  rw [e, e]
  congr 1
  by_cases hb : cap b
  · simp only [apgProfile, hb, ite_true, conductPart_eq]
    exact Contract.tower fun x => w x b
  · simp only [apgProfile, hb, ite_false]

theorem same_apg (ho : ∀ s b, b ∉ S → u s b = v s b) (cap : W.Being → Prop) :
    ∀ s b, b ∉ S → C.apgProfile cap u s b = C.apgProfile cap v s b := fun s b hb => by
  unfold apgProfile
  split_ifs
  · exact conductPart_col (fun s => ho s b hb) s
  · exact ho s b hb

theorem eventually_of_total (ho : ∀ s b, b ∉ S → u s b = v s b) (h : total C S v < total C S u) :
    ∀ᶠ T in atTop, valueP C T id v < valueP C T id u := by
  obtain ⟨c, r, hT⟩ := BareAnyTwo.onLots (C := C) S ho
  refine hT.mono fun T hT => ?_
  obtain ⟨hc, hT⟩ := hT
  rw [(hT id).1, (hT id).2]
  have := mul_lt_mul_of_pos_left h hc
  unfold total at this
  simpa using this

theorem not_prefersP_of_group (ho : ∀ s b, b ∉ S → u s b = v s b) (h : total C S v < total C S u) : ¬ PrefersP C v u :=
  not_prefersP (eventually_of_total ho h).frequently

theorem not_prefers_of_group (ho : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b)
    (h : total C S (C.welfare l') < total C S (C.welfare l)) : ¬ C.Prefers l' l ∧ ¬ C.Superior l' l :=
  not_prefers (eventually_of_total ho h).frequently

theorem not_prefersAPG_of_group (cap : W.Being → Prop) (ho : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b)
    (h : total C S (C.welfare l') < total C S (C.welfare l)) : ¬ C.PrefersAPG cap l' l ∧ ¬ C.SuperiorAPG cap l' l :=
  not_prefersAPG cap (eventually_of_total ho h).frequently

theorem strict_chooser (ho : ∀ s b, b ∉ S → u s b = v s b) (h : total C S v < total C S u) :
    ∃ φ : ℝ → ℝ, StrictMono φ ∧ StrictConcaveOn ℝ Set.univ φ ∧ ∀ᶠ T in atTop, valueP C T φ v < valueP C T φ u := by
  let e : (C.State → W.Being → ℝ) → ℝ := fun w =>
    ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * Real.exp (-(w i.1 i.2))
  let δ : ℝ := total C S u - total C S v
  have hδ : 0 < δ := sub_pos.2 h
  let ε : ℝ := δ / (|e u - e v| + 1)
  have hd : 0 < |e u - e v| + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hd
  have hlt : ε * (e u - e v) < δ := by
    have h1 : ε * (|e u - e v| + 1) = δ := div_mul_cancel₀ _ hd.ne'
    have h2 : ε * (e u - e v) ≤ ε * |e u - e v| := mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
    nlinarith
  have hexp : StrictConvexOn ℝ Set.univ fun x : ℝ => Real.exp (-x) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have := strictConvexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) (fun h => hxy (neg_injective h)) ha hb hab
    simp only [smul_eq_mul] at this ⊢
    rwa [show -(a * x + b * y) = a * -x + b * -y by ring]
  refine ⟨fun x => x - ε * Real.exp (-x), fun x y hxy => ?_, ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩, ?_⟩
  · have := mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (neg_lt_neg hxy)) hε
    show x - ε * Real.exp (-x) < y - ε * Real.exp (-y)
    linarith
  · have := mul_lt_mul_of_pos_left (hexp.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab) hε
    simp only [smul_eq_mul] at this ⊢
    nlinarith
  · obtain ⟨c, r, hT⟩ := BareAnyTwo.onLots (C := C) S ho
    refine hT.mono fun T hT => ?_
    obtain ⟨hc, hT⟩ := hT
    rw [(hT _).1, (hT _).2]
    have key : ∀ w : C.State → W.Being → ℝ, ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 *
        (w i.1 i.2 - ε * Real.exp (-(w i.1 i.2))) = total C S w - ε * e w := fun w => by
      show _ = (∑ i ∈ C.states ×ˢ S, _) - ε * ∑ i ∈ C.states ×ˢ S, _
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [key, key]
    have : total C S v - ε * e v < total C S u - ε * e u := by
      have : ε * (e u - e v) < total C S u - total C S v := hlt
      linarith [mul_sub ε (e u) (e v)]
    linarith [mul_lt_mul_of_pos_left this hc]

section Limits

open SmallTable BareExchange BareStepOneMore

noncomputable def tb {L : Type} (a b : L → ℝ) : L → Fin 3 → Fin 5 → ℝ := fun l _ x =>
  if x = 0 then a l else if x = 1 then b l else 5

variable {L : Type} {a b : L → ℝ} {m n : L}

theorem tb_value (φ : ℝ → ℝ) (T : ℕ) : (mk (tb a b)).value T φ m = 3 * (φ (a m) + φ (b m) + 3 * φ 5) := by
  rw [SmallTable.value_eq]
  have e : ∀ s : Fin 3, ∑ x : Fin 5, φ (tb a b m s x) = φ (a m) + φ (b m) + 3 * φ 5 := fun s => by
    have h2 : tb a b m s 2 = 5 := by unfold tb; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    have h3 : tb a b m s 3 = 5 := by unfold tb; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    have h4 : tb a b m s 4 = 5 := by unfold tb; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    have h0 : tb a b m s 0 = a m := ite_eq_left rfl
    have h1 : tb a b m s 1 = b m := by unfold tb; rw [ite_eq_right (by decide), ite_eq_left rfl]
    rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]; ring
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem tb_prefers : (mk (tb a b)).Prefers m n ↔ min (a n) (b n) ≤ min (a m) (b m) ∧ a n + b n ≤ a m + b m :=
  pair_exact (C := mk (tb a b)) (x := (0 : Fin 5)) (y := (1 : Fin 5)) (by decide) rfl ⟨(0 : Fin 3), Finset.mem_univ _⟩
    (fun s => by show tb a b n s 0 = a n; simp [tb]) (fun s => by show tb a b n s 1 = b n; simp [tb])
    (fun s => by show tb a b m s 0 = a m; simp [tb]) (fun s => by show tb a b m s 1 = b m; simp [tb])
    fun s c hc hc' => by show tb a b n s c = tb a b m s c; simp [tb, hc, hc']

theorem sep (w : L → Fin 3 → Fin 5 → ℝ) : (mk w).Separating := fun s s' h => by
  have hb : ∀ c : Fin 5, GroupLift.Example.badE s c ↔ GroupLift.Example.badE s' c := bad_iff_of_conduct h
  have key : ∀ s s' : Fin 3, (∀ c : Fin 5, GroupLift.Example.badE s c ↔ GroupLift.Example.badE s' c) → s = s' := by decide
  exact key s s' hb

theorem tie : let C := mk (tb (L := Bool) (fun l => if l then 0 else 5) fun l => if l then 10 else 5)
    (∀ T, C.value T id true = C.value T id false) ∧ C.Superior false true ∧ ∀ cap, C.SuperiorAPG cap false true := by
  intro C
  have h : C.Superior false true := by
    refine ⟨tb_prefers.2 (by norm_num), fun y => min y 5, chooser_min 5, Filter.Eventually.of_forall fun T => ?_⟩
    rw [tb_value, tb_value]; norm_num
  exact ⟨fun T => by rw [tb_value, tb_value]; norm_num, h, fun cap => (superiorAPG_iff_of_natureFree (natureFree_of_sep (sep _) cap _)
    (natureFree_of_sep (sep _) cap _)).2 h⟩

theorem not_all_prefer : let C := mk (tb (L := Bool) (fun l => if l then 1 else 2) fun l => if l then 11 else 9)
    (∀ T, C.value T id false < C.value T id true) ∧ ¬ C.Prefers false true ∧ ¬ C.Prefers true false := by
  intro C
  refine ⟨fun T => ?_, fun h => ?_, fun h => ?_⟩
  · rw [tb_value, tb_value]; norm_num
  · have := tb_prefers.1 h; norm_num at this
  · have := tb_prefers.1 h; norm_num at this

theorem third_law : let C := mk (tb (L := Fin 3) ![0, 1, 6] ![10, 8, 6])
    (∀ T, C.value T id 1 < C.value T id 0) ∧ ¬ C.Prefers 1 0 ∧ C.Superior 2 0 ∧ ¬ C.Justified 0 := by
  intro C
  have h : C.Superior (2 : Fin 3) (0 : Fin 3) := by
    refine ⟨tb_prefers.2 (by norm_num [min_def]), id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
    rw [tb_value, tb_value]; norm_num
  have h1 : ∀ T, C.value T id (1 : Fin 3) < C.value T id (0 : Fin 3) := fun T => by rw [tb_value, tb_value]; norm_num
  exact ⟨h1, (not_prefers (Filter.Eventually.of_forall h1).frequently).1, h, fun hj => hj.2 _ (Set.mem_univ _) h⟩

def go (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := if b = 0 then (if l then 3 else 6) else if b = 1 then (if l then 17 else 20) else 9

def uo (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := if b = 0 then (if l then 0 else 5) else 0

theorem go0 (l : Bool) (s : Fin 3) (b : Fin 5) : 0 ≤ go l s b := by unfold go; split_ifs <;> norm_num
theorem uo0 (l : Bool) (s : Fin 3) (b : Fin 5) : 0 ≤ uo l s b := by unfold uo; split_ifs <;> norm_num

theorem order_removes (compt : Fin 3 → Fin 5 → Prop) (t : ℝ) : let C := gs go uo go0 uo0 fun _ _ => True
    (∀ T, C.value T id true < C.value T id false) ∧ ¬ C.Superior true false ∧
      OrderOfDecision C id {true, false} compt t = {true} := by
  intro C
  have h1 : ∀ T, C.value T id true < C.value T id false := fun T => by
    change valueP C T id (fun s b => go true s b - uo true s b) < valueP C T id fun s b => go false s b - uo false s b
    rw [gs_value, gs_value]
    have e : ∀ (l : Bool) (s : Fin 3), ∑ b : Fin 5, id (go l s b - uo l s b) = if l then 47 else 48 := fun l s => by
      rw [Fin.sum_univ_five]
      unfold go uo
      cases l <;> norm_num [Fin.ext_iff]
    simp only [e]
    norm_num
  refine ⟨h1, (not_prefers (Filter.Eventually.of_forall h1).frequently).2, ?_⟩
  refine GoodsAgainstSuffering.alone (C := C) (p := true) (Or.inl rfl) (fun m _ s b => ?_) (fun m _ hm => ?_) (fun m _ hm => ?_)
    (freedomTest_of_free _ fun _ _ => trivial) fun _ _ _ => gs_rights _
  · change uo true s b ≤ uo m s b
    cases m <;> unfold uo <;> split_ifs <;> simp_all
  · obtain rfl : m = false := by cases m <;> simp_all
    exact ⟨(0 : Fin 3), (0 : Fin 5), by change uo true 0 0 < uo false 0 0; norm_num [uo]⟩
  · obtain rfl : m = false := by cases m <;> simp_all
    refine ⟨17, (0 : Fin 3), (0 : Fin 5), ?_, ?_, fun s b h => ?_⟩
    · change go false 0 0 - uo false 0 0 < 17; norm_num [go, uo]
    · change go false 0 0 - uo false 0 0 < go true 0 0 - uo true 0 0; norm_num [go, uo]
    · change go true s b - uo true s b < go false s b - uo false s b at h
      change 17 ≤ go true s b - uo true s b
      revert h; fin_cases b <;> norm_num [go, uo, Fin.ext_iff]

end Limits

end Lex.TotalAsChooser
