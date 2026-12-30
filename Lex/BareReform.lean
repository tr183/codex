import Lex.BareAnyTwo
import Lex.PairModels

namespace Lex.BareReform

open Finset Contract Filter FiniteLots BareAnyTwo

variable {W : World} {C : Contract W} {S : Finset W.Being} {u v : C.State → W.Being → ℝ} {l l' a b : C.Law}

noncomputable def own (C : Contract W) (u v : C.State → W.Being → ℝ) (x : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * (u s x - v s x)

theorem net_eq_sum : net C S u v = ∑ x ∈ S, C.chance x * own C u v x := by
  unfold net own
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem valueP_sub (ho : ∀ s x, x ∉ S → u s x = v s x) (φ : ℝ → ℝ) : ∀ᶠ T in atTop,
    valueP C T φ u - valueP C T φ v = ∑ x ∈ S, C.chance x * ∑ s ∈ C.states, C.prob s * (φ (u s x) - φ (v s x)) := by
  classical
  filter_upwards [(Filter.eventually_all_finset S).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hT
  have hsub : S ⊆ W.upto T := fun c hc => W.mem_upto.2 (hT c hc)
  unfold Contract.valueP
  rw [Finset.sum_comm, Finset.sum_comm (s := C.states), ← Finset.sum_sub_distrib,
    ← Finset.sum_subset hsub fun x _ hx => ?_]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun s _ => by rw [ho s x hx, sub_self]

theorem valueP_sub_eq (T : ℕ) (φ : ℝ → ℝ) : valueP C T φ u - valueP C T φ v =
    ∑ x ∈ W.upto T, C.chance x * ∑ s ∈ C.states, C.prob s * (φ (u s x) - φ (v s x)) := by
  unfold Contract.valueP
  rw [Finset.sum_comm, Finset.sum_comm (s := C.states), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

def TwoLevel (p q : ℝ) (u v : C.State → W.Being → ℝ) (x : W.Being) : Prop :=
  ∀ s, (v s x = p ∨ v s x = q) ∧ (u s x = p ∨ u s x = q)

theorem TwoLevel.sum_eq {p q : ℝ} (hpq : p < q) {x : W.Being} (hl : TwoLevel (C := C) p q u v x) (φ : ℝ → ℝ) :
    ∑ s ∈ C.states, C.prob s * (φ (u s x) - φ (v s x)) = (φ q - φ p) / (q - p) * own C u v x := by
  have hlin : ∀ y, (y = p ∨ y = q) → φ y = φ p + (φ q - φ p) / (q - p) * (y - p) := by
    rintro y (rfl | rfl)
    · ring
    · rw [div_mul_cancel₀ _ (sub_pos.2 hpq).ne']; ring
  unfold own
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hlin _ (hl s).1, hlin _ (hl s).2]; ring

def Kept (C : Contract W) (m : ℝ) (u v : C.State → W.Being → ℝ) (x : W.Being) : Prop :=
  (∀ s, v s x ≤ u s x ∨ m ≤ u s x) ∨ ∃ p q, p < q ∧ TwoLevel (C := C) p q u v x ∧ 0 ≤ own C u v x

def Raised (C : Contract W) (m : ℝ) (u v : C.State → W.Being → ℝ) (x : W.Being) : Prop :=
  ((∀ s, v s x ≤ u s x ∨ m ≤ u s x) ∧ ∃ s, v s x < u s x ∧ v s x < m) ∨
    ∃ p q, p < q ∧ p < m ∧ TwoLevel (C := C) p q u v x ∧ 0 < own C u v x

theorem Kept.seen {m : ℝ} {x : W.Being} (h : Kept C m u v x) :
    0 ≤ ∑ s ∈ C.states, C.prob s * (min (u s x) m - min (v s x) m) := by
  rcases h with h | ⟨p, q, hpq, hl, h⟩
  · refine Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (sub_nonneg.2 ?_)
    rcases h s with h | h
    · exact min_le_min_right m h
    · rw [min_eq_right h]; exact min_le_right _ _
  · rw [hl.sum_eq hpq fun y => min y m]
    exact mul_nonneg (div_nonneg (sub_nonneg.2 (min_le_min_right m hpq.le)) (sub_pos.2 hpq).le) h

theorem Raised.seen {m : ℝ} {x : W.Being} (h : Raised C m u v x) :
    0 < ∑ s ∈ C.states, C.prob s * (min (u s x) m - min (v s x) m) := by
  rcases h with ⟨h, s, h1, h2⟩ | ⟨p, q, hpq, hpm, hl, h⟩
  · refine Finset.sum_pos' (fun s _ => mul_nonneg (C.prob_pos s).le (sub_nonneg.2 ?_))
      ⟨s, C.mem_states s, mul_pos (C.prob_pos s) (sub_pos.2 ?_)⟩
    · rcases h s with h | h
      · exact min_le_min_right m h
      · rw [min_eq_right h]; exact min_le_right _ _
    · rw [min_eq_left h2.le]; exact lt_min h1 h2
  · rw [hl.sum_eq hpq fun y => min y m]
    refine mul_pos (div_pos (sub_pos.2 ?_) (sub_pos.2 hpq)) h
    rw [min_eq_left hpm.le]; exact lt_min hpq hpm

theorem back_chooser {m : ℝ} (h : ∀ x, Kept C m (C.welfare l') (C.welfare l) x)
    (h' : ∃ x, Raised C m (C.welfare l') (C.welfare l) x) :
    ∃ φ, Chooser φ ∧ ∀ᶠ N in atTop, C.value N φ l < C.value N φ l' := by
  obtain ⟨x, hx⟩ := h'
  refine ⟨_, chooser_min m, (eventually_ge_atTop (W.gen x)).mono fun N hN => ?_⟩
  have e : C.value N (fun y => min y m) l' - C.value N (fun y => min y m) l = _ :=
    valueP_sub_eq (u := C.welfare l') (v := C.welfare l) N fun y => min y m
  have : 0 < C.value N (fun y => min y m) l' - C.value N (fun y => min y m) l := by
    rw [e]
    exact Finset.sum_pos' (fun y _ => mul_nonneg (C.chance_pos y).le (h y).seen)
      ⟨x, W.mem_upto.2 hN, mul_pos (C.chance_pos x) hx.seen⟩
  linarith

theorem not_superior_of_strict {φ : ℝ → ℝ} (hφ : Chooser φ) (h : ∀ᶠ N in atTop, C.value N φ l < C.value N φ l') :
    ¬ C.Superior l l' := fun hs => by
  obtain ⟨N, h1, h2⟩ := (hs.1.and h).exists
  exact absurd (h1 φ hφ) (not_le.2 h2)

theorem not_superior_back {m : ℝ} (h : ∀ x, Kept C m (C.welfare l') (C.welfare l) x)
    (h' : ∃ x, Raised C m (C.welfare l') (C.welfare l) x) : ¬ C.Superior l l' := by
  obtain ⟨φ, hφ, hlt⟩ := back_chooser h h'
  exact not_superior_of_strict hφ hlt

theorem both_justified (hf : C.feasible = {l, l'}) (ho : ∀ s x, x ∉ S → C.welfare l' s x = C.welfare l s x)
    (hnet : net C S (C.welfare l') (C.welfare l) < 0) {m : ℝ} (h : ∀ x, Kept C m (C.welfare l') (C.welfare l) x)
    (h' : ∃ x, Raised C m (C.welfare l') (C.welfare l) x) : C.Justified l ∧ C.Justified l' := by
  refine ⟨⟨hf ▸ Or.inl rfl, fun k hk => ?_⟩, ⟨hf ▸ Or.inr rfl, fun k hk => ?_⟩⟩
  · rw [hf] at hk
    rcases hk with rfl | hk
    · exact superior_irrefl _
    · rw [Set.mem_singleton_iff.1 hk]; exact not_superior_of_net_neg ho hnet
  · rw [hf] at hk
    rcases hk with rfl | hk
    · exact not_superior_back h h'
    · rw [Set.mem_singleton_iff.1 hk]; exact superior_irrefl _

theorem payer_not_lowest (ho : ∀ s x, x ∉ S → u s x = v s x) (hp : PrefersP C u v) {s₀ : C.State} {x₀ : W.Being}
    (h0 : u s₀ x₀ < v s₀ x₀) : ∃ s x, v s x < u s x ∧ v s x ≤ u s₀ x₀ := by
  classical
  by_contra hno
  push Not at hno
  have hx0 : x₀ ∈ S := by by_contra h; exact h0.ne (ho s₀ x₀ h)
  obtain ⟨k, hk0, hk1, hk⟩ : ∃ k, u s₀ x₀ < k ∧ k ≤ v s₀ x₀ ∧ ∀ s ∈ C.states, ∀ x ∈ S, v s x < u s x → k ≤ v s x := by
    let G := (C.states ×ˢ S).filter fun i => v i.1 i.2 < u i.1 i.2
    rcases G.eq_empty_or_nonempty with hG | hG
    · refine ⟨v s₀ x₀, h0, le_rfl, fun s hs x hx h => ?_⟩
      exact absurd (hG ▸ mem_filter.2 ⟨mem_product.2 ⟨hs, hx⟩, h⟩ : (s, x) ∈ (∅ : Finset _)) (notMem_empty _)
    · obtain ⟨i, hi, him⟩ := G.exists_min_image (fun i => v i.1 i.2) hG
      refine ⟨min (v s₀ x₀) (v i.1 i.2), lt_min h0 (hno _ _ (mem_filter.1 hi).2), min_le_left _ _, fun s hs x hx h => ?_⟩
      exact (min_le_right _ _).trans (him (s, x) (mem_filter.2 ⟨mem_product.2 ⟨hs, hx⟩, h⟩))
  have h := (prefersP_iff_caps ho).1 hp k
  refine absurd h (not_le.2 (Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (wt_nonneg i hi))
    ⟨(s₀, x₀), mem_product.2 ⟨C.mem_states s₀, hx0⟩, mul_lt_mul_of_pos_left ?_ (C.weight_pos s₀ x₀)⟩))
  · rcases le_or_gt (u i.1 i.2) (v i.1 i.2) with h | h
    · exact min_le_min_right k h
    · rw [min_eq_right (hk _ (mem_product.1 hi).1 _ (mem_product.1 hi).2 h)]; exact min_le_right _ _
  · show min (u s₀ x₀) k < min (v s₀ x₀) k
    rw [min_eq_left hk0.le, min_eq_right hk1]; exact hk0

theorem prefers_iff_one_level (ho : ∀ s x, x ∉ S → C.welfare l' s x = C.welfare l s x) {g : ℝ}
    (hg : ∀ s x, C.welfare l s x < C.welfare l' s x → C.welfare l s x = g)
    (hend : ∀ s x s' x', C.welfare l s x < C.welfare l' s x → C.welfare l' s' x' < C.welfare l s' x' →
      C.welfare l' s x ≤ C.welfare l s' x') :
    C.Prefers l' l ↔ 0 ≤ net C S (C.welfare l') (C.welfare l) ∧
      ∀ s x, C.welfare l' s x < C.welfare l s x → g ≤ C.welfare l' s x := by
  constructor
  · intro hp
    refine ⟨net_nonneg_of_prefersP ho hp, fun s x h => ?_⟩
    obtain ⟨s', x', h1, h2⟩ := payer_not_lowest ho hp h
    rwa [hg s' x' h1] at h2
  · rintro ⟨h1, h2⟩
    refine (prefers_iff_net ho fun s x s' x' h h' => ⟨?_, hend s x s' x' h h'⟩).2 h1
    rw [hg s x h]; exact h2 s' x' h'

noncomputable def capped (h : ℝ) (u v : C.State → W.Being → ℝ) (s : C.State) (x : W.Being) : ℝ :=
  if v s x < u s x then max (v s x) (min (u s x) h) else u s x

theorem capped_le {h : ℝ} (s : C.State) (x : W.Being) : capped h u v s x ≤ u s x := by
  unfold capped
  split_ifs with hs
  · exact max_le hs.le (min_le_left _ _)
  · exact le_rfl

theorem capped_borne {h : ℝ} (hend : ∀ s x s' x', v s x < u s x → u s' x' < v s' x' → v s x ≤ u s' x')
    (hh : ∀ s x, u s x < v s x → h ≤ v s x) : Borne (C := C) (capped h u v) v := by
  intro s x s' x' h1 h2
  have g1 : v s x < u s x := h1.trans_le (capped_le s x)
  have g2 : u s' x' < v s' x' := by
    by_contra hc
    unfold capped at h2
    split_ifs at h2 with hs
    · exact absurd h2 (not_lt.2 (le_max_left _ _))
    · exact hc h2
  have e2 : capped h u v s' x' = u s' x' := ite_eq_right (not_lt.2 g2.le)
  have e1 : capped h u v s x = max (v s x) (min (u s x) h) := ite_eq_left g1
  refine ⟨e2 ▸ hend s x s' x' g1 g2, ?_⟩
  rw [e1] at h1 ⊢
  rcases lt_max_iff.1 h1 with h3 | h3
  · exact absurd h3 (lt_irrefl _)
  · rw [max_eq_right h3.le]; exact (min_le_right _ _).trans (hh s' x' g2)

theorem prefers_of_capped (ho : ∀ s x, x ∉ S → C.welfare l' s x = C.welfare l s x) {h : ℝ}
    (hend : ∀ s x s' x', C.welfare l s x < C.welfare l' s x → C.welfare l' s' x' < C.welfare l s' x' →
      C.welfare l s x ≤ C.welfare l' s' x') (hh : ∀ s x, C.welfare l' s x < C.welfare l s x → h ≤ C.welfare l s x)
    (hnet : 0 ≤ net C S (capped h (C.welfare l') (C.welfare l)) (C.welfare l)) : C.Prefers l' l := by
  have hoc : ∀ s x, x ∉ S → capped h (C.welfare l') (C.welfare l) s x = C.welfare l s x := fun s x hx => by
    unfold capped; rw [ite_eq_right (by rw [ho s x hx]; exact lt_irrefl _), ho s x hx]
  refine ((prefersP_iff_net hoc (capped_borne hend hh)).2 hnet).mono fun T hT φ hφ => (hT φ hφ).trans ?_
  exact valueP_le_of_le (fun s x => capped_le s x) hφ T

theorem superior_of_capped (ho : ∀ s x, x ∉ S → C.welfare l' s x = C.welfare l s x) {h : ℝ}
    (hend : ∀ s x s' x', C.welfare l s x < C.welfare l' s x → C.welfare l' s' x' < C.welfare l s' x' →
      C.welfare l s x ≤ C.welfare l' s' x') (hh : ∀ s x, C.welfare l' s x < C.welfare l s x → h ≤ C.welfare l s x)
    (hnet : 0 < net C S (capped h (C.welfare l') (C.welfare l)) (C.welfare l)) : C.Superior l' l := by
  refine ⟨prefers_of_capped ho hend hh hnet.le, id, chooser_id, (value_id_sub ho).mono fun T hT => ?_⟩
  have h1 : net C S (capped h (C.welfare l') (C.welfare l)) (C.welfare l) ≤ net C S (C.welfare l') (C.welfare l) := by
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (wt_nonneg i hi)
    have h2 : capped h (C.welfare l') (C.welfare l) i.1 i.2 ≤ C.welfare l' i.1 i.2 := capped_le i.1 i.2
    linarith
  linarith

def Move (C : Contract W) (lo hi : ℝ) (u v : C.State → W.Being → ℝ) (x : W.Being) : Prop :=
  (∀ s, (v s x < u s x → v s x ≤ lo ∧ u s x ≤ hi) ∧ (u s x < v s x → lo ≤ u s x ∧ hi ≤ v s x)) ∨
    ∃ p q, p ≤ q ∧ TwoLevel (C := C) p q u v x ∧
      ((p ≤ lo ∧ q ≤ hi ∧ 0 ≤ own C u v x) ∨ (lo ≤ p ∧ hi ≤ q ∧ own C u v x ≤ 0))

theorem exists_slope {φ : ℝ → ℝ} (hφ : Chooser φ) {lo hi : ℝ} (h : lo ≤ hi) : ∃ k, 0 ≤ k ∧
    (∀ p q, p ≤ q → p ≤ lo → q ≤ hi → k * (q - p) ≤ φ q - φ p) ∧
      ∀ p q, p ≤ q → lo ≤ p → hi ≤ q → φ q - φ p ≤ k * (q - p) := by
  rcases h.eq_or_lt with rfl | hlt
  · obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ lo
    refine ⟨k, hk0, fun p q hpq _ hq => ?_, fun p q hpq hp _ => ?_⟩
    · rcases hq.eq_or_lt with rfl | hq'
      · linarith [hk p]
      · have h1 := Chooser.secant_le' hφ hpq hq'.le hpq hq
        have h3 : k * (lo - q) ≤ φ lo - φ q := by linarith [hk q]
        have h4 : (lo - q) * (k * (q - p)) ≤ (lo - q) * (φ q - φ p) := by
          have := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 hpq)
          linarith
        exact le_of_mul_le_mul_left h4 (sub_pos.2 hq')
    · rcases hp.eq_or_lt with rfl | hp'
      · linarith [hk q]
      · have h1 := Chooser.secant_le' hφ hp'.le hpq hp hpq
        have h3 : φ p - φ lo ≤ k * (p - lo) := by linarith [hk p]
        have h4 : (p - lo) * (φ q - φ p) ≤ (p - lo) * (k * (q - p)) := by
          have := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 hpq)
          linarith
        exact le_of_mul_le_mul_left h4 (sub_pos.2 hp')
  · have hd : 0 < hi - lo := sub_pos.2 hlt
    refine ⟨(φ hi - φ lo) / (hi - lo), div_nonneg (sub_nonneg.2 (hφ.1 h)) hd.le, fun p q hpq hp hq => ?_,
      fun p q hpq hp hq => ?_⟩
    · rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      linarith [Chooser.secant_le' hφ hpq hlt.le hp hq]
    · rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      linarith [Chooser.secant_le' hφ hlt.le hpq hp hq]

theorem Move.own_le {lo hi : ℝ} {x : W.Being} (h : Move C lo hi u v x) {φ : ℝ → ℝ} {k : ℝ}
    (h1 : ∀ p q, p ≤ q → p ≤ lo → q ≤ hi → k * (q - p) ≤ φ q - φ p)
    (h2 : ∀ p q, p ≤ q → lo ≤ p → hi ≤ q → φ q - φ p ≤ k * (q - p)) :
    k * own C u v x ≤ ∑ s ∈ C.states, C.prob s * (φ (u s x) - φ (v s x)) := by
  unfold own
  rcases h with h | ⟨p, q, hpq, hl, h⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have key : k * (u s x - v s x) ≤ φ (u s x) - φ (v s x) := by
      rcases lt_trichotomy (v s x) (u s x) with hs | hs | hs
      · obtain ⟨g1, g2⟩ := (h s).1 hs
        exact h1 _ _ hs.le g1 g2
      · rw [hs]; simp
      · obtain ⟨g1, g2⟩ := (h s).2 hs
        linarith [h2 _ _ hs.le g1 g2]
    have := mul_le_mul_of_nonneg_left key (C.prob_pos s).le
    linarith
  · rcases hpq.eq_or_lt with rfl | hlt
    · have e : ∀ s, u s x = v s x := fun s => by
        rcases (hl s).1 with g1 | g1 <;> rcases (hl s).2 with g2 | g2 <;> rw [g1, g2]
      simp [e]
    · have hd : 0 < q - p := sub_pos.2 hlt
      rw [TwoLevel.sum_eq hlt hl]
      rcases h with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
      · refine mul_le_mul_of_nonneg_right ?_ g3
        rw [le_div_iff₀ hd]; exact h1 p q hpq g1 g2
      · refine mul_le_mul_of_nonpos_right ?_ g3
        rw [div_le_iff₀ hd]; exact h2 p q hpq g1 g2

theorem sub_ge_of_moves {lo hi : ℝ} (hle : lo ≤ hi) (h : ∀ x, Move C lo hi u v x) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∃ k, 0 ≤ k ∧ ∀ T, k * (valueP C T id u - valueP C T id v) ≤ valueP C T φ u - valueP C T φ v := by
  obtain ⟨k, hk0, h1, h2⟩ := exists_slope hφ hle
  refine ⟨k, hk0, fun T => ?_⟩
  rw [valueP_sub_eq, valueP_sub_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have := mul_le_mul_of_nonneg_left ((h x).own_le h1 h2) (C.chance_pos x).le
  unfold own at this
  simp only [id_eq]
  linarith

theorem prefersP_iff_util {lo hi : ℝ} (hle : lo ≤ hi) (h : ∀ x, Move C lo hi u v x) :
    PrefersP C u v ↔ ∀ᶠ T in atTop, valueP C T id v ≤ valueP C T id u := by
  refine ⟨fun hp => hp.mono fun T hT => hT id chooser_id, fun hu => hu.mono fun T hT φ hφ => ?_⟩
  obtain ⟨k, hk0, hk⟩ := sub_ge_of_moves hle h hφ
  linarith [hk T, mul_nonneg hk0 (sub_nonneg.2 hT)]

theorem superiorP_of_util {lo hi : ℝ} (hle : lo ≤ hi) (h : ∀ x, Move C lo hi u v x)
    (hu : ∀ᶠ T in atTop, valueP C T id v < valueP C T id u) : SuperiorP C u v :=
  ⟨(prefersP_iff_util hle h).2 (hu.mono fun _ hT => hT.le), id, chooser_id, hu⟩

theorem move_of_eq {lo hi : ℝ} {x : W.Being} (h : ∀ s, u s x = v s x) : Move C lo hi u v x :=
  Or.inl fun s => ⟨fun h1 => absurd h1 (by rw [h s]; exact lt_irrefl _), fun h1 => absurd h1 (by rw [h s]; exact lt_irrefl _)⟩

theorem valueP_id_sub (ho : ∀ s x, x ∉ S → u s x = v s x) :
    ∀ᶠ T in atTop, valueP C T id u - valueP C T id v = net C S u v := by
  filter_upwards [valueP_sub (C := C) ho id] with T hT
  rw [hT, net_eq_sum]
  rfl

theorem prefersP_iff_of_moves (ho : ∀ s x, x ∉ S → u s x = v s x) {lo hi : ℝ} (hle : lo ≤ hi)
    (h : ∀ x ∈ S, Move C lo hi u v x) : PrefersP C u v ↔ 0 ≤ net C S u v := by
  classical
  refine ⟨net_nonneg_of_prefersP ho, fun hn => (prefersP_iff_util hle fun x => ?_).2 ?_⟩
  · by_cases hx : x ∈ S
    · exact h x hx
    · exact move_of_eq fun s => ho s x hx
  · filter_upwards [valueP_id_sub (C := C) ho] with T hT
    linarith

theorem prefers_iff_of_moves (ho : ∀ s x, x ∉ S → C.welfare l' s x = C.welfare l s x) {lo hi : ℝ} (hle : lo ≤ hi)
    (h : ∀ x ∈ S, Move C lo hi (C.welfare l') (C.welfare l) x) :
    C.Prefers l' l ↔ 0 ≤ net C S (C.welfare l') (C.welfare l) := prefersP_iff_of_moves ho hle h

theorem superiorP_of_moves (ho : ∀ s x, x ∉ S → v s x ≤ u s x) {lo hi : ℝ} (hle : lo ≤ hi)
    (h : ∀ x ∈ S, Move C lo hi u v x) (hnet : 0 < net C S u v) : SuperiorP C u v := by
  classical
  have key : ∀ᶠ T in atTop, ∀ φ, Chooser φ →
      ∑ x ∈ S, C.chance x * ∑ s ∈ C.states, C.prob s * (φ (u s x) - φ (v s x)) ≤ valueP C T φ u - valueP C T φ v := by
    filter_upwards [(Filter.eventually_all_finset S).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hT φ hφ
    rw [valueP_sub_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => W.mem_upto.2 (hT c hc)) fun x _ hx => ?_
    exact mul_nonneg (C.chance_pos x).le (Finset.sum_nonneg fun s _ =>
      mul_nonneg (C.prob_pos s).le (sub_nonneg.2 (hφ.1 (ho s x hx))))
  refine ⟨key.mono fun T hT φ hφ => ?_, id, chooser_id, key.mono fun T hT => ?_⟩
  · obtain ⟨k, hk0, h1, h2⟩ := exists_slope hφ hle
    have h3 : k * net C S u v ≤ ∑ x ∈ S, C.chance x * ∑ s ∈ C.states, C.prob s * (φ (u s x) - φ (v s x)) := by
      rw [net_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have := mul_le_mul_of_nonneg_left ((h x hx).own_le h1 h2) (C.chance_pos x).le
      linarith
    linarith [hT φ hφ, mul_nonneg hk0 hnet.le]
  · have h4 := hT id chooser_id
    have h5 : ∑ x ∈ S, C.chance x * ∑ s ∈ C.states, C.prob s * (id (u s x) - id (v s x)) = net C S u v := by
      rw [net_eq_sum]; rfl
    linarith

theorem superior_of_moves (ho : ∀ s x, x ∉ S → C.welfare l s x ≤ C.welfare l' s x) {lo hi : ℝ} (hle : lo ≤ hi)
    (h : ∀ x ∈ S, Move C lo hi (C.welfare l') (C.welfare l) x)
    (hnet : 0 < net C S (C.welfare l') (C.welfare l)) : C.Superior l' l := superiorP_of_moves ho hle h hnet

theorem superior_iff_of_moves (ho : ∀ s x, x ∉ S → C.welfare l' s x = C.welfare l s x) {lo hi : ℝ} (hle : lo ≤ hi)
    (h : ∀ x ∈ S, Move C lo hi (C.welfare l') (C.welfare l) x) :
    C.Superior l' l ↔ 0 ≤ net C S (C.welfare l') (C.welfare l) ∧
      ∃ m, 0 < ∑ x ∈ S, C.chance x * ∑ s ∈ C.states, C.prob s *
        (min (C.welfare l' s x) m - min (C.welfare l s x) m) := by
  have e : ∀ m, ∑ x ∈ S, C.chance x * ∑ s ∈ C.states, C.prob s * (min (C.welfare l' s x) m - min (C.welfare l s x) m) =
      ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * min (C.welfare l' i.1 i.2) m -
        ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * min (C.welfare l i.1 i.2) m := fun m => by
    rw [← Finset.sum_sub_distrib, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  constructor
  · intro hs
    obtain ⟨-, m, hm⟩ := sup_iff_caps.1 ((superiorP_iff (onLots S ho)).1 hs)
    exact ⟨net_nonneg_of_prefersP ho hs.1, m, by rw [e]; linarith⟩
  · rintro ⟨h1, m, hm⟩
    exact ⟨(prefers_iff_of_moves ho hle h).2 h1, _, chooser_min m, (valueP_sub ho fun y => min y m).mono fun T hT => by
      have h1 : C.value T (fun y => min y m) l' - C.value T (fun y => min y m) l = _ := hT
      linarith⟩

theorem not_justified_of_moves (ho : ∀ s x, x ∉ S → C.welfare l s x ≤ C.welfare l' s x) {lo hi : ℝ} (hle : lo ≤ hi)
    (h : ∀ x ∈ S, Move C lo hi (C.welfare l') (C.welfare l) x)
    (hnet : 0 < net C S (C.welfare l') (C.welfare l)) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  not_justified_of_superior hf (superior_of_moves ho hle h hnet)

theorem moves_of_borne (hb : Borne (C := C) u v) (hG : ∃ s x, v s x < u s x) (hL : ∃ s x, u s x < v s x) :
    ∃ lo hi, lo ≤ hi ∧ ∀ x, Move C lo hi u v x := by
  obtain ⟨s₀, x₀, h0⟩ := hG
  obtain ⟨s₁, x₁, h1⟩ := hL
  let A : Set ℝ := {y | ∃ s x, v s x < u s x ∧ y = v s x}
  let B : Set ℝ := {y | ∃ s x, u s x < v s x ∧ y = v s x}
  have hA : BddAbove A := ⟨u s₁ x₁, by rintro _ ⟨s, x, h, rfl⟩; exact (hb s x s₁ x₁ h h1).1⟩
  have hB : BddBelow B := ⟨u s₀ x₀, by rintro _ ⟨s, x, h, rfl⟩; exact (hb s₀ x₀ s x h0 h).2⟩
  have hAn : A.Nonempty := ⟨_, s₀, x₀, h0, rfl⟩
  have hBn : B.Nonempty := ⟨_, s₁, x₁, h1, rfl⟩
  refine ⟨sSup A, sInf B, csSup_le hAn ?_, fun x => Or.inl fun s => ⟨fun h => ⟨le_csSup hA ⟨s, x, h, rfl⟩, ?_⟩,
    fun h => ⟨csSup_le hAn ?_, csInf_le hB ⟨s, x, h, rfl⟩⟩⟩⟩
  · rintro _ ⟨s, x, h, rfl⟩
    refine le_csInf hBn ?_
    rintro _ ⟨s', x', h', rfl⟩
    exact h.le.trans (hb s x s' x' h h').2
  · refine le_csInf hBn ?_
    rintro _ ⟨s', x', h', rfl⟩
    exact (hb s x s' x' h h').2
  · rintro _ ⟨s', x', h', rfl⟩
    exact (hb s' x' s x h' h).1

theorem levels_of_pairs {P Q : Finset W.Being} (hP : P.Nonempty) {p q : W.Being → ℝ} (hpq : ∀ b ∈ P, p b ≤ q b)
    (hh : ∀ b ∈ P, TwoLevel (C := C) (p b) (q b) u v b ∧ 0 ≤ own C u v b)
    (hpay : ∀ j ∈ Q, (∀ s, u s j ≤ v s j ∧ (u s j < v s j → ∀ b ∈ P, p b ≤ u s j ∧ q b ≤ v s j)) ∨
      (p j ≤ q j ∧ TwoLevel (C := C) (p j) (q j) u v j ∧ own C u v j ≤ 0 ∧ ∀ b ∈ P, p b ≤ p j ∧ q b ≤ q j)) :
    ∃ lo hi, lo ≤ hi ∧ ∀ x, x ∈ P ∨ x ∈ Q → Move C lo hi u v x := by
  obtain ⟨b₀, hb₀⟩ := hP
  refine ⟨P.sup' ⟨b₀, hb₀⟩ p, P.sup' ⟨b₀, hb₀⟩ q, Finset.sup'_le _ _ fun b hb => (hpq b hb).trans (Finset.le_sup' q hb),
    fun x hx => ?_⟩
  rcases hx with hx | hx
  · obtain ⟨h1, h2⟩ := hh x hx
    exact Or.inr ⟨p x, q x, hpq x hx, h1, Or.inl ⟨Finset.le_sup' p hx, Finset.le_sup' q hx, h2⟩⟩
  · rcases hpay x hx with h | ⟨h1, h2, h3, h4⟩
    · exact Or.inl fun s => ⟨fun h' => absurd h' (not_lt.2 (h s).1), fun h' =>
        ⟨Finset.sup'_le _ _ fun b hb => ((h s).2 h' b hb).1, Finset.sup'_le _ _ fun b hb => ((h s).2 h' b hb).2⟩⟩
    · exact Or.inr ⟨p x, q x, h1, h2, Or.inr ⟨Finset.sup'_le _ _ fun b hb => (h4 b hb).1,
        Finset.sup'_le _ _ fun b hb => (h4 b hb).2, h3⟩⟩

theorem superior_of_pairs {P Q : Finset W.Being} (hd : Disjoint P Q) (hP : P.Nonempty) {p q : W.Being → ℝ}
    (hpq : ∀ b ∈ P, p b ≤ q b) (ho : ∀ s x, x ∉ P → x ∉ Q → C.welfare l s x ≤ C.welfare l' s x)
    (hh : ∀ b ∈ P, TwoLevel (C := C) (p b) (q b) (C.welfare l') (C.welfare l) b ∧
      0 ≤ own C (C.welfare l') (C.welfare l) b)
    (hpay : ∀ j ∈ Q, (∀ s, C.welfare l' s j ≤ C.welfare l s j ∧
        (C.welfare l' s j < C.welfare l s j → ∀ b ∈ P, p b ≤ C.welfare l' s j ∧ q b ≤ C.welfare l s j)) ∨
      (p j ≤ q j ∧ TwoLevel (C := C) (p j) (q j) (C.welfare l') (C.welfare l) j ∧
        own C (C.welfare l') (C.welfare l) j ≤ 0 ∧ ∀ b ∈ P, p b ≤ p j ∧ q b ≤ q j))
    (hnet : 0 < net C (P.disjUnion Q hd) (C.welfare l') (C.welfare l)) : C.Superior l' l := by
  obtain ⟨lo, hi, hle, hm⟩ := levels_of_pairs (C := C) (u := C.welfare l') (v := C.welfare l) hP hpq hh hpay
  refine superior_of_moves (S := P.disjUnion Q hd) (fun s x hx => ?_) hle (fun x hx => hm x (Finset.mem_disjUnion.1 hx)) hnet
  rw [Finset.mem_disjUnion, not_or] at hx
  exact ho s x hx.1 hx.2

theorem kept_alone {compt : C.State → W.Being → Prop} {t : ℝ} (ho : ∀ s x, x ∉ S → C.welfare a s x = C.welfare b s x)
    (hnet : 0 < net C S (C.welfare a) (C.welfare b))
    (hle : ∀ s x, C.suffering a s x ≤ C.suffering b s x) (hlt : ∃ s x, C.suffering a s x < C.suffering b s x)
    (hfree : FreedomTest C compt b → FreedomTest C compt a) (hR : RightsTest C b → RightsTest C a)
    (hF : Floor C t b → Floor C t a) : OrderOfDecision C id {a, b} compt t = {a} := by
  have hx : ¬ PrefersP C (C.welfare b) (C.welfare a) := fun hp => by
    have h1 := net_nonneg_of_prefersP (S := S) (fun s x h => (ho s x h).symm) hp
    have h2 : net C S (C.welfare b) (C.welfare a) = - net C S (C.welfare a) (C.welfare b) := by
      unfold net
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  have sb : ¬ SufferingTest C id {a, b} b := PairModels.suff_fail (Or.inl rfl) hle hlt hx
  have sa : SufferingTest C id {a, b} a := PairModels.suff_pass fun l' hl' s x => by
    rcases hl' with rfl | hl'
    · exact le_rfl
    · rw [Set.mem_singleton_iff.1 hl']; exact hle s x
  refine PairModels.od_left ⟨fun P hP hPb => ?_, _, (PairModels.mem_odTests C).2 (Or.inl rfl), sa, sb⟩
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact absurd hPb sb
  · exact hfree hPb
  · exact hR hPb
  · exact hF hPb

noncomputable def shortfall (C : Contract W) (P : Finset W.Being) (c v : C.State → W.Being → ℝ) : ℝ :=
  ∑ i ∈ C.states ×ˢ P, C.prob i.1 * C.chance i.2 * (c i.1 i.2 - v i.1 i.2)

theorem exists_rate (P : Finset W.Being) (c v : C.State → W.Being → ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ E, shortfall C P c v = E * σ := ⟨shortfall C P c v / σ, (div_mul_cancel₀ _ hσ).symm⟩

variable {P Q : Finset W.Being} {c : C.State → W.Being → ℝ}

theorem net_eq_rates (hd : Disjoint P Q) : net C (P.disjUnion Q hd) u v =
    shortfall C P c v - shortfall C P c u - shortfall C Q v u := by
  simp only [net, shortfall, Finset.sum_product_right, Finset.sum_disjUnion]
  rw [← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring

theorem superior_of_rates (hd : Disjoint P Q) (ho : ∀ s x, x ∉ P → x ∉ Q → C.welfare l s x ≤ C.welfare l' s x)
    {σ E E' : ℝ} (h0 : shortfall C P c (C.welfare l) = E * σ) (h1 : shortfall C P c (C.welfare l') = E' * σ)
    {lo hi : ℝ} (hle : lo ≤ hi) (h : ∀ x ∈ P.disjUnion Q hd, Move C lo hi (C.welfare l') (C.welfare l) x)
    (hlt : shortfall C Q (C.welfare l) (C.welfare l') < (E - E') * σ) : C.Superior l' l :=
  superior_of_moves (fun s x hx => ho s x (fun h => hx (mem_disjUnion.2 (Or.inl h))) fun h => hx (mem_disjUnion.2 (Or.inr h)))
    hle h (by rw [net_eq_rates (c := c) hd, h0, h1]; linarith)

theorem not_justified_of_rates (hd : Disjoint P Q) (ho : ∀ s x, x ∉ P → x ∉ Q → C.welfare l s x ≤ C.welfare l' s x)
    {σ E E' : ℝ} (h0 : shortfall C P c (C.welfare l) = E * σ) (h1 : shortfall C P c (C.welfare l') = E' * σ)
    {lo hi : ℝ} (hle : lo ≤ hi) (h : ∀ x ∈ P.disjUnion Q hd, Move C lo hi (C.welfare l') (C.welfare l) x)
    (hlt : shortfall C Q (C.welfare l) (C.welfare l') < (E - E') * σ) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  not_justified_of_superior hf (superior_of_rates hd ho h0 h1 hle h hlt)

section Rates

variable (hd : Disjoint P Q) (ho : ∀ s x, x ∉ P → x ∉ Q → C.welfare l' s x = C.welfare l s x) {σ E E' : ℝ}
  (h0 : shortfall C P c (C.welfare l) = E * σ) (h1 : shortfall C P c (C.welfare l') = E' * σ)
include hd ho h0 h1

omit h0 h1 in
theorem rates_out : ∀ s x, x ∉ P.disjUnion Q hd → C.welfare l' s x = C.welfare l s x := fun s x hx =>
  ho s x (fun h => hx (mem_disjUnion.2 (Or.inl h))) fun h => hx (mem_disjUnion.2 (Or.inr h))

omit ho in
theorem rates_net : net C (P.disjUnion Q hd) (C.welfare l') (C.welfare l) =
    (E - E') * σ - shortfall C Q (C.welfare l) (C.welfare l') := by
  rw [net_eq_rates (c := c) hd, h0, h1]; ring

theorem prefers_iff_rates {lo hi : ℝ} (hle : lo ≤ hi)
    (h : ∀ x ∈ P.disjUnion Q hd, Move C lo hi (C.welfare l') (C.welfare l) x) :
    C.Prefers l' l ↔ shortfall C Q (C.welfare l) (C.welfare l') ≤ (E - E') * σ := by
  rw [prefers_iff_of_moves (rates_out hd ho) hle h, rates_net hd h0 h1, sub_nonneg]

theorem not_superior_of_rates (hlt : (E - E') * σ < shortfall C Q (C.welfare l) (C.welfare l')) : ¬ C.Superior l' l :=
  not_superior_of_net_neg (rates_out hd ho) (by rw [rates_net hd h0 h1]; linarith)

theorem not_superior_of_raises (hE : E < E') (hσ : 0 < σ) (hQ : 0 ≤ shortfall C Q (C.welfare l) (C.welfare l')) :
    ¬ C.Superior l' l :=
  not_superior_of_rates hd ho h0 h1 ((mul_neg_of_neg_of_pos (by linarith) hσ).trans_le hQ)

theorem both_justified_of_rates (hf : C.feasible = {l, l'})
    (hlt : (E - E') * σ < shortfall C Q (C.welfare l) (C.welfare l')) {m : ℝ}
    (h : ∀ x, Kept C m (C.welfare l') (C.welfare l) x) (h' : ∃ x, Raised C m (C.welfare l') (C.welfare l) x) :
    C.Justified l ∧ C.Justified l' :=
  both_justified hf (rates_out hd ho) (by rw [rates_net hd h0 h1]; linarith) h h'

end Rates

theorem justified_iff_menu (hl : l ∈ C.feasible) {B : Set C.Law} {T : C.Law → Finset W.Being} {lo hi : C.Law → ℝ}
    (hB : ∀ k ∈ C.feasible, k ∈ B → lo k ≤ hi k ∧ (∀ s x, x ∉ T k → C.welfare k s x = C.welfare l s x) ∧
      ∀ x ∈ T k, Move C (lo k) (hi k) (C.welfare k) (C.welfare l) x)
    (hN : ∀ k ∈ C.feasible, k ∉ B → k = l ∨ ∃ φ, Chooser φ ∧ ∀ᶠ N in atTop, C.value N φ k < C.value N φ l) :
    C.Justified l ↔ ∀ k ∈ C.feasible, k ∈ B → ¬ (0 ≤ net C (T k) (C.welfare k) (C.welfare l) ∧
      ∃ m, 0 < ∑ x ∈ T k, C.chance x * ∑ s ∈ C.states, C.prob s *
        (min (C.welfare k s x) m - min (C.welfare l s x) m)) := by
  constructor
  · intro hj k hk hkB hs
    obtain ⟨h1, h2, h3⟩ := hB k hk hkB
    exact hj.2 k hk ((superior_iff_of_moves h2 h1 h3).2 hs)
  · refine fun h => ⟨hl, fun k hk hs => ?_⟩
    by_cases hkB : k ∈ B
    · obtain ⟨h1, h2, h3⟩ := hB k hk hkB
      exact h k hk hkB ((superior_iff_of_moves h2 h1 h3).1 hs)
    · rcases hN k hk hkB with rfl | ⟨φ, hφ, hlt⟩
      · exact superior_irrefl _ hs
      · obtain ⟨N, h1, h2⟩ := ((hs.1).and hlt).exists
        exact absurd (h1 φ hφ) (not_le.2 h2)

theorem layers_iff {lay : ℕ → C.Law} {K n : ℕ} (hn : n ≤ K) (hf : ∀ k, k ∈ C.feasible ↔ ∃ m ≤ K, k = lay m)
    (ho : ∀ m ≤ K, ∀ s x, x ∉ S → C.welfare (lay m) s x = C.welfare (lay n) s x)
    (hup : ∀ m ≤ K, n < m → (∃ lo hi, lo ≤ hi ∧ ∀ x ∈ S, Move C lo hi (C.welfare (lay m)) (C.welfare (lay n)) x) ∧
      ∃ φ, Chooser φ ∧ ∀ᶠ N in atTop, C.value N φ (lay n) < C.value N φ (lay m))
    (hdown : ∀ m < n, ∃ φ, Chooser φ ∧ ∀ᶠ N in atTop, C.value N φ (lay m) < C.value N φ (lay n)) :
    C.Justified (lay n) ↔ ∀ m ≤ K, n < m → net C S (C.welfare (lay m)) (C.welfare (lay n)) < 0 := by
  constructor
  · intro hj m hm hnm
    obtain ⟨⟨lo, hi, hle, h⟩, φ, hφ, hlt⟩ := hup m hm hnm
    by_contra hc
    exact hj.2 (lay m) ((hf _).2 ⟨m, hm, rfl⟩) ⟨(prefers_iff_of_moves (ho m hm) hle h).2 (not_lt.1 hc), φ, hφ, hlt⟩
  · refine fun h => ⟨(hf _).2 ⟨n, hn, rfl⟩, fun k hk hs => ?_⟩
    obtain ⟨m, hm, rfl⟩ := (hf k).1 hk
    rcases lt_trichotomy m n with hmn | rfl | hmn
    · obtain ⟨φ, hφ, hlt⟩ := hdown m hmn
      exact not_superior_of_strict hφ hlt hs
    · exact superior_irrefl _ hs
    · exact not_superior_of_net_neg (ho m hm) (h m hm hmn) hs

section Numbers

open SmallTable
open Checks.TwoOffices (world)

noncomputable def tab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 2 then (if (l = false ∧ s ≠ 2) ∨ (l = true ∧ s = 2) then 6 else 10) else if b = 3 then (if l then 9 else 10) else 9

theorem tab_out (s : Fin 3) (b : Fin 5) (hb : b ∉ ({2, 3} : Finset (Fin 5))) :
    (mk tab).welfare true s b = (mk tab).welfare false s b := by
  show tab true s b = tab false s b
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  simp [tab, hb.1, hb.2]

theorem tab_net : net (mk tab) {2, 3} ((mk tab).welfare true) ((mk tab).welfare false) = 1 := by
  unfold net
  rw [Finset.sum_product]
  show ∑ s : Fin 3, ∑ b ∈ ({2, 3} : Finset (Fin 5)), (1 : ℝ) * 1 * (tab true s b - tab false s b) = 1
  simp [Fin.sum_univ_three, tab]
  norm_num

theorem tab_own : own (mk tab) ((mk tab).welfare true) ((mk tab).welfare false) (2 : Fin 5) = 4 := by
  unfold own
  show ∑ s : Fin 3, (1 : ℝ) * (tab true s 2 - tab false s 2) = 4
  simp [Fin.sum_univ_three, tab]
  norm_num

theorem tab_moves : ∀ x ∈ ({2, 3} : Finset (Fin 5)),
    Move (mk tab) 6 10 ((mk tab).welfare true) ((mk tab).welfare false) x := by
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · refine Or.inr ⟨6, 10, by norm_num, fun s => ?_, Or.inl ⟨le_rfl, le_rfl, by rw [tab_own]; norm_num⟩⟩
    change (tab false s 2 = 6 ∨ tab false s 2 = 10) ∧ (tab true s 2 = 6 ∨ tab true s 2 = 10)
    fin_cases s <;> norm_num [tab]
  · rw [Finset.mem_singleton.1 hx]
    refine Or.inl fun s => ?_
    change (tab false s 3 < tab true s 3 → _) ∧ (tab true s 3 < tab false s 3 → 6 ≤ tab true s 3 ∧ 10 ≤ tab false s 3)
    norm_num [tab]

example : (mk tab).Superior true false ∧ ¬ (mk tab).Justified false :=
  have h : 0 < net (mk tab) {2, 3} ((mk tab).welfare true) ((mk tab).welfare false) := by rw [tab_net]; norm_num
  ⟨superior_of_moves (C := mk tab) (S := ({2, 3} : Finset (Fin 5))) (fun s x hx => (tab_out s x hx).ge) (by norm_num) tab_moves h,
    not_justified_of_moves (C := mk tab) (S := ({2, 3} : Finset (Fin 5))) (fun s x hx => (tab_out s x hx).ge) (by norm_num) tab_moves h trivial⟩

noncomputable def low (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 2 then (if l then 8 else 5) else if b = 3 then (if l then 3 else 5) else 9

theorem who_pays_needed : 0 < net (mk low) {2, 3} ((mk low).welfare true) ((mk low).welfare false) ∧
    (∀ s (b : Fin 5), b ∉ ({2, 3} : Finset (Fin 5)) → (mk low).welfare true s b = (mk low).welfare false s b) ∧
    ¬ (mk low).Superior true false ∧ (mk low).Justified false := by
  have ho : ∀ s (b : Fin 5), b ∉ ({2, 3} : Finset (Fin 5)) → (mk low).welfare true s b = (mk low).welfare false s b := by
    intro s b hb
    show low true s b = low false s b
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    simp [low, hb.1, hb.2]
  have hns : ¬ (mk low).Superior true false := fun hs => by
    obtain ⟨s, x, h1, h2⟩ := payer_not_lowest (C := mk low) (S := ({2, 3} : Finset (Fin 5))) ho hs.1
      (s₀ := (0 : Fin 3)) (x₀ := (3 : Fin 5)) (by show low true 0 3 < low false 0 3; norm_num [low])
    change low false s x < low true s x at h1
    change low false s x ≤ low true 0 3 at h2
    revert h1 h2
    fin_cases x <;> norm_num [low]
  refine ⟨?_, ho, hns, trivial, fun k _ => ?_⟩
  · unfold net
    rw [Finset.sum_product]
    show 0 < ∑ s : Fin 3, ∑ b ∈ ({2, 3} : Finset (Fin 5)), (1 : ℝ) * 1 * (low true s b - low false s b)
    simp [low]
    norm_num
  · cases k
    · exact superior_irrefl _
    · exact hns

end Numbers

end Lex.BareReform
