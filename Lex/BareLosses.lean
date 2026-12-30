import Lex.BareAnyTwo
import Lex.StopLoss

namespace Lex.BareLosses

open Finset Filter Contract

variable {W : World} {C : Contract W}

noncomputable def lost (C : Contract W) (l l' : C.Law) (T : ℕ) (k : ℝ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * max (min (C.welfare l s b) k - min (C.welfare l' s b) k) 0

theorem value_min_sub (l l' : C.Law) (T : ℕ) (k : ℝ) :
    C.value T (fun x => min x k) l - C.value T (fun x => min x k) l' = lost C l l' T k - lost C l' l T k := by
  unfold Contract.value lost
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_sub, ← mul_sub]
  congr 1
  rcases le_total (min (C.welfare l s b) k) (min (C.welfare l' s b) k) with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

theorem prefers_iff_losses {lB lP : C.Law} :
    C.Prefers lB lP ↔ ∀ᶠ T in atTop, ∀ k, lost C lP lB T k ≤ lost C lB lP T k := by
  unfold Contract.Prefers
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)
  rw [Contract.value_le_iff_stopLoss']
  refine forall_congr' fun k => ?_
  have := value_min_sub (C := C) lB lP T k
  constructor <;> intro h <;> linarith

theorem superior_of_losses {lB lP : C.Law} (h : ∀ᶠ T in atTop, ∀ k, lost C lP lB T k ≤ lost C lB lP T k) {k₀ : ℝ}
    (h₀ : ∀ᶠ T in atTop, lost C lP lB T k₀ < lost C lB lP T k₀) : C.Superior lB lP :=
  ⟨prefers_iff_losses.2 h, _, chooser_min k₀, h₀.mono fun T hT => by
    have := value_min_sub (C := C) lB lP T k₀
    show C.value T (fun x => min x k₀) lP < C.value T (fun x => min x k₀) lB
    linarith⟩

noncomputable def lostG (C : Contract W) (G : Finset W.Being) (l l' : C.Law) (k : ℝ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * max (min (C.welfare l s b) k - min (C.welfare l' s b) k) 0

theorem lost_eq_group {l l' : C.Law} {G : Finset W.Being} (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) :
    ∀ᶠ T in atTop, ∀ k, lost C l l' T k = lostG C G l l' k := by
  filter_upwards [eventually_ge_atTop (G.sup W.gen)] with T hT k
  have hsub : G ⊆ W.upto T := fun b hb => W.mem_upto.2 ((Finset.le_sup (f := W.gen) hb).trans hT)
  unfold lost lostG
  refine Finset.sum_congr rfl fun s _ => (Finset.sum_subset hsub fun b _ hb => ?_).symm
  rw [hout s b hb, sub_self, max_self, mul_zero]

theorem superior_iff_losses {lB lP : C.Law} {G : Finset W.Being}
    (hout : ∀ s b, b ∉ G → C.welfare lB s b = C.welfare lP s b) :
    C.Superior lB lP ↔ (∀ k, lostG C G lP lB k ≤ lostG C G lB lP k) ∧ ∃ k, lostG C G lP lB k < lostG C G lB lP k := by
  have e1 := lost_eq_group (C := C) hout
  have e2 := lost_eq_group (C := C) (l := lP) (l' := lB) fun s b hb => (hout s b hb).symm
  constructor
  · rintro ⟨hp, φ, hφ, hlt⟩
    obtain ⟨T, h, h1, h2, h3⟩ := ((prefers_iff_losses.1 hp).and (e1.and (e2.and hlt))).exists
    refine ⟨fun k => by rw [← h1 k, ← h2 k]; exact h k, ?_⟩
    obtain ⟨k, -, hk⟩ := (Contract.value_lt_iff_stopLoss T lB lP).1 ⟨φ, hφ, h3⟩
    refine ⟨k, ?_⟩
    have := value_min_sub (C := C) lB lP T k
    rw [← h1 k, ← h2 k]
    linarith
  · rintro ⟨h, k₀, h₀⟩
    exact superior_of_losses ((e1.and e2).mono fun T hT k => by rw [hT.1 k, hT.2 k]; exact h k)
      ((e1.and e2).mono fun T hT => by rw [hT.1 k₀, hT.2 k₀]; exact h₀)

theorem prefers_iff_lossesG {lB lP : C.Law} {G : Finset W.Being}
    (hout : ∀ s b, b ∉ G → C.welfare lB s b = C.welfare lP s b) :
    C.Prefers lB lP ↔ ∀ k, lostG C G lP lB k ≤ lostG C G lB lP k := by
  have e1 := lost_eq_group (C := C) hout
  have e2 := lost_eq_group (C := C) (l := lP) (l' := lB) fun s b hb => (hout s b hb).symm
  rw [prefers_iff_losses]
  constructor
  · intro h k
    obtain ⟨T, h, h1, h2⟩ := (h.and (e1.and e2)).exists
    rw [← h1 k, ← h2 k]; exact h k
  · exact fun h => (e1.and e2).mono fun T hT k => by rw [hT.1 k, hT.2 k]; exact h k

theorem losses_of_states {lB lP : C.Law}
    (h : ∀ᶠ T in atTop, ∀ s k, ∑ b ∈ W.upto T, C.chance b * max (min (C.welfare lP s b) k - min (C.welfare lB s b) k) 0 ≤
      ∑ b ∈ W.upto T, C.chance b * max (min (C.welfare lB s b) k - min (C.welfare lP s b) k) 0) : C.Prefers lB lP := by
  rw [prefers_iff_losses]
  refine h.mono fun T hT k => Finset.sum_le_sum fun s _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hT s k) (C.prob_pos s).le

open BareAnyTwo (Borne)

theorem borne_of_banded {lP lB : C.Law} {lo hi : ℝ} (h : Banded C lP lB lo hi) :
    Borne (C := C) (C.welfare lB) (C.welfare lP) := fun s b s' b' h1 h2 =>
  ⟨((h s b).1 h1).1.trans ((h s' b').2 h2).1, ((h s b).1 h1).2.trans ((h s' b').2 h2).2⟩

theorem exists_banded_iff [Finite W.Being] {lP lB : C.Law} :
    (∃ lo hi, lo < hi ∧ Banded C lP lB lo hi) ↔ Borne (C := C) (C.welfare lB) (C.welfare lP) := by
  constructor
  · rintro ⟨lo, hi, -, h⟩
    exact borne_of_banded h
  intro h
  classical
  have := Fintype.ofFinite W.Being
  set L := (C.states ×ˢ (Finset.univ : Finset W.Being)).filter fun q => C.welfare lP q.1 q.2 < C.welfare lB q.1 q.2 with hL
  set A := (C.states ×ˢ (Finset.univ : Finset W.Being)).filter fun q => C.welfare lB q.1 q.2 < C.welfare lP q.1 q.2 with hA
  have mL : ∀ s b, C.welfare lP s b < C.welfare lB s b → (s, b) ∈ L := fun s b hs =>
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨C.mem_states s, Finset.mem_univ b⟩, hs⟩
  have mA : ∀ s b, C.welfare lB s b < C.welfare lP s b → (s, b) ∈ A := fun s b hs =>
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨C.mem_states s, Finset.mem_univ b⟩, hs⟩
  by_cases hLe : L.Nonempty
  · obtain ⟨p, hp, hpm⟩ := L.exists_max_image (fun q => C.welfare lP q.1 q.2) hLe
    obtain ⟨q, hq, hqm⟩ := L.exists_max_image (fun q => C.welfare lB q.1 q.2) hLe
    refine ⟨C.welfare lP p.1 p.2, C.welfare lB q.1 q.2, (Finset.mem_filter.1 hp).2.trans_le (hqm p hp), fun s b => ?_⟩
    exact ⟨fun hs => ⟨hpm _ (mL s b hs), hqm _ (mL s b hs)⟩, fun hs =>
      ⟨(h _ _ s b (Finset.mem_filter.1 hp).2 hs).1, (h _ _ s b (Finset.mem_filter.1 hq).2 hs).2⟩⟩
  by_cases hAe : A.Nonempty
  · obtain ⟨p, hp, hpm⟩ := A.exists_min_image (fun q => C.welfare lB q.1 q.2) hAe
    obtain ⟨q, hq, hqm⟩ := A.exists_min_image (fun q => C.welfare lP q.1 q.2) hAe
    refine ⟨C.welfare lB p.1 p.2, C.welfare lP q.1 q.2, (hpm q hq).trans_lt (Finset.mem_filter.1 hq).2, fun s b => ?_⟩
    exact ⟨fun hs => absurd ⟨_, mL s b hs⟩ hLe, fun hs => ⟨hpm _ (mA s b hs), hqm _ (mA s b hs)⟩⟩
  · exact ⟨0, 1, one_pos, fun s b => ⟨fun hs => absurd ⟨_, mL s b hs⟩ hLe, fun hs => absurd ⟨_, mA s b hs⟩ hAe⟩⟩

theorem prefers_iff_net_of_borne {lP lB : C.Law} (h : Borne (C := C) (C.welfare lB) (C.welfare lP)) :
    C.Prefers lB lP ↔ ∀ᶠ T in atTop, netGain C lP lB T ≤ 0 := by
  constructor
  · intro hp
    exact (hp.apply id chooser_id).mono fun T hT => by
      have := value_id_sub (C := C) lP lB T
      linarith
  · intro hn
    refine hn.mono fun T hT φ hφ => ?_
    have := value_id_sub (C := C) lP lB T
    exact BareAnyTwo.weak_at (p := C.prob) (fun s => (C.prob_pos s).le) h T
      (by change C.value T id lP ≤ C.value T id lB; linarith) hφ

def drop (k x y : ℝ) : ℝ := max (min x k - min y k) 0

theorem pay_iff {v w a a' e e' : ℝ} (hv : 0 < v) (hw : 0 ≤ w) (ha : a' < a) (he : e' ≤ e) :
    (∀ k, v * drop k a a' ≤ w * drop k e e') ↔ e' ≤ a' ∧ v * (a - a') ≤ w * (min e a - e') := by
  unfold drop
  constructor
  · intro h
    have h1 : e' ≤ a' := by
      by_contra hn
      push Not at hn
      have := h (min a e')
      rw [min_eq_right (min_le_left a e'), min_eq_left (le_min ha.le hn.le), min_eq_right ((min_le_right a e').trans he),
        min_eq_right (min_le_right a e'), sub_self, max_self, mul_zero] at this
      have h2 : 0 < max (min a e' - a') 0 := lt_max_of_lt_left (sub_pos.2 (lt_min ha hn))
      nlinarith [mul_pos hv h2]
    refine ⟨h1, ?_⟩
    have := h a
    rwa [min_self, min_eq_left ha.le, min_eq_left (h1.trans ha.le), max_eq_left (by linarith),
      max_eq_left (sub_nonneg.2 (le_min he (h1.trans ha.le)))] at this
  · rintro ⟨h1, h2⟩ k
    rcases le_total k a' with hk | hk
    · rw [min_eq_right (hk.trans ha.le), min_eq_right hk, sub_self, max_self, mul_zero]
      exact mul_nonneg hw (le_max_right _ _)
    rw [min_eq_left hk, min_eq_left (h1.trans hk), max_eq_left (sub_nonneg.2 (le_min ha.le hk)),
      max_eq_left (sub_nonneg.2 (le_min he (h1.trans hk)))]

    have h3 : v * (a - a') ≤ w * (min e a - e') := h2
    have h4 : (min e a - e') * (min a k - a') ≤ (min e k - e') * (a - a') := by
      rcases le_total e k with p | p <;> rcases le_total a k with q | q <;> rcases le_total e a with r | r <;>
        simp only [min_eq_left, min_eq_right, p, q, r] <;> nlinarith
    have h5 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 (le_min ha.le hk))
    have h6 := mul_le_mul_of_nonneg_left h4 hw
    refine le_of_mul_le_mul_right (a := a - a') ?_ (sub_pos.2 ha)
    nlinarith

def Pays (C : Contract W) (lB lP : C.Law) (s : C.State) (p q : W.Being) : Prop :=
  C.welfare lP s q ≤ C.welfare lB s p ∧ C.welfare lP s q ≤ C.welfare lB s q ∧
    C.chance p * (C.welfare lP s p - C.welfare lB s p) ≤
      C.chance q * (min (C.welfare lB s q) (C.welfare lP s p) - C.welfare lP s q)

theorem two_le {lB lP : C.Law} {s : C.State} {p q : W.Being} (h : Pays C lB lP s p q) (k : ℝ) :
    0 ≤ C.chance p * (min (C.welfare lB s p) k - min (C.welfare lP s p) k) +
      C.chance q * (min (C.welfare lB s q) k - min (C.welfare lP s q) k) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hq := mul_nonneg (C.chance_pos q).le (sub_nonneg.2 (min_le_min_right k h2))
  rcases le_or_gt (C.welfare lP s p) (C.welfare lB s p) with h4 | h4
  · exact add_nonneg (mul_nonneg (C.chance_pos p).le (sub_nonneg.2 (min_le_min_right k h4))) hq
  · have := (pay_iff (C.chance_pos p) (C.chance_pos q).le h4 h2).2 ⟨h1, h3⟩ k
    unfold drop at this
    rw [max_eq_left (sub_nonneg.2 (min_le_min_right k h4.le)), max_eq_left (sub_nonneg.2 (min_le_min_right k h2))] at this
    linarith

theorem two_total {lB lP : C.Law} {s : C.State} {p q : W.Being} (h : Pays C lB lP s p q) :
    0 ≤ C.chance p * (C.welfare lB s p - C.welfare lP s p) + C.chance q * (C.welfare lB s q - C.welfare lP s q) := by
  have := h.2.2
  have h2 := mul_le_mul_of_nonneg_left (min_le_left (C.welfare lB s q) (C.welfare lP s p)) (C.chance_pos q).le
  linarith

theorem pair_superior {lB lP : C.Law} {x y : C.State → W.Being} (hne : ∀ s, x s ≠ y s)
    (others : ∀ s b, b ≠ x s → b ≠ y s → C.welfare lP s b ≤ C.welfare lB s b)
    (each : ∀ s, (C.welfare lP s (x s) ≤ C.welfare lB s (x s) ∧ C.welfare lP s (y s) ≤ C.welfare lB s (y s)) ∨
      Pays C lB lP s (x s) (y s) ∨ Pays C lB lP s (y s) (x s))
    (gain : ∃ s, 0 < C.chance (x s) * (C.welfare lB s (x s) - C.welfare lP s (x s)) +
        C.chance (y s) * (C.welfare lB s (y s) - C.welfare lP s (y s)) ∨
      ∃ b, b ≠ x s ∧ b ≠ y s ∧ C.welfare lP s b < C.welfare lB s b) : C.Superior lB lP := by
  classical
  have split : ∀ (f : C.State → W.Being → ℝ) (s : C.State) (T : ℕ), W.gen (x s) ≤ T → W.gen (y s) ≤ T →
      ∑ b ∈ W.upto T, f s b = f s (x s) + f s (y s) + ∑ b ∈ ((W.upto T).erase (x s)).erase (y s), f s b := by
    intro f s T h1 h2
    have hx : x s ∈ W.upto T := W.mem_upto.2 h1
    have hy : y s ∈ (W.upto T).erase (x s) := Finset.mem_erase.2 ⟨(hne s).symm, W.mem_upto.2 h2⟩
    rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ hy, add_assoc]
  have rest : ∀ {s : C.State} {T : ℕ} {b : W.Being}, b ∈ ((W.upto T).erase (x s)).erase (y s) → b ≠ x s ∧ b ≠ y s :=
    fun hb => ⟨(Finset.mem_erase.1 (Finset.mem_erase.1 hb).2).1, (Finset.mem_erase.1 hb).1⟩
  have ev : ∀ᶠ T in atTop, ∀ s ∈ C.states, W.gen (x s) ≤ T ∧ W.gen (y s) ≤ T :=
    (Filter.eventually_all_finset C.states).2 fun s _ =>
      (eventually_ge_atTop (W.gen (x s))).and (eventually_ge_atTop (W.gen (y s)))
  constructor
  · filter_upwards [ev] with T hT
    rw [Contract.value_le_iff_stopLoss']
    intro k
    unfold Contract.value
    refine Finset.sum_le_sum fun s hs => sub_nonneg.1 ?_
    rw [← Finset.sum_sub_distrib]
    have e : ∀ b ∈ W.upto T, C.prob s * C.chance b * min (C.welfare lB s b) k -
        C.prob s * C.chance b * min (C.welfare lP s b) k
        = C.prob s * (C.chance b * (min (C.welfare lB s b) k - min (C.welfare lP s b) k)) := fun b _ => by ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum,
      split (fun s b => C.chance b * (min (C.welfare lB s b) k - min (C.welfare lP s b) k)) s T (hT s hs).1 (hT s hs).2]
    refine mul_nonneg (C.prob_pos s).le (add_nonneg ?_ (Finset.sum_nonneg fun b hb => ?_))
    · rcases each s with h | h | h
      · exact add_nonneg (mul_nonneg (C.chance_pos _).le (sub_nonneg.2 (min_le_min_right k h.1)))
          (mul_nonneg (C.chance_pos _).le (sub_nonneg.2 (min_le_min_right k h.2)))
      · exact two_le h k
      · rw [add_comm]; exact two_le h k
    · exact mul_nonneg (C.chance_pos _).le (sub_nonneg.2 (min_le_min_right k (others s b (rest hb).1 (rest hb).2)))
  · refine ⟨id, chooser_id, ?_⟩
    obtain ⟨s₀, h₀⟩ := gain
    have ev2 : ∀ᶠ T in atTop, (∃ b, b ≠ x s₀ ∧ b ≠ y s₀ ∧ C.welfare lP s₀ b < C.welfare lB s₀ b) →
        ∃ b' ∈ W.upto T, b' ≠ x s₀ ∧ b' ≠ y s₀ ∧ C.welfare lP s₀ b' < C.welfare lB s₀ b' := by
      by_cases hb : ∃ b, b ≠ x s₀ ∧ b ≠ y s₀ ∧ C.welfare lP s₀ b < C.welfare lB s₀ b
      · obtain ⟨b, hb⟩ := hb
        exact (eventually_ge_atTop (W.gen b)).mono fun T hT _ => ⟨b, W.mem_upto.2 hT, hb⟩
      · exact Filter.Eventually.of_forall fun T h => absurd h hb
    filter_upwards [ev, ev2] with T hT hT2
    have hpair : ∀ s, 0 ≤ C.chance (x s) * (C.welfare lB s (x s) - C.welfare lP s (x s)) +
        C.chance (y s) * (C.welfare lB s (y s) - C.welfare lP s (y s)) := fun s => by
      rcases each s with h | h | h
      · exact add_nonneg (mul_nonneg (C.chance_pos _).le (sub_nonneg.2 h.1))
          (mul_nonneg (C.chance_pos _).le (sub_nonneg.2 h.2))
      · exact two_total h
      · rw [add_comm]; exact two_total h
    have hrest : ∀ s, ∀ b ∈ ((W.upto T).erase (x s)).erase (y s),
        0 ≤ C.chance b * (C.welfare lB s b - C.welfare lP s b) := fun s b hb =>
      mul_nonneg (C.chance_pos _).le (sub_nonneg.2 (others s b (rest hb).1 (rest hb).2))
    have hstate : ∀ s ∈ C.states, ∑ b ∈ W.upto T, C.chance b * (C.welfare lB s b - C.welfare lP s b) =
        C.chance (x s) * (C.welfare lB s (x s) - C.welfare lP s (x s)) +
        C.chance (y s) * (C.welfare lB s (y s) - C.welfare lP s (y s)) +
        ∑ b ∈ ((W.upto T).erase (x s)).erase (y s), C.chance b * (C.welfare lB s b - C.welfare lP s b) := fun s hs =>
      split (fun s b => C.chance b * (C.welfare lB s b - C.welfare lP s b)) s T (hT s hs).1 (hT s hs).2
    have hnet : 0 < netGain C lB lP T := by
      unfold netGain
      have e : ∀ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare lB s b - C.welfare lP s b) =
          C.prob s * ∑ b ∈ W.upto T, C.chance b * (C.welfare lB s b - C.welfare lP s b) := fun s _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [Finset.sum_congr rfl e]
      refine Finset.sum_pos' (fun s hs => mul_nonneg (C.prob_pos s).le ?_)
        ⟨s₀, C.mem_states s₀, mul_pos (C.prob_pos s₀) ?_⟩
      · rw [hstate s hs]; exact add_nonneg (hpair s) (Finset.sum_nonneg (hrest s))
      · rw [hstate s₀ (C.mem_states s₀)]
        rcases h₀ with h | hb
        · exact add_pos_of_pos_of_nonneg h (Finset.sum_nonneg (hrest s₀))
        · obtain ⟨b', hb', h1, h2, h3⟩ := hT2 hb
          refine add_pos_of_nonneg_of_pos (hpair s₀)
            (Finset.sum_pos' (hrest s₀) ⟨b', ?_, mul_pos (C.chance_pos _) (sub_pos.2 h3)⟩)
          exact Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hb'⟩⟩
    have := value_id_sub (C := C) lB lP T
    linarith

theorem pairShift_pays {l l' : C.Law} {x y : C.State → W.Being} (h : PairShift C l l' x y) (s : C.State) :
    (C.welfare l s (x s) ≤ C.welfare l' s (x s) ∧ C.welfare l s (y s) ≤ C.welfare l' s (y s)) ∨
      Pays C l' l s (x s) (y s) ∨ Pays C l' l s (y s) (x s) := by
  rcases h.each s with h1 | ⟨h1, h2, h3⟩
  · exact Or.inl h1
  · rcases le_total (C.welfare l s (x s)) (C.welfare l' s (x s)) with h4 | h4
    · exact Or.inl ⟨h4, h2⟩
    · refine Or.inr (Or.inl ⟨h1, h2, ?_⟩)
      rw [h.alike s]
      refine mul_le_mul_of_nonneg_left ?_ (C.chance_pos _).le
      rcases le_total (C.welfare l' s (y s)) (C.welfare l s (x s)) with h5 | h5
      · rw [min_eq_left h5]; linarith
      · rw [min_eq_right h5]; linarith

section Numbers

open SmallTable

def shallow (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if s = 0 ∧ b = 2 then (if l then 10 else 0) else if s = 0 ∧ b = 3 then (if l then 5 else 6) else 5

theorem shallow_out (s : Fin 3) (b : Fin 5) (hb : b ∉ ({2, 3} : Finset (Fin 5))) :
    (mk shallow).welfare true s b = (mk shallow).welfare false s b := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  show shallow true s b = shallow false s b
  simp [shallow, hb.1, hb.2]

theorem shallow_but_banned : (mk shallow).Superior true false ∧
    ¬ ∃ lo hi, Banded (mk shallow) false true lo hi := by
  constructor
  · have hG : ∀ (l l' : Bool) (k : ℝ), lostG (mk shallow) {2, 3} l l' k =
        ∑ s : Fin 3, ∑ b ∈ ({2, 3} : Finset (Fin 5)), max (min (shallow l s b) k - min (shallow l' s b) k) 0 := by
      intro l l' k
      unfold lostG
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
      show (1 : ℝ) * 1 * _ = _
      rw [one_mul, one_mul]
    have e1 : ∀ k : ℝ, lostG (mk shallow) {2, 3} true false k =
        max (min 10 k - min 0 k) 0 + max (min 5 k - min 6 k) 0 := fun k => by
      rw [hG]; simp [Fin.sum_univ_three, shallow]
    have e2 : ∀ k : ℝ, lostG (mk shallow) {2, 3} false true k =
        max (min 0 k - min 10 k) 0 + max (min 6 k - min 5 k) 0 := fun k => by
      rw [hG]; simp [Fin.sum_univ_three, shallow]
    refine (superior_iff_losses (G := ({2, 3} : Finset (Fin 5))) shallow_out).2 ⟨fun k => ?_, 10, ?_⟩
    · rw [e1, e2, max_eq_right (sub_nonpos.2 (min_le_min_right k (by norm_num : (0 : ℝ) ≤ 10))), zero_add]
      refine le_add_of_le_of_nonneg (max_le_max ?_ le_rfl) (le_max_right _ _)
      rcases le_total k 0 with h | h <;> rcases le_total k 5 with h1 | h1 <;> rcases le_total k 6 with h2 | h2 <;>
        rcases le_total k 10 with h3 | h3 <;> simp only [min_eq_left, min_eq_right, h, h1, h2, h3] <;> linarith
    · rw [e1, e2]; norm_num
  · rintro ⟨lo, hi, h⟩
    have h1 := (h (0 : Fin 3) (2 : Fin 5)).1 (show shallow false 0 2 < shallow true 0 2 by simp [shallow])
    have h2 := (h (0 : Fin 3) (3 : Fin 5)).2 (show shallow true 0 3 < shallow false 0 3 by norm_num [shallow])
    have h3 : (10 : ℝ) ≤ hi := by have := h1.2; change shallow true 0 2 ≤ hi at this; simpa [shallow] using this
    have h4 : hi ≤ (6 : ℝ) := by have := h2.2; change hi ≤ shallow false 0 3 at this; simpa [shallow] using this
    linarith

example (k : ℝ) : 1 * drop k 10 7 ≤ 2 * drop k 9 1 :=
  (pay_iff one_pos zero_le_two (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩ k

end Numbers

end Lex.BareLosses
