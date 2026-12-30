import Lex.BareAnyTwo
import Lex.BareExchange
import Lex.SmallTable

namespace Lex.BareEnds

open Finset Contract Filter FiniteLots BareAnyTwo

section Table

variable {ι : Type*} {P : Finset ι} {w x y : ι → ℝ} {lo hi : ℝ}

theorem chord_le {φ : ℝ → ℝ} (hφ : Chooser φ) (h : lo < hi) {z : ℝ} (h1 : lo ≤ z) (h2 : z ≤ hi) :
    φ lo + (φ hi - φ lo) / (hi - lo) * (z - lo) ≤ φ z := by
  have hd : 0 < hi - lo := sub_pos.2 h
  have ha : 0 ≤ (hi - z) / (hi - lo) := div_nonneg (sub_nonneg.2 h2) hd.le
  have hb : 0 ≤ (z - lo) / (hi - lo) := div_nonneg (sub_nonneg.2 h1) hd.le
  have hab : (hi - z) / (hi - lo) + (z - lo) / (hi - lo) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hd.ne']; ring
  have hc := hφ.2.2 (Set.mem_univ lo) (Set.mem_univ hi) ha hb hab
  have e : ((hi - z) / (hi - lo)) • lo + ((z - lo) / (hi - lo)) • hi = z := by
    simp only [smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']; ring
  rw [e] at hc
  simp only [smul_eq_mul] at hc
  refine le_trans (le_of_eq ?_) hc
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd.ne', add_mul,
    div_mul_cancel₀ _ hd.ne']
  ring

theorem slope_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) (h : lo < hi) : 0 ≤ (φ hi - φ lo) / (hi - lo) :=
  div_nonneg (sub_nonneg.2 (hφ.1 h.le)) (sub_nonneg.2 h.le)

theorem two_ended_sum (φ : ℝ → ℝ) (h : lo < hi) (hy : ∀ i ∈ P, y i = lo ∨ y i = hi) :
    ∑ i ∈ P, w i * φ (y i) = ∑ i ∈ P, w i * (φ lo + (φ hi - φ lo) / (hi - lo) * (y i - lo)) :=
  Finset.sum_congr rfl fun i hi' => by
    have hd : hi - lo ≠ 0 := (sub_pos.2 h).ne'
    rcases hy i hi' with e | e <;> rw [e]
    · rw [sub_self, mul_zero, add_zero]
    · rw [div_mul_cancel₀ _ hd]; ring

theorem ends_weak_iff (hw : ∀ i ∈ P, 0 ≤ w i) (h : lo < hi) (hy : ∀ i ∈ P, y i = lo ∨ y i = hi) (hx : ∀ i ∈ P, lo ≤ x i) :
    Weak P w x y ↔ ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * min (x i) hi := by
  constructor
  · intro hW
    have := hW _ (chooser_min hi)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi' => ?_)) this
    rcases hy i hi' with e | e <;> rw [e]
    · rw [min_eq_left h.le]
    · rw [min_self]
  · intro hm φ hφ
    rw [two_ended_sum φ h hy]
    set m := (φ hi - φ lo) / (hi - lo) with hmdef
    have hm0 : 0 ≤ m := slope_nonneg hφ h
    calc ∑ i ∈ P, w i * (φ lo + m * (y i - lo))
        = ∑ i ∈ P, w i * (φ lo - m * lo) + m * ∑ i ∈ P, w i * y i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ P, w i * (φ lo - m * lo) + m * ∑ i ∈ P, w i * min (x i) hi := by
          gcongr
      _ = ∑ i ∈ P, w i * (φ lo + m * (min (x i) hi - lo)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ P, w i * φ (x i) := Finset.sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left
          ((chord_le hφ h (le_min (hx i hi') h.le) (min_le_right _ _)).trans (hφ.1 (min_le_left _ _))) (hw i hi')

theorem ends_sup_iff (hw : ∀ i ∈ P, 0 < w i) (h : lo < hi) (hy : ∀ i ∈ P, y i = lo ∨ y i = hi) (hx : ∀ i ∈ P, lo ≤ x i) :
    Sup P w x y ↔ ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * min (x i) hi ∧
      (∑ i ∈ P, w i * y i < ∑ i ∈ P, w i * min (x i) hi ∨ ∃ i ∈ P, x i ≠ lo ∧ x i ≠ hi) := by
  have hw0 : ∀ i ∈ P, 0 ≤ w i := fun i hi' => (hw i hi').le
  unfold Sup
  rw [ends_weak_iff hw0 h hy hx]
  refine and_congr_right fun hm => ⟨?_, ?_⟩
  · rintro ⟨φ, hφ, hlt⟩
    by_contra hn
    push Not at hn
    have hx2 : ∀ i ∈ P, x i = lo ∨ x i = hi := fun i hi' => or_iff_not_imp_left.2 (hn.2 i hi')
    have e : ∑ i ∈ P, w i * min (x i) hi = ∑ i ∈ P, w i * x i := Finset.sum_congr rfl fun i hi' => by
      rcases hx2 i hi' with e | e <;> rw [e]
      · rw [min_eq_left h.le]
      · rw [min_self]
    have e2 := le_antisymm hm hn.1
    rw [e] at e2
    rw [two_ended_sum φ h hy, two_ended_sum φ h hx2] at hlt
    refine absurd hlt (not_lt.2 (le_of_eq ?_))
    have key : ∀ z : ι → ℝ, ∑ i ∈ P, w i * (φ lo + (φ hi - φ lo) / (hi - lo) * (z i - lo)) =
        ∑ i ∈ P, w i * (φ lo - (φ hi - φ lo) / (hi - lo) * lo) + (φ hi - φ lo) / (hi - lo) * ∑ i ∈ P, w i * z i := fun z => by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [key, key, e2]
  · rintro (hlt | ⟨i, hi', h1, h2⟩)
    · refine ⟨_, chooser_min hi, lt_of_le_of_lt (le_of_eq (Finset.sum_congr rfl fun i hi' => ?_)) hlt⟩
      rcases hy i hi' with e | e <;> rw [e]
      · rw [min_eq_left h.le]
      · rw [min_self]
    · rcases lt_or_gt_of_ne h2 with h2 | h2
      ·
        have hlo : lo < x i := lt_of_le_of_ne (hx i hi') (Ne.symm h1)
        refine ⟨_, chooser_min (x i), ?_⟩
        set φ : ℝ → ℝ := fun t => min t (x i) with hφdef
        have hφ : Chooser φ := chooser_min (x i)
        change ∑ i ∈ P, w i * φ (y i) < ∑ i ∈ P, w i * φ (x i)
        rw [two_ended_sum φ h hy]
        set m := (φ hi - φ lo) / (hi - lo) with hmdef
        have hm0 : 0 ≤ m := slope_nonneg hφ h
        have hm1 : m < 1 := by
          rw [hmdef, div_lt_one (sub_pos.2 h)]
          simp only [hφdef, min_eq_right h2.le, min_eq_left hlo.le]
          linarith
        calc ∑ i ∈ P, w i * (φ lo + m * (y i - lo))
            = ∑ i ∈ P, w i * (φ lo - m * lo) + m * ∑ i ∈ P, w i * y i := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
          _ ≤ ∑ i ∈ P, w i * (φ lo - m * lo) + m * ∑ i ∈ P, w i * min (x i) hi := by gcongr
          _ = ∑ i ∈ P, w i * (φ lo + m * (min (x i) hi - lo)) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
          _ < ∑ i ∈ P, w i * φ (x i) := by
              refine Finset.sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left
                ((chord_le hφ h (le_min (hx j hj) h.le) (min_le_right _ _)).trans (hφ.1 (min_le_left _ _))) (hw0 j hj))
                ⟨i, hi', mul_lt_mul_of_pos_left ?_ (hw i hi')⟩
              rw [min_eq_left h2.le]
              simp only [hφdef, min_eq_left hlo.le, min_self]
              nlinarith
      · refine ⟨id, chooser_id, lt_of_le_of_lt hm (Finset.sum_lt_sum (fun j hj =>
          mul_le_mul_of_nonneg_left (min_le_left _ _) (hw0 j hj)) ⟨i, hi', mul_lt_mul_of_pos_left ?_ (hw i hi')⟩)⟩
        rw [min_eq_right h2.le]; exact h2

theorem floor_of_weak (hw : ∀ i ∈ P, 0 < w i) (hy : ∀ i ∈ P, lo ≤ y i) (hW : Weak P w x y) : ∀ i ∈ P, lo ≤ x i := by
  intro i hi
  by_contra hn
  push Not at hn
  refine absurd (hW _ (chooser_min lo)) (not_le.2 (Finset.sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left ?_ (hw j hj).le)
    ⟨i, hi, mul_lt_mul_of_pos_left ?_ (hw i hi)⟩))
  · rw [min_eq_right (hy j hj)]; exact min_le_right _ _
  · rw [min_eq_right (hy i hi), min_eq_left hn.le]; exact hn

end Table

variable {W : World} {C : Contract W} {S : Finset W.Being} {u v : C.State → W.Being → ℝ} {l l' : C.Law} {lo hi : ℝ}

theorem ends_prefersP_iff (ho : ∀ s b, b ∉ S → u s b = v s b) (h : lo < hi) (hv : ∀ s, ∀ b ∈ S, v s b = lo ∨ v s b = hi) :
    PrefersP C u v ↔ (∀ s, ∀ b ∈ S, lo ≤ u s b) ∧ ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * v i.1 i.2 ≤
      ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * min (u i.1 i.2) hi := by
  have hy : ∀ i ∈ C.states ×ˢ S, v i.1 i.2 = lo ∨ v i.1 i.2 = hi := fun i hi' => hv i.1 i.2 (Finset.mem_product.1 hi').2
  rw [prefersP_iff (onLots S ho)]
  constructor
  · intro hW
    have hfl := floor_of_weak (lo := lo) (fun i _ => C.weight_pos i.1 i.2)
      (fun i hi' => (hy i hi').elim (fun e => e.ge) fun e => h.le.trans e.ge) hW
    exact ⟨fun s b hb => hfl (s, b) (Finset.mem_product.2 ⟨C.mem_states s, hb⟩), (ends_weak_iff wt_nonneg h hy hfl).1 hW⟩
  · rintro ⟨hu, hm⟩
    exact (ends_weak_iff wt_nonneg h hy fun i hi' => hu i.1 i.2 (Finset.mem_product.1 hi').2).2 hm

theorem ends_superiorP_iff (ho : ∀ s b, b ∉ S → u s b = v s b) (h : lo < hi) (hv : ∀ s, ∀ b ∈ S, v s b = lo ∨ v s b = hi)
    (hu : ∀ s, ∀ b ∈ S, lo ≤ u s b) :
    SuperiorP C u v ↔ ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * v i.1 i.2 ≤
        ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * min (u i.1 i.2) hi ∧
      (∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * v i.1 i.2 <
        ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * min (u i.1 i.2) hi ∨ ∃ s, ∃ b ∈ S, u s b ≠ lo ∧ u s b ≠ hi) := by
  rw [superiorP_iff (onLots S ho), ends_sup_iff (fun i _ => C.weight_pos i.1 i.2) h
    (fun i hi' => hv i.1 i.2 (Finset.mem_product.1 hi').2) fun i hi' => hu i.1 i.2 (Finset.mem_product.1 hi').2]
  refine and_congr_right fun _ => or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, hi', h1⟩
    exact ⟨i.1, i.2, (Finset.mem_product.1 hi').2, h1⟩
  · rintro ⟨s, b, hb, h1⟩
    exact ⟨(s, b), Finset.mem_product.2 ⟨C.mem_states s, hb⟩, h1⟩

theorem each_prefersP (h : ∀ b, Weak C.states C.prob (u · b) (v · b)) : PrefersP C u v := by
  refine Eventually.of_forall fun T φ hφ => ?_
  unfold Contract.valueP
  rw [Finset.sum_comm, Finset.sum_comm (s := C.states) (f := fun s b => C.prob s * C.chance b * φ (u s b))]
  refine Finset.sum_le_sum fun b _ => ?_
  have := mul_le_mul_of_nonneg_left (h b φ hφ) (C.chance_pos b).le
  simp only [Finset.mul_sum] at this
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun s _ => by ring)) (this.trans (le_of_eq
    (Finset.sum_congr rfl fun s _ => by ring)))

theorem each_superiorP (h : ∀ b, Weak C.states C.prob (u · b) (v · b)) {b₀ : W.Being}
    (h₀ : Sup C.states C.prob (u · b₀) (v · b₀)) : SuperiorP C u v := by
  refine ⟨each_prefersP h, ?_⟩
  obtain ⟨-, φ, hφ, hlt⟩ := h₀
  refine ⟨φ, hφ, (eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_⟩
  unfold Contract.valueP
  rw [Finset.sum_comm, Finset.sum_comm (s := C.states) (f := fun s b => C.prob s * C.chance b * φ (u s b))]
  have key : ∀ (z : C.State → W.Being → ℝ) (b : W.Being),
      ∑ s ∈ C.states, C.prob s * C.chance b * φ (z s b) = C.chance b * ∑ s ∈ C.states, C.prob s * φ (z s b) :=
    fun z b => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  simp only [key]
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (h b φ hφ) (C.chance_pos b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hlt (C.chance_pos b₀)⟩

theorem each_ends_superiorP {lo hi : W.Being → ℝ} (hlh : ∀ b, lo b ≤ hi b) (hv : ∀ s b, v s b = lo b ∨ v s b = hi b)
    (hu : ∀ s b, lo b ≤ u s b)
    (hm : ∀ b, ∑ s ∈ C.states, C.prob s * v s b ≤ ∑ s ∈ C.states, C.prob s * min (u s b) (hi b)) :
    PrefersP C u v ∧ ((∃ b, ∑ s ∈ C.states, C.prob s * v s b < ∑ s ∈ C.states, C.prob s * min (u s b) (hi b)) →
      SuperiorP C u v) := by
  have hw : ∀ s ∈ C.states, 0 ≤ C.prob s := fun s _ => (C.prob_pos s).le
  have hW : ∀ b, Weak C.states C.prob (u · b) (v · b) := fun b => by
    rcases (hlh b).lt_or_eq with h | h
    · exact (ends_weak_iff hw h (fun s _ => hv s b) fun s _ => hu s b).2 (hm b)
    · intro φ hφ
      refine Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hφ.1 ?_) (hw s hs)
      change v s b ≤ u s b
      rcases hv s b with e | e <;> rw [e]
      · exact hu s b
      · exact h ▸ hu s b
  refine ⟨each_prefersP hW, ?_⟩
  rintro ⟨b, hb⟩
  refine each_superiorP hW ⟨hW b, _, chooser_min (hi b), lt_of_le_of_lt (le_of_eq (Finset.sum_congr rfl fun s _ => ?_)) hb⟩
  change C.prob s * min (v s b) (hi b) = C.prob s * v s b
  rcases hv s b with e | e <;> rw [e]
  · rw [min_eq_left (hlh b)]
  · rw [min_self]

theorem each_ends_superior {lo hi : W.Being → ℝ} (hlh : ∀ b, lo b ≤ hi b)
    (hv : ∀ s b, C.welfare l s b = lo b ∨ C.welfare l s b = hi b) (hu : ∀ s b, lo b ≤ C.welfare l' s b)
    (hm : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ ∑ s ∈ C.states, C.prob s * min (C.welfare l' s b) (hi b))
    (hs : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare l s b < ∑ s ∈ C.states, C.prob s * min (C.welfare l' s b) (hi b)) :
    C.Superior l' l := (each_ends_superiorP hlh hv hu hm).2 hs

theorem each_borne_superiorP
    (hb : ∀ b s s', v s b < u s b → u s' b < v s' b → v s b ≤ u s' b ∧ u s b ≤ v s' b)
    (hm : ∀ b, ∑ s ∈ C.states, C.prob s * v s b ≤ ∑ s ∈ C.states, C.prob s * u s b) :
    PrefersP C u v ∧ ((∃ b, ∑ s ∈ C.states, C.prob s * v s b < ∑ s ∈ C.states, C.prob s * u s b) → SuperiorP C u v) := by
  have hW : ∀ b, Weak C.states C.prob (u · b) (v · b) := fun b =>
    ExchangeMoves.exchange_weak (fun s _ => (C.prob_pos s).le) (fun s _ s' _ => hb b s s') (hm b)
  exact ⟨each_prefersP hW, fun ⟨b, h⟩ => each_superiorP hW ⟨hW b, id, chooser_id, h⟩⟩

theorem state_borne_superiorP [DecidableEq C.State] (ho : ∀ s b, b ∉ S → v s b ≤ u s b)
    (hb : ∀ s, ∀ b ∈ S, ∀ b' ∈ S, v s b < u s b → u s b' < v s b' → v s b ≤ u s b' ∧ u s b ≤ v s b')
    (hm : ∀ s, ∑ b ∈ S, C.chance b * v s b ≤ ∑ b ∈ S, C.chance b * u s b) :
    PrefersP C u v ∧ ((∃ s, ∑ b ∈ S, C.chance b * v s b < ∑ b ∈ S, C.chance b * u s b ∨
      ∃ b ∈ S, v s b < u s b ∧ ∀ b' ∈ S, u s b' < v s b' → v s b < u s b') → SuperiorP C u v) := by
  have hF : ∀ (z : C.State → W.Being → ℝ) (s : C.State),
      ∑ i ∈ BareExchange.posG C S with i.1 = s, BareExchange.wtP C i * z i.1 i.2 = C.prob s * ∑ b ∈ S, C.chance b * z s b :=
    fun z s => by
      rw [BareExchange.sum_state s (fun i => BareExchange.wtP C i * z i.1 i.2), Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by simp only [BareExchange.wtP]; ring
  have hx : ∀ s, ∀ i ∈ (BareExchange.posG C S).filter (·.1 = s), ∀ j ∈ (BareExchange.posG C S).filter (·.1 = s),
      v i.1 i.2 < u i.1 i.2 → u j.1 j.2 < v j.1 j.2 → v i.1 i.2 ≤ u j.1 j.2 ∧ u i.1 i.2 ≤ v j.1 j.2 := by
    rintro s ⟨s1, b1⟩ h1 ⟨s2, b2⟩ h2
    obtain ⟨g1, e1⟩ := Finset.mem_filter.1 h1
    obtain ⟨g2, e2⟩ := Finset.mem_filter.1 h2
    have m1 : b1 ∈ S := (Finset.mem_product.1 g1).2
    have m2 : b2 ∈ S := (Finset.mem_product.1 g2).2
    have e1' : s1 = s := e1
    have e2' : s2 = s := e2
    subst e1' e2'
    exact hb _ b1 m1 b2 m2
  have hle : ∀ s, ∑ i ∈ BareExchange.posG C S with i.1 = s, BareExchange.wtP C i * v i.1 i.2 ≤
      ∑ i ∈ BareExchange.posG C S with i.1 = s, BareExchange.wtP C i * u i.1 i.2 := fun s => by
    rw [hF v s, hF u s]; exact mul_le_mul_of_nonneg_left (hm s) (C.prob_pos s).le
  have hweak := fun s => ExchangeMoves.exchange_weak (fun i _ => BareExchange.wtP_nonneg (C := C) i) (hx s) (hle s)
  refine ⟨BareExchange.prefersP_of_table ho (BareExchange.weak_of_classes (fun i => i.1) hweak), ?_⟩
  rintro ⟨s, hs⟩
  refine BareExchange.superiorP_of_table ho (BareExchange.sup_of_classes (fun i => i.1) hweak ⟨s,
    ExchangeMoves.exchange_sup (fun i _ => BareExchange.wtP_nonneg i) (hx s) (hle s) ?_⟩)
  rcases hs with hs | ⟨b, hb', hlt, hlow⟩
  · left; rw [hF v s, hF u s]; exact mul_lt_mul_of_pos_left hs (C.prob_pos s)
  · refine Or.inr ⟨(s, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨C.mem_states s, hb'⟩, rfl⟩, C.weight_pos s b, hlt, ?_⟩
    rintro ⟨s2, b2⟩ h2 hl
    obtain ⟨g2, e2⟩ := Finset.mem_filter.1 h2
    have e2' : s2 = s := e2
    subst e2'
    exact hlow b2 (Finset.mem_product.1 g2).2 hl

theorem below_not_prefersP (ho : ∀ s b, b ∉ S → u s b = v s b) {t : ℝ} (hv : ∀ s, ∀ b ∈ S, t ≤ v s b)
    (hlow : ∃ s, ∃ b ∈ S, u s b < t) : ¬ PrefersP C u v := by
  rw [prefersP_iff (onLots S ho)]
  intro hW
  obtain ⟨s, b, hb, hlt⟩ := hlow
  exact not_le.2 hlt (floor_of_weak (lo := t) (fun i _ => C.weight_pos i.1 i.2)
    (fun i hi' => hv i.1 i.2 (Finset.mem_product.1 hi').2) hW (s, b) (Finset.mem_product.2 ⟨C.mem_states s, hb⟩))

theorem sum_alike (f : C.State → ℝ) : ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * f i.1 =
    (∑ b ∈ S, C.chance b) * ∑ s ∈ C.states, C.prob s * f s := by
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem chance_sum_pos (hS : S.Nonempty) : 0 < ∑ b ∈ S, C.chance b := Finset.sum_pos (fun b _ => C.chance_pos b) hS

open Classical in
theorem sum_event (E : C.State → Prop) (a c : ℝ) : ∑ s ∈ C.states, C.prob s * (if E s then a else c) =
    chanceOf C E * a + (Contract.mass C - chanceOf C E) * c := by
  have h1 : ∀ s, C.prob s * (if E s then a else c) = (if E s then C.prob s else 0) * (a - c) + C.prob s * c := fun s => by
    split_ifs <;> ring
  simp only [h1]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_filter]
  unfold chanceOf Contract.mass
  ring

variable {E E' : C.State → Prop} {m c D D' : ℝ}

open Classical in

theorem event_total {z : C.State → W.Being → ℝ} {a : ℝ} (hz : ∀ s, ∀ b ∈ S, z s b = m - if E s then a else c) :
    ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * z i.1 i.2 =
      (∑ b ∈ S, C.chance b) * (Contract.mass C * m - (chanceOf C E * a + (Contract.mass C - chanceOf C E) * c)) := by
  refine (Finset.sum_congr rfl fun i hi' => by rw [hz i.1 i.2 (Finset.mem_product.1 hi').2]).trans
    ((sum_alike (S := S) fun s => m - if E s then a else c).trans ?_)
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [sum_event, ← Finset.sum_mul]
  unfold Contract.mass
  ring

open Classical in

theorem event_prefers_iff (hS : S.Nonempty) (ho : ∀ s b, b ∉ S → u s b = v s b) (hD : 0 < D) (hc : 0 ≤ c) (hD' : 0 ≤ D')
    (hcD : c ≤ D) (hDD : D' ≤ D) (hv : ∀ s, ∀ b ∈ S, v s b = m - if E s then D else 0)
    (hu : ∀ s, ∀ b ∈ S, u s b = m - if E' s then D' else c) :
    PrefersP C u v ↔ (Contract.mass C - chanceOf C E') * c + chanceOf C E' * D' ≤ chanceOf C E * D := by
  rw [ends_prefersP_iff (lo := m - D) (hi := m) ho (by linarith) fun s b hb => by
    rw [hv s b hb]; split_ifs <;> simp]
  have e2 := event_total (z := fun s b => min (u s b) m) (S := S) (E := E') (m := m) (a := D') (c := c) fun s b hb => by
    show min (u s b) m = _
    rw [hu s b hb, min_eq_left (by split_ifs <;> linarith)]
  rw [event_total hv, e2, mul_le_mul_iff_right₀ (chance_sum_pos hS), sub_le_sub_iff_left,
    and_iff_right fun s b hb => by rw [hu s b hb]; split_ifs <;> linarith]
  constructor <;> intro h <;> linarith

open Classical in

theorem event_superior (hS : S.Nonempty) (ho : ∀ s b, b ∉ S → u s b = v s b) (hD : 0 < D) (hc : 0 ≤ c) (hD' : 0 ≤ D')
    (hcD : c ≤ D) (hDD : D' ≤ D) (hv : ∀ s, ∀ b ∈ S, v s b = m - if E s then D else 0)
    (hu : ∀ s, ∀ b ∈ S, u s b = m - if E' s then D' else c)
    (h : (Contract.mass C - chanceOf C E') * c + chanceOf C E' * D' < chanceOf C E * D) : SuperiorP C u v := by
  refine (superiorP_iff (onLots S ho)).2 ⟨(prefersP_iff (onLots S ho)).1
    ((event_prefers_iff hS ho hD hc hD' hcD hDD hv hu).2 h.le), id, chooser_id, ?_⟩
  simp only [id]
  rw [event_total hv, event_total hu]
  refine mul_lt_mul_of_pos_left ?_ (chance_sum_pos hS)
  linarith

open Classical in

theorem miss_not_preferred {κ : ℝ} (hS : S.Nonempty) (ho : ∀ s b, b ∉ S → u s b = v s b) (hD : 0 ≤ D) (hκ : 0 < κ)
    (hv : ∀ s, ∀ b ∈ S, v s b = m - if E s then D else 0)
    (hu : ∀ s, ∀ b ∈ S, u s b = m - κ - if E' s then D else 0) (hmiss : ∃ s, E' s) : ¬ PrefersP C u v := by
  obtain ⟨s, hs⟩ := hmiss
  obtain ⟨b, hb⟩ := hS
  refine below_not_prefersP ho (t := m - D) (fun s b hb => ?_) ⟨s, b, hb, ?_⟩
  · rw [hv s b hb]; split_ifs <;> linarith
  · rw [hu s b hb, ite_eq_left hs]; linarith

open Classical in

theorem absence_prefers_iff {κ : ℝ} (hS : S.Nonempty) (ho : ∀ s b, b ∉ S → u s b = v s b) (hD : 0 < D) (hκ : 0 ≤ κ) (hκD : κ ≤ D)
    (hv : ∀ s, ∀ b ∈ S, v s b = m - if E s then D else 0)
    (hu : ∀ s, ∀ b ∈ S, u s b = m - κ - if E' s then D else 0) :
    PrefersP C v u ↔ D * (chanceOf C E - chanceOf C E') ≤ κ * chanceOf C E := by
  rw [ends_prefersP_iff (lo := m - κ - D) (hi := m - κ) (fun s b hb => (ho s b hb).symm) (by linarith) fun s b hb => by
    rw [hu s b hb]; split_ifs <;> simp]
  have e1 := event_total (z := u) (S := S) (E := E') (m := m - κ) (a := D) (c := 0) hu
  have e2 := event_total (z := fun s b => min (v s b) (m - κ)) (S := S) (E := E) (m := m - κ) (a := D - κ) (c := 0)
    fun s b hb => by
      show min (v s b) (m - κ) = _
      rw [hv s b hb]
      split_ifs
      · rw [min_eq_left (by linarith)]; ring
      · rw [min_eq_right (by linarith)]; ring
  rw [e1, e2, mul_le_mul_iff_right₀ (chance_sum_pos hS), sub_le_sub_iff_left,
    and_iff_right fun s b hb => by rw [hv s b hb]; split_ifs <;> linarith]
  constructor <;> intro h <;> linarith

theorem superiorP_of_not (ho : ∀ s b, b ∉ S → u s b = v s b) (h : PrefersP C u v) (hn : ¬ PrefersP C v u) : SuperiorP C u v := by
  rw [prefersP_iff (onLots S fun s b hb => (ho s b hb).symm)] at hn
  refine (superiorP_iff (onLots S ho)).2 ⟨(prefersP_iff (onLots S ho)).1 h, ?_⟩
  unfold Weak at hn
  push Not at hn
  exact hn

open Classical in

theorem both_stand_iff {κ : ℝ} (hS : S.Nonempty) (ho : ∀ s b, b ∉ S → u s b = v s b) (hD : 0 < D) (hκ : 0 < κ) (hκD : κ ≤ D)
    (hv : ∀ s, ∀ b ∈ S, v s b = m - if E s then D else 0)
    (hu : ∀ s, ∀ b ∈ S, u s b = m - κ - if E' s then D else 0) (hmiss : ∃ s, E' s) :
    (¬ SuperiorP C u v ∧ ¬ SuperiorP C v u) ↔ κ * chanceOf C E < D * (chanceOf C E - chanceOf C E') := by
  have h1 := miss_not_preferred hS ho hD.le hκ hv hu hmiss
  rw [and_iff_right fun h => h1 h.1, ← not_le, ← absence_prefers_iff hS ho hD hκ.le hκD hv hu]
  exact not_congr ⟨fun h => h.1, fun h => superiorP_of_not (fun s b hb => (ho s b hb).symm) h h1⟩

section Numbers

open SmallTable
open Checks.TwoOffices (world)

noncomputable def runTab (l : Bool) (s : Fin 3) (_ : Fin 5) : ℝ :=
  20 - if l then (if s = 0 then 4 else 2) else (if s = 0 then 10 else 0)

theorem chance_eq {Law : Type} {tab : Law → Fin 3 → Fin 5 → ℝ} {E : Fin 3 → Prop} (a : Fin 3 → ℝ)
    (h : ∀ s, (E s ∧ a s = 1) ∨ (¬ E s ∧ a s = 0)) : chanceOf (mk tab) E = a 0 + a 1 + a 2 := by
  classical
  unfold chanceOf
  rw [Finset.sum_filter]
  refine (Fin.sum_univ_three _).trans ?_
  have e : ∀ s : Fin 3, (if E s then (1 : ℝ) else 0) = a s := fun s => by
    rcases h s with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (e 0) (e 1)) (e 2)

theorem mass_three {Law : Type} {tab : Law → Fin 3 → Fin 5 → ℝ} : Contract.mass (mk tab) = 3 := by
  show ∑ _s : Fin 3, (1 : ℝ) = 3
  simp

example : (mk runTab).Superior true false := by
  classical
  refine event_superior (C := mk runTab) (S := (Finset.univ : Finset (Fin 5))) (E := fun s => s = (0 : Fin 3))
    (E' := fun s => s = (0 : Fin 3)) (m := 20) (c := 2) (D := 10) (D' := 4) ⟨(0 : Fin 5), Finset.mem_univ _⟩
    (fun s b hb => absurd (Finset.mem_univ _) hb) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun s b _ => ?_) (fun s b _ => ?_) ?_
  · show runTab false s b = _
    unfold runTab; simp
  · show runTab true s b = _
    unfold runTab; simp
  · have h : chanceOf (mk runTab) (fun s => s = (0 : Fin 3)) = 1 := by
      rw [chance_eq (fun s : Fin 3 => if s = 0 then 1 else 0) fun s => by by_cases h : s = 0 <;> simp [h]]
      simp
    rw [h, mass_three]; norm_num

noncomputable def ownTab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then 28 else if s = 0 then 21 else 30)
  else if b = 1 then (if l then 11 / 2 else if s = 0 then 3 else 6) else 10

example : (mk ownTab).Superior true false := by
  have e : ∀ f : Fin 3 → ℝ, ∑ s ∈ (mk ownTab).states, (mk ownTab).prob s * f s = f 0 + f 1 + f 2 := fun f => by
    show ∑ s : Fin 3, (1 : ℝ) * f s = _
    simp only [one_mul, Fin.sum_univ_three]
  refine each_ends_superior (C := mk ownTab) (lo := fun b : Fin 5 => if b = 0 then 21 else if b = 1 then 3 else 10)
    (hi := fun b : Fin 5 => if b = 0 then 30 else if b = 1 then 6 else 10) (fun b => ?_) (fun s b => ?_) (fun s b => ?_)
    (fun b => ?_) ⟨(0 : Fin 5), ?_⟩
  · split_ifs <;> norm_num
  · show ownTab false s b = _ ∨ ownTab false s b = _
    unfold ownTab
    by_cases h0 : b = 0 <;> by_cases h1 : b = 1 <;> by_cases h2 : s = 0 <;> simp [h0, h1, h2]
  · show _ ≤ ownTab true s b
    unfold ownTab
    split_ifs <;> norm_num
  · refine le_trans (le_of_eq (e fun s => ownTab false s b)) (le_trans ?_ (le_of_eq (e fun s => min (ownTab true s b)
      (if b = 0 then 30 else if b = 1 then 6 else 10)).symm))
    unfold ownTab
    by_cases h0 : b = 0 <;> by_cases h1 : b = 1 <;> simp [h0, h1] <;> norm_num
  · refine lt_of_le_of_lt (le_of_eq (e fun s => ownTab false s 0)) (lt_of_lt_of_le ?_ (le_of_eq (e fun s =>
      min (ownTab true s 0) (if (0 : Fin 5) = 0 then 30 else if (0 : Fin 5) = 1 then 6 else 10)).symm))
    unfold ownTab
    norm_num

noncomputable def watchTab (l : Bool) (s : Fin 3) (_ : Fin 5) : ℝ :=
  if l then 20 - 3 - (if s = 1 then 10 else 0) else 20 - if s = 2 then 0 else 10

example : ¬ (mk watchTab).Superior true false ∧ ¬ (mk watchTab).Superior false true := by
  classical
  refine (both_stand_iff (C := mk watchTab) (S := (Finset.univ : Finset (Fin 5))) (E := fun s => ¬ s = (2 : Fin 3))
    (E' := fun s => s = (1 : Fin 3)) (m := 20) (κ := 3) (D := 10) ⟨(0 : Fin 5), Finset.mem_univ _⟩
    (fun s b hb => absurd (Finset.mem_univ _) hb) (by norm_num) (by norm_num) (by norm_num) (fun s b _ => ?_)
    (fun s b _ => ?_) ⟨(1 : Fin 3), rfl⟩).2 ?_
  · show watchTab false s b = _
    unfold watchTab
    by_cases h : s = 2 <;> simp [h]
  · show watchTab true s b = _
    unfold watchTab; simp
  · have h : chanceOf (mk watchTab) (fun s => ¬ s = (2 : Fin 3)) = 2 := by
      rw [chance_eq (fun s : Fin 3 => if s = 2 then 0 else 1) fun s => by by_cases h : s = 2 <;> simp [h]]
      norm_num
    have h' : chanceOf (mk watchTab) (fun s => s = (1 : Fin 3)) = 1 := by
      rw [chance_eq (fun s : Fin 3 => if s = 1 then 1 else 0) fun s => by by_cases h : s = 1 <;> simp [h]]
      simp
    rw [h, h']; norm_num

end Numbers

end Lex.BareEnds
