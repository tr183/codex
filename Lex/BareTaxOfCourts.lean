import Lex.BareTaxByClass
import Lex.BareCaseFacts

namespace Lex.BareTaxOfCourts

open Finset Contract Filter FiniteLots BareAnyTwo BareReform BareVerdicts BareTaxByClass

variable {W : World} {C : Contract W} {S : Finset W.Being} {l l' : C.Law}

section Within

variable {K : Type*} [DecidableEq K] {κ : W.Being → K} {h d : K → ℝ} {wr wr' : W.Being → C.State → Prop} {c : C.State → W.Being → ℝ}

open Classical in

noncomputable def averted (C : Contract W) (S : Finset W.Being) (κ : W.Being → K) (d : K → ℝ) (wr wr' : W.Being → C.State → Prop) (n : K) : ℝ :=
  d n * ∑ x ∈ S with κ x = n, C.chance x * (pr C (wr x) - pr C (wr' x))

noncomputable def levied (C : Contract W) (S : Finset W.Being) (κ : W.Being → K) (c : C.State → W.Being → ℝ) (n : K) : ℝ :=
  ∑ i ∈ C.states ×ˢ S with κ i.2 = n, C.prob i.1 * C.chance i.2 * c i.1 i.2

structure Laid (C : Contract W) (S : Finset W.Being) (l l' : C.Law) (κ : W.Being → K) (h d : K → ℝ) (wr wr' : W.Being → C.State → Prop)
    (c : C.State → W.Being → ℝ) : Prop where
  loss_nonneg : ∀ n, 0 ≤ d n
  without : ∀ s, ∀ x ∈ S, (wr x s → C.welfare l s x = h (κ x) - d (κ x)) ∧ (¬ wr x s → C.welfare l s x = h (κ x))
  with_it : ∀ s, ∀ x ∈ S, (wr' x s → C.welfare l' s x = h (κ x) - d (κ x)) ∧ (¬ wr' x s → C.welfare l' s x = h (κ x) - c s x)
  tax_nonneg : ∀ s, ∀ x ∈ S, 0 ≤ c s x
  exempt : ∀ s, ∀ x ∈ S, wr' x s → c s x = 0
  below_loss : ∀ s, ∀ x ∈ S, c s x ≤ d (κ x)
  outside : ∀ s x, x ∉ S → C.welfare l s x ≤ C.welfare l' s x

open Classical in

noncomputable def decided (C : Contract W) (κ : W.Being → K) (h d : K → ℝ) (wr' : W.Being → C.State → Prop) (s : C.State) (x : W.Being) : ℝ :=
  h (κ x) - if wr' x s then d (κ x) else 0

namespace Laid

variable (H : Laid C S l l' κ h d wr wr' c)
include H

omit [DecidableEq K] in
open Classical in
theorem eq_l {s : C.State} {x : W.Being} (hx : x ∈ S) : C.welfare l s x = h (κ x) - if wr x s then d (κ x) else 0 := by
  split_ifs with hw
  · exact (H.without s x hx).1 hw
  · rw [(H.without s x hx).2 hw, sub_zero]

omit [DecidableEq K] in
theorem eq_l' {s : C.State} {x : W.Being} (hx : x ∈ S) : C.welfare l' s x = decided C κ h d wr' s x - c s x := by
  unfold decided
  split_ifs with hw
  · rw [(H.with_it s x hx).1 hw, H.exempt s x hx hw, sub_zero]
  · rw [(H.with_it s x hx).2 hw, sub_zero]

omit [DecidableEq K] in
theorem own_eq {x : W.Being} (hx : x ∈ S) :
    own C (decided C κ h d wr') (C.welfare l) x = d (κ x) * (pr C (wr x) - pr C (wr' x)) := by
  unfold own pr
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [H.eq_l hx]; unfold decided; split_ifs <;> ring

omit [DecidableEq K] in
theorem at_full {s : C.State} {x : W.Being} (hx : x ∈ S) (hc : 0 < c s x) : decided C κ h d wr' s x = h (κ x) := by
  unfold decided
  rw [ite_eq_right fun hw => hc.ne' (H.exempt s x hx hw), sub_zero]

omit [DecidableEq K] in
theorem within : Within C S (fun n => h n - d n) h κ (fun _ => κ) (fun _ => κ) (C.welfare l) (decided C κ h d wr') (decided C κ h d wr')
    (C.welfare l') := by
  refine ⟨fun x hx => Or.inr ⟨h (κ x) - d (κ x), h (κ x), by linarith [H.loss_nonneg (κ x)], fun s => ⟨?_, ?_⟩, ?_⟩,
    fun s x _ => ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩, fun s x hx => ⟨by rw [H.eq_l' hx]; linarith [H.tax_nonneg s x hx], fun hlt => ?_⟩⟩
  · rw [H.eq_l hx]; split_ifs <;> simp
  · unfold decided; split_ifs <;> simp
  · rcases le_total 0 (own C (decided C κ h d wr') (C.welfare l) x) with h0 | h0
    · exact Or.inl ⟨le_rfl, le_rfl, h0⟩
    · exact Or.inr ⟨le_rfl, le_rfl, h0⟩
  · have hc : 0 < c s x := by rw [H.eq_l' hx] at hlt; linarith
    rw [H.eq_l' hx, H.at_full hx hc]
    exact ⟨by linarith [H.below_loss s x hx], le_rfl⟩

theorem spared_eq (n : K) : spared C S κ (fun _ => κ) (C.welfare l) (decided C κ h d wr') (decided C κ h d wr') n = averted C S κ d wr wr' n := by
  unfold spared averted
  rw [Finset.sum_eq_zero (s := (C.states ×ˢ S).filter _) fun i _ => by simp, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [H.own_eq (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2]; ring

theorem paid_eq (n : K) : paid C S (fun _ => κ) (decided C κ h d wr') (C.welfare l') n = levied C S κ c n := by
  unfold paid levied
  exact Finset.sum_congr rfl fun i hi => by rw [H.eq_l' (Finset.mem_product.1 (Finset.mem_filter.1 hi).1).2]; ring

theorem levied_nonneg (n : K) : 0 ≤ levied C S κ c n :=
  Finset.sum_nonneg fun i hi => mul_nonneg (C.weight_pos i.1 i.2).le (H.tax_nonneg _ _ (Finset.mem_product.1 (Finset.mem_filter.1 hi).1).2)

theorem levied_pos {s : C.State} {x : W.Being} (hx : x ∈ S) (hc : 0 < c s x) : 0 < levied C S κ c (κ x) :=
  Finset.sum_pos' (fun i hi => mul_nonneg (C.weight_pos i.1 i.2).le (H.tax_nonneg _ _ (Finset.mem_product.1 (Finset.mem_filter.1 hi).1).2))
    ⟨(s, x), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨C.mem_states s, hx⟩, rfl⟩, mul_pos (C.weight_pos s x) hc⟩

open Classical in

theorem gains (hnn : ∀ n, 0 ≤ averted C S κ d wr wr' n) (hs : ∃ n, 0 < averted C S κ d wr wr' n)
    (hlow : ∀ s, ∀ x ∈ S, 0 < c s x → ∃ n, 0 < averted C S κ d wr wr' n ∧ h n - d n < C.welfare l' s x) :
    Gains C S (C.welfare l) (decided C κ h d wr') (C.welfare l') := by
  obtain ⟨n₁, hn₁⟩ := hs
  have hmem : ∀ n, 0 < averted C S κ d wr wr' n → n ∈ S.image κ := fun n hn => by
    by_contra hno
    have : S.filter (fun x => κ x = n) = ∅ := Finset.filter_eq_empty_iff.2 fun x hx e => hno (Finset.mem_image.2 ⟨x, hx, e⟩)
    unfold averted at hn
    rw [this] at hn; simp at hn
  obtain ⟨n₀, hn₀, hmin⟩ := ((S.image κ).filter fun n => 0 < averted C S κ d wr wr' n).exists_min_image (fun n => h n - d n)
    ⟨n₁, Finset.mem_filter.2 ⟨hmem n₁ hn₁, hn₁⟩⟩
  have hpos₀ := (Finset.mem_filter.1 hn₀).2
  have hlow' : ∀ s, ∀ x ∈ S, 0 < c s x → h n₀ - d n₀ < C.welfare l' s x := fun s x hx hc => by
    obtain ⟨n, hn, h1⟩ := hlow s x hx hc
    exact (hmin n (Finset.mem_filter.2 ⟨hmem n hn, hn⟩)).trans_lt h1
  obtain ⟨m, hm0, hm⟩ : ∃ m, h n₀ - d n₀ < m ∧ ∀ s, ∀ x ∈ S, 0 < c s x → m ≤ C.welfare l' s x := by
    let E := (C.states ×ˢ S).filter fun i => 0 < c i.1 i.2
    rcases E.eq_empty_or_nonempty with hE | hE
    · refine ⟨h n₀ - d n₀ + 1, by linarith, fun s x hx hc => ?_⟩
      exact absurd (hE ▸ Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨C.mem_states s, hx⟩, hc⟩ : (s, x) ∈ (∅ : Finset _)) (Finset.notMem_empty _)
    · obtain ⟨i, hi, him⟩ := E.exists_min_image (fun i => C.welfare l' i.1 i.2) hE
      have hi' := Finset.mem_filter.1 hi
      exact ⟨C.welfare l' i.1 i.2, hlow' i.1 i.2 (Finset.mem_product.1 hi'.1).2 hi'.2,
        fun s x hx hc => him (s, x) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨C.mem_states s, hx⟩, hc⟩)⟩
  refine Or.inr ⟨m, fun s x hx hlt => hm s x hx (by rw [H.eq_l' hx] at hlt; linarith), ?_⟩
  have e : ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * (min (decided C κ h d wr' i.1 i.2) m - min (C.welfare l i.1 i.2) m) =
      ∑ n ∈ S.image κ, (min (h n) m - min (h n - d n) m) * ∑ x ∈ S with κ x = n, C.chance x * (pr C (wr x) - pr C (wr' x)) := by
    rw [← fiber (P := S) (b := κ) (fun x hx => Finset.mem_image_of_mem κ hx) (fun n => min (h n) m - min (h n - d n) m)
      fun x => C.chance x * (pr C (wr x) - pr C (wr' x)), Finset.sum_product_right]
    refine Finset.sum_congr rfl fun x hx => ?_
    unfold pr
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [H.eq_l hx]; unfold decided; split_ifs <;> simp <;> ring
  rw [e]
  have hd := H.loss_nonneg
  refine Finset.sum_pos' (fun n _ => ?_) ⟨n₀, (Finset.mem_filter.1 hn₀).1, ?_⟩
  · rcases (hd n).eq_or_lt with h0 | h0
    · rw [← h0, sub_zero, sub_self, zero_mul]
    · have := hnn n; unfold averted at this
      exact mul_nonneg (sub_nonneg.2 (min_le_min_right m (by linarith))) (nonneg_of_mul_nonneg_right this h0)
  · unfold averted at hpos₀
    have hd0 : 0 < d n₀ := by
      rcases (hd n₀).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul] at hpos₀; exact absurd hpos₀ (lt_irrefl _)
      · exact h0
    refine mul_pos (sub_pos.2 ?_) ((mul_pos_iff_of_pos_left hd0).1 hpos₀)
    rw [min_eq_left hm0.le]; exact lt_min (by linarith) hm0

end Laid

theorem levy_within_class (H : Laid C S l l' κ h d wr wr' c) (hcd : ∀ s, ∀ x ∈ S, 0 < c s x → c s x < d (κ x)) (hcls : ∀ n, levied C S κ c n ≤ averted C S κ d wr wr' n)
    (hs : ∃ n, 0 < averted C S κ d wr wr' n) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  superior_of_each_class H.outside H.within (fun n => by rw [H.spared_eq, H.paid_eq]; exact hcls n)
    (H.gains (fun n => (H.levied_nonneg n).trans (hcls n)) hs fun s x hx hc => ⟨κ x, (H.levied_pos hx hc).trans_le (hcls (κ x)), by
      rw [H.eq_l' hx, H.at_full hx hc]; linarith [hcd s x hx hc]⟩)

theorem fallback_superior (H : Laid C S l l' κ h d wr wr' c) (hcd : ∀ s, ∀ x ∈ S, 0 < c s x → c s x < d (κ x)) {used : K → ℝ} (hused : ∀ n, levied C S κ c n ≤ used n)
    (hworth : ∀ n, used n ≤ averted C S κ d wr wr' n) (hs : ∃ n, 0 < averted C S κ d wr wr' n) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  levy_within_class H hcd (fun n => (hused n).trans (hworth n)) hs

noncomputable def paying (C : Contract W) (S : Finset W.Being) (κ : W.Being → K) (ex : W.Being → C.State → Prop) (n : K) : ℝ :=
  ∑ x ∈ S with κ x = n, C.chance x * pr C fun s => ¬ ex x s

open Classical in

noncomputable def evenLevy (C : Contract W) (S : Finset W.Being) (κ : W.Being → K) (d : K → ℝ) (wr wr' ex : W.Being → C.State → Prop) (θ : ℝ)
    (s : C.State) (x : W.Being) : ℝ :=
  if ex x s then 0 else θ * (averted C S κ d wr wr' (κ x) / paying C S κ ex (κ x))

theorem paying_nonneg (ex : W.Being → C.State → Prop) (n : K) : 0 ≤ paying C S κ ex n :=
  Finset.sum_nonneg fun x _ => mul_nonneg (C.chance_pos x).le (pr_nonneg _)

theorem fits (hd : ∀ n, 0 ≤ d n) (n : K) : averted C S κ d wr wr' n ≤ d n * paying C S κ wr' n := by
  unfold averted paying
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos x).le) (hd n)
  unfold pr
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have := (C.prob_pos s).le
  by_cases h1 : wr x s <;> by_cases h2 : wr' x s <;> simp [h1, h2, this]

theorem evenLevy_spec (hnn : ∀ n, 0 ≤ averted C S κ d wr wr' n) {ex : W.Being → C.State → Prop}
    (hfit : ∀ n, averted C S κ d wr wr' n ≤ d n * paying C S κ ex n) {θ : ℝ} (h0 : 0 ≤ θ) :
    (∀ s x, 0 ≤ evenLevy C S κ d wr wr' ex θ s x) ∧ (∀ s x, ex x s → evenLevy C S κ d wr wr' ex θ s x = 0) ∧
      (θ < 1 → ∀ s x, 0 < evenLevy C S κ d wr wr' ex θ s x → evenLevy C S κ d wr wr' ex θ s x < d (κ x)) ∧
        ∀ n, levied C S κ (evenLevy C S κ d wr wr' ex θ) n = θ * averted C S κ d wr wr' n := by
  have hq : ∀ n, 0 ≤ θ * (averted C S κ d wr wr' n / paying C S κ ex n) := fun n =>
    mul_nonneg h0 (div_nonneg (hnn n) (paying_nonneg ex n))
  refine ⟨fun s x => ?_, fun s x hx => ite_eq_left hx, fun h1 s x hx => ?_, fun n => ?_⟩
  · unfold evenLevy; split_ifs
    · exact le_rfl
    · exact hq _
  · unfold evenLevy at hx ⊢
    split_ifs at hx ⊢ with he
    · exact absurd hx (lt_irrefl _)
    · have hpos : 0 < averted C S κ d wr wr' (κ x) / paying C S κ ex (κ x) := by
        by_contra hno
        exact absurd hx (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos h0 (not_lt.1 hno)))
      have hp : 0 < paying C S κ ex (κ x) := by
        rcases (paying_nonneg (C := C) (S := S) (κ := κ) ex (κ x)).eq_or_lt with e | e
        · rw [← e, div_zero] at hpos; exact absurd hpos (lt_irrefl _)
        · exact e
      calc θ * (averted C S κ d wr wr' (κ x) / paying C S κ ex (κ x))
          < 1 * (averted C S κ d wr wr' (κ x) / paying C S κ ex (κ x)) := mul_lt_mul_of_pos_right h1 hpos
        _ ≤ d (κ x) := by rw [one_mul, div_le_iff₀ hp]; exact hfit (κ x)
  · have e : levied C S κ (evenLevy C S κ d wr wr' ex θ) n =
        θ * (averted C S κ d wr wr' n / paying C S κ ex n) * paying C S κ ex n := by
      unfold levied
      have : ∀ i ∈ (C.states ×ˢ S).filter (fun i => κ i.2 = n), C.prob i.1 * C.chance i.2 * evenLevy C S κ d wr wr' ex θ i.1 i.2 =
          θ * (averted C S κ d wr wr' n / paying C S κ ex n) * (C.chance i.2 * (C.prob i.1 * open Classical in if ¬ ex i.2 i.1 then 1 else 0)) := by
        intro i hi
        have hk := (Finset.mem_filter.1 hi).2
        unfold evenLevy
        rw [hk]
        by_cases he : ex i.2 i.1
        · simp [he]
        · simp [he]; ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
      congr 1
      unfold paying pr
      rw [Finset.sum_filter, Finset.sum_product_right, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only
      split_ifs with hk
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by congr
      · exact Finset.sum_const_zero
    rw [e]
    rcases (paying_nonneg (C := C) (S := S) (κ := κ) ex n).eq_or_lt with h2 | h2
    · have : averted C S κ d wr wr' n = 0 := le_antisymm (by have := hfit n; rwa [← h2, mul_zero] at this) (hnn n)
      rw [this, ← h2]; simp
    · rw [mul_assoc, div_mul_cancel₀ _ h2.ne']

theorem laid_even {ex : W.Being → C.State → Prop} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hd : ∀ n, 0 ≤ d n)
    (hl : ∀ s, ∀ x ∈ S, (wr x s → C.welfare l s x = h (κ x) - d (κ x)) ∧ (¬ wr x s → C.welfare l s x = h (κ x)))
    (hl' : ∀ s, ∀ x ∈ S, (wr' x s → C.welfare l' s x = h (κ x) - d (κ x)) ∧
      (¬ wr' x s → C.welfare l' s x = h (κ x) - evenLevy C S κ d wr wr' ex θ s x))
    (hex : ∀ x s, wr' x s → ex x s) (ho : ∀ s x, x ∉ S → C.welfare l s x ≤ C.welfare l' s x)
    (hnn : ∀ n, 0 ≤ averted C S κ d wr wr' n) (hfit : ∀ n, averted C S κ d wr wr' n ≤ d n * paying C S κ ex n) :
    Laid C S l l' κ h d wr wr' (evenLevy C S κ d wr wr' ex θ) := by
  obtain ⟨g1, g2, -, -⟩ := evenLevy_spec hnn hfit h0
  refine ⟨hd, hl, hl', fun s x _ => g1 s x, fun s x _ hw => g2 s x (hex x s hw), fun s x _ => ?_, ho⟩
  unfold evenLevy
  split_ifs
  · exact hd _
  · rcases (paying_nonneg (C := C) (S := S) (κ := κ) ex (κ x)).eq_or_lt with e | e
    · rw [← e, div_zero, mul_zero]; exact hd _
    · have h2 : averted C S κ d wr wr' (κ x) / paying C S κ ex (κ x) ≤ d (κ x) := by rw [div_le_iff₀ e]; exact hfit (κ x)
      have h3 : 0 ≤ averted C S κ d wr wr' (κ x) / paying C S κ ex (κ x) := div_nonneg (hnn _) e.le
      exact (mul_le_of_le_one_left h3 h1).trans h2

theorem worth_is_enough {ex : W.Being → C.State → Prop} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (hd : ∀ n, 0 ≤ d n)
    (hl : ∀ s, ∀ x ∈ S, (wr x s → C.welfare l s x = h (κ x) - d (κ x)) ∧ (¬ wr x s → C.welfare l s x = h (κ x)))
    (hl' : ∀ s, ∀ x ∈ S, (wr' x s → C.welfare l' s x = h (κ x) - d (κ x)) ∧
      (¬ wr' x s → C.welfare l' s x = h (κ x) - evenLevy C S κ d wr wr' ex θ s x))
    (hex : ∀ x s, wr' x s → ex x s) (ho : ∀ s x, x ∉ S → C.welfare l s x ≤ C.welfare l' s x)
    (hnn : ∀ n, 0 ≤ averted C S κ d wr wr' n) (hfit : ∀ n, averted C S κ d wr wr' n ≤ d n * paying C S κ ex n)
    (hs : ∃ n, 0 < averted C S κ d wr wr' n) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨-, -, g3, g4⟩ := evenLevy_spec hnn hfit h0
  exact levy_within_class (laid_even h0 h1.le hd hl hl' hex ho hnn hfit) (fun s x _ => g3 h1 s x)
    (fun n => by rw [g4 n]; linarith [mul_le_mul_of_nonneg_right h1.le (hnn n)]) hs

theorem worth_iff {ex : W.Being → C.State → Prop} {θ : ℝ} (h0 : 0 ≤ θ) (hd : ∀ n, 0 ≤ d n)
    (hl : ∀ s, ∀ x ∈ S, (wr x s → C.welfare l s x = h (κ x) - d (κ x)) ∧ (¬ wr x s → C.welfare l s x = h (κ x)))
    (hl' : ∀ s, ∀ x ∈ S, (wr' x s → C.welfare l' s x = h (κ x) - d (κ x)) ∧
      (¬ wr' x s → C.welfare l' s x = h (κ x) - evenLevy C S κ d wr wr' ex θ s x))
    (hex : ∀ x s, wr' x s → ex x s) (ho : ∀ s x, x ∉ S → C.welfare l' s x = C.welfare l s x)
    (hnn : ∀ n, 0 ≤ averted C S κ d wr wr' n) (hfit : ∀ n, averted C S κ d wr wr' n ≤ d n * paying C S κ ex n)
    (hs : ∃ n, 0 < averted C S κ d wr wr' n) : C.Prefers l' l ↔ θ ≤ 1 := by
  classical
  obtain ⟨-, g2, -, g4⟩ := evenLevy_spec hnn hfit h0
  constructor
  · intro hp

    have hn := net_nonneg_of_prefersP (S := S) ho hp
    have e : net C S (C.welfare l') (C.welfare l) =
        ∑ n ∈ S.image κ, averted C S κ d wr wr' n - ∑ n ∈ S.image κ, levied C S κ (evenLevy C S κ d wr wr' ex θ) n := by
      have e1 : ∑ n ∈ S.image κ, averted C S κ d wr wr' n = ∑ x ∈ S, d (κ x) * (C.chance x * (pr C (wr x) - pr C (wr' x))) :=
        (fiber (P := S) (b := κ) (fun x hx => Finset.mem_image_of_mem κ hx) d _).symm
      have e2 : ∑ n ∈ S.image κ, levied C S κ (evenLevy C S κ d wr wr' ex θ) n =
          ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * evenLevy C S κ d wr wr' ex θ i.1 i.2 :=
        Finset.sum_fiberwise_of_maps_to (g := fun i : C.State × W.Being => κ i.2)
          (fun i hi => Finset.mem_image_of_mem κ (Finset.mem_product.1 hi).2) _
      rw [e1, e2, Finset.sum_product_right, net_eq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      unfold own pr
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only
      have h2 : C.welfare l' s x = (h (κ x) - if wr' x s then d (κ x) else 0) - evenLevy C S κ d wr wr' ex θ s x := by
        split_ifs with hw
        · rw [(hl' s x hx).1 hw, g2 s x (hex x s hw), sub_zero]
        · rw [(hl' s x hx).2 hw, sub_zero]
      have h3 : C.welfare l s x = h (κ x) - if wr x s then d (κ x) else 0 := by
        split_ifs with hw
        · exact (hl s x hx).1 hw
        · rw [(hl s x hx).2 hw, sub_zero]
      rw [h2, h3]; split_ifs <;> ring
    have hG : 0 < ∑ n ∈ S.image κ, averted C S κ d wr wr' n := by
      obtain ⟨n, hn'⟩ := hs
      refine Finset.sum_pos' (fun m _ => hnn m) ⟨n, ?_, hn'⟩
      by_contra hno
      have : S.filter (fun x => κ x = n) = ∅ := Finset.filter_eq_empty_iff.2 fun x hx e => hno (Finset.mem_image.2 ⟨x, hx, e⟩)
      unfold averted at hn'
      rw [this] at hn'; simp at hn'
    rw [e, Finset.sum_congr rfl fun n _ => g4 n, ← Finset.mul_sum] at hn
    by_contra hc
    push Not at hc
    linarith [mul_lt_mul_of_pos_right hc hG]
  · intro h1
    have H := laid_even h0 h1 hd hl hl' hex (fun s x hx => (ho s x hx).ge) hnn hfit
    exact prefersP_of_each_class H.outside H.within fun n => by
      rw [H.spared_eq, H.paid_eq, g4 n]; linarith [mul_le_mul_of_nonneg_right h1 (hnn n)]

end Within

theorem levy_from_above {κ : W.Being → ℕ} {h d : ℕ → ℝ} {wr wr' : W.Being → C.State → Prop} {c : C.State → W.Being → ℝ}
    (H : Laid C S l l' κ h d wr wr' c) (hcd : ∀ s, ∀ x ∈ S, 0 < c s x → c s x < d (κ x)) (hh : Monotone h) (hlo : Monotone fun n => h n - d n)
    (hc : ∀ n, ∑ m ∈ range (n + 1), levied C S κ c m ≤ ∑ m ∈ range (n + 1), averted C S κ d wr wr' m)
    (hnn : ∀ n, 0 ≤ averted C S κ d wr wr' n) (hs : ∃ n, 0 < averted C S κ d wr wr' n) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  refine superior_of_classes hlo hh (fun n => by linarith [H.loss_nonneg n]) H.outside H.within
    (fun n => by simp only [H.spared_eq, H.paid_eq]; exact hc n) (H.gains hnn hs fun s x hx hcp => ?_)
  have h1 : 0 < ∑ m ∈ range (κ x + 1), averted C S κ d wr wr' m := lt_of_lt_of_le
    (Finset.sum_pos' (fun m _ => H.levied_nonneg m) ⟨κ x, Finset.self_mem_range_succ _, H.levied_pos hx hcp⟩) (hc (κ x))
  obtain ⟨n, hn, hn'⟩ : ∃ n ∈ range (κ x + 1), 0 < averted C S κ d wr wr' n := by
    by_contra hno
    push Not at hno
    exact absurd h1 (not_lt.2 (Finset.sum_nonpos hno))
  refine ⟨n, hn', ?_⟩
  have h2 := hlo (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have h3 := hcd s x hx hcp
  rw [H.eq_l' hx, H.at_full hx hcp]
  dsimp only at h2
  linarith

theorem reform_case (R : Courts.Reform C l l') (hp : R.Progressive) (hlow : R.Lowers) (hlt : R.burden < R.gain) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  classical
  have hS : ∀ {x}, x ∈ R.parties.disjUnion R.payers R.disjoint ↔ x ∈ R.parties ∨ x ∈ R.payers := fun {x} => Finset.mem_disjUnion
  let a : C.State → W.Being → ℝ := fun s x => if x ∈ R.payers then C.welfare l s x else C.welfare l' s x
  have aP : ∀ s, ∀ x ∈ R.parties, a s x = C.welfare l' s x := fun s x hx => ite_eq_right (Finset.disjoint_left.1 R.disjoint hx)
  have aQ : ∀ s, ∀ x ∈ R.payers, a s x = C.welfare l s x := fun s x hx => ite_eq_left hx
  have m : ∀ (E : C.State → W.Being → Prop) x, Courts.mass C E x = ∑ s ∈ C.states, C.prob s * if E s x then (1 : ℝ) else 0 := fun E x => by
    unfold Courts.mass; exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  have ownP : ∀ x ∈ R.parties, own C a (C.welfare l) x = R.L x * (Courts.mass C R.wrong x - Courts.mass C R.wrong' x) := fun x hx => by
    rw [m, m, ← Finset.sum_sub_distrib, Finset.mul_sum]
    unfold own
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [aP s x hx, R.party_l s x hx, R.party_l' s x hx]; split_ifs <;> ring
  have hW : Within C (R.parties.disjUnion R.payers R.disjoint) (fun _ : Unit => R.t) (fun _ => R.t) (fun _ => ()) (fun _ _ => ()) (fun _ _ => ())
      (C.welfare l) a a (C.welfare l') := by
    refine ⟨fun x hx => ?_, fun s x _ => ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩, fun s x hx => ?_⟩
    · rcases hS.1 hx with hx | hx
      · refine Or.inr ⟨R.w x - R.L x, R.w x, by linarith [R.L_nonneg x hx], fun s => ⟨?_, ?_⟩,
          Or.inl ⟨by linarith [R.L_nonneg x hx, R.w_le x hx], R.w_le x hx, ?_⟩⟩
        · rw [R.party_l s x hx]; split_ifs <;> simp
        · rw [aP s x hx, R.party_l' s x hx]; split_ifs <;> simp
        · rw [ownP x hx]; exact mul_nonneg (R.L_nonneg x hx) (sub_nonneg.2 (hlow x hx))
      · exact Or.inl fun s => by rw [aQ s x hx]; exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    · rcases hS.1 hx with hx | hx
      · rw [aP s x hx]; exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
      · rw [aQ s x hx]; exact ⟨R.payer_le hx, fun h => ⟨hp s x hx, (hp s x hx).trans h.le⟩⟩
  have e1 : ∀ n : Unit, spared C (R.parties.disjUnion R.payers R.disjoint) (fun _ => ()) (fun _ _ => ()) (C.welfare l) a a n = R.gain := fun n => by
    unfold spared Courts.Reform.gain
    rw [Finset.sum_eq_zero (s := (C.states ×ˢ _).filter _) fun i _ => by simp, add_zero, Finset.filter_true_of_mem fun _ _ => rfl,
      Finset.sum_disjUnion, Finset.sum_eq_zero (s := R.payers) fun x hx => by
        unfold own; rw [Finset.sum_eq_zero fun s _ => by rw [aQ s x hx, sub_self, mul_zero], mul_zero], add_zero]
    exact Finset.sum_congr rfl fun x hx => by rw [ownP x hx]; ring
  have e2 : ∀ n : Unit, paid C (R.parties.disjUnion R.payers R.disjoint) (fun _ _ => ()) a (C.welfare l') n = R.burden := fun n => by
    unfold paid Courts.Reform.burden
    rw [Finset.filter_true_of_mem fun _ _ => rfl, Finset.sum_product_right, Finset.sum_disjUnion,
      Finset.sum_eq_zero (s := R.parties) fun x hx => Finset.sum_eq_zero fun s _ => by rw [aP s x hx, sub_self, mul_zero], zero_add]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [aQ s x hx, R.payer_l' s x hx]; ring
  refine superior_of_each_class (fun s x hx => ?_) hW (fun n => by rw [e1, e2]; exact hlt.le) (Or.inl ?_)
  · rw [hS, not_or] at hx; exact (R.other s x hx.1 hx.2).ge
  · have := total (C := C) (S := R.parties.disjUnion R.payers R.disjoint) (κ := fun _ => ()) (γ := fun _ _ => ()) (ρ := fun _ _ => ())
      (v := C.welfare l) (a := a) (r := a) (u := C.welfare l') (T := Finset.univ) fun x _ => ⟨Finset.mem_univ _, fun s => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    rw [← this]; simp only [Finset.univ_unique, Finset.sum_singleton, e1, e2]; linarith

theorem transfer_case (R : Courts.Transfer C l l') (hp : R.Progressive) (hlt : R.levy < R.relief) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  classical
  have hS : ∀ {x}, x ∈ R.parties.disjUnion R.payers R.disjoint ↔ x ∈ R.parties ∨ x ∈ R.payers := fun {x} => Finset.mem_disjUnion
  let r : C.State → W.Being → ℝ := fun s x => if x ∈ R.payers then C.welfare l s x else C.welfare l' s x
  have rP : ∀ s, ∀ x ∈ R.parties, r s x = C.welfare l' s x := fun s x hx => ite_eq_right (Finset.disjoint_left.1 R.disjoint hx)
  have rQ : ∀ s, ∀ x ∈ R.payers, r s x = C.welfare l s x := fun s x hx => ite_eq_left hx
  have hW : Within C (R.parties.disjUnion R.payers R.disjoint) (fun _ : Unit => R.t) (fun _ => R.t) (fun _ => ()) (fun _ _ => ()) (fun _ _ => ())
      (C.welfare l) (C.welfare l) r (C.welfare l') := by
    refine ⟨fun x _ => Or.inl fun s => ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩, fun s x hx => ?_, fun s x hx => ?_⟩
    · rcases hS.1 hx with hx | hx
      · rw [rP s x hx]
        exact ⟨by linarith [R.party_l' s x hx, R.fee_nonneg s x], fun h => ⟨h.le.trans (R.party_le s x hx), R.party_le s x hx⟩⟩
      · rw [rQ s x hx]; exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
    · rcases hS.1 hx with hx | hx
      · rw [rP s x hx]; exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
      · rw [rQ s x hx]
        exact ⟨by linarith [R.payer_l' s x hx, R.tax_nonneg s x], fun h => ⟨hp s x hx, (hp s x hx).trans h.le⟩⟩
  have e1 : ∀ n : Unit, spared C (R.parties.disjUnion R.payers R.disjoint) (fun _ => ()) (fun _ _ => ()) (C.welfare l) (C.welfare l) r n = R.relief := fun n => by
    unfold spared Courts.Transfer.relief
    rw [Finset.sum_eq_zero fun x _ => by unfold own; simp, zero_add, Finset.filter_true_of_mem fun _ _ => rfl, Finset.sum_product_right,
      Finset.sum_disjUnion, Finset.sum_eq_zero (s := R.payers) fun x hx => Finset.sum_eq_zero fun s _ => by rw [rQ s x hx, sub_self, mul_zero], add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [rP s x hx, R.party_l' s x hx]; ring
  have e2 : ∀ n : Unit, paid C (R.parties.disjUnion R.payers R.disjoint) (fun _ _ => ()) r (C.welfare l') n = R.levy := fun n => by
    unfold paid Courts.Transfer.levy
    rw [Finset.filter_true_of_mem fun _ _ => rfl, Finset.sum_product_right, Finset.sum_disjUnion,
      Finset.sum_eq_zero (s := R.parties) fun x hx => Finset.sum_eq_zero fun s _ => by rw [rP s x hx, sub_self, mul_zero], zero_add]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [rQ s x hx, R.payer_l' s x hx]; ring
  refine superior_of_each_class (fun s x hx => ?_) hW (fun n => by rw [e1, e2]; exact hlt.le) (Or.inl ?_)
  · rw [hS, not_or] at hx; exact (R.other s x hx.1 hx.2).ge
  · have := total (C := C) (S := R.parties.disjUnion R.payers R.disjoint) (κ := fun _ => ()) (γ := fun _ _ => ()) (ρ := fun _ _ => ())
      (v := C.welfare l) (a := C.welfare l) (r := r) (u := C.welfare l') (T := Finset.univ) fun x _ => ⟨Finset.mem_univ _, fun s => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    rw [← this]; simp only [Finset.univ_unique, Finset.sum_singleton, e1, e2]; linarith

section Numbers

open SmallTable

def cls (b : Fin 5) : Bool := b = 2 ∨ b = 3

noncomputable def full (n : Bool) : ℝ := if n then 20 else 4

noncomputable def loss (n : Bool) : ℝ := if n then 10 else 3

def wrongs (l : Bool) (b : Fin 5) (s : Fin 3) : Prop := (b = 0 ∨ b = 2) ∧ (s = 0 ∨ (s = 1 ∧ l = false))

abbrev four : Finset (Fin 5) := {0, 1, 2, 3}

open Classical in

noncomputable def tbl (pay : Fin 3 → Fin 5 → ℝ) (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b ∈ four then (full (cls b) - if wrongs l b s then loss (cls b) else 0) - (if l then pay s b else 0) else 7

theorem tbl_laid {pay : Fin 3 → Fin 5 → ℝ} (h0 : ∀ s x, 0 ≤ pay s x) (h1 : ∀ s x, wrongs true x s → pay s x = 0)
    (h2 : ∀ s x, 0 < pay s x → pay s x < loss (cls x)) :
    Laid (mk (tbl pay)) four false true cls full loss (wrongs false) (wrongs true) pay where
  loss_nonneg n := by unfold loss; split_ifs <;> norm_num
  without s x hx := by
    show (wrongs false x s → tbl pay false s x = _) ∧ (¬ wrongs false x s → tbl pay false s x = _)
    unfold tbl
    rw [ite_eq_left hx]
    exact ⟨fun h => by rw [ite_eq_left h]; simp, fun h => by rw [ite_eq_right h]; simp⟩
  with_it s x hx := by
    show (wrongs true x s → tbl pay true s x = _) ∧ (¬ wrongs true x s → tbl pay true s x = _)
    unfold tbl
    rw [ite_eq_left hx]
    exact ⟨fun h => by rw [ite_eq_left h, h1 s x h]; simp, fun h => by rw [ite_eq_right h]; simp⟩
  tax_nonneg s x _ := h0 s x
  exempt s x _ := h1 s x
  below_loss s x _ := by
    rcases (h0 s x).eq_or_lt with e | e
    · rw [← e]; unfold loss; split_ifs <;> norm_num
    · exact (h2 s x e).le
  outside s x hx := by
    show tbl pay false s x ≤ tbl pay true s x
    unfold tbl
    rw [ite_eq_right hx, ite_eq_right hx]

theorem f0 : four.filter (fun x => cls x = false) = {0, 1} := by decide

theorem f1 : four.filter (fun x => cls x = true) = {2, 3} := by decide

open Classical in
theorem count (x : Fin 5) : ∑ s : Fin 3, (1 : ℝ) * (if wrongs false x s then 1 else 0) - ∑ s : Fin 3, (1 : ℝ) * (if wrongs true x s then 1 else 0) =
    if x = 0 ∨ x = 2 then 1 else 0 := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  by_cases hx : x = 0 ∨ x = 2 <;> simp [wrongs, hx]

open Classical in

theorem tbl_averted (pay : Fin 3 → Fin 5 → ℝ) (n : Bool) : averted (mk (tbl pay)) four cls loss (wrongs false) (wrongs true) n = loss n := by
  show loss n * ∑ x ∈ four with cls x = n, (1 : ℝ) *
      (∑ s : Fin 3, 1 * (if wrongs false x s then 1 else 0) - ∑ s : Fin 3, 1 * if wrongs true x s then 1 else 0) = _
  rw [Finset.sum_congr rfl fun x _ => by rw [count]]
  cases n
  · rw [f0, Finset.sum_pair (by decide)]; simp
  · rw [f1, Finset.sum_pair (by decide)]; simp

theorem tbl_levied (pay : Fin 3 → Fin 5 → ℝ) (n : Bool) : levied (mk (tbl pay)) four cls pay n =
    if n then ∑ s, pay s 2 + ∑ s, pay s 3 else ∑ s, pay s 0 + ∑ s, pay s 1 := by
  unfold levied
  rw [Finset.sum_filter, Finset.sum_product_right]
  show ∑ x ∈ four, ∑ s : Fin 3, (if cls x = n then (1 : ℝ) * 1 * pay s x else 0) = _
  cases n <;> simp [four, cls]

noncomputable def due (_ : Fin 3) (b : Fin 5) : ℝ := if b = 1 then 1 / 2 else if b = 3 then 2 else 0

theorem due_poor (s : Fin 3) : tbl due true s 1 = 7 / 2 ∧ tbl due false s 1 = 4 := by
  norm_num [tbl, wrongs, cls, full, due]

theorem due_rich : (tbl due true 0 2 = 10 ∧ tbl due true 1 2 = 20 ∧ tbl due true 2 2 = 20) ∧
    tbl due false 0 2 = 10 ∧ tbl due false 1 2 = 10 ∧ tbl due false 2 2 = 20 := by
  norm_num [tbl, wrongs, cls, full, loss, due]

theorem numbers_low_payer : (mk (tbl due)).Superior true false ∧ ¬ (mk (tbl due)).Justified false ∧
    ¬ ∃ lo hi, ∀ x : Fin 5, Move (mk (tbl due)) lo hi ((mk (tbl due)).welfare true) ((mk (tbl due)).welfare false) x := by
  classical
  have hcd : ∀ s x, 0 < due s x → due s x < loss (cls x) := fun s x hc => by
    unfold due at hc ⊢
    split_ifs at hc ⊢ with h1 h2
    · rw [h1]; norm_num [cls, loss]
    · rw [h2]; norm_num [cls, loss]
    · exact absurd hc (lt_irrefl _)
  have hsup := levy_within_class (tbl_laid (pay := due) (fun s x => by unfold due; split_ifs <;> norm_num)
    (fun s x hw => by unfold due; rcases hw.1 with h | h <;> rw [h] <;> simp) hcd) (fun s x _ => hcd s x) (fun n => by
    rw [tbl_averted, tbl_levied]; cases n <;> simp [loss, due] <;> norm_num) ⟨true, by rw [tbl_averted]; norm_num [loss]⟩
  refine ⟨hsup.1, hsup.2 trivial, ?_⟩
  rintro ⟨lo, hi, hm⟩
  have v1 : ∀ s, (mk (tbl due)).welfare true s (1 : Fin 5) = 7 / 2 ∧ (mk (tbl due)).welfare false s (1 : Fin 5) = 4 := due_poor
  have h1 : lo ≤ 7 / 2 := by
    rcases hm (1 : Fin 5) with h | ⟨p, q, hpq, hl, h⟩
    · have := ((h (0 : Fin 3)).2 (by rw [(v1 _).1, (v1 _).2]; norm_num)).1
      rwa [(v1 _).1] at this
    · have g1 := (hl (0 : Fin 3)).1; have g2 := (hl (0 : Fin 3)).2
      rw [(v1 _).2] at g1; rw [(v1 _).1] at g2
      have hown : own (mk (tbl due)) ((mk (tbl due)).welfare true) ((mk (tbl due)).welfare false) (1 : Fin 5) = -(3 / 2) := by
        unfold own
        rw [Finset.sum_congr rfl fun s _ => by rw [(v1 s).1, (v1 s).2]]
        show ∑ _s : Fin 3, (1 : ℝ) * (7 / 2 - 4) = _
        norm_num
      rcases h with ⟨-, -, h⟩ | ⟨h, -, -⟩
      · rw [hown] at h; norm_num at h
      · rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2 <;> linarith
  have h2 : 10 ≤ lo := by
    have w1 : (mk (tbl due)).welfare true (1 : Fin 3) (2 : Fin 5) = 20 := due_rich.1.2.1
    have w2 : (mk (tbl due)).welfare false (1 : Fin 3) (2 : Fin 5) = 10 := due_rich.2.2.1
    rcases hm (2 : Fin 5) with h | ⟨p, q, hpq, hl, h⟩
    · have := ((h (1 : Fin 3)).1 (by rw [w1, w2]; norm_num)).1
      rwa [w2] at this
    · have g1 := (hl (1 : Fin 3)).1; have g2 := (hl (1 : Fin 3)).2
      rw [w2] at g1; rw [w1] at g2
      have hown : own (mk (tbl due)) ((mk (tbl due)).welfare true) ((mk (tbl due)).welfare false) (2 : Fin 5) = 10 := by
        show ∑ s : Fin 3, (1 : ℝ) * (tbl due true s 2 - tbl due false s 2) = _
        obtain ⟨⟨a1, a2, a3⟩, a4, a5, a6⟩ := due_rich
        rw [Fin.sum_univ_three, a1, a2, a3, a4, a5, a6]; norm_num
      rcases h with ⟨h, -, -⟩ | ⟨-, -, h⟩
      · rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2 <;> linarith
      · rw [hown] at h; norm_num at h
  linarith

example : (mk (tbl (evenLevy (mk (tbl due)) four cls loss (wrongs false) (wrongs true) (wrongs true) (1 / 2)))).Superior true false := by
  classical
  have g := evenLevy_spec (C := mk (tbl due)) (S := four) (κ := cls) (d := loss) (wr := wrongs false) (wr' := wrongs true) (ex := wrongs true)
    (θ := 1 / 2) (fun n => by rw [tbl_averted]; unfold loss; split_ifs <;> norm_num)
    (fun n => fits (fun m => by unfold loss; split_ifs <;> norm_num) n) (by norm_num)
  have g3 := g.2.2.1 (by norm_num)
  refine (levy_within_class (tbl_laid (fun s x => g.1 s x) (fun s x h => g.2.1 s x h) fun s x h => g3 s x h) (fun s x _ h => g3 s x h) (fun n => ?_)
    ⟨true, by rw [tbl_averted]; norm_num [loss]⟩).1
  have h1 : levied (mk (tbl (evenLevy (mk (tbl due)) four cls loss (wrongs false) (wrongs true) (wrongs true) (1 / 2)))) four cls
      (evenLevy (mk (tbl due)) four cls loss (wrongs false) (wrongs true) (wrongs true) (1 / 2)) n = _ := g.2.2.2 n
  rw [h1, tbl_averted, tbl_averted]
  unfold loss; split_ifs <;> norm_num

noncomputable def top (_ : Fin 3) (b : Fin 5) : ℝ := if b = 3 then 4 else 0

def num (b : Fin 5) : ℕ := if cls b then 1 else 0

theorem num_cls (x : Fin 5) : decide (0 < num x) = cls x := by revert x; decide

theorem num_two (x : Fin 5) (n : ℕ) : num x ≠ n + 1 + 1 := by unfold num; split_ifs <;> omega

theorem numbers_from_above : (mk (tbl top)).Superior true false := by
  classical
  have hcd : ∀ s x, 0 < top s x → top s x < loss (cls x) := fun s x hc => by
    unfold top at hc ⊢
    split_ifs at hc ⊢ with h1
    · rw [h1]; norm_num [cls, loss]
    · exact absurd hc (lt_irrefl _)
  have H := tbl_laid (pay := top) (fun s x => by unfold top; split_ifs <;> norm_num)
    (fun s x hw => by unfold top; rcases hw.1 with h | h <;> rw [h] <;> simp) hcd
  let h : ℕ → ℝ := fun n => full (decide (0 < n))
  let d : ℕ → ℝ := fun n => loss (decide (0 < n))
  have ek : ∀ x, decide (0 < num x) = cls x := num_cls
  have H' : Laid (mk (tbl top)) four false true num h d (wrongs false) (wrongs true)
      top := by
    refine ⟨fun n => H.loss_nonneg _, fun s x hx => ?_, fun s x hx => ?_, H.tax_nonneg, H.exempt, fun s x hx => ?_, H.outside⟩
    · simp only [h, d, ek]; exact H.without s x hx
    · simp only [h, d, ek]; exact H.with_it s x hx
    · simp only [d, ek]; exact H.below_loss s x hx
  have a0 : ∀ n, averted (mk (tbl top)) four num d (wrongs false) (wrongs true) n =
      if n = 0 then 3 else if n = 1 then 10 else 0 := fun n => by
    rcases n with _ | _ | n
    · have := tbl_averted top false
      unfold averted at this ⊢
      rw [show four.filter (fun x => num x = 0) = four.filter fun x => cls x = false by decide]
      exact this.trans (by norm_num [loss])
    · have := tbl_averted top true
      unfold averted at this ⊢
      rw [show four.filter (fun x => num x = 0 + 1) = four.filter fun x => cls x = true by decide]
      exact this.trans (by norm_num [loss])
    · unfold averted
      rw [show four.filter (fun x => num x = n + 1 + 1) = ∅ from Finset.filter_eq_empty_iff.2 fun x _ => num_two x n]
      simp
  have b0 : ∀ n, levied (mk (tbl top)) four num top n =
      if n = 1 then 12 else 0 := fun n => by
    unfold levied
    rw [Finset.sum_filter, Finset.sum_product_right]
    show ∑ x ∈ four, ∑ s : Fin 3, (if num x = n then (1 : ℝ) * 1 * top s x else 0) = _
    by_cases hn : n = 1
    · subst hn; simp [four, num, cls, top]; norm_num
    · rw [ite_eq_right hn]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases h3 : x = 3
      · rw [ite_eq_right]; rw [h3]; simpa [num, cls] using fun h => hn h.symm
      · simp [top, h3]
  refine (levy_from_above H' (fun s x _ hc => by simp only [d, ek]; exact hcd s x hc) ?_ ?_ (fun n => ?_) (fun n => ?_) ⟨0, by rw [a0]; norm_num⟩).1
  · intro m n hmn; simp only [h, full]
    by_cases h1 : 0 < m
    · simp [h1, h1.trans_le hmn]
    · by_cases h2 : 0 < n <;> simp [h1, h2]; norm_num
  · intro m n hmn; simp only [h, d, full, loss]
    by_cases h1 : 0 < m
    · simp [h1, h1.trans_le hmn]
    · by_cases h2 : 0 < n <;> simp [h1, h2]; norm_num
  · rw [Finset.sum_congr rfl fun m _ => b0 m, Finset.sum_congr rfl fun m _ => a0 m]
    rcases n with _ | n
    · norm_num
    · rw [Finset.sum_ite_eq' (range (n + 1 + 1)) 1, ite_eq_left (Finset.mem_range.2 (by omega))]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := range 2) (Finset.range_subset_range.2 (by omega)) fun m _ _ => ?_)
      · norm_num [Finset.sum_range_succ]
      · split_ifs <;> norm_num
  · rw [a0]; split_ifs <;> norm_num

noncomputable def wronged (_ : Fin 3) (b : Fin 5) : ℝ := if b = 0 then 1 / 2 else 0

theorem numbers_wronged_payer : ¬ (mk (tbl wronged)).Superior true false := by
  classical
  refine Contract.not_superior_of_floor (t := 1) (fun s b => ?_) ⟨(0 : Fin 3), (0 : Fin 5), ?_⟩
  · show 1 ≤ tbl wronged false s b
    unfold tbl
    split_ifs with h1 h2 <;> (try simp only [full, loss]) <;> (try split_ifs) <;> norm_num at *
  · show tbl wronged true 0 0 < 1
    norm_num [tbl, wrongs, cls, full, loss, wronged]

end Numbers

end Lex.BareTaxOfCourts

#print axioms Lex.BareTaxOfCourts.levy_within_class
#print axioms Lex.BareTaxOfCourts.evenLevy_spec
#print axioms Lex.BareTaxOfCourts.worth_is_enough
#print axioms Lex.BareTaxOfCourts.worth_iff
#print axioms Lex.BareTaxOfCourts.levy_from_above
#print axioms Lex.BareTaxOfCourts.reform_case
#print axioms Lex.BareTaxOfCourts.transfer_case
#print axioms Lex.BareTaxOfCourts.numbers_low_payer
#print axioms Lex.BareTaxOfCourts.numbers_from_above
#print axioms Lex.BareTaxOfCourts.numbers_wronged_payer
#print axioms Lex.BareTaxOfCourts.fallback_superior
