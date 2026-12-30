import Lex.BareAnyTwo
import Lex.BareLastStep
import Lex.BareShapes
import Lex.SmallTable

open Finset

set_option linter.unusedSectionVars false

namespace Lex.BareShare

section Lists

variable {ι : Type*} {I : Finset ι} {w a b : ι → ℝ} {m M : ℝ}

theorem step_le {φ : ℝ → ℝ} (hφ : Chooser φ) {x L d : ℝ} (h : x ≤ L) (hd : 0 ≤ d) : φ (L + d) - φ L ≤ φ (x + d) - φ x := by
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ L + d - x by linarith) with h0 | h0
  · have h1 : d = 0 := by linarith
    simp [h1]
  · have h1 : 0 ≤ (L - x) / (L + d - x) := div_nonneg (by linarith) h0.le
    have h2 : 0 ≤ d / (L + d - x) := div_nonneg hd h0.le
    have h3 : d / (L + d - x) + (L - x) / (L + d - x) = 1 := by field_simp; ring
    have c1 := hφ.2.2 (Set.mem_univ x) (Set.mem_univ (L + d)) h2 h1 h3
    have c2 := hφ.2.2 (Set.mem_univ x) (Set.mem_univ (L + d)) h1 h2 (by rw [add_comm]; exact h3)
    have e1 : (d / (L + d - x)) • x + ((L - x) / (L + d - x)) • (L + d) = L := by
      simp only [smul_eq_mul]; field_simp; ring
    have e2 : ((L - x) / (L + d - x)) • x + (d / (L + d - x)) • (L + d) = x + d := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [e1] at c1
    rw [e2] at c2
    simp only [smul_eq_mul] at c1 c2
    have e3 : φ x + φ (L + d) = (d / (L + d - x) + (L - x) / (L + d - x)) * φ x +
        (d / (L + d - x) + (L - x) / (L + d - x)) * φ (L + d) := by rw [h3]; ring
    linarith

open Classical in

noncomputable def up (I : Finset ι) (w a b : ι → ℝ) : ℝ := ∑ i ∈ I with a i < b i, w i

theorem le_of_share (hw : ∀ i ∈ I, 0 ≤ w i) (hm : 0 < m) (hmM : m ≤ M)
    (hstart : ∀ i ∈ I, ∀ j ∈ I, a i < b i → b j < a j → a i ≤ b j) (hgain : ∀ i ∈ I, a i < b i → m ≤ b i - a i)
    (hloss : ∀ j ∈ I, b j < a j → a j - b j ≤ M) (h : M * up I w b a ≤ m * up I w a b) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ i ∈ I, w i * φ (a i) ≤ ∑ i ∈ I, w i * φ (b i) := by
  classical
  have hM : 0 < M := hm.trans_le hmM
  have key : ∀ L : ℝ, (∀ i ∈ I, a i < b i → a i ≤ L) → (∀ j ∈ I, b j < a j → L ≤ b j) →
      ∑ i ∈ I, w i * φ (a i) ≤ ∑ i ∈ I, w i * φ (b i) := by
    intro L h1 h2
    have hk : 0 ≤ φ (L + m) - φ L := sub_nonneg.2 (hφ.1 (by linarith))
    have hr : m * (φ (L + M) - φ L) ≤ M * (φ (L + m) - φ L) := BareLastStep.gain_le_of_le hφ L hm.le hmM hM
    have hpt : ∀ i ∈ I, (if a i < b i then w i * (φ (L + m) - φ L) else 0) -
        (if b i < a i then w i * (φ (L + M) - φ L) else 0) ≤ w i * φ (b i) - w i * φ (a i) := by
      intro i hi
      rcases lt_trichotomy (a i) (b i) with hab | hab | hab
      · rw [ite_eq_left hab, ite_eq_right (not_lt.2 hab.le), sub_zero, ← mul_sub]
        refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
        have e1 := step_le hφ (h1 i hi hab) hm.le
        have e2 := hφ.1 (show a i + m ≤ b i by linarith [hgain i hi hab])
        linarith
      · simp [hab]
      · rw [ite_eq_right (not_lt.2 hab.le), ite_eq_left hab, zero_sub, ← mul_sub, ← mul_neg]
        refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
        have e1 := step_le hφ (h2 i hi hab) hM.le
        have e2 := hφ.1 (show a i ≤ b i + M by linarith [hloss i hi hab])
        linarith
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_mul,
      ← Finset.sum_mul] at hs
    have hU : 0 ≤ up I w a b := Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.1 hi).1
    have hD : 0 ≤ up I w b a := Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.1 hi).1
    change up I w a b * _ - up I w b a * _ ≤ _ at hs
    have h3 : up I w b a * (φ (L + M) - φ L) ≤ up I w a b * (φ (L + m) - φ L) := by
      refine le_of_mul_le_mul_left ?_ hm
      calc m * (up I w b a * (φ (L + M) - φ L)) = up I w b a * (m * (φ (L + M) - φ L)) := by ring
        _ ≤ up I w b a * (M * (φ (L + m) - φ L)) := mul_le_mul_of_nonneg_left hr hD
        _ = M * up I w b a * (φ (L + m) - φ L) := by ring
        _ ≤ m * up I w a b * (φ (L + m) - φ L) := mul_le_mul_of_nonneg_right h hk
        _ = m * (up I w a b * (φ (L + m) - φ L)) := by ring
    linarith
  by_cases hG : (I.filter fun i => a i < b i).Nonempty
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ a hG
    obtain ⟨hi, hi'⟩ := Finset.mem_filter.1 hi
    exact key (a i) (fun j hj hj' => hmax j (Finset.mem_filter.2 ⟨hj, hj'⟩)) fun j hj hj' => hstart i hi j hj hi' hj'
  · by_cases hB : (I.filter fun i => b i < a i).Nonempty
    · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ b hB
      exact key (b j) (fun i hi hi' => absurd ⟨i, Finset.mem_filter.2 ⟨hi, hi'⟩⟩ hG)
        fun i hi hi' => hmin i (Finset.mem_filter.2 ⟨hi, hi'⟩)
    · exact key 0 (fun i hi hi' => absurd ⟨i, Finset.mem_filter.2 ⟨hi, hi'⟩⟩ hG)
        fun i hi hi' => absurd ⟨i, Finset.mem_filter.2 ⟨hi, hi'⟩⟩ hB

theorem lt_of_share (hw : ∀ i ∈ I, 0 ≤ w i) (hgain : ∀ i ∈ I, a i < b i → m ≤ b i - a i)
    (hloss : ∀ j ∈ I, b j < a j → a j - b j ≤ M) (h : M * up I w b a < m * up I w a b) :
    ∑ i ∈ I, w i * a i < ∑ i ∈ I, w i * b i := by
  classical
  have hpt : ∀ i ∈ I, (if a i < b i then w i * m else 0) - (if b i < a i then w i * M else 0) ≤ w i * b i - w i * a i := by
    intro i hi
    rcases lt_trichotomy (a i) (b i) with hab | hab | hab
    · rw [ite_eq_left hab, ite_eq_right (not_lt.2 hab.le), sub_zero, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (hgain i hi hab) (hw i hi)
    · simp [hab]
    · rw [ite_eq_right (not_lt.2 hab.le), ite_eq_left hab, zero_sub, ← mul_sub, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith [hloss i hi hab]) (hw i hi)
  have hs := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_mul,
    ← Finset.sum_mul] at hs
  change up I w a b * m - up I w b a * M ≤ _ at hs
  linarith

theorem share_eq {G B : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hGB : 0 < G + B) : M * B ≤ m * G ↔ M / (m + M) ≤ G / (G + B) := by
  rw [div_le_div_iff₀ (by linarith) hGB]
  constructor <;> intro h <;> nlinarith

variable {A B : Finset ι} {s : ι → ℝ} {L : ℝ}

theorem caps_iff (hs : ∀ i, 0 ≤ s i) :
    (∀ φ, Chooser φ → ∑ i ∈ A, w i * φ L + ∑ i ∈ B, w i * φ (L + s i) ≤
        ∑ i ∈ A, w i * φ (L + s i) + ∑ i ∈ B, w i * φ L) ↔
      ∀ c, 0 ≤ c → ∑ i ∈ B, w i * min (s i) c ≤ ∑ i ∈ A, w i * min (s i) c := by
  have e1 : ∀ φ : ℝ → ℝ, ∑ x ∈ A.disjSum B, Sum.elim w w x * φ (Sum.elim (fun _ => L) (fun i => L + s i) x) =
      ∑ i ∈ A, w i * φ L + ∑ i ∈ B, w i * φ (L + s i) := fun φ => by rw [Finset.sum_disjSum]; rfl
  have e2 : ∀ φ : ℝ → ℝ, ∑ x ∈ A.disjSum B, Sum.elim w w x * φ (Sum.elim (fun i => L + s i) (fun _ => L) x) =
      ∑ i ∈ A, w i * φ (L + s i) + ∑ i ∈ B, w i * φ L := fun φ => by rw [Finset.sum_disjSum]; rfl
  have h := StopLoss.chooser_le_iff_stopLoss (A.disjSum B) (Sum.elim w w)
    (Sum.elim (fun i => L + s i) (fun _ => L)) (Sum.elim (fun _ => L) (fun i => L + s i))
  simp only [e1, e2, fun t : ℝ => e1 (fun z => min z t), fun t : ℝ => e2 (fun z => min z t)] at h
  rw [h]
  have hF : ∀ (F : Finset ι) (c : ℝ), 0 ≤ c →
      ∑ i ∈ F, w i * min (L + s i) (L + c) = ∑ i ∈ F, w i * min L (L + c) + ∑ i ∈ F, w i * min (s i) c := by
    intro F c hc
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [min_add_add_left, min_eq_left (show L ≤ L + c by linarith)]; ring
  constructor
  · intro h c hc
    have := h (L + c)
    rw [hF A c hc, hF B c hc] at this
    linarith
  · intro h t
    rcases le_total L t with ht | ht
    · obtain ⟨c, rfl⟩ : ∃ c, t = L + c := ⟨t - L, by ring⟩
      rw [hF A c (by linarith), hF B c (by linarith)]
      linarith [h c (by linarith)]
    · have hz : ∀ (F : Finset ι), ∑ i ∈ F, w i * min (L + s i) t = ∑ i ∈ F, w i * min L t := fun F =>
        Finset.sum_congr rfl fun i _ => by rw [min_eq_right (by linarith [hs i]), min_eq_right ht]
      rw [hz A, hz B]

theorem stakes_iff [DecidableEq ι] (hs : ∀ i, 0 ≤ s i) :
    (∀ φ, Chooser φ → ∑ i ∈ A, w i * φ L + ∑ i ∈ B, w i * φ (L + s i) ≤
        ∑ i ∈ A, w i * φ (L + s i) + ∑ i ∈ B, w i * φ L) ↔
      ∀ c ∈ (A ∪ B).image s, ∑ i ∈ B, w i * min (s i) c ≤ ∑ i ∈ A, w i * min (s i) c := by
  classical
  refine ⟨fun h c hc => ?_, fun h => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    exact (caps_iff hs).1 h _ (hs i)
  · have e1 : ∀ φ : ℝ → ℝ, ∑ x ∈ A.disjSum B, Sum.elim w w x * φ (Sum.elim (fun _ => L) (fun i => L + s i) x) =
        ∑ i ∈ A, w i * φ L + ∑ i ∈ B, w i * φ (L + s i) := fun φ => by rw [Finset.sum_disjSum]; rfl
    have e2 : ∀ φ : ℝ → ℝ, ∑ x ∈ A.disjSum B, Sum.elim w w x * φ (Sum.elim (fun i => L + s i) (fun _ => L) x) =
        ∑ i ∈ A, w i * φ (L + s i) + ∑ i ∈ B, w i * φ L := fun φ => by rw [Finset.sum_disjSum]; rfl
    have hbr := StopLoss.chooser_le_iff_stopLoss_of_breakpoints (A.disjSum B) (Sum.elim w w)
      (Sum.elim (fun i => L + s i) (fun _ => L)) (Sum.elim (fun _ => L) (fun i => L + s i))
    simp only [e1, e2, fun t : ℝ => e1 (fun z => min z t), fun t : ℝ => e2 (fun z => min z t)] at hbr
    refine hbr.2 fun t ht => ?_
    have hF : ∀ (F : Finset ι) (c : ℝ), 0 ≤ c →
        ∑ i ∈ F, w i * min (L + s i) (L + c) = ∑ i ∈ F, w i * min L (L + c) + ∑ i ∈ F, w i * min (s i) c := by
      intro F c hc
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [min_add_add_left, min_eq_left (show L ≤ L + c by linarith)]; ring
    have hcase : t = L ∨ ∃ i ∈ A ∪ B, t = L + s i := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_disjSum] at ht
      rcases ht with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact Or.inr ⟨i, Finset.mem_union_left _ hi, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨i, Finset.mem_union_right _ hi, rfl⟩
    rcases hcase with rfl | ⟨i, hi, rfl⟩
    · have hz : ∀ F : Finset ι, ∑ i ∈ F, w i * min (t + s i) t = ∑ i ∈ F, w i * min t t := fun F =>
        Finset.sum_congr rfl fun i _ => by rw [min_eq_right (by linarith [hs i]), min_self]
      rw [hz A, hz B]
    · rw [hF A _ (hs i), hF B _ (hs i)]
      linarith [h (s i) (Finset.mem_image_of_mem s hi)]

theorem middle_stake : (∑ _i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)), (1 : ℝ) = 5 ∧ ∑ _i ∈ ({5, 6, 7, 8} : Finset (Fin 9)), (1 : ℝ) = 4) ∧
    3 * (1 : ℝ) + 2 * 7 = 17 ∧ 4 * (3 : ℝ) = 12 ∧
    ¬ ∀ φ, Chooser φ → 5 * φ 0 + 4 * φ 3 ≤ 3 * φ 1 + 2 * φ 7 + 4 * φ (0 : ℝ) := by
  refine ⟨⟨by simp, by simp⟩, by norm_num, by norm_num, fun h => ?_⟩
  have := h _ (chooser_min 3)
  norm_num at this

theorem share_iff (hm : 0 < m) (hmM : m ≤ M) (hwB : ∀ i ∈ B, 0 ≤ w i) :
    (∀ φ, Chooser φ → ∑ i ∈ A, w i * φ L + ∑ i ∈ B, w i * φ (L + M) ≤
        ∑ i ∈ A, w i * φ (L + m) + ∑ i ∈ B, w i * φ L) ↔ M * ∑ i ∈ B, w i ≤ m * ∑ i ∈ A, w i := by
  simp only [← Finset.sum_mul]
  have hM : 0 < M := hm.trans_le hmM
  constructor
  · intro h
    have := h id chooser_id
    simp only [id] at this
    linarith
  · intro h φ hφ
    have hk : 0 ≤ φ (L + m) - φ L := sub_nonneg.2 (hφ.1 (by linarith))
    have hr : m * (φ (L + M) - φ L) ≤ M * (φ (L + m) - φ L) := BareLastStep.gain_le_of_le hφ L hm.le hmM hM
    have h3 : (∑ i ∈ B, w i) * (φ (L + M) - φ L) ≤ (∑ i ∈ A, w i) * (φ (L + m) - φ L) := by
      refine le_of_mul_le_mul_left ?_ hm
      calc m * ((∑ i ∈ B, w i) * (φ (L + M) - φ L)) = (∑ i ∈ B, w i) * (m * (φ (L + M) - φ L)) := by ring
        _ ≤ (∑ i ∈ B, w i) * (M * (φ (L + m) - φ L)) := mul_le_mul_of_nonneg_left hr (Finset.sum_nonneg hwB)
        _ = M * (∑ i ∈ B, w i) * (φ (L + m) - φ L) := by ring
        _ ≤ m * (∑ i ∈ A, w i) * (φ (L + m) - φ L) := mul_le_mul_of_nonneg_right h hk
        _ = m * ((∑ i ∈ A, w i) * (φ (L + m) - φ L)) := by ring
    linarith

theorem apart : ¬ ∀ φ, Chooser φ → (10 : ℝ) * φ 1 + 90 * φ 100 ≤ 10 * φ 0 + 90 * φ 101 := fun h => by
  have := h _ (chooser_min 1)
  norm_num at this

end Lists

section Laws

open Contract BareAnyTwo FiniteLots

variable {W : World} {C : Contract W} {S : Finset W.Being} {u v : C.State → W.Being → ℝ} {m M : ℝ}

noncomputable def side (C : Contract W) (S : Finset W.Being) (u v : C.State → W.Being → ℝ) : ℝ :=
  up (C.states ×ˢ S) (fun i => C.prob i.1 * C.chance i.2) (fun i => v i.1 i.2) (fun i => u i.1 i.2)

theorem superiorP_of_share (ho : ∀ s b, b ∉ S → u s b = v s b) (hm : 0 < m) (hmM : m ≤ M)
    (hstart : ∀ s b s' b', v s b < u s b → u s' b' < v s' b' → v s b ≤ u s' b')
    (hgain : ∀ s b, v s b < u s b → m ≤ u s b - v s b) (hloss : ∀ s b, u s b < v s b → v s b - u s b ≤ M) :
    (M * side C S v u ≤ m * side C S u v → PrefersP C u v) ∧
      (M * side C S v u < m * side C S u v → SuperiorP C u v) := by
  have weak : M * side C S v u ≤ m * side C S u v → PrefersP C u v := fun h =>
    (prefersP_iff (onLots S ho)).2 fun φ hφ => le_of_share wt_nonneg hm hmM
      (fun i _ j _ => hstart i.1 i.2 j.1 j.2) (fun i _ => hgain i.1 i.2) (fun i _ => hloss i.1 i.2) h hφ
  refine ⟨weak, fun h => (superiorP_iff (onLots S ho)).2 ⟨(prefersP_iff (onLots S ho)).1 (weak h.le), id, chooser_id, ?_⟩⟩
  exact lt_of_share wt_nonneg (fun i _ => hgain i.1 i.2) (fun i _ => hloss i.1 i.2) h

variable {l l' : C.Law}

theorem superior_of_share (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b) (hm : 0 < m) (hmM : m ≤ M)
    (hstart : ∀ s b s' b', C.welfare l s b < C.welfare l' s b → C.welfare l' s' b' < C.welfare l s' b' →
      C.welfare l s b ≤ C.welfare l' s' b')
    (hgain : ∀ s b, C.welfare l s b < C.welfare l' s b → m ≤ C.welfare l' s b - C.welfare l s b)
    (hloss : ∀ s b, C.welfare l' s b < C.welfare l s b → C.welfare l s b - C.welfare l' s b ≤ M) :
    (M * side C S (C.welfare l) (C.welfare l') ≤ m * side C S (C.welfare l') (C.welfare l) → C.Prefers l' l) ∧
      (M * side C S (C.welfare l) (C.welfare l') < m * side C S (C.welfare l') (C.welfare l) → C.Superior l' l) :=
  superiorP_of_share ho hm hmM hstart hgain hloss

theorem superior_iff_level (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b) {g e c w : ℝ} (hc : 0 < c) (hcw : c < w)
    (hg : ∀ s b, C.welfare l s b < C.welfare l' s b → C.welfare l s b = g ∧ w ≤ C.welfare l' s b - C.welfare l s b)
    (he : ∀ s b, C.welfare l' s b < C.welfare l s b → C.welfare l' s b = e ∧ C.welfare l s b - C.welfare l' s b ≤ c)
    (hL : ∃ s b, C.welfare l' s b < C.welfare l s b)
    (hpos : 0 < side C S (C.welfare l') (C.welfare l))
    (h : side C S (C.welfare l) (C.welfare l') ≤ side C S (C.welfare l') (C.welfare l)) : C.Superior l' l ↔ g ≤ e := by
  constructor
  · intro hs
    by_contra hlt
    obtain ⟨s, b, hb⟩ := hL
    refine BareShapes.not_superior_of_loser (k := g) hb ?_ (fun s' b' h' => (hg s' b' h').1.ge) hs
    rw [(he s b hb).1]
    exact not_le.1 hlt
  · intro hge
    have hw : C.Prefers l' l := (superior_of_share ho hc le_rfl
      (fun s b s' b' h1 h2 => by rw [(hg s b h1).1, (he s' b' h2).1]; exact hge)
      (fun s b h1 => hcw.le.trans (hg s b h1).2) (fun s b h1 => (he s b h1).2)).1 (mul_le_mul_of_nonneg_left h hc.le)
    refine (superiorP_iff (onLots S ho)).2 ⟨(prefersP_iff (onLots S ho)).1 hw, id, chooser_id, ?_⟩
    refine lt_of_share (m := w) (M := c) wt_nonneg (fun i _ h1 => (hg i.1 i.2 h1).2) (fun i _ h1 => (he i.1 i.2 h1).2) ?_
    exact (mul_le_mul_of_nonneg_left h hc.le).trans_lt (mul_lt_mul_of_pos_right hcw hpos)

theorem counted_iff {x : C.State → W.Being → ℝ} (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b + x s b)
    (hb : Borne (C := C) (C.welfare l') (fun s b => C.welfare l s b + x s b)) :
    PrefersP C (C.welfare l') (fun s b => C.welfare l s b + x s b) ↔
      ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * x i.1 i.2 ≤ net C S (C.welfare l') (C.welfare l) := by
  rw [prefersP_iff_net ho hb]
  have e : net C S (C.welfare l') (fun s b => C.welfare l s b + x s b) =
      net C S (C.welfare l') (C.welfare l) - ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * x i.1 i.2 := by
    unfold net
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, sub_nonneg]

theorem counted_superior {x : C.State → W.Being → ℝ} (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b + x s b)
    (hb : Borne (C := C) (C.welfare l') (fun s b => C.welfare l s b + x s b))
    (h : ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * x i.1 i.2 < net C S (C.welfare l') (C.welfare l)) :
    SuperiorP C (C.welfare l') (fun s b => C.welfare l s b + x s b) := by
  refine superiorP_of_net ho hb (Or.inl ?_)
  have e : net C S (C.welfare l') (fun s b => C.welfare l s b + x s b) =
      net C S (C.welfare l') (C.welfare l) - ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * x i.1 i.2 := by
    unfold net
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]; linarith

end Laws

section Vote

open ProcedureContract BareLastStep

variable {Ω V Λ Pf : Type*} [Fintype Ω] [Fintype V] [Fintype Pf] [DecidableEq Pf]
variable {μ : Ω → ℝ} {w : V → ℝ} {u : Ω → V → Λ → ℝ} {ballot : Ω → Pf} {m M : ℝ}

noncomputable def behind (μ : Ω → ℝ) (w : V → ℝ) (u : Ω → V → Λ → ℝ) (ballot : Ω → Pf) (p : Pf) (x y : Λ) : ℝ :=
  up (univ.filter (fun ω => ballot ω = p) ×ˢ univ) (fun i => μ i.1 * w i.2) (fun i => u i.1 i.2 y) (fun i => u i.1 i.2 x)

theorem beatsOn_of_share (hμ : ∀ ω, 0 ≤ μ ω) (hw : ∀ v, 0 ≤ w v) {p : Pf} {x y : Λ} (hm : 0 < m) (hmM : m ≤ M)
    (hstart : ∀ ω v ω' v', ballot ω = p → ballot ω' = p → u ω v y < u ω v x → u ω' v' x < u ω' v' y →
      u ω v y ≤ u ω' v' x)
    (hgain : ∀ ω v, ballot ω = p → u ω v y < u ω v x → m ≤ u ω v x - u ω v y)
    (hloss : ∀ ω v, ballot ω = p → u ω v x < u ω v y → u ω v y - u ω v x ≤ M)
    (h : M * behind μ w u ballot p y x < m * behind μ w u ballot p x y) : BeatsOn μ w u ballot p x y := by
  have e : ∀ (φ : ℝ → ℝ) (z : Λ), worth μ w u ballot φ p z =
      ∑ i ∈ univ.filter (fun ω => ballot ω = p) ×ˢ (univ : Finset V), μ i.1 * w i.2 * φ (u i.1 i.2 z) := fun φ z => by
    unfold worth
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hb : ∀ i ∈ univ.filter (fun ω => ballot ω = p) ×ˢ (univ : Finset V), ballot i.1 = p := fun i hi =>
    (Finset.mem_filter.1 (Finset.mem_product.1 hi).1).2
  have hW : ∀ i ∈ univ.filter (fun ω => ballot ω = p) ×ˢ (univ : Finset V), 0 ≤ μ i.1 * w i.2 := fun i _ =>
    mul_nonneg (hμ _) (hw _)
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [e, e]
    exact le_of_share hW hm hmM (fun i hi j hj => hstart i.1 i.2 j.1 j.2 (hb i hi) (hb j hj))
      (fun i hi => hgain i.1 i.2 (hb i hi)) (fun i hi => hloss i.1 i.2 (hb i hi)) h.le hφ
  · rw [e, e]
    exact lt_of_share hW (fun i hi => hgain i.1 i.2 (hb i hi)) (fun i hi => hloss i.1 i.2 (hb i hi)) h

theorem must_adopt (hμ : ∀ ω, 0 ≤ μ ω) (hw : ∀ v, 0 ≤ w v) {p : Pf} {x : Λ} (hm : 0 < m) (hmM : m ≤ M)
    (hstart : ∀ y ω v ω' v', ballot ω = p → ballot ω' = p → u ω v y < u ω v x → u ω' v' x < u ω' v' y →
      u ω v y ≤ u ω' v' x)
    (hgain : ∀ y ω v, ballot ω = p → u ω v y < u ω v x → m ≤ u ω v x - u ω v y)
    (hloss : ∀ y ω v, ballot ω = p → u ω v x < u ω v y → u ω v y - u ω v x ≤ M)
    (h : ∀ y, y ≠ x → M * behind μ w u ballot p y x < m * behind μ w u ballot p x y) {P : Pf → Λ}
    (hP : ∀ Q, ¬ PSup μ w u ballot Q P) : P p = x := by
  by_contra hne
  exact not_beaten hP p x (beatsOn_of_share hμ hw hm hmM (hstart _) (hgain _) (hloss _) (h _ hne))

end Vote

example {φ : ℝ → ℝ} (hφ : Chooser φ) : φ 0 + φ 0 + φ 0 + φ 2 ≤ φ 1 + φ 1 + φ 1 + φ 0 := by
  have h := (share_iff (A := ({0, 1, 2} : Finset (Fin 4))) (B := {3}) (w := fun _ => 1) (L := 0) (m := 1) (M := 2) one_pos
    (by norm_num) (fun _ _ => zero_le_one)).2 (by norm_num) φ hφ
  norm_num [Finset.sum_insert] at h
  linarith

example : ¬ ∀ φ, Chooser φ → 3 * φ 0 + 2 * φ 2 ≤ 3 * φ 1 + 2 * φ (0 : ℝ) := fun h => by
  have := h id chooser_id
  norm_num at this

noncomputable def vt (ω : Fin 2) (v : Fin 6) (l : Fin 2) : ℝ :=
  if l = 1 then (if v = 5 then 0 else if v = 4 ∧ ω = 1 then 0 else 1) else (if v = 5 then 3 / 2 else if v = 4 ∧ ω = 1 then 1 else 0)

example {P : Unit → Fin 2} (hP : ∀ Q, ¬ ProcedureContract.PSup (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 6 => 1) vt
    (fun _ => ()) Q P) : P () = 1 := by
  refine must_adopt (m := 1) (M := 3 / 2) (fun _ => zero_le_one) (fun _ => zero_le_one) one_pos (by norm_num) ?_ ?_ ?_ ?_ hP
  · intro y ω v ω' v' _ _ h1 h2
    have hy : y = 0 := by
      by_contra hy
      rw [show y = 1 by omega] at h1
      exact lt_irrefl _ h1
    subst hy
    revert h1 h2
    fin_cases ω <;> fin_cases v <;> norm_num [vt] <;> fin_cases ω' <;> fin_cases v' <;> norm_num [vt]
  · intro y ω v _
    fin_cases y <;> fin_cases ω <;> fin_cases v <;> norm_num [vt]
  · intro y ω v _
    fin_cases y <;> fin_cases ω <;> fin_cases v <;> norm_num [vt]
  · intro y hy
    have hy : y = 0 := by omega
    subst hy
    have e : ∀ x z : Fin 2, behind (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 6 => 1) vt (fun _ => ()) () x z =
        ∑ ω, ∑ v, if vt ω v z < vt ω v x then (1 : ℝ) else 0 := fun x z => by
      classical
      unfold behind up
      rw [Finset.sum_filter, Finset.sum_product]
      simp
    rw [e, e]
    simp only [Fin.sum_univ_two, Fin.sum_univ_six]
    norm_num [vt, Fin.ext_iff]

section Counted

open SmallTable BareAnyTwo Contract

noncomputable def jy (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := if l then ![0, 2, 6, 0, 0] b else ![0, 5, 6, 0, 0] b

noncomputable def joy : Fin 5 → ℝ := ![0, 0, 1, 0, 0]

theorem jy_out : ∀ b : Fin 5, b ∉ ({1, 2} : Finset (Fin 5)) → jy false 0 b = jy true 0 b + joy b := by
  intro b
  fin_cases b <;> norm_num [jy, joy]

theorem jy_borne : ∀ b b' : Fin 5, jy true 0 b + joy b < jy false 0 b → jy false 0 b' < jy true 0 b' + joy b' →
    jy true 0 b + joy b ≤ jy false 0 b' ∧ jy false 0 b ≤ jy true 0 b' + joy b' := by
  intro b b'
  fin_cases b <;> fin_cases b' <;> norm_num [jy, joy]

example : SuperiorP (mk jy) ((mk jy).welfare false) (fun s b => (mk jy).welfare true s b + joy b) := by
  refine superiorP_of_net (S := ({1, 2} : Finset (Fin 5))) (fun _ => jy_out) (fun _ b _ b' => jy_borne b b') (Or.inl ?_)
  unfold net
  rw [Finset.sum_product]
  show 0 < ∑ s : Fin 3, ∑ b ∈ ({1, 2} : Finset (Fin 5)), (1 : ℝ) * 1 * (jy false s b - (jy true s b + joy b))
  norm_num [jy, joy, Fin.sum_univ_three]

end Counted

end Lex.BareShare

#print axioms Lex.BareShare.le_of_share
#print axioms Lex.BareShare.lt_of_share
#print axioms Lex.BareShare.share_eq
#print axioms Lex.BareShare.caps_iff
#print axioms Lex.BareShare.share_iff
#print axioms Lex.BareShare.stakes_iff
#print axioms Lex.BareShare.middle_stake
#print axioms Lex.BareShare.apart
#print axioms Lex.BareShare.superiorP_of_share
#print axioms Lex.BareShare.superior_of_share
#print axioms Lex.BareShare.superior_iff_level
#print axioms Lex.BareShare.counted_iff
#print axioms Lex.BareShare.counted_superior
#print axioms Lex.BareShare.beatsOn_of_share
#print axioms Lex.BareShare.must_adopt
