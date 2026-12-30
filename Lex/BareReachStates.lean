import Lex.BareSmallerLevel
import Lex.BareStopsExamples

namespace Lex.BareReachStates

open Finset Contract Filter Classical BareAnyTwo BareStops APCommonFactor

variable {W : World} {C : Contract W} {lcen lloc : C.Law} {c : W.Being} {k : W.Being → W.Being} {w : C.State → W.Being → ℝ}
  {m hc hl : W.Being → ℝ}

noncomputable def alike (C : Contract W) (w : C.State → W.Being → ℝ) (b : W.Being) (v : ℝ) : Finset C.State :=
  C.states.filter (fun s => w s b = v)

theorem split (b : W.Being) (f : C.State → ℝ) :
    ∑ s ∈ C.states, f s = ∑ v ∈ C.states.image (fun s => w s b), ∑ s ∈ alike C w b v, f s :=
  (Finset.sum_fiberwise_of_maps_to (fun _ hs => Finset.mem_image_of_mem _ hs) f).symm

theorem reach_superior (hcen : ∀ s b, C.welfare lcen s b ≤ w s b - if C.bad s c then hc b else 0)
    (hloc : ∀ s b, w s b - (if C.bad s (k b) then hl b else 0) - m b ≤ C.welfare lloc s b)
    (h0 : ∀ b, 0 ≤ hl b ∧ 0 ≤ m b ∧ hl b + m b ≤ hc b)
    (hsave : ∀ b v, ∑ s ∈ alike C w b v, C.prob s * ((if C.bad s (k b) then hl b else 0) + m b) ≤
      ∑ s ∈ alike C w b v, C.prob s * (if C.bad s c then hc b else 0))
    (hone : ∃ b v, ∑ s ∈ alike C w b v, C.prob s * ((if C.bad s (k b) then hl b else 0) + m b) <
      ∑ s ∈ alike C w b v, C.prob s * (if C.bad s c then hc b else 0)) : C.Superior lloc lcen := by
  have hX : ∀ b v, ∑ s ∈ alike C w b v, C.prob s * (w s b - (if C.bad s (k b) then hl b else 0) - m b) =
      ∑ s ∈ alike C w b v, C.prob s * w s b -
        ∑ s ∈ alike C w b v, C.prob s * ((if C.bad s (k b) then hl b else 0) + m b) := fun b v => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hY : ∀ b v, ∑ s ∈ alike C w b v, C.prob s * (w s b - if C.bad s c then hc b else 0) =
      ∑ s ∈ alike C w b v, C.prob s * w s b - ∑ s ∈ alike C w b v, C.prob s * (if C.bad s c then hc b else 0) := fun b v => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  refine superior_of_expect (fun φ hφ b => ?_) ?_
  · obtain ⟨h1, h2, h3⟩ := h0 b
    have hmid : ∑ s ∈ C.states, C.prob s * φ (w s b - if C.bad s c then hc b else 0) ≤
        ∑ s ∈ C.states, C.prob s * φ (w s b - (if C.bad s (k b) then hl b else 0) - m b) := by
      rw [split (w := w) b, split (w := w) b]
      refine Finset.sum_le_sum fun v _ => ?_
      refine two_point (fun s _ => (C.prob_pos s).le) hφ (a := v) (c := v - hc b) (by linarith)
        (fun s hs => ?_) (fun s hs => ?_) ?_
      · rw [(Finset.mem_filter.1 hs).2]
        by_cases hb : C.bad s c <;> simp [hb]
      · rw [(Finset.mem_filter.1 hs).2]
        by_cases hb : C.bad s (k b) <;> simp only [hb, ite_true, ite_false] <;> constructor <;> linarith
      · rw [hX, hY]
        linarith [hsave b v]
    unfold Contract.expect
    refine (Finset.sum_le_sum fun s _ => ?_).trans (hmid.trans (Finset.sum_le_sum fun s _ => ?_))
    · exact mul_le_mul_of_nonneg_left (hφ.1 (hcen s b)) (C.prob_pos s).le
    · exact mul_le_mul_of_nonneg_left (hφ.1 (hloc s b)) (C.prob_pos s).le
  · obtain ⟨b, v, hb⟩ := hone
    refine ⟨b, ?_⟩
    unfold Contract.expect
    have hv : v ∈ C.states.image (fun s => w s b) := by
      by_contra hn
      have he : alike C w b v = ∅ := Finset.filter_eq_empty_iff.2 fun s hs e => hn (Finset.mem_image.2 ⟨s, hs, e⟩)
      rw [he, Finset.sum_empty, Finset.sum_empty] at hb
      exact lt_irrefl _ hb
    have hmid : ∑ s ∈ C.states, C.prob s * (w s b - if C.bad s c then hc b else 0) <
        ∑ s ∈ C.states, C.prob s * (w s b - (if C.bad s (k b) then hl b else 0) - m b) := by
      rw [split (w := w) b, split (w := w) b]
      refine Finset.sum_lt_sum (fun v _ => ?_) ⟨v, hv, ?_⟩
      · rw [hX, hY]
        linarith [hsave b v]
      · rw [hX, hY]
        linarith
    refine lt_of_le_of_lt (Finset.sum_le_sum fun s _ => ?_) (hmid.trans_le (Finset.sum_le_sum fun s _ => ?_))
    · exact mul_le_mul_of_nonneg_left (hcen s b) (C.prob_pos s).le
    · exact mul_le_mul_of_nonneg_left (hloc s b) (C.prob_pos s).le

def Apart (C : Contract W) (w : C.State → W.Being → ℝ) (b x : W.Being) : Prop :=
  ∀ v, Checks.total C * ∑ s ∈ alike C w b v with C.bad s x, C.prob s = C.pBad x * ∑ s ∈ alike C w b v, C.prob s

theorem harm_alike (b x : W.Being) (v H : ℝ) :
    ∑ s ∈ alike C w b v, C.prob s * (if C.bad s x then H else 0) = (∑ s ∈ alike C w b v with C.bad s x, C.prob s) * H := by
  rw [Finset.sum_filter, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp

theorem reach_superior_apart (hcen : ∀ s b, C.welfare lcen s b ≤ w s b - if C.bad s c then hc b else 0)
    (hloc : ∀ s b, w s b - (if C.bad s (k b) then hl b else 0) - m b ≤ C.welfare lloc s b)
    (h0 : ∀ b, 0 ≤ hl b ∧ 0 ≤ m b ∧ hl b + m b ≤ hc b)
    (hap : ∀ b, Apart C w b c ∧ Apart C w b (k b))
    (hsave : ∀ b, C.pBad (k b) * hl b + Checks.total C * m b ≤ C.pBad c * hc b)
    (hone : ∃ b, C.pBad (k b) * hl b + Checks.total C * m b < C.pBad c * hc b) : C.Superior lloc lcen := by
  have hne : C.states.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    obtain ⟨b, hb⟩ := hone
    simp [Contract.pBad, Checks.total, hn] at hb
  have hZ : 0 < Checks.total C := Finset.sum_pos (fun s _ => C.prob_pos s) hne
  have key : ∀ b v, Checks.total C * ∑ s ∈ alike C w b v, C.prob s * ((if C.bad s (k b) then hl b else 0) + m b) =
      (∑ s ∈ alike C w b v, C.prob s) * (C.pBad (k b) * hl b + Checks.total C * m b) ∧
      Checks.total C * ∑ s ∈ alike C w b v, C.prob s * (if C.bad s c then hc b else 0) =
      (∑ s ∈ alike C w b v, C.prob s) * (C.pBad c * hc b) := fun b v => by
    constructor
    · simp only [mul_add, Finset.sum_add_distrib]
      rw [harm_alike, ← Finset.sum_mul, ← mul_assoc, (hap b).2 v]
      ring
    · rw [harm_alike, ← mul_assoc, (hap b).1 v]
      ring
  refine reach_superior hcen hloc h0 (fun b v => ?_) ?_
  · refine le_of_mul_le_mul_left ?_ hZ
    rw [(key b v).1, (key b v).2]
    exact mul_le_mul_of_nonneg_left (hsave b) (Finset.sum_nonneg fun s _ => (C.prob_pos s).le)
  · obtain ⟨b, hb⟩ := hone
    obtain ⟨s₀, hs₀⟩ := hne
    refine ⟨b, w s₀ b, lt_of_mul_lt_mul_left ?_ hZ.le⟩
    rw [(key b _).1, (key b _).2]
    exact mul_lt_mul_of_pos_left hb (Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, Finset.mem_filter.2 ⟨hs₀, rfl⟩⟩)

theorem reach_not_justified (hf : lloc ∈ C.feasible)
    (hcen : ∀ s b, C.welfare lcen s b ≤ w s b - if C.bad s c then hc b else 0)
    (hloc : ∀ s b, w s b - (if C.bad s (k b) then hl b else 0) - m b ≤ C.welfare lloc s b)
    (h0 : ∀ b, 0 ≤ hl b ∧ 0 ≤ m b ∧ hl b + m b ≤ hc b)
    (hsave : ∀ b v, ∑ s ∈ alike C w b v, C.prob s * ((if C.bad s (k b) then hl b else 0) + m b) ≤
      ∑ s ∈ alike C w b v, C.prob s * (if C.bad s c then hc b else 0))
    (hone : ∃ b v, ∑ s ∈ alike C w b v, C.prob s * ((if C.bad s (k b) then hl b else 0) + m b) <
      ∑ s ∈ alike C w b v, C.prob s * (if C.bad s c then hc b else 0)) : ¬ C.Justified lcen :=
  fun hj => hj.2 lloc hf (reach_superior hcen hloc h0 hsave hone)

variable {K : Type*} {cap : W.Being → Prop} {κ : W.Being → C.State → K}

theorem reach_averaged (hf : lloc ∈ C.feasible) (hr : NoOwnRiskF C cap κ (C.welfare lloc) (C.welfare lcen))
    (hcen : ∀ s b, C.welfare lcen s b ≤ w s b - if C.bad s c then hc b else 0)
    (hloc : ∀ s b, w s b - (if C.bad s (k b) then hl b else 0) - m b ≤ C.welfare lloc s b)
    (h0 : ∀ b, 0 ≤ hl b ∧ 0 ≤ m b ∧ hl b + m b ≤ hc b)
    (hsave : ∀ b v, ∑ s ∈ alike C w b v, C.prob s * ((if C.bad s (k b) then hl b else 0) + m b) ≤
      ∑ s ∈ alike C w b v, C.prob s * (if C.bad s c then hc b else 0))
    (hone : ∃ b v, ∑ s ∈ alike C w b v, C.prob s * ((if C.bad s (k b) then hl b else 0) + m b) <
      ∑ s ∈ alike C w b v, C.prob s * (if C.bad s c then hc b else 0)) : ¬ JustifiedF C cap κ lcen :=
  fun hj => hj.2 lloc hf ((superior_iff_superiorFL hr).1 (reach_superior hcen hloc h0 hsave hone))

theorem apart_const (w₀ : W.Being → ℝ) (b x : W.Being) : Apart C (fun _ => w₀) b x := by
  intro v
  by_cases hv : w₀ b = v
  · have e : alike C (fun _ => w₀) b v = C.states := Finset.filter_true_of_mem fun _ _ => hv
    rw [e]
    show Checks.total C * C.pBad x = C.pBad x * Checks.total C
    ring
  · have e : alike C (fun _ => w₀) b v = ∅ := Finset.filter_false_of_mem fun _ _ => hv
    rw [e]
    simp

end Lex.BareReachStates

namespace Lex.BareReachStates.Example

open Finset Contract Filter SmallTable Checks.TwoOffices BareAnyTwo BareStops BareStops.Example

noncomputable def base (s : Fin 3) : ℝ := if s = 0 then 10 else 100

noncomputable def tab (l : Fin 2) (s : Fin 3) (_ : Fin 5) : ℝ :=
  if l = 0 then base s - (if s ≠ 0 then 6 else 0) else base s - (if s = 0 then 3 else 0) - 1

theorem not_superior : ¬ (mk tab).Superior (1 : Fin 2) (0 : Fin 2) := by
  intro h
  obtain ⟨T, hT⟩ := (h.1.apply (fun x => min x 10) (chooser_min 10)).exists
  rw [SmallTable.value_eq, SmallTable.value_eq] at hT
  revert hT
  rw [imp_false, not_le]
  simp [Fin.sum_univ_three, tab, base]
  norm_num

theorem printed_words_not_enough : (mk tab).Justified (0 : Fin 2) := by
  refine ⟨trivial, fun l' _ hs => ?_⟩
  have hl : l' = (0 : Fin 2) ∨ l' = (1 : Fin 2) := by
    clear hs
    exact (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) l'
  rcases hl with rfl | rfl
  · obtain ⟨-, φ, -, h⟩ := hs
    obtain ⟨T, hT⟩ := h.exists
    exact lt_irrefl _ hT
  · exact not_superior hs

theorem facts : (∀ s b, (mk tab).welfare (0 : Fin 2) s b = base s - if (mk tab).bad s (1 : Fin 5) then 6 else 0) ∧
    (∀ s b, (mk tab).welfare (1 : Fin 2) s b = base s - (if (mk tab).bad s (0 : Fin 5) then 3 else 0) - 1) ∧
    (3 : ℝ) + 1 ≤ 6 ∧ (1 : ℝ) * 3 + 3 * 1 < 2 * 6 := by
  refine ⟨fun s b => ?_, fun s b => ?_, by norm_num, by norm_num⟩
  · show tab 0 s b = _
    by_cases h : s = 0
    · rw [ite_eq_right fun e => (bad1 s tab).1 e h]; simp [tab, h]
    · rw [ite_eq_left ((bad1 s tab).2 h)]; simp [tab, h]
  · show tab 1 s b = _
    by_cases h : s = 0
    · rw [ite_eq_left ((bad0 s tab).2 h)]; simp [tab, h]
    · rw [ite_eq_right fun e => h ((bad0 s tab).1 e)]; simp [tab, h]

noncomputable def base' (s : Fin 3) : ℝ := if s = 2 then 100 else 10

noncomputable def tab' (l : Fin 2) (s : Fin 3) (_ : Fin 5) : ℝ :=
  if l = 0 then base' s - (if s ≠ 0 then 6 else 0) else base' s - (if s = 0 then 3 else 0) - 1

theorem reach_example : ¬ (mk tab').Justified (0 : Fin 2) := by
  have hb1 : ∀ s : Fin 3, (@ite ℝ ((mk tab').bad s (1 : Fin 5)) (Classical.propDecidable _) 6 0) = if s ≠ 0 then 6 else 0 := fun s => by
    by_cases h : s = 0
    · rw [ite_eq_right fun e => (bad1 s tab').1 e h, ite_eq_right fun e => e h]
    · rw [ite_eq_left ((bad1 s tab').2 h), ite_eq_left h]
  have hb0 : ∀ s : Fin 3, (@ite ℝ ((mk tab').bad s (0 : Fin 5)) (Classical.propDecidable _) 3 0) = if s = 0 then 3 else 0 := fun s => by
    by_cases h : s = 0
    · rw [ite_eq_left ((bad0 s tab').2 h), ite_eq_left h]
    · rw [ite_eq_right fun e => h ((bad0 s tab').1 e), ite_eq_right h]
  have hsum : ∀ (b : Fin 5) (v : ℝ) (f : Fin 3 → ℝ), ∑ s ∈ alike (mk tab') (fun s _ => base' s) b v, f s =
      ∑ s : Fin 3, if base' s = v then f s else 0 := fun b v f => by
    unfold alike
    rw [Finset.sum_filter]
  refine reach_not_justified (C := mk tab') (lloc := (1 : Fin 2)) (c := (1 : Fin 5)) (k := fun _ => (0 : Fin 5))
    (w := fun s _ => base' s) (hc := fun _ => 6) (hl := fun _ => 3) (m := fun _ => 1) trivial (fun s b => ?_) (fun s b => ?_)
    (fun _ => by norm_num) (fun b v => ?_) ⟨(0 : Fin 5), 100, ?_⟩
  · show tab' 0 s b ≤ base' s - (@ite ℝ ((mk tab').bad s (1 : Fin 5)) (Classical.propDecidable _) 6 0)
    rw [hb1]; simp [tab']
  · show base' s - (@ite ℝ ((mk tab').bad s (0 : Fin 5)) (Classical.propDecidable _) 3 0) - 1 ≤ tab' 1 s b
    rw [hb0]; simp [tab']
  · rw [hsum, hsum]
    show ∑ s : Fin 3, (if base' s = v then (1 : ℝ) * ((@ite ℝ ((mk tab').bad s (0 : Fin 5)) (Classical.propDecidable _) 3 0) + 1) else 0) ≤
      ∑ s : Fin 3, (if base' s = v then (1 : ℝ) * (@ite ℝ ((mk tab').bad s (1 : Fin 5)) (Classical.propDecidable _) 6 0) else 0)
    simp only [hb0, hb1, Fin.sum_univ_three]
    by_cases h1 : (10 : ℝ) = v
    · subst h1; simp [base']; norm_num
    · by_cases h2 : (100 : ℝ) = v
      · subst h2; simp [base']
      · simp [base', h1, h2]
  · rw [hsum, hsum]
    show ∑ s : Fin 3, (if base' s = 100 then (1 : ℝ) * ((@ite ℝ ((mk tab').bad s (0 : Fin 5)) (Classical.propDecidable _) 3 0) + 1) else 0) <
      ∑ s : Fin 3, (if base' s = 100 then (1 : ℝ) * (@ite ℝ ((mk tab').bad s (1 : Fin 5)) (Classical.propDecidable _) 6 0) else 0)
    simp only [hb0, hb1, Fin.sum_univ_three]
    simp [base']

end Lex.BareReachStates.Example

#print axioms Lex.BareReachStates.reach_superior
#print axioms Lex.BareReachStates.reach_superior_apart
#print axioms Lex.BareReachStates.reach_not_justified
#print axioms Lex.BareReachStates.reach_averaged
#print axioms Lex.BareReachStates.apart_const
#print axioms Lex.BareReachStates.Example.printed_words_not_enough
#print axioms Lex.BareReachStates.Example.facts
#print axioms Lex.BareReachStates.Example.reach_example
