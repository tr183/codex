import Lex.Insolvency
import Lex.Space
import Lex.BareExchange
import Lex.SmallTable

namespace Lex.BareAnyStart

open Finset Contract FiniteLots BareExchange
open Lex.SmallTable (mk)

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}

theorem race_any_start [DecidableEq W.Being] [DecidableEq C.State] {win : C.State → W.Being}
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hlose : ∀ s, ∀ b ∈ G, b ≠ win s → C.welfare l s b ≤ C.welfare l' s b)
    (hord : ∀ s, ∀ b ∈ G, C.welfare l s b < C.welfare l' s b → C.welfare l' s (win s) < C.welfare l s (win s) →
      C.welfare l s b ≤ C.welfare l' s (win s) ∧ C.welfare l' s b ≤ C.welfare l s (win s))
    (hm : ∀ s, ∑ b ∈ G, C.chance b * C.welfare l s b ≤ ∑ b ∈ G, C.chance b * C.welfare l' s b)
    (hs : ∃ s, ∑ b ∈ G, C.chance b * C.welfare l s b < ∑ b ∈ G, C.chance b * C.welfare l' s b) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have e : ∀ (m : C.Law) s, ∑ i ∈ posG C G with i.1 = s, wtP C i * lev C m i = C.prob s * ∑ b ∈ G, C.chance b * C.welfare m s b := fun m s => by
    rw [sum_state (C := C) (G := G) s fun q => wtP C q * lev C m q, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by simp only [wtP, lev]; ring
  refine superior_of_exchange (fun q => q.1) (lev C l) hout (fun φ _ => le_rfl) (fun i hi j hj hij h1 h2 => ?_) (fun s => ?_) (Or.inl ?_)
  · obtain ⟨s, a⟩ := i; obtain ⟨s', b⟩ := j
    obtain rfl : s = s' := hij
    have hb : b = win s := by
      by_contra hb; exact absurd (hlose s b (Finset.mem_product.1 hj).2 hb) (not_le.2 h2)
    subst hb
    exact hord s a (Finset.mem_product.1 hi).2 h1 h2
  · rw [e, e]; exact mul_le_mul_of_nonneg_left (hm s) (C.prob_pos s).le
  · obtain ⟨s, h⟩ := hs
    exact ⟨s, by rw [e, e]; exact mul_lt_mul_of_pos_left h (C.prob_pos s)⟩

theorem race_any_start_case [DecidableEq W.Being] [DecidableEq C.State] [Nonempty C.State] {base : W.Being → ℝ} {V : ℝ} {c : ℝ → ℝ} {win : C.State → W.Being}
    {t : C.State → ℝ} {e : C.State → W.Being → ℝ} (hR : Space.Race C G l base V c win t e) (hf : l' ∈ C.feasible)
    (hgain : ∀ s b, b ∈ G → base b < C.welfare l' s b) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) : ¬ C.Justified l := by
  have h : ∀ s, ∀ b ∈ G, C.welfare l s b < C.welfare l' s b := fun s b hb => (hR.welfare_le s b hb).trans_lt (hgain s b hb)
  obtain ⟨s⟩ := ‹Nonempty C.State›
  exact (race_any_start (win := win) hout (fun s b hb _ => (h s b hb).le) (fun s b _ _ h2 => absurd (h s _ (hR.win_mem s)) h2.asymm)
    (fun s => Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (h s b hb).le (C.chance_pos b).le)
    ⟨s, Finset.sum_lt_sum_of_nonempty ⟨_, hR.win_mem s⟩ fun b hb => mul_lt_mul_of_pos_left (h s b hb) (C.chance_pos b)⟩).2 hf

theorem division_any_start [DecidableEq W.Being] [DecidableEq C.State] (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hord : ∀ s, ∀ a ∈ G, ∀ b ∈ G, C.welfare l s a < C.welfare l' s a → C.welfare l' s b < C.welfare l s b →
      C.welfare l s a ≤ C.welfare l' s b ∧ C.welfare l' s a ≤ C.welfare l s b)
    (hm : ∀ s, ∑ b ∈ G, C.chance b * C.welfare l s b ≤ ∑ b ∈ G, C.chance b * C.welfare l' s b)
    (hs : (∃ s, ∑ b ∈ G, C.chance b * C.welfare l s b < ∑ b ∈ G, C.chance b * C.welfare l' s b) ∨
      ∃ s, ∃ a ∈ G, C.welfare l s a < C.welfare l' s a ∧ ∀ b ∈ G, C.welfare l' s b < C.welfare l s b → C.welfare l s a < C.welfare l' s b) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have e : ∀ (m : C.Law) s, ∑ i ∈ posG C G with i.1 = s, wtP C i * lev C m i = C.prob s * ∑ b ∈ G, C.chance b * C.welfare m s b := fun m s => by
    rw [sum_state (C := C) (G := G) s fun q => wtP C q * lev C m q, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by simp only [wtP, lev]; ring
  refine superior_of_exchange (fun q => q.1) (lev C l) hout (fun φ _ => le_rfl) (fun i hi j hj hij h1 h2 => ?_) (fun s => ?_) ?_
  · obtain ⟨s, a⟩ := i; obtain ⟨s', b⟩ := j
    obtain rfl : s = s' := hij
    exact hord s a (Finset.mem_product.1 hi).2 b (Finset.mem_product.1 hj).2 h1 h2
  · rw [e, e]; exact mul_le_mul_of_nonneg_left (hm s) (C.prob_pos s).le
  · rcases hs with ⟨s, h⟩ | ⟨s, a, ha, h1, h2⟩
    · exact Or.inl ⟨s, by rw [e, e]; exact mul_lt_mul_of_pos_left h (C.prob_pos s)⟩
    · refine Or.inr ⟨(s, a), Finset.mem_product.2 ⟨C.mem_states s, ha⟩, h1, fun j hj hjs hp => ?_⟩
      obtain ⟨s', b⟩ := j
      obtain rfl : s' = s := hjs
      exact h2 b (Finset.mem_product.1 hj).2 hp

theorem stay_case [DecidableEq W.Being] [DecidableEq C.State] {m : C.State → ℝ} {w0 : ℝ} (h : Insolvency.Race C G l l' m w0)
    {s₀ : C.State} {a₀ : W.Being} (ha : a₀ ∈ G) (h0 : C.welfare l s₀ a₀ < m s₀) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  refine division_any_start (G := G) h.others (fun s a ha b hb h1 h2 => ?_) (fun s => ?_) (Or.inr ⟨s₀, a₀, ha, ?_, fun b hb _ => ?_⟩)
  · rw [h.stay s a ha] at h1 ⊢; rw [h.stay s b hb] at h2 ⊢; exact ⟨h1.le, h2.le⟩
  · have hw : 0 < w0 ∨ G = ∅ := by
      rcases G.eq_empty_or_nonempty with hG | ⟨b, hb⟩
      · exact Or.inr hG
      · exact Or.inl (h.chance b hb ▸ C.chance_pos b)
    rcases hw with hw | hG
    · have e1 : ∑ b ∈ G, C.chance b * C.welfare l s b = w0 * ∑ b ∈ G, C.welfare l s b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b hb => by rw [h.chance b hb]
      have e2 : ∑ b ∈ G, C.chance b * C.welfare l' s b = w0 * (G.card * m s) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b hb => by rw [h.chance b hb, h.stay s b hb]
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (h.race_le s) hw.le
    · simp [hG]
  · rw [h.stay s₀ a₀ ha]; exact h0
  · rw [h.stay s₀ b hb]; exact h0

theorem pool_case [DecidableEq W.Being] [DecidableEq C.State] {x : W.Being → C.State → ℝ} (hP : Corporations.Pool C G l l' x) {s₀ : C.State} {b₁ b₂ : W.Being}
    (h₁ : b₁ ∈ G) (h₂ : b₂ ∈ G) (hne : x b₁ s₀ ≠ x b₂ s₀) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hc : (0 : ℝ) < G.card := by exact_mod_cast Finset.card_pos.2 ⟨b₁, h₁⟩
  have hsum : ∀ s, ∑ b ∈ G, C.welfare l s b = ∑ b ∈ G, C.welfare l' s b := fun s => by
    rw [Finset.sum_congr rfl fun b hb => hP.alone s b hb, Finset.sum_congr rfl fun b hb => hP.pooled s b hb, Finset.sum_const, nsmul_eq_mul]
    field_simp

  obtain ⟨a, ha, hlt⟩ : ∃ a ∈ G, x a s₀ < (∑ c ∈ G, x c s₀) / G.card := by
    by_contra hn
    push Not at hn
    have he : ∀ a ∈ G, x a s₀ = (∑ c ∈ G, x c s₀) / G.card := by
      have h0 : ∑ a ∈ G, (x a s₀ - (∑ c ∈ G, x c s₀) / G.card) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; field_simp; ring
      intro a ha
      have := (Finset.sum_eq_zero_iff_of_nonneg fun a ha => sub_nonneg.2 (hn a ha)).1 h0 a ha
      linarith
    exact hne ((he b₁ h₁).trans (he b₂ h₂).symm)
  refine division_any_start (G := G) (fun s b hb => (hP.others s b hb).ge) (fun s a ha b hb h1 h2 => ?_) (fun s => le_of_eq ?_)
    (Or.inr ⟨s₀, a, ha, by rw [hP.alone s₀ a ha, hP.pooled s₀ a ha]; exact hlt, fun b hb _ => by rw [hP.alone s₀ a ha, hP.pooled s₀ b hb]; exact hlt⟩)
  · rw [hP.pooled s a ha] at h1 ⊢; rw [hP.pooled s b hb] at h2 ⊢; exact ⟨h1.le, h2.le⟩
  · have e : ∀ m : C.Law, ∑ b ∈ G, C.chance b * C.welfare m s b = C.chance b₁ * ∑ b ∈ G, C.welfare m s b := fun m => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b hb => by rw [hP.equal b hb b₁ h₁]
    rw [e, e, hsum]

theorem estate_any_claims [DecidableEq W.Being] [DecidableEq C.State] {base : W.Being → ℝ} {got share : C.State → W.Being → ℝ}
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hR : ∀ s, ∀ b ∈ G, C.welfare l s b = base b + got s b)
    (hS : ∀ s, ∀ b ∈ G, C.welfare l' s b = base b + share s b)
    (hord : ∀ s, ∀ a ∈ G, ∀ b ∈ G, got s a < share s a → share s b < got s b →
      base a + got s a ≤ base b + share s b ∧ base a + share s a ≤ base b + got s b)
    (hm : ∀ s, ∑ b ∈ G, C.chance b * got s b ≤ ∑ b ∈ G, C.chance b * share s b)
    (hs : ∃ s, ∑ b ∈ G, C.chance b * got s b < ∑ b ∈ G, C.chance b * share s b) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have e : ∀ s, ∑ b ∈ G, C.chance b * C.welfare l s b = ∑ b ∈ G, C.chance b * base b + ∑ b ∈ G, C.chance b * got s b := fun s => by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b hb => by rw [hR s b hb]; ring
  have e' : ∀ s, ∑ b ∈ G, C.chance b * C.welfare l' s b = ∑ b ∈ G, C.chance b * base b + ∑ b ∈ G, C.chance b * share s b := fun s => by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b hb => by rw [hS s b hb]; ring
  refine division_any_start (G := G) hout (fun s a ha b hb h1 h2 => ?_) (fun s => by rw [e, e']; linarith [hm s])
    (Or.inl (hs.imp fun s h => by rw [e, e']; linarith))
  rw [hR s a ha, hS s a ha] at h1 ⊢
  rw [hR s b hb, hS s b hb] at h2 ⊢
  exact hord s a ha b hb (by linarith) (by linarith)

noncomputable def wS : Bool → Fin 3 → Fin 5 → ℝ := fun l _ b =>
  (if b = 0 then 0 else if b = 1 ∨ b = 2 then 5 else 0) + if l ∧ (b = 0 ∨ b = 1 ∨ b = 2) then 1 else 0

theorem numbers_race : (mk wS).Superior true false ∧ ¬ (mk wS).Justified false := by
  have h : ∀ (s : Fin 3) (b : Fin 5), wS false s b ≤ wS true s b := fun s b => by
    unfold wS; split_ifs <;> simp_all
  have r := race_any_start (C := mk wS) (G := ({0, 1, 2} : Finset (Fin 5))) (l := false) (l' := true) (win := fun _ => (0 : Fin 5)) (fun s b _ => h s b)
    (fun s b _ _ => h s b) (fun s b _ _ h2 => absurd (h s 0) (not_le.2 h2))
    (fun s => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h s b) zero_le_one)
    ⟨(0 : Fin 3), Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (h 0 b) zero_le_one)
      ⟨(0 : Fin 5), by decide, mul_lt_mul_of_pos_left (show wS false 0 0 < wS true 0 0 by norm_num [wS]) zero_lt_one⟩⟩
  exact ⟨r.1, r.2 (Set.mem_univ _)⟩

noncomputable def wE : Bool → Fin 3 → Fin 5 → ℝ := fun l _ b =>
  if b = 0 then (if l then 2 else 0) else if b = 1 then (if l then 4 else 2) else if b = 2 then (if l then 7 else 9) else 0

theorem numbers_stay : (mk wE).Superior true false ∧ ¬ (mk wE).Justified false ∧
    ¬ ∃ m : (mk wE).State → ℝ, ∀ s, ∀ b ∈ ({0, 1, 2} : Finset (Fin 5)), (mk wE).welfare true s b = m s := by
  have r := division_any_start (C := mk wE) (G := ({0, 1, 2} : Finset (Fin 5))) (l := false) (l' := true)
    (fun s b hb => by
      show wE false s b ≤ wE true s b
      have : b ≠ 0 ∧ b ≠ 1 ∧ b ≠ 2 := by simpa using hb
      simp [wE, this.1, this.2.1, this.2.2])
    (fun s a ha b hb h1 h2 => by
      change wE false s a < wE true s a at h1
      change wE true s b < wE false s b at h2
      show wE false s a ≤ wE true s b ∧ wE true s a ≤ wE false s b
      fin_cases ha <;> fin_cases hb <;>
        first
        | (exfalso; norm_num [wE] at h1; done)
        | (exfalso; norm_num [wE] at h2; done)
        | norm_num [wE])
    (fun s => by
      show ∑ b ∈ ({0, 1, 2} : Finset (Fin 5)), (1 : ℝ) * wE false s b ≤ ∑ b ∈ ({0, 1, 2} : Finset (Fin 5)), (1 : ℝ) * wE true s b
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      norm_num [wE])
    (Or.inl ⟨(0 : Fin 3), by
      show ∑ b ∈ ({0, 1, 2} : Finset (Fin 5)), (1 : ℝ) * wE false 0 b < ∑ b ∈ ({0, 1, 2} : Finset (Fin 5)), (1 : ℝ) * wE true 0 b
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      norm_num [wE]⟩)
  refine ⟨r.1, r.2 (Set.mem_univ _), fun ⟨m, h⟩ => ?_⟩
  have a := h (0 : Fin 3) (0 : Fin 5) (by decide)
  have b := h (0 : Fin 3) (1 : Fin 5) (by decide)
  change wE true 0 0 = _ at a
  change wE true 0 1 = _ at b
  norm_num [wE] at a b
  linarith

end Lex.BareAnyStart

#print axioms Lex.BareAnyStart.race_any_start
#print axioms Lex.BareAnyStart.race_any_start_case
#print axioms Lex.BareAnyStart.division_any_start
#print axioms Lex.BareAnyStart.stay_case
#print axioms Lex.BareAnyStart.pool_case
#print axioms Lex.BareAnyStart.estate_any_claims
#print axioms Lex.BareAnyStart.numbers_race
#print axioms Lex.BareAnyStart.numbers_stay
