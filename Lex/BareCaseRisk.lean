import Lex.BareAtLeast
import Lex.APCommonFactor

namespace Lex.BareCaseRisk

open Contract Finset Filter BareAtLeast HybridRisk APCommonFactor

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem ex_mono {w w' : C.State → W.Being → ℝ} (h : ∀ s b, w s b ≤ w' s b) (b : W.Being) : ex C w b ≤ ex C w' b :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s b) (C.prob_pos s).le

theorem valueH_mono {w w' : C.State → W.Being → ℝ} (h : ∀ s b, w s b ≤ w' s b) {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ) :
    valueH C cap T φ w ≤ valueH C cap T φ w' := by
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
  unfold HybridRisk.pos
  split_ifs
  · exact hφ.1 (ex_mono h b)
  · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h s b)) (C.prob_pos s).le

theorem prefersH_mono {u v u' v' : C.State → W.Being → ℝ} (h : PrefersH C cap u v) (hu : ∀ s b, u s b ≤ u' s b)
    (hv : ∀ s b, v' s b ≤ v s b) : PrefersH C cap u' v' :=
  h.mono fun T hT φ hφ => ((valueH_mono hv hφ T).trans (hT φ hφ)).trans (valueH_mono hu hφ T)

section Factor

variable {K : Type*} [DecidableEq K] {κ : W.Being → C.State → K}

theorem cmean_mono {w w' : C.State → W.Being → ℝ} (h : ∀ s b, w s b ≤ w' s b) (s : C.State) (b : W.Being) :
    cmean C κ w s b ≤ cmean C κ w' s b := by
  unfold cmean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (h s' b) (C.prob_pos s').le)
    (Finset.sum_nonneg fun s' _ => (C.prob_pos s').le)

theorem valueF_mono {w w' : C.State → W.Being → ℝ} (h : ∀ s b, w s b ≤ w' s b) {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ) :
    valueF C cap κ T φ w ≤ valueF C cap κ T φ w' := by
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
  unfold posF
  split_ifs
  · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (cmean_mono h s b)) (C.prob_pos s).le
  · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h s b)) (C.prob_pos s).le

theorem prefersF_mono {u v u' v' : C.State → W.Being → ℝ} (h : PrefersF C cap κ u v) (hu : ∀ s b, u s b ≤ u' s b)
    (hv : ∀ s b, v' s b ≤ v s b) : PrefersF C cap κ u' v' :=
  h.mono fun T hT φ hφ => ((valueF_mono hv hφ T).trans (hT φ hφ)).trans (valueF_mono hu hφ T)

end Factor

open Classical in

theorem liberty_beats_mandate {b : W.Being} (hb : cap b) {wL wM : C.State → W.Being → ℝ}
    (ho : ∀ s a, a ≠ b → wM s a ≤ wL s a) (hown : ex C wM b ≤ ex C wL b) : PrefersH C cap wL wM := by
  let u : C.State → W.Being → ℝ := fun s a => if a = b then wL s b else wM s a
  have hu : ∀ s a, a ≠ b → u s a = wM s a := fun s a h => ite_eq_right h
  have e : ex C u b = ex C wL b := Finset.sum_congr rfl fun s _ => by
    show _ * (if b = b then _ else _) = _; rw [ite_eq_left rfl]
  refine prefersH_mono ((prefersH_own_iff (w := u) (w' := wM) hb hu).2 (by rw [e]; exact hown)) (fun s a => ?_) fun _ _ => le_rfl
  by_cases h : a = b
  · subst h; show (if a = a then _ else _) ≤ _; rw [ite_eq_left rfl]
  · rw [hu s a h]; exact ho s a h

theorem own_risk_excused {b : W.Being} (hb : cap b) {w w' : C.State → W.Being → ℝ}
    (ho : ∀ s a, a ≠ b → w' s a ≤ w s a) {w₀ : ℝ} (hsure : ∀ s, w' s b ≤ w₀)
    (hmean : (∑ s ∈ C.states, C.prob s) * w₀ ≤ ex C w b) : PrefersH C cap w w' :=
  liberty_beats_mandate hb ho (le_trans (by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hsure s) (C.prob_pos s).le) hmean)

open Classical in

theorem own_risk_not_excused {b : W.Being} (hb : cap b) {w w' : C.State → W.Being → ℝ}
    (ho : ∀ s a, a ≠ b → w s a ≤ w' s a) (hlt : ex C w b < ex C w' b) : ¬ PrefersH C cap w w' := by
  intro h
  let u : C.State → W.Being → ℝ := fun s a => if a = b then w s b else w' s a
  have hu : ∀ s a, a ≠ b → u s a = w' s a := fun s a h => ite_eq_right h
  have e : ex C u b = ex C w b := Finset.sum_congr rfl fun s _ => by
    show _ * (if b = b then _ else _) = _; rw [ite_eq_left rfl]
  have h' : PrefersH C cap u w' := prefersH_mono h (fun s a => by
    by_cases h : a = b
    · subst h; show _ ≤ (if a = a then _ else _); rw [ite_eq_left rfl]
    · rw [hu s a h]; exact ho s a h) fun _ _ => le_rfl
  have := (prefersH_own_iff (w := u) (w' := w') hb hu).1 h'
  rw [e] at this
  exact absurd this (not_le.2 hlt)

open Classical in

theorem own_risk_f_not_excused {K : Type*} [DecidableEq K] {κ : W.Being → C.State → K} {b : W.Being} {w w' : C.State → W.Being → ℝ}
    (hcase : ∀ u : C.State → W.Being → ℝ, (∀ s, u s b = w s b) → OwnPair C b u w' → ¬ PrefersF C cap κ u w')
    (ho : ∀ s a, a ≠ b → w s a ≤ w' s a) : ¬ PrefersF C cap κ w w' := by
  intro h
  let u : C.State → W.Being → ℝ := fun s a => if a = b then w s b else w' s a
  have hu : ∀ s a, a ≠ b → u s a = w' s a := fun s a h => ite_eq_right h
  refine hcase u (fun s => ite_eq_left rfl) hu (prefersF_mono h (fun s a => ?_) fun _ _ => le_rfl)
  by_cases h : a = b
  · subst h; show _ ≤ (if a = a then _ else _); rw [ite_eq_left rfl]
  · rw [hu s a h]; exact ho s a h

theorem split_of_low_gainer {l l' : C.Law} (S : Finset W.Being) (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (hsum : BareAnyTwo.net C S (C.welfare l') (C.welfare l) < 0) {s₀ : C.State} {b₀ : W.Being} (hb : b₀ ∈ S)
    (hgain : C.welfare l s₀ b₀ < C.welfare l' s₀ b₀)
    (hlow : ∀ s, ∀ b ∈ S, C.welfare l' s b < C.welfare l s b → C.welfare l s₀ b₀ < C.welfare l' s b) :
    ¬ C.Prefers l' l ∧ ¬ C.Prefers l l' := by
  classical
  refine ⟨fun h => absurd (BareAnyTwo.net_nonneg_of_prefersP ho h) (not_le.2 hsum), fun h => ?_⟩
  let F : Finset (C.State × W.Being) := insert (s₀, b₀) ((C.states ×ˢ S).filter fun i => C.welfare l' i.1 i.2 < C.welfare l i.1 i.2)
  have hF : F.Nonempty := insert_nonempty _ _
  let k := F.inf' hF fun i => C.welfare l' i.1 i.2
  have hk : C.welfare l s₀ b₀ < k := (Finset.lt_inf'_iff hF).2 fun i hi => by
    rcases mem_insert.1 hi with rfl | hi
    · exact hgain
    · obtain ⟨h1, h2⟩ := mem_filter.1 hi
      exact hlow i.1 i.2 (mem_product.1 h1).2 h2
  have hk0 : k ≤ C.welfare l' s₀ b₀ := Finset.inf'_le (fun i : C.State × W.Being => C.welfare l' i.1 i.2) (mem_insert_self _ _)
  have caps := (BareAnyTwo.prefersP_iff_caps (C := C) (S := S) (u := C.welfare l) (v := C.welfare l')
    fun s b hbS => (ho s b hbS).symm).1 h k
  refine absurd caps (not_le.2 (Finset.sum_lt_sum (fun i hi => ?_) ⟨(s₀, b₀), mem_product.2 ⟨C.mem_states _, hb⟩, ?_⟩))
  · refine mul_le_mul_of_nonneg_left ?_ (C.weight_pos i.1 i.2).le
    rcases le_or_gt (C.welfare l i.1 i.2) (C.welfare l' i.1 i.2) with h1 | h1
    · exact min_le_min_right _ h1
    · have : k ≤ C.welfare l' i.1 i.2 := Finset.inf'_le (fun i : C.State × W.Being => C.welfare l' i.1 i.2)
        (mem_insert_of_mem (mem_filter.2 ⟨hi, h1⟩))
      rw [min_eq_right this]; exact min_le_right _ _
  · refine mul_lt_mul_of_pos_left ?_ (C.weight_pos s₀ b₀)
    show min (C.welfare l s₀ b₀) k < min (C.welfare l' s₀ b₀) k
    rw [min_eq_left hk.le, min_eq_right hk0]; exact hk

end Lex.BareCaseRisk

#print axioms Lex.BareCaseRisk.prefersH_mono
#print axioms Lex.BareCaseRisk.prefersF_mono
#print axioms Lex.BareCaseRisk.liberty_beats_mandate
#print axioms Lex.BareCaseRisk.own_risk_excused
#print axioms Lex.BareCaseRisk.own_risk_not_excused
#print axioms Lex.BareCaseRisk.own_risk_f_not_excused
#print axioms Lex.BareCaseRisk.split_of_low_gainer
