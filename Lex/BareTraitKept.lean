import Lex.TraitOrder

namespace Lex.BareTraitKept

open Contract MinCascade Finset Filter

variable {W : World} {C : Contract W} {compt : C.State → W.Being → Prop} {t : ℝ} {lT lB : C.Law}

theorem not_preferred_of_more (h : ∃ᶠ T in atTop, C.value T id lB < C.value T id lT) : ¬ PrefersP C (C.welfare lB) (C.welfare lT) := fun hp => by
  obtain ⟨T, h1, h2⟩ := (h.and_eventually hp).exists
  exact absurd (h2 id chooser_id) (not_le.2 h1)

theorem not_preferred_of_low {z : ℝ} (hz : ∀ s b, z ≤ C.welfare lB s b) {s₀ : C.State} {b₀ : W.Being} (hlow : C.welfare lT s₀ b₀ < z) :
    ¬ PrefersP C (C.welfare lT) (C.welfare lB) := fun hp => by
  obtain ⟨T, h1, h2⟩ := (hp.and (eventually_ge_atTop (W.gen b₀))).exists
  refine absurd (h1 _ (chooser_min z)) (not_le.2 ?_)
  unfold valueP
  refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => ?_) ⟨s₀, C.mem_states s₀, Finset.sum_lt_sum (fun b _ => ?_) ⟨b₀, W.mem_upto.2 h2, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (le_min (hz s b) le_rfl)) (C.weight_pos s b).le
  · exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (le_min (hz s₀ b) le_rfl)) (C.weight_pos s₀ b).le
  · exact mul_lt_mul_of_pos_left ((min_le_left _ _).trans_lt (hlow.trans_le (le_min (hz s₀ b₀) le_rfl))) (C.weight_pos s₀ b₀)

theorem not_preferred_of_short {l l' : C.Law} {z : ℝ} (h : ∃ᶠ T in atTop, C.value T (fun v => min v z) l < C.value T (fun v => min v z) l') : ¬ PrefersP C (C.welfare l) (C.welfare l') := fun hp => by
  obtain ⟨T, h1, h2⟩ := (h.and_eventually hp).exists
  exact absurd (h2 _ (chooser_min z)) (not_le.2 h1)

theorem failed_not_alone_short (hfree : ∀ b x, C.free lB b x) (hRB : RightsTest C lB) (hfl : Floor C t lT → Floor C t lB)
    (hfail : ¬ FreedomTest C compt lT ∨ ¬ RightsTest C lT ∨ (Floor C t lB ∧ ¬ Floor C t lT)) {z : ℝ}
    (hmore : ∃ᶠ T in atTop, C.value T (fun v => min v z) lB < C.value T (fun v => min v z) lT) :
    (¬ SuperiorP C (negS C lT) (negS C lB) → OrderOfDecision C id {lB, lT} compt t = {lB}) ∧
      (SuperiorP C (negS C lT) (negS C lB) → OrderOfDecision C id {lB, lT} compt t = {lB, lT}) :=
  TraitThreshold.kept_of_failed hfree hRB hfl hfail (not_preferred_of_short hmore)

theorem failed_not_alone (hfree : ∀ b x, C.free lB b x) (hRB : RightsTest C lB) (hfl : Floor C t lT → Floor C t lB)
    (hfail : ¬ FreedomTest C compt lT ∨ ¬ RightsTest C lT ∨ (Floor C t lB ∧ ¬ Floor C t lT))
    (hmore : ∃ᶠ T in atTop, C.value T id lB < C.value T id lT) :
    (¬ SuperiorP C (negS C lT) (negS C lB) → OrderOfDecision C id {lB, lT} compt t = {lB}) ∧
      (SuperiorP C (negS C lT) (negS C lB) → OrderOfDecision C id {lB, lT} compt t = {lB, lT}) :=
  TraitThreshold.kept_of_failed hfree hRB hfl hfail (not_preferred_of_more hmore)

theorem open_decided (hfree : ∀ b x, C.free lB b x) (hRB : RightsTest C lB) (hfl : Floor C t lT ↔ Floor C t lB) (hFT : FreedomTest C compt lT) (hRT : RightsTest C lT)
    (hmore : ∃ᶠ T in atTop, C.value T id lB < C.value T id lT) {z : ℝ} (hz : ∀ s b, z ≤ C.welfare lB s b) {s₀ : C.State} {b₀ : W.Being} (hlow : C.welfare lT s₀ b₀ < z) :
    (SuperiorP C (negS C lT) (negS C lB) → OrderOfDecision C id {lT, lB} compt t = {lT}) ∧
      (SuperiorP C (negS C lB) (negS C lT) → OrderOfDecision C id {lT, lB} compt t = {lB}) ∧
      (¬ SuperiorP C (negS C lT) (negS C lB) → ¬ SuperiorP C (negS C lB) (negS C lT) → OrderOfDecision C id {lT, lB} compt t = {lT, lB}) := by
  have n1 := not_preferred_of_low hz hlow
  have n2 := not_preferred_of_more hmore
  obtain ⟨h1, h2, h3⟩ := CrossingLottery.curb_freedom_passes (t := t) hFT hfree (iff_of_true hRT hRB)
  exact ⟨fun h => (h1 h n2).1 (or_iff_not_imp_right.2 fun e => hfl.2 (not_not.1 e)),
    fun h => (h2 h n1).1 (or_iff_not_imp_right.2 fun e => hfl.1 (not_not.1 e)), fun h h' => (h3 h h').1 hfl⟩

theorem open_decided_short (hfree : ∀ b x, C.free lB b x) (hRB : RightsTest C lB) (hfl : Floor C t lT ↔ Floor C t lB) (hFT : FreedomTest C compt lT) (hRT : RightsTest C lT) {z₁ z₂ : ℝ}
    (hT : ∃ᶠ T in atTop, C.value T (fun v => min v z₁) lB < C.value T (fun v => min v z₁) lT) (hB : ∃ᶠ T in atTop, C.value T (fun v => min v z₂) lT < C.value T (fun v => min v z₂) lB) :
    (SuperiorP C (negS C lT) (negS C lB) → OrderOfDecision C id {lT, lB} compt t = {lT}) ∧
      (SuperiorP C (negS C lB) (negS C lT) → OrderOfDecision C id {lT, lB} compt t = {lB}) ∧
      (¬ SuperiorP C (negS C lT) (negS C lB) → ¬ SuperiorP C (negS C lB) (negS C lT) → OrderOfDecision C id {lT, lB} compt t = {lT, lB}) := by
  have n1 := not_preferred_of_short hB
  have n2 := not_preferred_of_short hT
  obtain ⟨h1, h2, h3⟩ := CrossingLottery.curb_freedom_passes (t := t) hFT hfree (iff_of_true hRT hRB)
  exact ⟨fun h => (h1 h n2).1 (or_iff_not_imp_right.2 fun e => hfl.2 (not_not.1 e)),
    fun h => (h2 h n1).1 (or_iff_not_imp_right.2 fun e => hfl.1 (not_not.1 e)), fun h h' => (h3 h h').1 hfl⟩

end Lex.BareTraitKept

#print axioms Lex.BareTraitKept.not_preferred_of_more
#print axioms Lex.BareTraitKept.not_preferred_of_low
#print axioms Lex.BareTraitKept.failed_not_alone
#print axioms Lex.BareTraitKept.open_decided
#print axioms Lex.BareTraitKept.not_preferred_of_short
#print axioms Lex.BareTraitKept.failed_not_alone_short
#print axioms Lex.BareTraitKept.open_decided_short
