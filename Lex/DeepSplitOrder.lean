import Lex.CrossingLottery
import Lex.RuleResidues

open Filter

namespace Lex.DeepSplitOrder

open Contract MinCascade OrdinalSuffering

variable {W : World} {C : Contract W}
variable {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ} {a b : C.Law}

theorem value_le_of_net (hnet : ∀ᶠ T in atTop, 0 < netGain C b a T) :
    ∀ᶠ T in atTop, C.value T id a ≤ C.value T id b :=
  hnet.mono fun T hT => by
    have e := value_id_sub (C := C) b a T
    linarith

theorem not_all_prefer_ban (hnet : ∀ᶠ T in atTop, 0 < netGain C b a T) :
    ¬ PrefersP C (C.welfare a) (C.welfare b) := fun h => by
  obtain ⟨T, h1, h2⟩ := ((h.apply id chooser_id).and hnet).exists
  have e := value_id_sub (C := C) b a T
  have h1' : C.value T id b ≤ C.value T id a := h1
  linarith

theorem not_all_prefer_perm {lo hi : ℝ} (hB : Banded C b a lo hi) (hd : RuleResidues.DeepestLoss C b a lo) :
    ¬ PrefersP C (C.welfare b) (C.welfare a) := fun h => by
  obtain ⟨T, h1, h2⟩ := ((h.apply _ (chooser_min lo)).and (RuleResidues.cautious_prefers_ban hB hd)).exists
  have h1' : C.value T (fun x => min x lo) a ≤ C.value T (fun x => min x lo) b := h1
  linarith

theorem deep_split_kept {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : lift a p x = b)
    (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    {lo hi : ℝ} (hB : Banded C b a lo hi) (hd : RuleResidues.DeepestLoss C b a lo)
    (hnet : ∀ᶠ T in atTop, 0 < netGain C b a T) (ha : Floor C t a) (hb : ¬ Floor C t b) :
    OrderOfDecision C id {a, b} compt lift t = {a, b} := by
  obtain ⟨h1, h2⟩ := CrossingLottery.curb_lottery_free (compt := compt) (t := t) hx hl hf hfb hR
    (value_le_of_net hnet)
  by_cases hs : SuperiorP C (negS C a) (negS C b)
  · exact h1 hs (not_all_prefer_perm hB hd)
  · exact (h2 hs fun _ => not_all_prefer_ban hnet).2 ha hb

theorem deep_split_other_floor {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : lift a p x = b)
    (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    {lo hi : ℝ} (hB : Banded C b a lo hi) (hd : RuleResidues.DeepestLoss C b a lo)
    (hnet : ∀ᶠ T in atTop, 0 < netGain C b a T) (hfl : Floor C t b ∨ ¬ Floor C t a) :
    (SuperiorP C (negS C a) (negS C b) → OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
      (¬ SuperiorP C (negS C a) (negS C b) → OrderOfDecision C id {a, b} compt lift t = {b}) := by
  obtain ⟨h1, h2⟩ := CrossingLottery.curb_lottery_free (compt := compt) (t := t) hx hl hf hfb hR
    (value_le_of_net hnet)
  exact ⟨fun hs => h1 hs (not_all_prefer_perm hB hd), fun hs => (h2 hs fun _ => not_all_prefer_ban hnet).1 hfl⟩

theorem floor_sep (ha : ∀ s y, t ≤ C.welfare a s y) {s₀ : C.State} {y₀ : W.Being} (h0 : C.welfare b s₀ y₀ < t) :
    Floor C t a ∧ ¬ Floor C t b :=
  ⟨ha, fun h => absurd (h s₀ y₀) (not_le.2 h0)⟩

theorem deep_split_decided {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : lift a p x = b)
    (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    {lo hi : ℝ} (hB : Banded C b a lo hi) (hd : RuleResidues.DeepestLoss C b a lo)
    (hnet : ∀ᶠ T in atTop, 0 < netGain C b a T) (ha : ∀ s y, t ≤ C.welfare a s y) {s₀ : C.State} {y₀ : W.Being}
    (h0 : C.welfare b s₀ y₀ < t) :
    OrderOfDecision C id {a, b} compt lift t = {a, b} :=
  let ⟨hA, hB'⟩ := floor_sep ha h0
  deep_split_kept hx hl hf hfb hR hB hd hnet hA hB'

end Lex.DeepSplitOrder
