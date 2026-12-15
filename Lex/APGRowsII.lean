import Lex.APGRows

open Finset Filter

namespace Lex
namespace APGRowsII

open Classical HybridRisk APBridge APBridgeII APCommonFactor APGRows

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem valueG_id (T : ℕ) (l : C.Law) : valueF C cap (kG C) T id (C.welfare l) = C.value T id l :=
  valueF_id T (C.welfare l)

theorem superiorFL_of_superiorFL_of_prefersFL {l₁ l₂ l₃ : C.Law} (h₁₂ : SuperiorFL C cap (kG C) l₁ l₂)
    (h₂₃ : PrefersFL C cap (kG C) l₂ l₃) : SuperiorFL C cap (kG C) l₁ l₃ := by
  obtain ⟨hp, φ, hφ, hs⟩ := h₁₂
  refine ⟨prefersF_trans hp h₂₃, φ, hφ, (hs.and h₂₃).mono fun T hT => ?_⟩
  have := hT.2 φ hφ
  linarith [hT.1]

theorem superiorFL_trans {l₁ l₂ l₃ : C.Law} (h₁₂ : SuperiorFL C cap (kG C) l₁ l₂)
    (h₂₃ : SuperiorFL C cap (kG C) l₂ l₃) : SuperiorFL C cap (kG C) l₁ l₃ :=
  superiorFL_of_superiorFL_of_prefersFL h₁₂ h₂₃.1

theorem superiorFL_irrefl (l : C.Law) : ¬ SuperiorFL C cap (kG C) l l := by
  rintro ⟨-, φ, -, h⟩
  obtain ⟨T, hT⟩ := h.exists
  exact lt_irrefl _ hT

theorem superiorFL_asymm {l l' : C.Law} (h : SuperiorFL C cap (kG C) l l') : ¬ SuperiorFL C cap (kG C) l' l :=
  fun h' => superiorFL_irrefl l (superiorFL_trans h h')

theorem not_prefersFL_of_id {l l' : C.Law} (h : ∀ᶠ T in atTop, C.value T id l' < C.value T id l) :
    ¬ PrefersFL C cap (kG C) l' l := by
  intro hp
  obtain ⟨T, h1, h2⟩ := (h.and hp).exists
  have := h2 id chooser_id
  rw [valueG_id, valueG_id] at this
  linarith

theorem not_superiorFL_of_id {l l' : C.Law} (h : ∀ᶠ T in atTop, C.value T id l' < C.value T id l) :
    ¬ SuperiorFL C cap (kG C) l' l :=
  fun hs => not_prefersFL_of_id h hs.1

theorem justifiedF_of_two {l l' : C.Law} (hl : l ∈ C.feasible) (hall : ∀ m ∈ C.feasible, m = l ∨ m = l')
    (h : ¬ SuperiorFL C cap (kG C) l' l) : JustifiedF C cap (kG C) l :=
  ⟨hl, fun m hm => by
    rcases hall m hm with rfl | rfl
    · exact superiorFL_irrefl _
    · exact h⟩

theorem justifiedF_of_superior_all {l : C.Law} (hl : l ∈ C.feasible)
    (h : ∀ m ∈ C.feasible, m ≠ l → SuperiorFL C cap (kG C) l m) : JustifiedF C cap (kG C) l :=
  ⟨hl, fun m hm hs => by
    by_cases e : m = l
    · subst e; exact superiorFL_irrefl _ hs
    · exact superiorFL_asymm (h m hm e) hs⟩

theorem justifiedF_of_id {l : C.Law} (hl : l ∈ C.feasible)
    (h : ∀ m ∈ C.feasible, m ≠ l → ∀ᶠ T in atTop, C.value T id m < C.value T id l) :
    JustifiedF C cap (kG C) l :=
  ⟨hl, fun m hm hs => by
    by_cases e : m = l
    · subst e; exact superiorFL_irrefl _ hs
    · exact not_superiorFL_of_id (h m hm e) hs⟩

def JustifiedWithinG (C : Contract W) (cap : W.Being → Prop) (S : Set C.Law) (l : C.Law) : Prop :=
  l ∈ C.feasible ∧ l ∈ S ∧ ∀ l' ∈ C.feasible, l' ∈ S → ¬ SuperiorFL C cap (kG C) l' l

theorem justifiedWithinG_iff_of_dominated {S : Set C.Law}
    (hdom : ∀ l ∈ C.feasible, l ∉ S → ∃ l' ∈ C.feasible, l' ∈ S ∧ SuperiorFL C cap (kG C) l' l) {l : C.Law} :
    JustifiedWithinG C cap S l ↔ JustifiedF C cap (kG C) l ∧ l ∈ S := by
  constructor
  · rintro ⟨hf, hS, hno⟩
    refine ⟨⟨hf, fun l' hl' hsup => ?_⟩, hS⟩
    by_cases h' : l' ∈ S
    · exact hno l' hl' h' hsup
    · obtain ⟨l'', hl'', hS'', hs''⟩ := hdom l' hl' h'
      exact hno l'' hl'' hS'' (superiorFL_trans hs'' hsup)
  · rintro ⟨⟨hf, hno⟩, hS⟩
    exact ⟨hf, hS, fun l' hl' _ => hno l' hl'⟩

theorem justifiedWithinG_of_justifiedF {S : Set C.Law} {l : C.Law} (h : JustifiedF C cap (kG C) l) (hS : l ∈ S) :
    JustifiedWithinG C cap S l :=
  ⟨h.1, hS, fun l' hl' _ => h.2 l' hl'⟩

theorem justifiedWithinG_iff_of_sep (hs : Sep C) {S : Set C.Law} {l : C.Law} :
    JustifiedWithinG C cap S l ↔ C.JustifiedWithin S l := by
  unfold JustifiedWithinG Contract.JustifiedWithin
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun l' hl' => imp_congr Iff.rfl (not_congr ?_)))
  exact ⟨superior_of_superiorG (co_of_sep hs cap l'), fun h => superiorG_of_sep cap hs h⟩

theorem justifiedWithinG_iff_of_co {S : Set C.Law} (hco : ∀ l ∈ C.feasible, l ∈ S → CO C cap l) {l : C.Law}
    (hl : l ∈ S → CO C cap l) :
    JustifiedWithinG C cap S l ↔ C.JustifiedWithin S l := by
  unfold JustifiedWithinG Contract.JustifiedWithin
  refine ⟨fun ⟨hf, hS, h⟩ => ⟨hf, hS, fun l' hl' hS' hs => h l' hl' hS' (superiorG_of_co cap hs (hl hS))⟩,
    fun ⟨hf, hS, h⟩ => ⟨hf, hS, fun l' hl' hS' hs => h l' hl' hS' (superior_of_superiorG (hco l' hl' hS') hs)⟩⟩

def BeingDom (C : Contract W) (w w' : C.State → W.Being → ℝ) (b : W.Being) : Prop :=
  ∀ φ, Chooser φ →
    ∑ s ∈ C.states, C.prob s * φ (w' s b) ≤ ∑ s ∈ C.states, C.prob s * φ (w s b) ∧
    ∑ s ∈ C.states, C.prob s * φ (cmean C (kG C) w' s b) ≤ ∑ s ∈ C.states, C.prob s * φ (cmean C (kG C) w s b)

theorem posF_le_of_beingDom {w w' : C.State → W.Being → ℝ} {b : W.Being} (h : BeingDom C w w' b) {φ : ℝ → ℝ}
    (hφ : Chooser φ) : posF C cap (kG C) φ w' b ≤ posF C cap (kG C) φ w b := by
  unfold posF
  split_ifs
  · exact (h φ hφ).2
  · exact (h φ hφ).1

theorem valueF_le_of_beingDom {w w' : C.State → W.Being → ℝ} (h : ∀ b, BeingDom C w w' b) {φ : ℝ → ℝ}
    (hφ : Chooser φ) (T : ℕ) : valueF C cap (kG C) T φ w' ≤ valueF C cap (kG C) T φ w :=
  Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (posF_le_of_beingDom (h b) hφ) (C.chance_pos b).le

theorem prefersFL_of_beingDom {l l' : C.Law} (h : ∀ b, BeingDom C (C.welfare l) (C.welfare l') b) :
    PrefersFL C cap (kG C) l l' :=
  Filter.Eventually.of_forall fun T _ hφ => valueF_le_of_beingDom h hφ T

theorem superiorFL_of_beingDom {l l' : C.Law} (h : ∀ b, BeingDom C (C.welfare l) (C.welfare l') b)
    (hid : ∀ᶠ T in atTop, C.value T id l' < C.value T id l) : SuperiorFL C cap (kG C) l l' :=
  ⟨prefersFL_of_beingDom h, id, chooser_id, hid.mono fun T hT => by rw [valueG_id, valueG_id]; exact hT⟩

theorem not_justifiedFL_of_beingDom {l l' : C.Law} (hf : l ∈ C.feasible)
    (h : ∀ b, BeingDom C (C.welfare l) (C.welfare l') b)
    (hid : ∀ᶠ T in atTop, C.value T id l' < C.value T id l) : ¬ JustifiedF C cap (kG C) l' :=
  fun hj => hj.2 l hf (superiorFL_of_beingDom h hid)

theorem post_le_cmean {φ : ℝ → ℝ} (hφ : Chooser φ) (w : C.State → W.Being → ℝ) (b : W.Being) :
    ∑ s ∈ C.states, C.prob s * φ (w s b) ≤ ∑ s ∈ C.states, C.prob s * φ (cmean C (kG C) w s b) := by
  have := post_le_posF (C := C) (cap := fun _ => True) (κ := kG C) hφ w b
  simpa only [posF, ite_true] using this

theorem cmean_mono {w w' : C.State → W.Being → ℝ} {b : W.Being} (h : ∀ s, w' s b ≤ w s b) (s : C.State) :
    cmean C (kG C) w' s b ≤ cmean C (kG C) w s b := by
  unfold cmean
  have hpos : 0 < ∑ s' ∈ C.states.filter (fun s' => kG C b s' = kG C b s), C.prob s' :=
    Finset.sum_pos (fun x _ => C.prob_pos x) ⟨s, Finset.mem_filter.2 ⟨C.mem_states s, rfl⟩⟩
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (C.prob_pos x).le) hpos.le

theorem beingDom_of_conduct {w w' : C.State → W.Being → ℝ} {b : W.Being} (hc : ConductOnly C w' b)
    (h : ∀ φ, Chooser φ → ∑ s ∈ C.states, C.prob s * φ (w' s b) ≤ ∑ s ∈ C.states, C.prob s * φ (w s b)) :
    BeingDom C w w' b := fun φ hφ => by
  refine ⟨h φ hφ, ?_⟩
  have e : ∀ s, cmean C (kG C) w' s b = w' s b := cmean_of_onFactor (onFactorG_of_conduct hc)
  simp only [e]
  exact (h φ hφ).trans (post_le_cmean hφ w b)

theorem beingDom_of_cmean_le {w w' : C.State → W.Being → ℝ} {b : W.Being}
    (h : ∀ φ, Chooser φ → ∑ s ∈ C.states, C.prob s * φ (w' s b) ≤ ∑ s ∈ C.states, C.prob s * φ (w s b))
    (hm : ∀ s, cmean C (kG C) w' s b ≤ cmean C (kG C) w s b) : BeingDom C w w' b := fun φ hφ =>
  ⟨h φ hφ, Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hm s)) (C.prob_pos s).le⟩

theorem beingDom_of_le {w w' : C.State → W.Being → ℝ} {b : W.Being} (h : ∀ s, w' s b ≤ w s b) :
    BeingDom C w w' b :=
  beingDom_of_cmean_le (fun _ hφ => Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h s))
    (C.prob_pos s).le) (cmean_mono h)

theorem beingDom_of_eq {w w' : C.State → W.Being → ℝ} {b : W.Being} (h : ∀ s, w' s b = w s b) :
    BeingDom C w w' b :=
  beingDom_of_le fun s => (h s).le

end APGRowsII
end Lex
