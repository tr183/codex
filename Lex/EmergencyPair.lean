import Lex.WeightedSides
import Lex.OrdinalSuffering
import Lex.RangeInteriors

open Filter

namespace Lex.EmergencyPair

open AlikeReading (RightsTestR)
open Contract MinCascade Finset WeightedSides
open WithheldPower (Split SparesMore)

variable {W : World} {C : Contract W}

structure LossPair (C : Contract W) (act no : C.Law) (F P : C.State → Finset W.Being) (a b D H : ℝ) : Prop where
  wel : Sides C (C.welfare act) (C.welfare no) F P (a - D) b a (b - H)
  suf : Sides C (negS C act) (negS C no) F P (-D) 0 0 (-H)

variable {act no : C.Law} {F P : C.State → Finset W.Being} {a b D H t : ℝ}

theorem LossPair.symm (h : LossPair C act no F P a b D H) : LossPair C no act P F b a H D :=
  ⟨h.wel.symm, h.suf.symm⟩

def Lesser (C : Contract W) (F P : C.State → Finset W.Being) (D H : ℝ) : Prop :=
  D ≤ H ∧ mass C F * D ≤ mass C P * H ∧ ¬ (H ≤ D ∧ mass C P * H ≤ mass C F * D)

theorem LossPair.suffering_prefers_iff (h : LossPair C act no F P a b D H) (hF : 0 < mass C F) (hD : 0 < D)
    (hH : 0 < H) : PrefersP C (negS C act) (negS C no) ↔ D ≤ H ∧ mass C F * D ≤ mass C P * H := by
  rw [h.suf.prefersP_iff hF (by linarith) (by linarith), min_self, zero_sub, zero_sub, neg_neg, neg_neg, neg_le_neg_iff]

theorem LossPair.spares_iff (h : LossPair C act no F P a b D H) (hF : 0 < mass C F) (hP : 0 < mass C P) (hD : 0 < D)
    (hH : 0 < H) : SuperiorP C (negS C act) (negS C no) ↔ Lesser C F P D H := by
  rw [h.suf.superiorP_iff, h.suffering_prefers_iff hF hD hH, h.symm.suffering_prefers_iff hP hH hD, and_assoc]
  exact Iff.rfl

theorem LossPair.spares_iff' (h : LossPair C act no F P a b D H) (hF : 0 < mass C F) (hP : 0 < mass C P) (hD : 0 < D)
    (hH : 0 < H) : SuperiorP C (negS C no) (negS C act) ↔ Lesser C P F H D := h.symm.spares_iff hP hF hH hD

theorem LossPair.prefers_iff (h : LossPair C act no F P a b D H) (hF : 0 < mass C F) (hD : 0 < D) (hH : 0 < H) :
    C.Prefers act no ↔ b - H ≤ a - D ∧ mass C F * D ≤ mass C P * (min b a - (b - H)) := by
  have := WeightedSides.prefers_iff (a := act) (b := no) h.wel hF (by linarith) (by linarith)
  rwa [sub_sub_cancel] at this

theorem LossPair.prefers_iff_of_level (h : LossPair C act no F P a a D H) (hF : 0 < mass C F) (hD : 0 < D)
    (hH : 0 < H) : C.Prefers act no ↔ D ≤ H ∧ mass C F * D ≤ mass C P * H := by
  rw [h.prefers_iff hF hD hH, min_self, sub_sub_cancel]
  exact and_congr_left fun _ => ⟨fun k => by linarith, fun k => by linarith⟩

theorem LossPair.superior_iff_of_level (h : LossPair C act no F P a a D H) (hF : 0 < mass C F) (hP : 0 < mass C P)
    (hD : 0 < D) (hH : 0 < H) :
    (C.Superior act no ↔ Lesser C F P D H) ∧ (C.Superior no act ↔ Lesser C P F H D) := by
  have e1 := h.prefers_iff_of_level hF hD hH
  have e2 := h.symm.prefers_iff_of_level hP hH hD
  rw [WeightedSides.superior_iff_not (a := act) (b := no) h.wel, WeightedSides.superior_iff_not (a := no) (b := act)
    h.symm.wel, e1, e2, and_assoc, and_assoc]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem LossPair.superior_of_lower (h : LossPair C act no F P a b D D) (hF : 0 < mass C F) (hP : 0 < mass C P)
    (hD : 0 < D) (he : mass C F = mass C P) (hab : b < a) : C.Superior act no := by
  rw [WeightedSides.superior_iff_not (a := act) (b := no) h.wel, h.prefers_iff hF hD hD,
    h.symm.prefers_iff hP hD hD, min_eq_left hab.le, he]
  exact ⟨⟨by linarith, by rw [sub_sub_cancel]⟩, fun k => absurd k.1 (by linarith)⟩

theorem LossPair.corner (h : LossPair C act no F P a a D D) (hF : 0 < mass C F) (hP : 0 < mass C P) (hD : 0 < D)
    (he : mass C F = mass C P) : C.Prefers act no ∧ C.Prefers no act :=
  ⟨(h.prefers_iff_of_level hF hD hD).2 ⟨le_rfl, by rw [he]⟩,
    (h.symm.prefers_iff_of_level hP hD hD).2 ⟨le_rfl, by rw [he]⟩⟩

theorem LossPair.not_prefers_of_total (h : LossPair C act no F P a b D H) (ht : mass C P * H < mass C F * D) :
    ¬ C.Prefers act no :=
  h.wel.symm.not_prefersP_of_total (by rw [sub_sub_cancel, sub_sub_cancel]; exact ht)

open Classical in

noncomputable def during (G : C.State → Prop) (U : Finset W.Being) (s : C.State) : Finset W.Being := if G s then U else ∅

theorem mass_during (G : C.State → Prop) (U : Finset W.Being) :
    mass C (during G U) = WeightedSides.chanceOf C G * ∑ x ∈ U, C.chance x := by
  classical
  unfold WeightedSides.mass WeightedSides.chanceOf
  rw [sum_mul, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  unfold during
  by_cases h : G s
  · simp [h, mul_sum]
  · simp [h]

theorem mass_always (U : Finset W.Being) :
    mass C (fun _ => U) = (∑ s ∈ C.states, C.prob s) * ∑ x ∈ U, C.chance x := by
  unfold WeightedSides.mass; rw [sum_mul]; exact sum_congr rfl fun s _ => by rw [mul_sum]

theorem threshold_iff {q u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hD : 0 < D) (hH : 0 < H) :
    (1 - q) * u * D ≤ q * v * H ↔ D * u / (D * u + H * v) ≤ q := by
  rw [div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem threshold_always_iff {q u v : ℝ} (hv : 0 < v) (hH : 0 < H) : u * D ≤ q * v * H ↔ D * u / (H * v) ≤ q := by
  rw [div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

variable {compt : C.State → W.Being → Prop}

theorem LossPair.act_kept (h : LossPair C act no F P a b D H) (hF : 0 < mass C F) (hP : 0 < mass C P) (hD : 0 < D)
    (hH : 0 < H) (hfa : ∀ x y, C.free act x y) (hR : RightsTest C act ↔ RightsTest C no) (hl : Lesser C F P D H)
    (hx : ¬ C.Prefers no act) :
    ((Floor C t act ∨ ¬ Floor C t no) → OrderOfDecision C id {act, no} compt t = {act}) ∧
      (Floor C t no → ¬ Floor C t act → OrderOfDecision C id {act, no} compt t = {act, no}) :=
  OrdinalSuffering.plain_sup hfa hR ((h.spares_iff hF hP hD hH).2 hl) hx

theorem LossPair.no_kept (h : LossPair C act no F P a b D H) (hF : 0 < mass C F) (hP : 0 < mass C P) (hD : 0 < D)
    (hH : 0 < H) (hfn : ∀ x y, C.free no x y) (hR : RightsTest C act ↔ RightsTest C no) (hl : Lesser C P F H D)
    (hx : ¬ C.Prefers act no) :
    ((Floor C t no ∨ ¬ Floor C t act) → OrderOfDecision C id {act, no} compt t = {no}) ∧
      (Floor C t act → ¬ Floor C t no → OrderOfDecision C id {act, no} compt t = {act, no}) := by
  have := h.symm.act_kept (compt := compt) (t := t) hP hF hH hD hfn hR.symm hl hx
  rwa [Set.pair_comm no act] at this

theorem LossPair.neither_verdict (h : LossPair C act no F P a b D H) (hF : 0 < mass C F) (hP : 0 < mass C P)
    (hD : 0 < D) (hH : 0 < H) (hfa : ∀ x y, C.free act x y) (hfn : ∀ x y, C.free no x y)
    (hR : RightsTest C act ↔ RightsTest C no) (h1 : ¬ Lesser C F P D H) (h2 : ¬ Lesser C P F H D) :
    ((Floor C t act ↔ Floor C t no) → OrderOfDecision C id {act, no} compt t = {act, no}) ∧
      (Floor C t act → ¬ Floor C t no → OrderOfDecision C id {act, no} compt t = {act}) ∧
      (Floor C t no → ¬ Floor C t act → OrderOfDecision C id {act, no} compt t = {no}) := by
  have n1 := fun k => h1 ((h.spares_iff hF hP hD hH).1 k)
  have n2 := fun k => h2 ((h.spares_iff' hF hP hD hH).1 k)
  have k1 := OrdinalSuffering.plain_neither (compt := compt) (t := t) hfa hfn hR n1 n2
  have k2 := OrdinalSuffering.plain_neither (compt := compt) (t := t) hfn hfa hR.symm n2 n1
  refine ⟨k1.1, k1.2, fun x y => ?_⟩
  rw [Set.pair_comm]; exact k2.2 x y

theorem free_alone_kept {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {l l' : C.Law}
    (hf : FreedomTest C compt l) (hf' : ¬ FreedomTest C compt l')
    (hR : RightsTestR C A l ↔ RightsTestR C A l') :
    l ∈ OrderOfDecision C A {l, l'} compt t ∧ (l' ∈ OrderOfDecision C A {l, l'} compt t ↔
      (SufferingTest C A {l, l'} l' ∧ ¬ SufferingTest C A {l, l'} l) ∨ (Floor C t l' ∧ ¬ Floor C t l)) := by
  rw [WithheldPower.mem_od_pair_four, WithheldPower.mem_od_pair_four']
  refine ⟨Or.inl (Or.inr (Or.inl ⟨hf, hf'⟩)), ?_⟩
  constructor
  · rintro ((k | k | k | k) | k)
    · exact Or.inl k
    · exact absurd k.1 hf'
    · exact absurd (hR.2 k.1) k.2
    · exact Or.inr k
    · exact absurd (k.2.1 hf) hf'
  · rintro (k | k)
    · exact Or.inl (Or.inl k)
    · exact Or.inl (Or.inr (Or.inr (Or.inr k)))

theorem LossPair.floor_of_low (h : LossPair C act no F P a b D H) (hD : 0 < D)
    (hlow : ∃ s x, C.welfare act s x ≤ b - H) (hf : Floor C t act) : Floor C t no := by
  obtain ⟨s₀, x₀, h0⟩ := hlow
  intro s x
  by_cases hx : x ∈ F s
  · have e := h.wel.fst_u s x hx
    have := hf s x
    rw [h.wel.fst_v s x hx]; linarith
  · by_cases hy : x ∈ P s
    · rw [h.wel.snd_v s x hy]; exact (hf s₀ x₀).trans h0
    · rw [← h.wel.others s x hx hy]; exact hf s x

theorem LossPair.no_kept_below (h : LossPair C act no F P a b D H) (hF : 0 < mass C F) (hP : 0 < mass C P)
    (hD : 0 < D) (hH : 0 < H) (hfn : ∀ x y, C.free no x y) (hfa : ∀ x y, C.free act x y)
    (hR : RightsTest C act ↔ RightsTest C no) (hlow : ∃ s x, C.welfare act s x ≤ b - H)
    (hbelow : mass C P * H < mass C F * D) (ha : act ∈ C.feasible) (hn : no ∈ C.feasible) :
    C.JustifiedWithin {act, no} no ∧ no ∈ OrderOfDecision C id {act, no} compt t := by
  have hx := h.not_prefers_of_total hbelow
  refine ⟨?_, ?_⟩
  · rw [Set.pair_comm, TwoPositions.within_pair hn ha]; exact fun hs => hx hs.1
  have hl : ¬ Lesser C F P D H := fun k => absurd k.2.1 (not_le.2 hbelow)
  by_cases hl' : Lesser C P F H D
  · have := h.no_kept (compt := compt) (t := t) hF hP hD hH hfn hR hl' hx
    by_cases hfl : Floor C t act → Floor C t no
    · rw [this.1 (by by_cases k : Floor C t act; exacts [Or.inl (hfl k), Or.inr k])]; rfl
    · push Not at hfl; rw [this.2 hfl.1 hfl.2]; exact Or.inr rfl
  · obtain ⟨e1, -, e3⟩ := h.neither_verdict (compt := compt) (t := t) hF hP hD hH hfa hfn hR hl hl'
    by_cases k : Floor C t no
    · by_cases k' : Floor C t act
      · rw [e1 (iff_of_true k' k)]; exact Or.inr rfl
      · rw [e3 k k']; rfl
    · rw [e1 (iff_of_false (fun k' => k (h.floor_of_low hD hlow k')) k)]; exact Or.inr rfl

theorem LossPair.act_alone_below {w : ℝ} (h : LossPair C act no F P w w D H) (hF : 0 < mass C F) (hP : 0 < mass C P)
    (hD : 0 < D) (hDH : D < H) (hfa : ∀ x y, C.free act x y) (hfn : ∀ x y, C.free no x y)
    (hR : RightsTest C act ↔ RightsTest C no) (hbelow : mass C P * H < mass C F * D) (hvic : ∃ s, (P s).Nonempty)
    (hout : ∀ s x, x ∉ F s → x ∉ P s → w - D ≤ C.welfare act s x) (ha : act ∈ C.feasible) (hn : no ∈ C.feasible) :
    C.JustifiedWithin {act, no} act ∧ C.JustifiedWithin {act, no} no ∧
      OrderOfDecision C id {act, no} compt (w - D) = {act} := by
  have hH : 0 < H := hD.trans hDH
  have hl : ¬ Lesser C F P D H := fun k => absurd k.2.1 (not_le.2 hbelow)
  have hl' : ¬ Lesser C P F H D := fun k => absurd k.1 (not_le.2 hDH)
  obtain ⟨s1, s2⟩ := h.superior_iff_of_level hF hP hD hH
  refine ⟨?_, ?_, ?_⟩
  · rw [TwoPositions.within_pair ha hn, s2]; exact hl'
  · rw [Set.pair_comm, TwoPositions.within_pair hn ha, s1]; exact hl
  · refine (h.neither_verdict hF hP hD hH hfa hfn hR hl hl').2.1 (fun s x => ?_) fun k => ?_
    · by_cases hx : x ∈ F s
      · rw [h.wel.fst_u s x hx]
      · by_cases hy : x ∈ P s
        · rw [h.wel.snd_u s x hy]; linarith
        · exact hout s x hx hy
    · obtain ⟨s, x, hx⟩ := hvic
      have := k s x
      rw [h.wel.snd_v s x hx] at this
      linarith

section CaseLots

open DrawRanges

variable {K : (ℝ → ℝ) → ℝ} {α β w : ℝ}

noncomputable abbrev caseV (K : (ℝ → ℝ) → ℝ) (α β w D H : ℝ) : (ℝ → ℝ) → ℝ → ℝ := twoVal K α (w - H) H β w D

theorem caseV_cross (hD : 0 < D) (hH : 0 < H) : clamp01 (cross (w - H) H w D) = H / (D + H) := by
  have e : cross (w - H) H w D = H / (D + H) := by unfold cross; rw [add_comm H D, sub_sub_cancel]
  rw [e]
  unfold clamp01
  have h1 : H / (D + H) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  rw [min_eq_right h1, max_eq_right (by positivity)]

theorem caseLots_below (hα : 0 < α) (hβ : 0 < β) (hD : 0 < D) (hH : 0 < H) (ht : α * H < β * D) {t : ℝ}
    (hm : t ∈ Set.Icc (0 : ℝ) 1) :
    (Permitted (caseV K α β w D H) t ↔ t ≤ H / (D + H)) ∧ ¬ Permitted (caseV K α β w D H) 1 := by
  refine ⟨by rw [twoGroup_permitted_iff_of_lt hα hβ hH hD ht hm, caseV_cross hD hH], ?_⟩
  rw [twoGroup_permitted_iff_of_lt hα hβ hH hD ht ⟨zero_le_one, le_rfl⟩, caseV_cross hD hH, not_le,
    div_lt_one (by linarith)]
  linarith

theorem caseLots_above (hα : 0 < α) (hβ : 0 < β) (hD : 0 < D) (hH : 0 < H) (ht : β * D < α * H) {t : ℝ}
    (hm : t ∈ Set.Icc (0 : ℝ) 1) :
    (Permitted (caseV K α β w D H) t ↔ H / (D + H) ≤ t) ∧ ¬ Permitted (caseV K α β w D H) 0 := by
  refine ⟨by rw [twoGroup_permitted_iff hα hβ hH hD ht hm, caseV_cross hD hH], ?_⟩
  rw [twoGroup_permitted_iff hα hβ hH hD ht ⟨le_rfl, zero_le_one⟩, caseV_cross hD hH, not_le]
  positivity

theorem caseLots_at (hα : 0 < α) (hβ : 0 < β) (hD : 0 < D) (hH : 0 < H) (ht : α * H = β * D) {t : ℝ}
    (hm : t ∈ Set.Icc (0 : ℝ) 1) : Permitted (caseV K α β w D H) t ↔ t = H / (D + H) := by
  rw [twoGroup_permitted_iff_of_eq hα hβ hH hD ht hm, caseV_cross hD hH]

end CaseLots

structure Depth (C : Contract W) (u v : C.State → W.Being → ℝ) (A : C.State → Finset W.Being) (w : ℝ)
    (ℓ ℓ' : C.State → W.Being → ℝ) : Prop where
  fst : ∀ s, ∀ x ∈ A s, u s x = w - ℓ s x
  snd : ∀ s, ∀ x ∈ A s, v s x = w - ℓ' s x
  nonneg : ∀ s, ∀ x ∈ A s, 0 ≤ ℓ s x ∧ 0 ≤ ℓ' s x
  others : ∀ s, ∀ x ∉ A s, u s x = v s x

noncomputable def beyond (C : Contract W) (A : C.State → Finset W.Being) (ℓ : C.State → W.Being → ℝ) (d : ℝ) : ℝ :=
  ∑ s ∈ C.states, ∑ x ∈ A s, C.prob s * C.chance x * max (ℓ s x - d) 0

variable {u v : C.State → W.Being → ℝ} {A : C.State → Finset W.Being} {w : ℝ} {ℓ ℓ' : C.State → W.Being → ℝ}

theorem Depth.symm (h : Depth C u v A w ℓ ℓ') : Depth C v u A w ℓ' ℓ :=
  ⟨h.snd, h.fst, fun s x hx => (h.nonneg s x hx).symm, fun s x hx => (h.others s x hx).symm⟩

noncomputable def worth (C : Contract W) (A : C.State → Finset W.Being) (φ : ℝ → ℝ) (u : C.State → W.Being → ℝ) : ℝ :=
  ∑ i ∈ C.states.sigma A, C.prob i.1 * C.chance i.2 * φ (u i.1 i.2)

theorem Depth.value_sub (h : Depth C u v A w ℓ ℓ') :
    ∀ᶠ T in atTop, ∀ φ : ℝ → ℝ, valueP C T φ u - valueP C T φ v = worth C A φ u - worth C A φ v := by
  have hev : ∀ᶠ T in atTop, ∀ s ∈ C.states, ∀ x ∈ A s, x ∈ W.upto T :=
    (Filter.eventually_all_finset _).2 fun s _ => (Filter.eventually_all_finset _).2 fun x _ =>
      (eventually_ge_atTop (W.gen x)).mono fun T hT => W.mem_upto.2 hT
  refine hev.mono fun T hT φ => ?_
  unfold Contract.valueP worth
  rw [sum_sigma, sum_sigma, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun s hs => ?_
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  exact (sum_subset (fun x hx => hT s hs x hx) fun x _ hx => by rw [h.others s x hx]; ring).symm

theorem Depth.prefersP_iff_worth (h : Depth C u v A w ℓ ℓ') :
    PrefersP C u v ↔ ∀ φ, Chooser φ → worth C A φ v ≤ worth C A φ u := by
  constructor
  · intro hp φ hφ
    obtain ⟨T, h1, h2⟩ := (h.value_sub.and hp).exists
    linarith [h1 φ, h2 φ hφ]
  · exact fun H => h.value_sub.mono fun T hT φ hφ => by linarith [hT φ, H φ hφ]

theorem worth_cutoff {u : C.State → W.Being → ℝ} {ℓ : C.State → W.Being → ℝ} (hu : ∀ s, ∀ x ∈ A s, u s x = w - ℓ s x)
    (d : ℝ) : worth C A (fun y => min y (w - d)) u = (w - d) * mass C A - beyond C A ℓ d := by
  unfold worth WeightedSides.mass beyond
  rw [sum_sigma, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  simp only
  rw [hu s x hx]
  rcases le_total (ℓ s x) d with q | q
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring

theorem Depth.prefersP_iff (h : Depth C u v A w ℓ ℓ') :
    PrefersP C u v ↔ ∀ d, 0 ≤ d → beyond C A ℓ d ≤ beyond C A ℓ' d := by
  rw [h.prefersP_iff_worth]
  constructor
  · intro H d _
    have := H _ (chooser_min (w - d))
    rw [worth_cutoff h.fst, worth_cutoff h.snd] at this
    linarith
  · intro H
    have all : ∀ d, beyond C A ℓ d ≤ beyond C A ℓ' d := by
      intro d
      rcases le_total 0 d with hd | hd
      · exact H d hd

      have e : ∀ {k : C.State → W.Being → ℝ}, (∀ s, ∀ x ∈ A s, 0 ≤ k s x) →
          beyond C A k d = beyond C A k 0 - d * mass C A := by
        intro k hk
        unfold beyond WeightedSides.mass
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun s _ => ?_
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun x hx => ?_
        have := hk s x hx
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
      rw [e fun s x hx => (h.nonneg s x hx).1, e fun s x hx => (h.nonneg s x hx).2]
      linarith [H 0 le_rfl]
    refine Chooser.chooser_le_of_breakpoints _ (fun i : (_ : C.State) × W.Being => C.prob i.1 * C.chance i.2)
      (fun i => u i.1 i.2) (fun i => v i.1 i.2) fun z _ => ?_
    have h1 := worth_cutoff (C := C) h.fst (w - z)
    have h2 := worth_cutoff (C := C) h.snd (w - z)
    rw [sub_sub_cancel] at h1 h2
    show worth C A (fun y => min y z) v ≤ worth C A (fun y => min y z) u
    rw [h1, h2]
    linarith [all (w - z)]

theorem Depth.superiorP_iff (h : Depth C u v A w ℓ ℓ') :
    SuperiorP C u v ↔ (∀ d, 0 ≤ d → beyond C A ℓ d ≤ beyond C A ℓ' d) ∧ ∃ d, 0 ≤ d ∧ beyond C A ℓ d < beyond C A ℓ' d := by
  have e : SuperiorP C u v ↔ PrefersP C u v ∧ ¬ PrefersP C v u := by
    constructor
    · rintro ⟨hp, φ, hφ, hlt⟩
      refine ⟨hp, fun h' => ?_⟩
      obtain ⟨T, h1, h2⟩ := (hlt.and h').exists
      exact absurd h1 (not_lt.2 (h2 φ hφ))
    · rintro ⟨hp, hn⟩
      rw [h.symm.prefersP_iff_worth] at hn
      push Not at hn
      obtain ⟨φ, hφ, hlt⟩ := hn
      exact ⟨hp, φ, hφ, h.value_sub.mono fun T hT => by linarith [hT φ]⟩
  rw [e, h.prefersP_iff, h.symm.prefersP_iff]
  refine and_congr_right fun _ => ?_
  push Not
  rfl

theorem Depth.superior_iff (hw : Depth C (C.welfare act) (C.welfare no) A w ℓ ℓ')
    (hs : Depth C (negS C act) (negS C no) A 0 ℓ ℓ') :
    (C.Superior act no ↔ (∀ d, 0 ≤ d → beyond C A ℓ d ≤ beyond C A ℓ' d) ∧
      ∃ d, 0 ≤ d ∧ beyond C A ℓ d < beyond C A ℓ' d) ∧
      (C.Superior act no ↔ SuperiorP C (negS C act) (negS C no)) := by
  have h1 : C.Superior act no ↔ _ := hw.superiorP_iff
  exact ⟨h1, h1.trans hs.superiorP_iff.symm⟩

theorem designation_verdict {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {w o α β : ℝ} (hne : act ≠ no)
    (hF : FreedomTest C compt act ↔ FreedomTest C compt no) (hR : RightsTestR C A act ↔ RightsTestR C A no)
    (hs : Split C A act no) (h1 : ¬ SparesMore C A act no) (h2 : ¬ SparesMore C A no act)
    (hα : ∀ u : ℝ, Floor C u act ↔ u ≤ min (w - α) o) (hβ : ∀ u : ℝ, Floor C u no ↔ u ≤ min (w - β) o) (hlt : α < β) :
    (w - β < o → OrderOfDecision C A {act, no} compt (max (min (w - α) o) (min (w - β) o)) = {act}) ∧
      (o ≤ w - β → OrderOfDecision C A {act, no} compt (max (min (w - α) o) (min (w - β) o)) = {act, no}) := by
  obtain ⟨e1, e2⟩ := (WithheldPower.verdict_sustainable (compt := compt) hne hF hR hs hα hβ).1 h1 h2
  constructor
  · intro ho
    refine e1.2 ?_
    rw [min_eq_left ho.le]
    exact lt_min (by linarith) ho
  · intro ho
    refine e2.2 ?_
    rw [min_eq_right ho, min_eq_right (by linarith)]

namespace Example

open Lex.Checks.TwoOffices (world)
open SmallTable

noncomputable def lev (D H : ℝ) (goesOn : Prop) [Decidable goesOn] (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 ∨ b = 1 then (if l = true ∧ s ≠ 0 then -D else 0)
  else if b = 2 then (if (l = false ∧ s = 0) ∨ (goesOn ∧ s = 1) then -H else 0) else 0

noncomputable abbrev cE (D H : ℝ) (g : Prop) [Decidable g] : Contract world := SmallTable.mk (lev D H g)

def hosts (s : Fin 3) : Finset (Fin 5) := if s = 0 then ∅ else {0, 1}
def victims (s : Fin 3) : Finset (Fin 5) := if s = 0 then {2} else ∅

theorem pair {D H : ℝ} (hD : 0 < D) (hH : 0 < H) (g : Prop) [Decidable g] :
    LossPair (cE D H g) true false hosts victims 0 0 D H := by
  have hw : Sides (cE D H g) (lev D H g true) (lev D H g false) hosts victims (0 - D) 0 0 (0 - H) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show ∀ s : Fin 3, Disjoint (hosts s) (victims s)
      decide
    · show ∀ s : Fin 3, ∀ x ∈ hosts s, lev D H g true s x = 0 - D
      intro s x hx; fin_cases s <;> fin_cases x <;> simp_all [hosts, lev]
    · show ∀ s : Fin 3, ∀ x ∈ victims s, lev D H g true s x = 0
      intro s x hx; fin_cases s <;> fin_cases x <;> simp_all [victims, lev]
    · show ∀ s : Fin 3, ∀ x ∈ hosts s, lev D H g false s x = 0
      intro s x hx; fin_cases s <;> fin_cases x <;> simp_all [hosts, lev]
    · show ∀ s : Fin 3, ∀ x ∈ victims s, lev D H g false s x = 0 - H
      intro s x hx; fin_cases s <;> fin_cases x <;> simp_all [victims, lev]
    · show ∀ (s : Fin 3) (x : Fin 5), x ∉ hosts s → x ∉ victims s → lev D H g true s x = lev D H g false s x
      intro s x h1 h2; fin_cases s <;> fin_cases x <;> simp_all [hosts, victims, lev]
  refine ⟨hw, ?_⟩
  have hneg : ∀ l s b, lev D H g l s b ≤ 0 := by
    intro l s b; unfold lev; split_ifs <;> linarith
  have e : ∀ l, negS (cE D H g) l = lev D H g l := fun l => by
    rw [negS_eq]; funext s b; exact min_eq_left (hneg l s b)
  rw [e, e]
  simpa only [zero_sub] using hw

theorem mass_hosts (D H : ℝ) (g : Prop) [Decidable g] : mass (cE D H g) hosts = 4 := by
  show ∑ s : Fin 3, ∑ _x ∈ hosts s, (1 : ℝ) * 1 = 4
  simp [Fin.sum_univ_three, hosts]; norm_num

theorem mass_victims (D H : ℝ) (g : Prop) [Decidable g] : mass (cE D H g) victims = 1 := by
  show ∑ s : Fin 3, ∑ _x ∈ victims s, (1 : ℝ) * 1 = 1
  simp [Fin.sum_univ_three, victims]

theorem sure_and_unsure (t : ℝ) :
    OrderOfDecision (cE 1 3 False) id {true, false} (fun _ _ => True) (0 - 1) = {true} ∧
      false ∈ OrderOfDecision (cE 1 3 True) id {true, false} (fun _ _ => True) t := by
  constructor
  · refine ((pair one_pos (by norm_num) False).act_alone_below (by rw [mass_hosts]; norm_num)
      (by rw [mass_victims]; norm_num) one_pos (by norm_num) (fun _ _ => trivial) (fun _ _ => trivial)
      (iff_of_true (rights _) (rights _)) (by rw [mass_hosts, mass_victims]; norm_num) ⟨(0 : Fin 3), (2 : Fin 5), ?_⟩ ?_
      (Set.mem_univ _) (Set.mem_univ _)).2.2
    · decide
    · show ∀ (s : Fin 3) (x : Fin 5), x ∉ hosts s → x ∉ victims s → (0 : ℝ) - 1 ≤ lev 1 3 False true s x
      intro s x h1 h2; fin_cases s <;> fin_cases x <;> simp_all [hosts, victims, lev]
  · refine ((pair one_pos (by norm_num) True).no_kept_below (by rw [mass_hosts]; norm_num)
      (by rw [mass_victims]; norm_num) one_pos (by norm_num) (fun _ _ => trivial) (fun _ _ => trivial)
      (iff_of_true (rights _) (rights _)) ⟨(1 : Fin 3), (2 : Fin 5), ?_⟩
      (by rw [mass_hosts, mass_victims]; norm_num) (Set.mem_univ _) (Set.mem_univ _)).2
    show lev 1 3 True true 1 2 ≤ 0 - 3
    simp [lev]

end Example

end Lex.EmergencyPair
