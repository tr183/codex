import Lex.RetreatRegion
import Lex.WithheldPower
import Lex.TwoPositions

namespace Lex.WeightedSides

open Contract Finset Filter
open RetreatRegion (GainCovers gain_covers_iff)

section Profiles

variable {W : World} {C : Contract W}

structure Sides (C : Contract W) (u v : C.State → W.Being → ℝ) (F P : C.State → Finset W.Being)
    (f₁ p₁ f₂ p₂ : ℝ) : Prop where
  disj : ∀ s, Disjoint (F s) (P s)
  fst_u : ∀ s, ∀ x ∈ F s, u s x = f₁
  snd_u : ∀ s, ∀ x ∈ P s, u s x = p₁
  fst_v : ∀ s, ∀ x ∈ F s, v s x = f₂
  snd_v : ∀ s, ∀ x ∈ P s, v s x = p₂
  others : ∀ s x, x ∉ F s → x ∉ P s → u s x = v s x

noncomputable def mass (C : Contract W) (G : C.State → Finset W.Being) : ℝ :=
  ∑ s ∈ C.states, ∑ x ∈ G s, C.prob s * C.chance x

theorem mass_nonneg (G : C.State → Finset W.Being) : 0 ≤ mass C G :=
  sum_nonneg fun s _ => sum_nonneg fun x _ => (Contract.weight_pos s x).le

theorem mass_pos {G : C.State → Finset W.Being} {s : C.State} {x : W.Being} (h : x ∈ G s) : 0 < mass C G :=
  lt_of_lt_of_le (sum_pos (fun y _ => Contract.weight_pos s y) ⟨x, h⟩)
    (single_le_sum (f := fun s => ∑ x ∈ G s, C.prob s * C.chance x)
      (fun s _ => sum_nonneg fun y _ => (Contract.weight_pos s y).le) (C.mem_states s))

variable {u v : C.State → W.Being → ℝ} {F P : C.State → Finset W.Being} {f₁ p₁ f₂ p₂ : ℝ}

theorem Sides.symm (h : Sides C u v F P f₁ p₁ f₂ p₂) : Sides C v u P F p₂ f₂ p₁ f₁ :=
  ⟨fun s => (h.disj s).symm, h.snd_v, h.fst_v, h.snd_u, h.fst_u, fun s x h1 h2 => (h.others s x h2 h1).symm⟩

theorem Sides.value_sub (h : Sides C u v F P f₁ p₁ f₂ p₂) :
    ∀ᶠ T in atTop, ∀ φ : ℝ → ℝ, valueP C T φ u - valueP C T φ v =
      mass C P * (φ p₁ - φ p₂) - mass C F * (φ f₂ - φ f₁) := by
  classical
  have hev : ∀ᶠ T in atTop, ∀ s ∈ C.states, ∀ x ∈ F s ∪ P s, x ∈ W.upto T :=
    (Filter.eventually_all_finset _).2 fun s _ => (Filter.eventually_all_finset _).2 fun x _ =>
      (eventually_ge_atTop (W.gen x)).mono fun T hT => W.mem_upto.2 hT
  refine hev.mono fun T hT φ => ?_
  unfold Contract.valueP mass
  rw [← sum_sub_distrib, sum_mul, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun s hs => ?_
  rw [← sum_sub_distrib, ← sum_subset (fun x hx => hT s hs x hx) (fun x _ hx => by
    rw [mem_union, not_or] at hx
    rw [h.others s x hx.1 hx.2]; ring), sum_union (h.disj s), sum_mul, sum_mul]
  have e1 : ∑ x ∈ F s, (C.prob s * C.chance x * φ (u s x) - C.prob s * C.chance x * φ (v s x)) =
      -∑ x ∈ F s, C.prob s * C.chance x * (φ f₂ - φ f₁) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x hx => by rw [h.fst_u s x hx, h.fst_v s x hx]; ring
  have e2 : ∑ x ∈ P s, (C.prob s * C.chance x * φ (u s x) - C.prob s * C.chance x * φ (v s x)) =
      ∑ x ∈ P s, C.prob s * C.chance x * (φ p₁ - φ p₂) :=
    sum_congr rfl fun x hx => by rw [h.snd_u s x hx, h.snd_v s x hx]; ring
  rw [e1, e2]; ring

theorem Sides.prefersP_iff_all (h : Sides C u v F P f₁ p₁ f₂ p₂) :
    PrefersP C u v ↔ ∀ φ, Chooser φ → mass C F * (φ f₂ - φ f₁) ≤ mass C P * (φ p₁ - φ p₂) := by
  constructor
  · intro hp φ hφ
    obtain ⟨T, h1, h2⟩ := (h.value_sub.and hp).exists
    linarith [h1 φ, h2 φ hφ]
  · exact fun H => h.value_sub.mono fun T hT φ hφ => by linarith [hT φ, H φ hφ]

theorem Sides.superiorP_iff (h : Sides C u v F P f₁ p₁ f₂ p₂) :
    SuperiorP C u v ↔ PrefersP C u v ∧ ¬ PrefersP C v u := by
  constructor
  · rintro ⟨hp, φ, hφ, hlt⟩
    refine ⟨hp, fun h' => ?_⟩
    obtain ⟨T, h1, h2⟩ := (hlt.and h').exists
    exact absurd h1 (not_lt.2 (h2 φ hφ))
  · rintro ⟨hp, hn⟩
    rw [h.symm.prefersP_iff_all] at hn
    push Not at hn
    obtain ⟨φ, hφ, hlt⟩ := hn
    exact ⟨hp, φ, hφ, h.value_sub.mono fun T hT => by linarith [hT φ]⟩

theorem Sides.prefersP_iff (h : Sides C u v F P f₁ p₁ f₂ p₂) (hF : 0 < mass C F) (hf : f₁ < f₂) (hp : p₂ ≤ p₁) :
    PrefersP C u v ↔ p₂ ≤ f₁ ∧ mass C F * (f₂ - f₁) ≤ mass C P * (min p₁ f₂ - p₂) := by
  have k := gain_covers_iff (P := mass C P) (Q := mass C F) (f := p₁ - p₂) (c := f₂ - f₁) (wA := p₁) (wD := f₂)
    (mass_nonneg P) hF.le (sub_nonneg.2 hp) (sub_pos.2 hf).le
  unfold GainCovers at k
  simp only [sub_sub_cancel] at k
  have e : p₁ - p₂ - max (p₁ - f₂) 0 = min p₁ f₂ - p₂ := by
    rcases le_total p₁ f₂ with q | q
    · rw [max_eq_right (by linarith), min_eq_left q]; ring
    · rw [max_eq_left (by linarith), min_eq_right q]; ring
  rw [h.prefersP_iff_all, k, e]
  exact or_iff_right (mul_pos hF (sub_pos.2 hf)).ne'

theorem Sides.not_prefersP_of_total (h : Sides C u v F P f₁ p₁ f₂ p₂)
    (ht : mass C F * (f₂ - f₁) < mass C P * (p₁ - p₂)) : ¬ PrefersP C v u := by
  rw [h.symm.prefersP_iff_all]
  intro H
  have := H id chooser_id
  simp only [id] at this
  linarith

theorem Sides.double_equality {L M M' : ℝ} (h : Sides C u v F P L M M' L) (hF : 0 < mass C F) (hP : 0 < mass C P)
    (hM : L < M) (hM' : L < M') (he : mass C F * (M' - L) = mass C P * (M - L)) :
    (PrefersP C u v ↔ mass C F ≤ mass C P) ∧ (PrefersP C v u ↔ mass C P ≤ mass C F) := by
  have key : ∀ {A B x y : ℝ}, 0 < A → 0 < B → 0 < x → 0 < y → A * x = B * y → (x ≤ y ↔ B ≤ A) := by
    intro A B x y hA hB hx hy e
    constructor
    · intro hxy; by_contra hn; push Not at hn; nlinarith
    · intro hAB; by_contra hn; push Not at hn; nlinarith
  have d1 : 0 < M - L := by linarith
  have d2 : 0 < M' - L := by linarith
  constructor
  · rw [h.prefersP_iff hF hM' hM.le, he]
    refine Iff.trans ⟨fun k => ?_, fun k => ⟨le_rfl, ?_⟩⟩ (key hP hF d1 d2 he.symm)
    · have := le_of_mul_le_mul_left k.2 hP
      linarith [min_le_right M M']
    · rw [min_eq_left (by linarith)]
  · rw [h.symm.prefersP_iff hP hM hM'.le, ← he]
    refine Iff.trans ⟨fun k => ?_, fun k => ⟨le_rfl, ?_⟩⟩ (key hF hP d2 d1 he)
    · have := le_of_mul_le_mul_left k.2 hF
      linarith [min_le_right M' M]
    · rw [min_eq_left (by linarith)]

end Profiles

section Laws

variable {W : World} {C : Contract W} {a b : C.Law} {F P : C.State → Finset W.Being} {f₁ p₁ f₂ p₂ : ℝ}

abbrev LawSides (C : Contract W) (a b : C.Law) (F P : C.State → Finset W.Being) (f₁ p₁ f₂ p₂ : ℝ) : Prop :=
  Sides C (C.welfare a) (C.welfare b) F P f₁ p₁ f₂ p₂

theorem prefers_iff (h : LawSides C a b F P f₁ p₁ f₂ p₂) (hF : 0 < mass C F) (hf : f₁ < f₂) (hp : p₂ ≤ p₁) :
    C.Prefers a b ↔ p₂ ≤ f₁ ∧ mass C F * (f₂ - f₁) ≤ mass C P * (min p₁ f₂ - p₂) :=
  Sides.prefersP_iff h hF hf hp

theorem superior_iff_not (h : LawSides C a b F P f₁ p₁ f₂ p₂) : C.Superior a b ↔ C.Prefers a b ∧ ¬ C.Prefers b a :=
  Sides.superiorP_iff h

theorem superior_iff (h : LawSides C a b F P f₁ p₁ f₂ p₂) (hF : 0 < mass C F) (hf : f₁ < f₂) (hp : p₂ ≤ p₁)
    (ht : mass C F * (f₂ - f₁) < mass C P * (p₁ - p₂)) :
    C.Superior a b ↔ p₂ ≤ f₁ ∧ mass C F * (f₂ - f₁) ≤ mass C P * (min p₁ f₂ - p₂) := by
  rw [superior_iff_not h, prefers_iff h hF hf hp]
  exact and_iff_left (Sides.not_prefersP_of_total h ht)

theorem superior_of_mass_le (h : LawSides C a b F P f₁ p₁ f₂ p₂) (hF : 0 < mass C F) (hf : f₁ < f₂) (hp : p₂ ≤ p₁)
    (ht : mass C F * (f₂ - f₁) < mass C P * (p₁ - p₂)) (hlow : p₂ ≤ f₁) (hw : mass C F ≤ mass C P) :
    C.Superior a b := by
  refine (superior_iff h hF hf hp ht).2 ⟨hlow, ?_⟩
  rcases le_total p₁ f₂ with q | q
  · rw [min_eq_left q]; exact ht.le
  · rw [min_eq_right q]
    have h1 := mul_le_mul_of_nonneg_right hw (sub_pos.2 hf).le
    have h2 := mul_le_mul_of_nonneg_left (by linarith : f₂ - f₁ ≤ f₂ - p₂) (mass_nonneg (C := C) P)
    linarith

theorem superior_of_low_payers (h : LawSides C a b F P f₁ p₁ f₂ p₂) (hF : 0 < mass C F) (hf : f₁ < f₂)
    (hp : p₂ ≤ p₁) (ht : mass C F * (f₂ - f₁) < mass C P * (p₁ - p₂)) (hlow : p₂ ≤ f₁) (hq : p₁ ≤ f₂) :
    C.Superior a b :=
  (superior_iff h hF hf hp ht).2 ⟨hlow, by rw [min_eq_left hq]; exact ht.le⟩

theorem alone_iff (h : LawSides C a b F P f₁ p₁ f₂ p₂) (hF : 0 < mass C F) (hf : f₁ < f₂) (hp : p₂ ≤ p₁)
    (ht : mass C F * (f₂ - f₁) < mass C P * (p₁ - p₂)) (ha : a ∈ C.feasible) (hb : b ∈ C.feasible) :
    C.JustifiedWithin {a, b} a ∧ (C.JustifiedWithin {a, b} b ↔
      ¬ (p₂ ≤ f₁ ∧ mass C F * (f₂ - f₁) ≤ mass C P * (min p₁ f₂ - p₂))) := by
  refine ⟨(TwoPositions.within_pair ha hb).2 fun hs => Sides.not_prefersP_of_total h ht hs.1, ?_⟩
  rw [Set.pair_comm a b, TwoPositions.within_pair hb ha, superior_iff h hF hf hp ht]

theorem split_of_not (h : LawSides C a b F P f₁ p₁ f₂ p₂) (hF : 0 < mass C F) (hf : f₁ < f₂) (hp : p₂ ≤ p₁)
    (ht : mass C F * (f₂ - f₁) < mass C P * (p₁ - p₂))
    (hn : ¬ (p₂ ≤ f₁ ∧ mass C F * (f₂ - f₁) ≤ mass C P * (min p₁ f₂ - p₂))) :
    ¬ C.Prefers a b ∧ ¬ C.Prefers b a :=
  ⟨fun k => hn ((prefers_iff h hF hf hp).1 k), Sides.not_prefersP_of_total h ht⟩

theorem double_equality {L M M' : ℝ} (h : LawSides C a b F P L M M' L) (hF : 0 < mass C F) (hP : 0 < mass C P)
    (hM : L < M) (hM' : L < M') (he : mass C F * (M' - L) = mass C P * (M - L)) :
    (C.Superior a b ↔ mass C F < mass C P) ∧ (C.Superior b a ↔ mass C P < mass C F) ∧
      ((C.Prefers a b ∧ C.Prefers b a) ↔ mass C F = mass C P) := by
  obtain ⟨e1, e2⟩ := Sides.double_equality h hF hP hM hM' he
  have e1' : C.Prefers a b ↔ mass C F ≤ mass C P := e1
  have e2' : C.Prefers b a ↔ mass C P ≤ mass C F := e2
  refine ⟨?_, ?_, ?_⟩
  · rw [superior_iff_not h, e1', e2', not_le]; exact ⟨fun k => k.2, fun k => ⟨k.le, k⟩⟩
  · rw [superior_iff_not (Sides.symm h), e1', e2', not_le]; exact ⟨fun k => k.2, fun k => ⟨k.le, k⟩⟩
  · rw [e1', e2']; exact ⟨fun k => le_antisymm k.1 k.2, fun k => ⟨k.le, k.ge⟩⟩

theorem bench_superior_iff {xL xS y k : ℝ} (h : LawSides C a b F P (y - k) xL y xS) (hF : 0 < mass C F) (hk : 0 < k)
    (hx : xS < xL) (hhigh : xL ≤ y - k) :
    (C.Prefers a b ↔ mass C F * k ≤ mass C P * (xL - xS)) ∧
      (C.Superior a b ↔ mass C F * k ≤ mass C P * (xL - xS)) := by
  have e : C.Prefers a b ↔ mass C F * k ≤ mass C P * (xL - xS) := by
    rw [prefers_iff h hF (by linarith) hx.le, min_eq_left (by linarith), sub_sub_cancel]
    exact and_iff_right (by linarith)
  refine ⟨e, ?_⟩
  rw [superior_iff_not h, e]
  refine and_iff_left_of_imp fun hle hba => ?_
  have hP : 0 < mass C P := by
    rcases (mass_nonneg (C := C) P).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hle; exact absurd (mul_pos hF hk) (not_lt.2 hle)
    · exact h0
  have := ((Sides.prefersP_iff (Sides.symm h) hP hx (by linarith)).1 hba).1
  linarith

end Laws

def right3 (q : ℝ) : ℝ := q ^ 3 + 3 * q ^ 2 * (1 - q)

def right5 (q : ℝ) : ℝ := q ^ 5 + 5 * q ^ 4 * (1 - q) + 10 * q ^ 3 * (1 - q) ^ 2

theorem first_pair_gain (q : ℝ) : right3 q - q = q * (1 - q) * (2 * q - 1) := by unfold right3; ring

theorem second_pair_gain (q : ℝ) : right5 q - right3 q = 3 * q ^ 2 * (1 - q) ^ 2 * (2 * q - 1) := by
  unfold right5 right3; ring

theorem bench_three_five {W : World} {C : Contract W} {a b : C.Law} {F P : C.State → Finset W.Being} {x V y k q : ℝ}
    (h : LawSides C a b F P (y - k) (x + V * right5 q) y (x + V * right3 q)) (hF : 0 < mass C F) (hk : 0 < k)
    (hV : 0 < V) (hq : 1 / 2 < q) (hq1 : q < 1) (hhigh : x + V * right5 q ≤ y - k) :
    C.Superior a b ↔ mass C F * k ≤ mass C P * (V * (3 * q ^ 2 * (1 - q) ^ 2 * (2 * q - 1))) := by
  have hg : 0 < V * (right5 q - right3 q) := by
    rw [second_pair_gain]
    have h1 : 0 < 1 - q := by linarith
    have h2 : 0 < 2 * q - 1 := by linarith
    have h3 : 0 < q := by linarith
    positivity
  rw [(bench_superior_iff h hF hk (by nlinarith) hhigh).2, ← second_pair_gain]
  have : x + V * right5 q - (x + V * right3 q) = V * (right5 q - right3 q) := by ring
  rw [this]

theorem bench_numbers : 100 * (right3 (3 / 4) - 3 / 4) = 75 / 8 ∧ 100 * (right5 (3 / 4) - right3 (3 / 4)) = 675 / 128 ∧
    (4 : ℝ) < 675 / 128 := by unfold right5 right3; norm_num

section BurdenOfProof

variable {W : World} {C : Contract W}

structure Burden (C : Contract W) (lA lD : C.Law) (A D : W.Being) (V : C.State → Prop) (a d kA kD : ℝ) : Prop where
  ne : A ≠ D
  alike : C.chance A = C.chance D
  bears_A : ∀ s, V s → C.welfare lA s A = a - kA
  spared_A : ∀ s, ¬ V s → C.welfare lA s A = a
  onA_D : ∀ s, C.welfare lA s D = d
  bears_D : ∀ s, ¬ V s → C.welfare lD s D = d - kD
  spared_D : ∀ s, V s → C.welfare lD s D = d
  onD_A : ∀ s, C.welfare lD s A = a
  others : ∀ s x, x ≠ A → x ≠ D → C.welfare lA s x = C.welfare lD s x

open Classical in

noncomputable def chanceOf (C : Contract W) (V : C.State → Prop) : ℝ := ∑ s ∈ C.states with V s, C.prob s

open Classical in

noncomputable def only (V : C.State → Prop) (B : W.Being) (s : C.State) : Finset W.Being := if V s then {B} else ∅

theorem mem_only {V : C.State → Prop} {B x : W.Being} {s : C.State} : x ∈ only V B s ↔ V s ∧ x = B := by
  unfold only; by_cases h : V s <;> simp [h]

theorem mass_only (V : C.State → Prop) (B : W.Being) : mass C (only V B) = chanceOf C V * C.chance B := by
  unfold mass chanceOf
  rw [sum_mul, sum_filter]
  exact sum_congr rfl fun s _ => by unfold only; by_cases hV : V s <;> simp [hV]

variable {lA lD : C.Law} {A D : W.Being} {V : C.State → Prop} {a d kA kD : ℝ}

theorem Burden.sides (h : Burden C lA lD A D V a d kA kD) :
    LawSides C lA lD (only V A) (only (fun s => ¬ V s) D) (a - kA) d a (d - kD) := by
  refine ⟨fun s => ?_, fun s x hx => ?_, fun s x hx => ?_, fun s x hx => ?_, fun s x hx => ?_, fun s x h1 h2 => ?_⟩
  · rw [disjoint_left]; intro x hx hy; exact (mem_only.1 hy).1 (mem_only.1 hx).1
  · obtain ⟨hV, rfl⟩ := mem_only.1 hx; exact h.bears_A s hV
  · obtain ⟨-, rfl⟩ := mem_only.1 hx; exact h.onA_D s
  · obtain ⟨-, rfl⟩ := mem_only.1 hx; exact h.onD_A s
  · obtain ⟨hV, rfl⟩ := mem_only.1 hx; exact h.bears_D s hV
  · rw [mem_only, not_and] at h1 h2
    by_cases hA : x = A
    · have hV : ¬ V s := fun hV => h1 hV hA
      rw [hA, h.spared_A s hV, h.onD_A s]
    · by_cases hD : x = D
      · have hV : V s := by by_contra hV; exact h2 hV hD
        rw [hD, h.onA_D s, h.spared_D s hV]
      · exact h.others s x hA hD

theorem Burden.symm (h : Burden C lA lD A D V a d kA kD) : Burden C lD lA D A (fun s => ¬ V s) d a kD kA :=
  ⟨h.ne.symm, h.alike.symm, h.bears_D, fun s hs => h.spared_D s (not_not.1 hs), h.onD_A,
    fun s hs => h.bears_A s (not_not.1 hs), h.spared_A, h.onA_D, fun s x h1 h2 => (h.others s x h2 h1).symm⟩

theorem Burden.prefers_iff (h : Burden C lA lD A D V a d kA kD) (hV : 0 < chanceOf C V) (hA : 0 < kA)
    (hD : 0 < kD) : C.Prefers lA lD ↔
      d - kD ≤ a - kA ∧ chanceOf C V * kA ≤ chanceOf C (fun s => ¬ V s) * min kD (a - d + kD) := by
  have hc := C.chance_pos A
  have hm : 0 < mass C (only V A) := by rw [mass_only]; exact mul_pos hV hc
  rw [WeightedSides.prefers_iff h.sides hm (by linarith) (by linarith), mass_only, mass_only, ← h.alike,
    sub_sub_cancel]
  refine and_congr_right fun _ => ?_
  have e : min d a - (d - kD) = min kD (a - d + kD) := by
    rcases le_total d a with q | q
    · rw [min_eq_left q, min_eq_left (by linarith)]; ring
    · rw [min_eq_right q, min_eq_right (by linarith)]; ring
  rw [e]
  constructor
  · intro k; refine le_of_mul_le_mul_right ?_ hc; linarith
  · intro k; have := mul_le_mul_of_nonneg_right k hc.le; linarith

theorem Burden.prefers_iff_of_level (h : Burden C lA lD A D V a a kA kD) (hV : 0 < chanceOf C V) (hA : 0 < kA)
    (hD : 0 < kD) : C.Prefers lA lD ↔ kA ≤ kD ∧ chanceOf C V * kA ≤ chanceOf C (fun s => ¬ V s) * kD := by
  rw [h.prefers_iff hV hA hD, sub_self, zero_add, min_self]
  exact and_congr_left fun _ => ⟨fun k => by linarith, fun k => by linarith⟩

theorem mean_iff {a d eA eD : ℝ} (hA : 0 < eA) (hD : 0 ≤ eD) :
    (∀ φ, Chooser φ → φ a + φ (d - eD) ≤ φ (a - eA) + φ d) ↔ d - eD ≤ a - eA ∧ eA ≤ eD := by
  have k := gain_covers_iff (P := 1) (Q := 1) (f := eD) (c := eA) (wA := d) (wD := a) zero_le_one zero_le_one hD hA.le
  have e : (∀ φ, Chooser φ → φ a + φ (d - eD) ≤ φ (a - eA) + φ d) ↔
      ∀ φ, Chooser φ → 1 * (φ a - φ (a - eA)) ≤ 1 * (φ d - φ (d - eD)) :=
    forall_congr' fun φ => imp_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  rw [e, k]
  unfold GainCovers
  rw [one_mul, one_mul, or_iff_right hA.ne']
  refine and_congr_right fun h => ⟨fun q => by linarith [le_max_right (d - a) 0], fun q => ?_⟩
  rcases le_total (d - a) 0 with r | r
  · rw [max_eq_right r]; linarith
  · rw [max_eq_left r]; linarith

end BurdenOfProof

namespace Example

open Lex.Checks.TwoOffices (world)

noncomputable def lev (f₁ p₁ f₂ p₂ : ℝ) (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 4 then 9 else if b = 3 then (if l then p₁ else p₂) else if l then f₁ else f₂

noncomputable abbrev cS (f₁ p₁ f₂ p₂ : ℝ) : Contract world := SmallTable.mk (lev f₁ p₁ f₂ p₂)

theorem sides (f₁ p₁ f₂ p₂ : ℝ) : LawSides (cS f₁ p₁ f₂ p₂) true false (fun _ => ({0, 1, 2} : Finset (Fin 5)))
    (fun _ => ({3} : Finset (Fin 5))) f₁ p₁ f₂ p₂ := by
  refine ⟨fun s => (by decide : Disjoint ({0, 1, 2} : Finset (Fin 5)) {3}), ?_, ?_, ?_, ?_, ?_⟩
  · show ∀ _s : Fin 3, ∀ x ∈ ({0, 1, 2} : Finset (Fin 5)), lev f₁ p₁ f₂ p₂ true _s x = f₁
    intro s x hx; fin_cases x <;> simp_all [lev]
  · show ∀ _s : Fin 3, ∀ x ∈ ({3} : Finset (Fin 5)), lev f₁ p₁ f₂ p₂ true _s x = p₁
    intro s x hx; fin_cases x <;> simp_all [lev]
  · show ∀ _s : Fin 3, ∀ x ∈ ({0, 1, 2} : Finset (Fin 5)), lev f₁ p₁ f₂ p₂ false _s x = f₂
    intro s x hx; fin_cases x <;> simp_all [lev]
  · show ∀ _s : Fin 3, ∀ x ∈ ({3} : Finset (Fin 5)), lev f₁ p₁ f₂ p₂ false _s x = p₂
    intro s x hx; fin_cases x <;> simp_all [lev]
  · show ∀ _s : Fin 3, ∀ x, x ∉ ({0, 1, 2} : Finset (Fin 5)) → x ∉ ({3} : Finset (Fin 5)) →
      lev f₁ p₁ f₂ p₂ true _s x = lev f₁ p₁ f₂ p₂ false _s x
    intro s x hx hy; fin_cases x <;> simp_all [lev]

theorem mass_fst (f₁ p₁ f₂ p₂ : ℝ) :
    mass (cS f₁ p₁ f₂ p₂) (fun _ => ({0, 1, 2} : Finset (Fin 5))) = 9 := by
  show ∑ _s : Fin 3, ∑ _x ∈ ({0, 1, 2} : Finset (Fin 5)), (1 : ℝ) * 1 = 9
  norm_num

theorem mass_snd (f₁ p₁ f₂ p₂ : ℝ) : mass (cS f₁ p₁ f₂ p₂) (fun _ => ({3} : Finset (Fin 5))) = 3 := by
  show ∑ _s : Fin 3, ∑ _x ∈ ({3} : Finset (Fin 5)), (1 : ℝ) * 1 = 3
  norm_num

theorem higher_total_splits : (cS 2 6 3 1).JustifiedWithin {true, false} true ∧
    (cS 2 6 3 1).JustifiedWithin {true, false} false := by
  have h := alone_iff (sides 2 6 3 1) (by rw [mass_fst]; norm_num) (by norm_num) (by norm_num)
    (by rw [mass_fst, mass_snd]; norm_num) (Set.mem_univ _) (Set.mem_univ _)
  refine ⟨h.1, h.2.2 ?_⟩
  rw [mass_fst, mass_snd, min_eq_right (by norm_num)]
  norm_num

theorem alone : (cS 2 6 3 (-1)).JustifiedWithin {true, false} true ∧
    ¬ (cS 2 6 3 (-1)).JustifiedWithin {true, false} false := by
  have h := alone_iff (sides 2 6 3 (-1)) (by rw [mass_fst]; norm_num) (by norm_num) (by norm_num)
    (by rw [mass_fst, mass_snd]; norm_num) (Set.mem_univ _) (Set.mem_univ _)
  refine ⟨h.1, fun k => h.2.1 k ?_⟩
  rw [mass_fst, mass_snd, min_eq_right (by norm_num)]
  norm_num

noncomputable def burd (a d kA kD : ℝ) (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l = true ∧ s = 0 then a - kA else a) else if b = 1 then (if l = false ∧ s ≠ 0 then d - kD else d)
    else 0

noncomputable abbrev cB (a d kA kD : ℝ) : Contract world := SmallTable.mk (burd a d kA kD)

theorem burden (a d kA kD : ℝ) :
    Burden (cB a d kA kD) true false (0 : Fin 5) (1 : Fin 5) (fun s => s = (0 : Fin 3)) a d kA kD := by
  refine ⟨by decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ∀ s : Fin 3, s = 0 → burd a d kA kD true s 0 = a - kA
    intro s hs; simp [burd, hs]
  · show ∀ s : Fin 3, ¬ s = 0 → burd a d kA kD true s 0 = a
    intro s hs; simp [burd, hs]
  · show ∀ s : Fin 3, burd a d kA kD true s 1 = d
    intro s; simp [burd]
  · show ∀ s : Fin 3, ¬ s = 0 → burd a d kA kD false s 1 = d - kD
    intro s hs; simp [burd, hs]
  · show ∀ s : Fin 3, s = 0 → burd a d kA kD false s 1 = d
    intro s hs; simp [burd, hs]
  · show ∀ s : Fin 3, burd a d kA kD false s 0 = a
    intro s; simp [burd]
  · show ∀ (s : Fin 3) (x : Fin 5), x ≠ 0 → x ≠ 1 → burd a d kA kD true s x = burd a d kA kD false s x
    intro s x h0 h1; simp [burd, h0, h1]

end Example

end Lex.WeightedSides
