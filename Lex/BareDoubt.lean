import Lex.FiniteLots
import Lex.AdmittedPriors

namespace Lex.BareDoubt

open Finset Filter FiniteLots

section Count

variable {ι κ : Type*} {P : Finset ι} {R : Finset κ} {w x y : ι → ℝ} {c u v : κ → ℝ}

noncomputable def gain (P : Finset ι) (w x y : ι → ℝ) (φ : ℝ → ℝ) : ℝ := ∑ i ∈ P, w i * (φ (x i) - φ (y i))

noncomputable def upTo (P : Finset ι) (w x y : ι → ℝ) (t : ℝ) : ℝ := gain P w x y (fun z => min z t)

theorem gain_eq (φ : ℝ → ℝ) : gain P w x y φ = ∑ i ∈ P, w i * φ (x i) - ∑ i ∈ P, w i * φ (y i) := by
  unfold gain
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem gain_swap (φ : ℝ → ℝ) : gain P w y x φ = -gain P w x y φ := by rw [gain_eq, gain_eq]; ring

theorem weak_iff_upTo : Weak P w x y ↔ ∀ t, 0 ≤ upTo P w x y t := by
  rw [weak_iff_caps]
  exact forall_congr' fun t => by rw [upTo, gain_eq, sub_nonneg]

theorem sup_iff_upTo : Sup P w x y ↔ (∀ t, 0 ≤ upTo P w x y t) ∧ ∃ t, 0 < upTo P w x y t := by
  rw [sup_iff_caps]
  refine and_congr (forall_congr' fun t => ?_) (exists_congr fun t => ?_) <;> rw [upTo, gain_eq]
  · rw [sub_nonneg]
  · rw [sub_pos]

theorem exists_levels (P : Finset ι) (R : Finset κ) (w x y : ι → ℝ) (c u v : κ → ℝ) : ∃ B : Finset ℝ, ∀ n : ℝ,
    (∀ t ∈ B, 0 ≤ n * upTo P w x y t + upTo R c u v t) →
      ∀ φ, Chooser φ → 0 ≤ n * gain P w x y φ + gain R c u v φ := by
  classical
  refine ⟨(P.disjSum R).image (Sum.elim x u) ∪ (P.disjSum R).image (Sum.elim y v), fun n h φ hφ => ?_⟩
  have key : ∀ ψ : ℝ → ℝ, n * gain P w x y ψ + gain R c u v ψ =
      ∑ i ∈ P.disjSum R, Sum.elim (fun i => n * w i) c i * ψ (Sum.elim x u i) -
        ∑ i ∈ P.disjSum R, Sum.elim (fun i => n * w i) c i * ψ (Sum.elim y v i) := fun ψ => by
    simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, gain_eq, mul_sub, mul_sum, mul_assoc]
    ring
  rw [key, sub_nonneg]
  refine Chooser.chooser_le_of_breakpoints _ _ _ _ (fun t ht => ?_) φ hφ
  have := h t ht
  rwa [upTo, upTo, key, sub_nonneg] at this

theorem eventually_nonneg_iff {G K : ℝ} : (∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) * G + K) ↔ 0 < G ∨ G = 0 ∧ 0 ≤ K := by
  constructor
  · intro h
    rcases lt_trichotomy G 0 with hG | hG | hG
    · obtain ⟨N, hN⟩ := eventually_atTop.1 h
      obtain ⟨m, hm⟩ := exists_nat_gt (K / -G)
      have h1 := hN (max N m) (le_max_left _ _)
      have h2 : (m : ℝ) ≤ (max N m : ℕ) := by exact_mod_cast le_max_right N m
      rw [div_lt_iff₀ (by linarith)] at hm
      nlinarith
    · obtain ⟨n, hn⟩ := h.exists
      exact Or.inr ⟨hG, by rw [hG] at hn; linarith⟩
    · exact Or.inl hG
  · rintro (hG | ⟨hG, hK⟩)
    · obtain ⟨m, hm⟩ := exists_nat_gt (-K / G)
      refine eventually_atTop.2 ⟨m, fun n hn => ?_⟩
      have h2 : (m : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_lt_iff₀ hG] at hm
      nlinarith
    · exact Eventually.of_forall fun n => by rw [hG]; linarith

theorem eventually_pos_iff {G K : ℝ} : (∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * G + K) ↔ 0 < G ∨ G = 0 ∧ 0 < K := by
  constructor
  · intro h
    rcases (eventually_nonneg_iff.1 (h.mono fun n hn => hn.le)) with hG | ⟨hG, -⟩
    · exact Or.inl hG
    · obtain ⟨n, hn⟩ := h.exists
      exact Or.inr ⟨hG, by rw [hG] at hn; linarith⟩
  · rintro (hG | ⟨hG, hK⟩)
    · obtain ⟨m, hm⟩ := exists_nat_gt (-K / G)
      refine eventually_atTop.2 ⟨m, fun n hn => ?_⟩
      have h2 : (m : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_lt_iff₀ hG] at hm
      nlinarith
    · exact Eventually.of_forall fun n => by rw [hG]; linarith

theorem eventually_weak_iff : (∀ᶠ n : ℕ in atTop, ∀ φ, Chooser φ → 0 ≤ (n : ℝ) * gain P w x y φ + gain R c u v φ) ↔
    ∀ t, 0 < upTo P w x y t ∨ upTo P w x y t = 0 ∧ 0 ≤ upTo R c u v t := by
  constructor
  · exact fun h t => eventually_nonneg_iff.1 (h.mono fun n hn => hn _ (chooser_min t))
  · intro h
    obtain ⟨B, hB⟩ := exists_levels P R w x y c u v
    exact ((Filter.eventually_all_finset B).2 fun t _ => eventually_nonneg_iff.2 (h t)).mono fun n hn => hB n hn

theorem eventually_strict_iff
    (hw : ∀ t, 0 < upTo P w x y t ∨ upTo P w x y t = 0 ∧ 0 ≤ upTo R c u v t) :
    (∃ φ, Chooser φ ∧ ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * gain P w x y φ + gain R c u v φ) ↔
      ∃ t, 0 < upTo P w x y t ∨ upTo P w x y t = 0 ∧ 0 < upTo R c u v t := by
  constructor
  · rintro ⟨φ, hφ, h⟩
    by_contra hno
    push Not at hno
    have h0 : ∀ t, upTo P w x y t = 0 ∧ upTo R c u v t = 0 := fun t => by
      obtain ⟨h1, h2⟩ := hno t
      rcases hw t with h3 | ⟨h3, h4⟩
      · exact absurd h3 (not_lt.2 h1)
      · exact ⟨h3, le_antisymm (h2 h3) h4⟩
    obtain ⟨B, hB⟩ := exists_levels P R w y x c v u
    obtain ⟨n, hn⟩ := h.exists
    have := hB n (fun t _ => by
      have e1 : upTo P w y x t = 0 := by rw [upTo, gain_swap, ← upTo, (h0 t).1, neg_zero]
      have e2 : upTo R c v u t = 0 := by rw [upTo, gain_swap, ← upTo, (h0 t).2, neg_zero]
      rw [e1, e2, mul_zero, zero_add]) φ hφ
    rw [gain_swap, gain_swap (P := R)] at this
    linarith
  · rintro ⟨t, h⟩
    exact ⟨_, chooser_min t, eventually_pos_iff.2 h⟩

end Count

section Contract

variable {W : World} {C : Contract W} {Θ : Type*} {A : Finset Θ} {p : Θ → C.State → ℝ} {l l' : C.Law}
  {ι : Type*} [Fintype ι]

structure Repeats (C : Contract W) (l' l : C.Law) (D : ℕ) (Q : Finset W.Being) (e : ℕ → ι → W.Being) (w : ι → ℝ)
    (x y : C.State → ι → ℝ) : Prop where
  inj : ∀ g i g' i', e g i = e g' i' → g = g' ∧ i = i'
  gen : ∀ g i, W.gen (e g i) = D + g
  chance : ∀ g i, C.chance (e g i) = w i
  new : ∀ s g i, C.welfare l' s (e g i) = x s i
  old : ∀ s g i, C.welfare l s (e g i) = y s i
  apart : ∀ g i, e g i ∉ Q
  same : ∀ s b, b ∉ Q → (∀ g i, b ≠ e g i) → C.welfare l' s b = C.welfare l s b

variable {D : ℕ} {Q : Finset W.Being} {e : ℕ → ι → W.Being} {w : ι → ℝ} {x y : C.State → ι → ℝ}

noncomputable abbrev each (C : Contract W) (q : C.State → ℝ) (w : ι → ℝ) (x y : C.State → ι → ℝ) (φ : ℝ → ℝ) : ℝ :=
  gain (C.states ×ˢ (univ : Finset ι)) (fun k => q k.1 * w k.2) (fun k => x k.1 k.2) (fun k => y k.1 k.2) φ

noncomputable abbrev once (C : Contract W) (l' l : C.Law) (Q : Finset W.Being) (q : C.State → ℝ) (φ : ℝ → ℝ) : ℝ :=
  gain (C.states ×ˢ Q) (fun k => q k.1 * C.chance k.2) (fun k => C.welfare l' k.1 k.2) (fun k => C.welfare l k.1 k.2) φ

theorem value_sub (h : Repeats C l' l D Q e w x y) (q : C.State → ℝ) (φ : ℝ → ℝ) {T : ℕ} (hT : D ≤ T)
    (hQ : ∀ b ∈ Q, W.gen b ≤ T) : AdmittedPriors.valueP C q T φ l' - AdmittedPriors.valueP C q T φ l =
      ((T + 1 - D : ℕ) : ℝ) * each C q w x y φ + once C l' l Q q φ := by
  classical
  rw [AdmittedPriors.valueP_sub]
  unfold each once gain
  rw [sum_product, sum_product, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  set f : W.Being → ℝ := fun b => q s * C.chance b * (φ (C.welfare l' s b) - φ (C.welfare l s b)) with hf
  set E : Finset W.Being := (range (T + 1 - D) ×ˢ (univ : Finset ι)).image fun k => e k.1 k.2 with hE
  have hsub : E ∪ Q ⊆ W.upto T := by
    intro b hb
    rcases mem_union.1 hb with hb | hb
    · obtain ⟨⟨g, i⟩, hk, rfl⟩ := mem_image.1 hb
      have := mem_range.1 (mem_product.1 hk).1
      exact W.mem_upto.2 (by rw [h.gen]; omega)
    · exact W.mem_upto.2 (hQ b hb)
  have hdis : Disjoint E Q := disjoint_left.2 fun b hb hb' => by
    obtain ⟨⟨g, i⟩, -, rfl⟩ := mem_image.1 hb
    exact h.apart g i hb'
  have h0 : ∑ b ∈ W.upto T, f b = ∑ b ∈ E ∪ Q, f b := by
    refine (sum_subset hsub fun b hb hn => ?_).symm
    rw [mem_union, not_or] at hn
    rw [hf]
    dsimp only
    rw [h.same s b hn.2 fun g i hbe => hn.1 ?_, sub_self, mul_zero]
    rw [hE, mem_image]
    refine ⟨(g, i), mem_product.2 ⟨mem_range.2 ?_, mem_univ _⟩, hbe.symm⟩
    have := W.mem_upto.1 hb
    rw [hbe, h.gen] at this
    omega
  have h1 : ∑ b ∈ E, f b = ((T + 1 - D : ℕ) : ℝ) * ∑ i : ι, q s * w i * (φ (x s i) - φ (y s i)) := by
    have hin : Set.InjOn (fun k : ℕ × ι => e k.1 k.2) (range (T + 1 - D) ×ˢ (univ : Finset ι) : Finset (ℕ × ι)) := by
      rintro ⟨g, i⟩ - ⟨g', i'⟩ - hee
      obtain ⟨h1, h2⟩ := h.inj g i g' i' hee
      rw [h1, h2]
    have hterm : ∀ g i, f (e g i) = q s * w i * (φ (x s i) - φ (y s i)) := fun g i => by
      rw [hf]
      dsimp only
      rw [h.chance, h.new, h.old]
    rw [hE, sum_image hin, sum_product]
    simp only [hterm, sum_const, card_range, nsmul_eq_mul]
  rw [h0, sum_union hdis, h1]

theorem eventually_shift {S : ℕ → Prop} (D : ℕ) : (∀ᶠ T in atTop, S (T + 1 - D)) ↔ ∀ᶠ n in atTop, S n := by
  rw [eventually_atTop, eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N + 1, fun n hn => ?_⟩
    have := hN (n + D - 1) (by omega)
    rwa [show n + D - 1 + 1 - D = n by omega] at this
  · rintro ⟨N, hN⟩
    exact ⟨N + D, fun T hT => hN _ (by omega)⟩

theorem eventually_long (h : Repeats C l' l D Q e w x y) : ∀ᶠ T in atTop, ∀ (q : C.State → ℝ) (φ : ℝ → ℝ),
    AdmittedPriors.valueP C q T φ l' - AdmittedPriors.valueP C q T φ l =
      ((T + 1 - D : ℕ) : ℝ) * each C q w x y φ + once C l' l Q q φ := by
  filter_upwards [eventually_ge_atTop D, (Filter.eventually_all_finset Q).2 fun b _ => eventually_ge_atTop (W.gen b)]
    with T h1 h2 q φ
  exact value_sub h q φ h1 h2

theorem weak_repeats_iff (h : Repeats C l' l D Q e w x y) (q : C.State → ℝ) : (∀ᶠ T in atTop, ∀ φ, Chooser φ →
      AdmittedPriors.valueP C q T φ l ≤ AdmittedPriors.valueP C q T φ l') ↔
    ∀ t, 0 < each C q w x y (fun z => min z t) ∨
      each C q w x y (fun z => min z t) = 0 ∧ 0 ≤ once C l' l Q q (fun z => min z t) := by
  refine Iff.trans ?_ (eventually_weak_iff (P := C.states ×ˢ (univ : Finset ι)) (R := C.states ×ˢ Q))
  rw [← eventually_shift (S := fun n => ∀ φ, Chooser φ → 0 ≤ (n : ℝ) * each C q w x y φ + once C l' l Q q φ) D]
  refine eventually_congr ((eventually_long h).mono fun T hT => forall₂_congr fun φ _ => ?_)
  rw [← hT q φ, sub_nonneg]

theorem beats_repeats_iff (h : Repeats C l' l D Q e w x y) : AdmittedPriors.Beats C A p l' l ↔
    (∀ θ ∈ A, ∀ t, 0 < each C (p θ) w x y (fun z => min z t) ∨
      each C (p θ) w x y (fun z => min z t) = 0 ∧ 0 ≤ once C l' l Q (p θ) (fun z => min z t)) ∧
    ∃ θ ∈ A, ∃ t, 0 < each C (p θ) w x y (fun z => min z t) ∨
      each C (p θ) w x y (fun z => min z t) = 0 ∧ 0 < once C l' l Q (p θ) (fun z => min z t) := by
  have weak : (∀ᶠ T in atTop, ∀ θ ∈ A, ∀ φ, Chooser φ →
      AdmittedPriors.valueP C (p θ) T φ l ≤ AdmittedPriors.valueP C (p θ) T φ l') ↔
      ∀ θ ∈ A, ∀ t, 0 < each C (p θ) w x y (fun z => min z t) ∨
        each C (p θ) w x y (fun z => min z t) = 0 ∧ 0 ≤ once C l' l Q (p θ) (fun z => min z t) := by
    rw [Filter.eventually_all_finset]
    exact forall₂_congr fun θ _ => weak_repeats_iff h (p θ)
  unfold AdmittedPriors.Beats
  rw [weak]
  refine and_congr_right fun hw => exists_congr fun θ => and_congr_right fun hθ => ?_
  refine Iff.trans ?_ (eventually_strict_iff (P := C.states ×ˢ (univ : Finset ι)) (R := C.states ×ˢ Q) (hw θ hθ))
  refine exists_congr fun φ => and_congr_right fun _ => ?_
  rw [← eventually_shift (S := fun n => 0 < (n : ℝ) * each C (p θ) w x y φ + once C l' l Q (p θ) φ) D]
  refine eventually_congr ((eventually_long h).mono fun T hT => ?_)
  rw [← hT (p θ) φ, sub_pos]

theorem at_horizon_iff (h : Repeats C l' l D Q e w x y) (q : C.State → ℝ) {T : ℕ} (hT : D ≤ T)
    (hQ : ∀ b ∈ Q, W.gen b ≤ T) : (∀ φ, Chooser φ → AdmittedPriors.valueP C q T φ l ≤ AdmittedPriors.valueP C q T φ l') ↔
    ∀ t, -once C l' l Q q (fun z => min z t) ≤ ((T + 1 - D : ℕ) : ℝ) * each C q w x y (fun z => min z t) := by
  constructor
  · intro h1 t
    have := h1 _ (chooser_min t)
    have h2 := value_sub h q (fun z => min z t) hT hQ
    linarith
  · intro h1 φ hφ
    obtain ⟨B, hB⟩ := exists_levels (C.states ×ˢ (univ : Finset ι)) (C.states ×ˢ Q) (fun k => q k.1 * w k.2)
      (fun k => x k.1 k.2) (fun k => y k.1 k.2) (fun k => q k.1 * C.chance k.2) (fun k => C.welfare l' k.1 k.2)
      (fun k => C.welfare l k.1 k.2)
    have h2 := hB ((T + 1 - D : ℕ) : ℝ) (fun t _ => by have := h1 t; unfold upTo; linarith) φ hφ
    have h3 := value_sub h q φ hT hQ
    linarith

theorem beats_finite_iff (h : ∀ s b, b ∉ Q → C.welfare l' s b = C.welfare l s b) : AdmittedPriors.Beats C A p l' l ↔
    (∀ θ ∈ A, ∀ t, 0 ≤ once C l' l Q (p θ) (fun z => min z t)) ∧
      ∃ θ ∈ A, ∃ t, 0 < once C l' l Q (p θ) (fun z => min z t) := by
  have hr : Repeats C l' l 0 Q (fun _ (i : Empty) => i.elim) (fun i => i.elim) (fun _ i => i.elim) (fun _ i => i.elim) :=
    ⟨fun _ i => i.elim, fun _ i => i.elim, fun _ i => i.elim, fun _ _ i => i.elim, fun _ _ i => i.elim, fun _ i => i.elim,
      fun s b hb _ => h s b hb⟩
  rw [beats_repeats_iff hr]
  simp [each, gain]

end Contract

section TwoLosers

variable {v w y z c m : ℝ}

theorem two_losers_iff (hv : 0 < v) (hw : 0 < w) (hc : 0 < c) (hm : 0 < m) :
    (∀ t, v * (min y t - min (y - c) t) ≤ w * (min z t - min (z - m) t)) ↔
      z - m ≤ y - c ∧ v * c ≤ w * min m (y - (z - m)) := by
  constructor
  · intro h
    have h1 : z - m ≤ y - c := by
      by_contra hlt
      push Not at hlt
      have := h (min (z - m) y)
      have e1 : min (z - m) (min (z - m) y) = min (z - m) y := min_eq_right (min_le_left _ _)
      have e2 : min z (min (z - m) y) = min (z - m) y := min_eq_right ((min_le_left _ _).trans (by linarith))
      have e3 : min y (min (z - m) y) = min (z - m) y := min_eq_right (min_le_right _ _)
      have e4 : y - c < min (z - m) y := lt_min hlt (by linarith)
      rw [e1, e2, e3, min_eq_left e4.le, sub_self, mul_zero] at this
      nlinarith
    refine ⟨h1, ?_⟩
    have := h y
    rw [min_self, min_eq_left (show y - c ≤ y by linarith), min_eq_left (show z - m ≤ y by linarith)] at this
    have e : min m (y - (z - m)) = min z y - (z - m) := by
      rw [← min_sub_sub_right]; congr 1; ring
    rw [e]
    linarith
  · rintro ⟨h1, h2⟩ t
    have hR : 0 ≤ min z t - min (z - m) t := sub_nonneg.2 (min_le_min_right t (by linarith))
    rcases le_or_gt t (y - c) with ht | ht
    · rw [min_eq_right ht, min_eq_right (show t ≤ y by linarith), sub_self, mul_zero]
      exact mul_nonneg hw.le hR
    · rw [min_eq_left ht.le, min_eq_left (show z - m ≤ t by linarith)]
      have hmm : w * min m (y - (z - m)) ≤ w * m := mul_le_mul_of_nonneg_left (min_le_left _ _) hw.le
      have hmy : w * min m (y - (z - m)) ≤ w * (y - (z - m)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hw.le
      have hyt : min y t - (y - c) ≤ c := by linarith [min_le_left y t]
      rcases le_total z t with hz | hz
      · rw [min_eq_left hz]
        nlinarith [mul_le_mul_of_nonneg_left hyt hv.le]
      · rw [min_eq_right hz]
        rcases le_total y t with hy | hy
        · rw [min_eq_left hy]
          nlinarith
        · rw [min_eq_right hy]
          have hs : 0 < t - (y - c) := by linarith
          have hd : 0 ≤ y - c - (z - m) := by linarith
          have k1 : v * c * (t - (y - c)) ≤ w * (y - (z - m)) * (t - (y - c)) :=
            mul_le_mul_of_nonneg_right (h2.trans hmy) hs.le
          have k2 : w * (y - (z - m)) * (t - (y - c)) ≤ w * (t - (z - m)) * c := by
            have : 0 ≤ w * ((y - c - (z - m)) * (y - t)) := mul_nonneg hw.le (mul_nonneg hd (by linarith))
            nlinarith
          have k3 : v * (t - (y - c)) * c ≤ w * (t - (z - m)) * c := by linarith
          exact le_of_mul_le_mul_right k3 hc

theorem two_losers_lt (hv : 0 < v) (hw : 0 < w) (hc : 0 < c) (hm : 0 < m) (h1 : z - m < y - c)
    (h2 : v * c < w * min m (y - (z - m))) {t : ℝ} (ht : z - m < t) :
    v * (min y t - min (y - c) t) < w * (min z t - min (z - m) t) := by
  rw [min_eq_left ht.le]
  have hR : 0 < min z t - (z - m) := sub_pos.2 (lt_min (by linarith) ht)
  rcases le_or_gt t (y - c) with hty | hty
  · rw [min_eq_right hty, min_eq_right (show t ≤ y by linarith), sub_self, mul_zero]
    exact mul_pos hw hR
  ·
    have hpos : 0 < min y t - (y - c) := sub_pos.2 (lt_min (by linarith) hty)
    have hv' : 0 < w * min m (y - (z - m)) / c := div_pos (lt_trans (mul_pos hv hc) h2) hc
    have := (two_losers_iff (v := w * min m (y - (z - m)) / c) (y := y) (z := z) hv' hw hc hm).2
      ⟨h1.le, by rw [div_mul_cancel₀ _ hc.ne']⟩ t
    rw [min_eq_left hty.le, min_eq_left ht.le] at this
    have hlt : v < w * min m (y - (z - m)) / c := (lt_div_iff₀ hc).2 h2
    rw [min_eq_left hty.le]
    exact (mul_lt_mul_of_pos_right hlt hpos).trans_le this

theorem many_losers_iff {ι : Type*} {P : Finset ι} {v c : ι → ℝ} (hP : P.Nonempty) (hv : ∀ i ∈ P, 0 < v i)
    (hw : 0 < w) (hc : ∀ i ∈ P, 0 < c i) (hm : 0 < m) :
    (∀ t, ∑ i ∈ P, v i * (min y t - min (y - c i) t) ≤ w * (min z t - min (z - m) t)) ↔
      (∀ i ∈ P, z - m ≤ y - c i) ∧ ∑ i ∈ P, v i * c i ≤ w * min m (y - (z - m)) := by
  have hnn : ∀ t, ∀ i ∈ P, 0 ≤ v i * (min y t - min (y - c i) t) := fun t i hi =>
    mul_nonneg (hv i hi).le (sub_nonneg.2 (min_le_min_right t (by linarith [hc i hi])))
  constructor
  · intro h
    have h1 : ∀ i ∈ P, z - m ≤ y - c i := fun i hi => by
      by_contra hlt
      push Not at hlt
      have h2 := h (min (z - m) y)
      have h3 := (single_le_sum (hnn (min (z - m) y)) hi).trans h2
      have e1 : min (z - m) (min (z - m) y) = min (z - m) y := min_eq_right (min_le_left _ _)
      have e2 : min z (min (z - m) y) = min (z - m) y := min_eq_right ((min_le_left _ _).trans (by linarith))
      have e3 : min y (min (z - m) y) = min (z - m) y := min_eq_right (min_le_right _ _)
      have e4 : y - c i < min (z - m) y := lt_min hlt (by linarith [hc i hi])
      rw [e1, e2, e3, min_eq_left e4.le, sub_self, mul_zero] at h3
      nlinarith [hv i hi]
    refine ⟨h1, ?_⟩
    obtain ⟨i₀, hi₀⟩ := hP
    have h2 := h y
    rw [min_eq_left (show z - m ≤ y by linarith [h1 i₀ hi₀, hc i₀ hi₀])] at h2
    have e : min m (y - (z - m)) = min z y - (z - m) := by rw [← min_sub_sub_right]; congr 1; ring
    rw [e]
    refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) h2
    rw [min_self, min_eq_left (show y - c i ≤ y by linarith [hc i hi])]
    ring
  · rintro ⟨h1, h2⟩ t
    set S := ∑ i ∈ P, v i * c i with hS
    have hS0 : 0 < S := sum_pos (fun i hi => mul_pos (hv i hi) (hc i hi)) hP

    have h3 : ∀ i ∈ P, v i * (min y t - min (y - c i) t) ≤ w * (v i * c i / S) * (min z t - min (z - m) t) := fun i hi => by
      have hvc := mul_pos (hv i hi) (hc i hi)
      refine (two_losers_iff (hv i hi) (mul_pos hw (div_pos hvc hS0)) (hc i hi) hm).2 ⟨h1 i hi, ?_⟩ t
      have : v i * c i = S * (v i * c i / S) := by field_simp
      calc v i * c i = S * (v i * c i / S) := this
        _ ≤ w * min m (y - (z - m)) * (v i * c i / S) := mul_le_mul_of_nonneg_right h2 (div_pos hvc hS0).le
        _ = _ := by ring
    refine (sum_le_sum h3).trans (le_of_eq ?_)
    rw [← sum_mul, ← mul_sum, ← sum_div, ← hS, div_self hS0.ne', mul_one]

end TwoLosers

end Lex.BareDoubt
