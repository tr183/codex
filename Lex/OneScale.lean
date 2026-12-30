import Lex.ChooserFacts
import Lex.FiniteLots

namespace Lex.OneScale

open Finset FiniteLots Contract Filter Topology Function

section Lemmas

variable {f g G : ℝ → ℝ} {p q r : ℝ}

theorem cont (hm : Monotone G) (h1 : r < 1) (h : ∀ s t, s < t → G s + G t ≤ 2 * G (s + r * (t - s))) : Continuous G := by
  refine continuous_iff_continuousAt.2 fun c => hm.continuousAt_iff_leftLim_eq_rightLim.2 ?_
  refine le_antisymm (hm.leftLim_le_rightLim le_rfl) ?_
  have key : ∀ s < c, G s ≤ 2 * leftLim G c - rightLim G c := fun s hs => by
    have hd : 0 < (1 - r) * (c - s) := mul_pos (by linarith) (by linarith)
    have h3 := h s (c + (1 - r) * (c - s) / 2) (by linarith)
    have h4 : rightLim G c ≤ G (c + (1 - r) * (c - s) / 2) := hm.rightLim_le (by linarith)
    have h5 : G (s + r * (c + (1 - r) * (c - s) / 2 - s)) ≤ leftLim G c := hm.le_leftLim (by nlinarith)
    linarith
  have h6 : leftLim G c ≤ 2 * leftLim G c - rightLim G c :=
    le_of_tendsto (hm.tendsto_leftLim c) (eventually_nhdsWithin_of_forall fun s hs => key s hs)
  linarith

theorem cont_of_mix (hp : 0 < p) (hq : 0 ≤ q) (hf : Monotone f) (hg : Monotone g) (h : Continuous fun t => p * f t + q * g t) : Continuous f := by
  have key : ∀ s t, dist (f s) (f t) ≤ p⁻¹ * dist (p * f s + q * g s) (p * f t + q * g t) := by
    have : ∀ s t, s ≤ t → dist (f s) (f t) ≤ p⁻¹ * dist (p * f s + q * g s) (p * f t + q * g t) := fun s t hst => by
      have h1 := hf hst
      have h2 := mul_le_mul_of_nonneg_left (hg hst) hq
      have h3 := mul_le_mul_of_nonneg_left h1 hp.le
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm (p * f s + q * g s), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        inv_mul_eq_div, le_div_iff₀ hp]
      linarith
    intro s t
    rcases le_total s t with h1 | h1
    · exact this s t h1
    · rw [dist_comm, dist_comm (p * f s + q * g s)]; exact this t s h1
  refine continuous_iff_continuousAt.2 fun c => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun s => key s c) ?_)
  have := (tendsto_iff_dist_tendsto_zero.1 (h.tendsto c)).const_mul p⁻¹
  simpa using this

def Two (p q a b a' b' : ℝ) : Prop :=
  (∀ φ, Chooser φ → p * φ a' + q * φ b' ≤ p * φ a + q * φ b) ∧ ∃ φ, Chooser φ ∧ p * φ a' + q * φ b' < p * φ a + q * φ b

theorem Two.sum {a b a' b' : ℝ} (h : Two p q a b a' b') : p * a' + q * b' ≤ p * a + q * b := h.1 id chooser_id

theorem Two.low {a b a' b' : ℝ} (hp : 0 < p) (hq : 0 < q) (h : Two p q a b a' b') : min a' b' ≤ min a b := by
  have h1 := h.1 _ (chooser_min (min a' b'))
  simp only [min_eq_right (min_le_left a' b'), min_eq_right (min_le_right a' b')] at h1
  have h2 := min_le_right a (min a' b')
  have h3 := min_le_right b (min a' b')
  refine le_min ?_ ?_
  · by_contra hc
    have : min a (min a' b') < min a' b' := (min_le_left _ _).trans_lt (not_le.1 hc)
    nlinarith [mul_lt_mul_of_pos_left this hp, mul_le_mul_of_nonneg_left h3 hq.le]
  · by_contra hc
    have : min b (min a' b') < min a' b' := (min_le_left _ _).trans_lt (not_le.1 hc)
    nlinarith [mul_lt_mul_of_pos_left this hq, mul_le_mul_of_nonneg_left h2 hp.le]

theorem two_same (hp : 0 < p) (hq : 0 < q) {a b c : ℝ} (hs : p * a + q * b ≤ (p + q) * c) (hne : ¬(a = c ∧ b = c)) : Two p q c c a b := by
  have hpq : 0 < p + q := by linarith
  refine ⟨fun φ hφ => ?_, _, chooser_min c, ?_⟩
  · have h1 := hφ.2.2 (Set.mem_univ a) (Set.mem_univ b) (div_nonneg hp.le hpq.le) (div_nonneg hq.le hpq.le) (by field_simp)
    simp only [smul_eq_mul] at h1
    have h2 : φ (p / (p + q) * a + q / (p + q) * b) ≤ φ c := hφ.1 (by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hpq]; linarith)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hpq.le
    have h4 : (p + q) * (p / (p + q) * φ a + q / (p + q) * φ b) = p * φ a + q * φ b := by field_simp
    linarith
  · rw [min_self]
    have h2 := min_le_right a c
    have h3 := min_le_right b c
    by_cases ha : a < c
    · have : min a c < c := (min_le_left _ _).trans_lt ha
      nlinarith [mul_lt_mul_of_pos_left this hp, mul_le_mul_of_nonneg_left h3 hq.le]
    · by_cases hb : b < c
      · have : min b c < c := (min_le_left _ _).trans_lt hb
        nlinarith [mul_lt_mul_of_pos_left this hq, mul_le_mul_of_nonneg_left h2 hp.le]
      · push Not at ha hb
        refine absurd ⟨le_antisymm ?_ ha, le_antisymm ?_ hb⟩ hne
        · nlinarith [mul_le_mul_of_nonneg_left hb hq.le]
        · nlinarith [mul_le_mul_of_nonneg_left ha hp.le]

theorem second_le (hp : 0 < p) (hq : 0 < q) (hf : StrictMono f) (hg : Continuous g)
    (h : ∀ c s t, p * s + q * t ≤ (p + q) * c → ¬(s = c ∧ t = c) → min (f s) (g t) ≤ min (f c) (g c)) (c : ℝ) : g c ≤ f c := by
  have key : ∀ t < c, g t ≤ f c := fun t ht => by
    have hd : 0 < q * (c - t) / p := div_pos (mul_pos hq (by linarith)) hp
    have h1 := (h c (c + q * (c - t) / p) t (by rw [mul_add, mul_div_cancel₀ _ hp.ne']; linarith) fun e => by linarith [e.2]).trans (min_le_left _ _)
    exact (min_le_iff.1 h1).resolve_left (not_le.2 (hf (by linarith)))
  exact le_of_tendsto (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall (s := Set.Iio c) (a := c) fun t ht => key t ht)

theorem two_scale (hp : 0 < p) (hq : 0 < q) (H : ∀ a b a' b', Two p q a b a' b' ↔ Two p q (f a) (g b) (f a') (g b')) :
    ∃ A B, 0 < A ∧ ∀ t, f t = A * t + B ∧ g t = A * t + B := by
  have hpq : 0 < p + q := by linarith

  have hf : StrictMono f := fun s t hst => by
    obtain ⟨-, φ, hφ, h⟩ := (H t 0 s 0).1 ⟨fun φ hφ => by nlinarith [hφ.1 hst.le], id, chooser_id, by simp only [id]; nlinarith⟩
    by_contra hc
    nlinarith [hφ.1 (not_lt.1 hc)]
  have hg : StrictMono g := fun s t hst => by
    obtain ⟨-, φ, hφ, h⟩ := (H 0 t 0 s).1 ⟨fun φ hφ => by nlinarith [hφ.1 hst.le], id, chooser_id, by simp only [id]; nlinarith⟩
    by_contra hc
    nlinarith [hφ.1 (not_lt.1 hc)]
  have hS : ∀ c s t, p * s + q * t ≤ (p + q) * c → ¬(s = c ∧ t = c) → Two p q (f c) (g c) (f s) (g t) := fun c s t h h' => (H c c s t).1 (two_same hp hq h h')
  have hsum : ∀ c s t, p * s + q * t ≤ (p + q) * c → p * f s + q * g t ≤ p * f c + q * g c := fun c s t h => by
    by_cases h' : s = c ∧ t = c
    · rw [h'.1, h'.2]
    · exact (hS c s t h h').sum

  have hGm : Monotone fun t => p * f t + q * g t := fun s t hst => by
    have h1 := mul_le_mul_of_nonneg_left (hf.monotone hst) hp.le
    have h2 := mul_le_mul_of_nonneg_left (hg.monotone hst) hq.le
    exact add_le_add h1 h2
  have hG : Continuous fun t => p * f t + q * g t := by
    refine cont (r := max p q / (p + q)) hGm ((div_lt_one hpq).2 (max_lt (by linarith) (by linarith))) fun s t hst => ?_
    have e : (p + q) * (s + max p q / (p + q) * (t - s)) = (p + q) * s + max p q * (t - s) := by field_simp
    have h1 := hsum (s + max p q / (p + q) * (t - s)) s t (by rw [e]; nlinarith [le_max_right p q])
    have h2 := hsum (s + max p q / (p + q) * (t - s)) t s (by rw [e]; nlinarith [le_max_left p q])
    linarith
  have hfc : Continuous f := cont_of_mix hp hq.le hf.monotone hg.monotone hG
  have hgc : Continuous g := cont_of_mix hq hp.le hg.monotone hf.monotone (by simpa only [add_comm] using hG)

  have hfg : ∀ c, g c = f c := fun c => le_antisymm (second_le hp hq hf hgc (fun c s t h h' => (hS c s t h h').low hp hq) c)
    (second_le hq hp hg hfc (fun c s t h h' => by
      have := (hS c t s (by linarith) (fun e => h' ⟨e.2, e.1⟩)).low hp hq
      rwa [min_comm, min_comm (f c)] at this) c)

  have heq : ∀ s t m, p * s + q * t = (p + q) * m → p * f s + q * f t = (p + q) * f m := fun s t m hm => by
    refine le_antisymm ?_ ?_
    · have := hsum m s t hm.le
      rw [hfg, hfg] at this
      linarith
    · by_contra hc
      have ho : IsOpen {x | p * f s + q * f x < (p + q) * f m} := isOpen_lt (by fun_prop) continuous_const
      have h1 : ∀ᶠ x in 𝓝[>] t, p * f s + q * f x < (p + q) * f m := nhdsWithin_le_nhds (ho.mem_nhds (not_le.1 hc))
      obtain ⟨x, hx, htx⟩ := (h1.and (eventually_nhdsWithin_of_forall (s := Set.Ioi t) (a := t) fun x hx => hx)).exists
      have h2 : Two p q m m s x := (H m m s x).2 (by
        rw [hfg, hfg]
        exact two_same hp hq hx.le fun e => by rw [e.1, e.2] at hx; linarith)
      have h3 := h2.sum
      have h4 : t < x := htx
      nlinarith

  have h0 : ∀ s, (p + q) * (f (p / (p + q) * s) - f 0) = p * (f s - f 0) := fun s => by
    have := heq s 0 (p / (p + q) * s) (by field_simp; ring)
    linarith
  have h0' : ∀ t, (p + q) * (f (q / (p + q) * t) - f 0) = q * (f t - f 0) := fun t => by
    have := heq 0 t (q / (p + q) * t) (by field_simp; ring)
    linarith
  have hadd : ∀ x y, f (x + y) - f 0 = (f x - f 0) + (f y - f 0) := fun x y => by
    have h1 := heq ((p + q) / p * x) ((p + q) / q * y) (x + y) (by field_simp)
    have h2 := h0 ((p + q) / p * x)
    have h3 := h0' ((p + q) / q * y)
    have e2 : p / (p + q) * ((p + q) / p * x) = x := by field_simp
    have e3 : q / (p + q) * ((p + q) / q * y) = y := by field_simp
    rw [e2] at h2
    rw [e3] at h3
    exact mul_left_cancel₀ hpq.ne' (by linarith)
  let F : ℝ →+ ℝ := AddMonoidHom.mk' (fun t => f t - f 0) hadd
  have hF : ∀ t, f t - f 0 = t * (f 1 - f 0) := fun t => by
    have := map_real_smul F (by exact hfc.sub continuous_const) t 1
    simpa [F] using this
  exact ⟨f 1 - f 0, f 0, sub_pos.2 (hf one_pos), fun t => ⟨by linarith [hF t], by rw [hfg]; linarith [hF t]⟩⟩

end Lemmas

section Places

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {f : ι → ℝ → ℝ}

theorem same_scale {A B : ℝ} (hA : 0 < A) (x y : ι → ℝ) : Weak univ w x y ↔ Weak univ w (fun i => A * x i + B) (fun i => A * y i + B) := by
  refine ⟨fun h φ hφ => h _ (Chooser.comp_affine hφ hA.le B), fun h φ hφ => ?_⟩
  have := h _ (Chooser.comp_affine hφ (inv_nonneg.2 hA.le) (-(A⁻¹ * B)))
  simpa only [mul_add, inv_mul_cancel_left₀ hA.ne', add_neg_cancel_right] using this

theorem sup_iff_weak {x y : ι → ℝ} : Sup univ w x y ↔ Weak univ w x y ∧ ¬ Weak univ w y x := by
  simp only [Sup, Weak, not_forall, not_le, exists_prop]

variable (hw : ∀ i, 0 < w i) (h2 : ∃ i j : ι, i ≠ j)
include hw h2

theorem verdicts_iff : (∀ x y, Sup univ w x y ↔ Sup univ w (fun i => f i (x i)) (fun i => f i (y i))) ↔ ∃ A B, 0 < A ∧ ∀ i t, f i t = A * t + B := by
  classical
  constructor
  · intro H
    have pair : ∀ i j, i ≠ j → ∃ A B, 0 < A ∧ ∀ t, f i t = A * t + B ∧ f j t = A * t + B := fun i j hij => by
      refine two_scale (hw i) (hw j) fun a b a' b' => ?_
      let z : ℝ → ℝ → ι → ℝ := fun a b k => if k = i then a else if k = j then b else 0
      have hzi : ∀ a b, z a b i = a := fun a b => ite_eq_left rfl
      have hzj : ∀ a b, z a b j = b := fun a b => (ite_eq_right hij.symm).trans (ite_eq_left rfl)
      have hz : ∀ a b k, k ≠ i → k ≠ j → z a b k = 0 := fun a b k h1 h2 => (ite_eq_right h1).trans (ite_eq_right h2)
      have hj : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ j⟩
      have e : ∀ (h : ι → ℝ → ℝ) (φ : ℝ → ℝ) (a b : ℝ), ∑ k, w k * φ (h k (z a b k)) = w i * φ (h i a) + w j * φ (h j b) + ∑ k ∈ (univ.erase i).erase j, w k * φ (h k 0) := fun h φ a b => by
        rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase _ _ hj, hzi, hzj, add_assoc]
        congr 2
        exact sum_congr rfl fun k hk => by rw [hz a b k (mem_erase.1 (mem_erase.1 hk).2).1 (mem_erase.1 hk).1]
      have e' : ∀ (h : ι → ℝ → ℝ) (a b a' b' : ℝ), Sup univ w (fun k => h k (z a b k)) (fun k => h k (z a' b' k)) ↔ Two (w i) (w j) (h i a) (h j b) (h i a') (h j b') := fun h a b a' b' => by
        unfold Sup Weak Two
        simp only [e h, add_le_add_iff_right, add_lt_add_iff_right]
      exact (e' (fun _ t => t) a b a' b').symm.trans ((H (z a b) (z a' b')).trans (e' f a b a' b'))
    obtain ⟨i, j, hij⟩ := h2
    obtain ⟨A, B, hA, h⟩ := pair i j hij
    refine ⟨A, B, hA, fun k t => ?_⟩
    by_cases hk : k = i
    · rw [hk]; exact (h t).1
    · obtain ⟨A', B', -, h'⟩ := pair i k (Ne.symm hk)
      rw [(h' t).2, ← (h' t).1]; exact (h t).1
  · rintro ⟨A, B, hA, h⟩ x y
    simp only [h, sup_iff_weak]
    exact and_congr (same_scale hA x y) (not_congr (same_scale hA y x))

theorem weak_iff : (∀ x y, Weak univ w x y ↔ Weak univ w (fun i => f i (x i)) (fun i => f i (y i))) ↔ ∃ A B, 0 < A ∧ ∀ i t, f i t = A * t + B := by
  refine ⟨fun H => (verdicts_iff hw h2).1 fun x y => ?_, ?_⟩
  · rw [sup_iff_weak, sup_iff_weak]
    exact and_congr (H x y) (not_congr (H y x))
  · rintro ⟨A, B, hA, h⟩ x y
    simp only [h]
    exact same_scale hA x y

end Places

theorem single {w : ℝ} (hw : 0 < w) (x y : Unit → ℝ) : Weak univ (fun _ : Unit => w) x y ↔ y () ≤ x () := by
  constructor
  · intro h
    have := h id chooser_id
    simpa [hw] using this
  · intro h φ hφ
    simpa [hw] using hφ.1 h

end Lex.OneScale
