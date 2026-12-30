import Lex.LifeRules
import Lex.DueProcess

namespace Lex.DirectiveCapture

open Finset Contract FiniteLots LifeRules

section Capture

variable {ι : Type*} {I : Finset ι} {q q' a H : ι → ℝ} {z L : ℝ}

theorem capture_prefers (hH : ∀ i ∈ I, 0 ≤ H i) (hlow : ∀ i ∈ I, q i < q' i → z - L ≤ a i - H i)
    (h1 : ∑ i ∈ I, max (q' i - q i) 0 ≤ 1) (hL : ∑ i ∈ I, max (q' i - q i) 0 * H i ≤ L) :
    ∀ φ, Chooser φ → φ (z - L) + ∑ i ∈ I, (q i * φ (a i - H i) + (1 - q i) * φ (a i)) ≤
      φ z + ∑ i ∈ I, (q' i * φ (a i - H i) + (1 - q' i) * φ (a i)) := by
  intro φ hφ
  have he : ∀ i, 0 ≤ max (q' i - q i) 0 := fun i => le_max_right _ _
  have key := (trade_iff (I := I) (J := (univ : Finset Unit)) (v := fun i => max (q' i - q i) 0) (a := a) (L := H)
    (w := fun _ => 1) (b := fun _ => z) (H := fun _ => L)).2 (fun k => ?_) φ hφ
  · simp only [univ_unique, sum_singleton, one_mul] at key
    have hsum : ∑ i ∈ I, (q i * φ (a i - H i) + (1 - q i) * φ (a i)) - ∑ i ∈ I, (q' i * φ (a i - H i) + (1 - q' i) *
      φ (a i)) ≤
        ∑ i ∈ I, max (q' i - q i) 0 * φ (a i) - ∑ i ∈ I, max (q' i - q i) 0 * φ (a i - H i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have hd : 0 ≤ φ (a i) - φ (a i - H i) := sub_nonneg.2 (hφ.1 (by linarith [hH i hi]))
      have := mul_le_mul_of_nonneg_right (le_max_left (q' i - q i) 0) hd
      linarith
    linarith
  · simp only [univ_unique, sum_singleton, one_mul]
    have hL0 : 0 ≤ L := (Finset.sum_nonneg fun i hi => mul_nonneg (he i) (hH i hi)).trans hL

    have hb : ∀ i ∈ I, max (q' i - q i) 0 * lossBelow k (a i) (H i) ≤
        max (q' i - q i) 0 * min (H i) (max (k - (z - L)) 0) := by
      intro i hi
      by_cases hq : q i < q' i
      · refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (he i)
        · unfold lossBelow
          have := max_le_max (by linarith : k - (a i - H i) ≤ (k - a i) + H i) (le_refl (0 : ℝ))
          have h2 : max ((k - a i) + H i) 0 ≤ max (k - a i) 0 + H i :=
            max_le (by linarith [le_max_left (k - a i) 0]) (by linarith [le_max_right (k - a i) 0, hH i hi])
          linarith
        · unfold lossBelow
          have := max_le_max (by linarith [hlow i hi hq] : k - (a i - H i) ≤ k - (z - L)) (le_refl (0 : ℝ))
          linarith [le_max_right (k - a i) 0]
      · rw [max_eq_right (by linarith [not_lt.1 hq] : q' i - q i ≤ 0), zero_mul, zero_mul]
    refine (Finset.sum_le_sum hb).trans ?_
    have hr : 0 ≤ max (k - (z - L)) 0 := le_max_right _ _
    have a1 : ∑ i ∈ I, max (q' i - q i) 0 * min (H i) (max (k - (z - L)) 0) ≤ L :=
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (he i)).trans hL
    have a2 : ∑ i ∈ I, max (q' i - q i) 0 * min (H i) (max (k - (z - L)) 0) ≤ max (k - (z - L)) 0 := by
      refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (he i)).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left hr h1
    refine (le_min a1 a2).trans ?_
    unfold lossBelow
    rcases le_total k z with h | h
    · rw [max_eq_right (by linarith : k - z ≤ 0), sub_zero]; exact min_le_right _ _
    · rw [max_eq_left (by linarith : 0 ≤ k - z), max_eq_left (by linarith : 0 ≤ k - (z - L))]
      exact (min_le_left _ _).trans (by linarith)

theorem capture_one_iff {a H e z L : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hH : 0 < H) (hL : 0 ≤ L) :
    (∀ φ, Chooser φ → φ (z - L) + e * φ a ≤ φ z + e * φ (a - H)) ↔ z - L ≤ a - H ∧ e * H ≤ L := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have h1 := h _ (chooser_min (min a (z - L)))
      have hk : a - H < min a (z - L) := lt_min (by linarith) (not_le.1 hlt)
      rw [min_eq_right (min_le_right a (z - L)), min_eq_right (min_le_left a (z - L)),
        min_eq_right ((min_le_right a (z - L)).trans (by linarith)), min_eq_left hk.le] at h1
      nlinarith
    · have h1 := h id chooser_id
      simp only [id] at h1
      linarith
  · rintro ⟨h1, h2⟩ φ hφ
    have := capture_prefers (I := (univ : Finset Unit)) (q := fun _ => 0) (q' := fun _ => e) (a := fun _ => a)
      (H := fun _ => H) (z := z) (L := L) (fun _ _ => hH.le) (fun _ _ _ => h1) (by simpa [max_eq_left he.le] using he1)
      (by simpa [max_eq_left he.le] using h2) φ hφ
    simp only [univ_unique, sum_singleton] at this
    linarith

end Capture

theorem directive_iff {a d x y ρ : ℝ} (had : a < d) (hyx : y ≤ x) (hρ : 1 ≤ ρ) :
    (∀ φ, Chooser φ → φ d + ρ * φ y ≤ φ a + ρ * φ x) ↔ y ≤ a ∧ d - a ≤ ρ * (x - y) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hy
      have hk : a < min y d := lt_min (not_le.1 hy) had
      have h1 := h _ (chooser_min (min y d))
      rw [min_eq_right (min_le_right y d), min_eq_right (min_le_left y d), min_eq_left hk.le,
        min_eq_right ((min_le_left y d).trans hyx)] at h1
      linarith
    · have h1 := h id chooser_id
      simp only [id] at h1
      linarith
  · rintro ⟨hy, hg⟩ φ hφ

    have h := (trade_iff (I := (univ : Finset Unit)) (J := (univ : Finset Unit)) (v := fun _ => 1) (a := fun _ => d)
      (L := fun _ => d - a) (w := fun _ => ρ) (b := fun _ => x) (H := fun _ => x - y)).2 (fun k => ?_) φ hφ
    · simp only [univ_unique, sum_singleton, one_mul] at h
      rw [show d - (d - a) = a by ring, show x - (x - y) = y by ring] at h
      exact h
    · simp only [univ_unique, sum_singleton, one_mul, lossBelow]
      rw [show d - (d - a) = a by ring, show x - (x - y) = y by ring]
      have e0 : 0 ≤ max (k - y) 0 - max (k - x) 0 := sub_nonneg.2 (max_le_max (by linarith) le_rfl)
      rcases le_total k a with h1 | h1
      · rw [max_eq_right (by linarith : k - a ≤ 0), max_eq_right (by linarith : k - d ≤ 0), sub_zero]
        exact mul_nonneg (by linarith) e0
      · rw [max_eq_left (by linarith : 0 ≤ k - a), max_eq_left (by linarith : 0 ≤ k - y)]
        rcases le_total k x with h2 | h2
        · rw [max_eq_right (by linarith : k - x ≤ 0)]
          have : k - a ≤ ρ * (k - y - 0) := by nlinarith
          linarith [le_max_right (k - d) 0]
        · rw [max_eq_left (by linarith : 0 ≤ k - x)]
          have : ρ * (k - y - (k - x)) = ρ * (x - y) := by ring
          rw [this]
          linarith [le_max_left (k - d) 0]

theorem directive_no_gain {a d x y ρ : ℝ} (hda : d ≤ a) (hyx : y < x) (hρ : 0 < ρ) :
    (∀ φ, Chooser φ → φ d + ρ * φ y ≤ φ a + ρ * φ x) ∧ d + ρ * y < a + ρ * x :=
  ⟨fun _ hφ => add_le_add (hφ.1 hda) (mul_le_mul_of_nonneg_left (hφ.1 hyx.le) hρ.le),
    add_lt_add_of_le_of_lt hda (mul_lt_mul_of_pos_left hyx hρ)⟩

theorem duty_iff {x y v p : ℝ} (hv : 0 < v) (hp : 0 ≤ p) :
    (∀ φ, Chooser φ → φ x + φ y ≤ φ (x - v) + φ (y + p)) ↔ y ≤ x - v ∧ v ≤ p := by
  have h := directive_iff (a := x - v) (d := x) (x := y + p) (y := y) (ρ := 1) (by linarith) (by linarith) le_rfl
  simp only [one_mul, sub_sub_cancel, add_sub_cancel_left] at h
  exact h

section Laws

variable {W : World} {C : Contract W}

theorem freeze_prefers {frz conf : C.Law} {b : W.Being} {R : C.State → ℝ} (hR : ∀ s, 0 ≤ R s)
    (hb : ∀ s, C.welfare frz s b = C.welfare conf s b + R s)
    (ho : ∀ s x, x ≠ b → C.welfare frz s x = C.welfare conf s x) :
    C.Prefers frz conf ∧ (C.Superior frz conf ↔ ∃ s, 0 < R s) := by
  have hle : ∀ s x, C.welfare conf s x ≤ C.welfare frz s x := fun s x => by
    by_cases h : x = b
    · rw [h, hb]; linarith [hR s]
    · rw [ho s x h]
  refine ⟨Contract.prefers_of_le hle, fun h => ?_, fun ⟨s, hs⟩ =>
    Contract.superior_of_paretoBetter ⟨hle, s, b, by rw [hb]; linarith⟩⟩
  by_contra hn
  push Not at hn
  have e : C.welfare frz = C.welfare conf := by
    funext s x
    by_cases h : x = b
    · rw [h, hb, le_antisymm (hn s) (hR s), add_zero]
    · exact ho s x h
  obtain ⟨φ, -, hlt⟩ := h.2
  obtain ⟨T, hT⟩ := hlt.exists
  unfold Contract.value at hT
  rw [e] at hT
  exact lt_irrefl _ hT

theorem one_of_two_superior {G : Finset W.Being} {no a b one : C.Law}
    (hout : ∀ s x, x ∉ G → C.welfare one s x = C.welfare no s x)
    (hone : ∀ s, (∀ x ∈ G, C.welfare one s x = C.welfare a s x) ∨ ∀ x ∈ G, C.welfare one s x = C.welfare b s x)
    (ha : ∀ φ, Chooser φ → ∀ s, ∑ x ∈ G, C.chance x * φ (C.welfare no s x) ≤ ∑ x ∈ G, C.chance x * φ (C.welfare a s x))
    (hb : ∀ φ, Chooser φ → ∀ s, ∑ x ∈ G, C.chance x * φ (C.welfare no s x) ≤ ∑ x ∈ G, C.chance x * φ (C.welfare b s x))
    (hlt : ∃ φ, Chooser φ ∧ ∃ s, ∑ x ∈ G, C.chance x * φ (C.welfare no s x) < ∑ x ∈ G, C.chance x * φ (C.welfare a s
      x) ∧
      ∑ x ∈ G, C.chance x * φ (C.welfare no s x) < ∑ x ∈ G, C.chance x * φ (C.welfare b s x)) : C.Superior one no := by
  have e : ∀ (φ : ℝ → ℝ) s,
      ∑ x ∈ G, C.chance x * φ (C.welfare one s x) = ∑ x ∈ G, C.chance x * φ (C.welfare a s x) ∨
        ∑ x ∈ G, C.chance x * φ (C.welfare one s x) = ∑ x ∈ G, C.chance x * φ (C.welfare b s x) := fun φ s =>
    (hone s).imp (fun h => Finset.sum_congr rfl fun x hx => by rw [h x hx])
      fun h => Finset.sum_congr rfl fun x hx => by rw [h x hx]
  refine Contract.superior_of_groupState hout (fun φ hφ s => ?_) ?_
  · rcases e φ s with h | h
    · rw [h]; exact ha φ hφ s
    · rw [h]; exact hb φ hφ s
  · obtain ⟨φ, hφ, s, h1, h2⟩ := hlt
    refine ⟨φ, hφ, s, ?_⟩
    rcases e φ s with h | h
    · rw [h]; exact h1
    · rw [h]; exact h2

end Laws

theorem rest_prefers_iff {g r q b G H θ y : ℝ} (hg : 0 ≤ g) (hr : 0 ≤ r) (hb : 0 ≤ b) (hG : 0 ≤ G) (hH : 0 < H)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (∀ φ, Chooser φ → (g + r) * φ (y + G) + (q + b) * φ (y - H) ≤
      g * φ (y + (1 - θ) * G) + (r + q) * φ y + b * φ (y - (1 - θ) * H)) ↔ r * G + θ * (g * G) ≤ q * H + θ * (b * H)
          := by
  constructor
  · intro h
    have := h id chooser_id
    simp only [id] at this
    linarith
  · intro h φ hφ

    have hs : 0 ≤ φ y - φ (y - H) := sub_nonneg.2 (hφ.1 (by linarith))
    have hθH : 0 ≤ θ * H := mul_nonneg h0 hH.le
    have hθG : 0 ≤ θ * G := mul_nonneg h0 hG
    have e1 : θ * (φ y - φ (y - H)) ≤ φ (y - (1 - θ) * H) - φ (y - H) := by
      have := hφ.2.2 (Set.mem_univ y) (Set.mem_univ (y - H)) h0 (by linarith : 0 ≤ 1 - θ) (by ring)
      simp only [smul_eq_mul] at this
      rw [show θ * y + (1 - θ) * (y - H) = y - (1 - θ) * H by ring] at this
      linarith
    have e2 : H * (φ (y + G) - φ y) ≤ G * (φ y - φ (y - H)) := by
      rcases hG.eq_or_lt with h' | h'
      · rw [← h', add_zero, sub_self, mul_zero, zero_mul]
      · have := DueProcess.chord_le hφ hH h' (a := y) (v := y + G) (by linarith) (by linarith)
        rwa [add_sub_cancel_right] at this
    have e3 : H * (φ (y + G) - φ (y + (1 - θ) * G)) ≤ θ * G * (φ y - φ (y - H)) := by
      rcases hθG.eq_or_lt with h' | h'
      · rw [show y + (1 - θ) * G = y + G by linarith, sub_self, mul_zero, ← h', zero_mul]
      · have := DueProcess.chord_le hφ hH h' (a := y) (v := y + G) (by nlinarith) (by linarith)
        rwa [show y + G - θ * G = y + (1 - θ) * G by ring] at this
    have k1 := mul_le_mul_of_nonneg_left e1 (mul_nonneg hb hH.le)
    have k2 := mul_le_mul_of_nonneg_left e2 hr
    have k3 := mul_le_mul_of_nonneg_left e3 hg
    have k4 := mul_le_mul_of_nonneg_right h hs
    have : 0 ≤ H * (g * φ (y + (1 - θ) * G) + (r + q) * φ y + b * φ (y - (1 - θ) * H) -
        ((g + r) * φ (y + G) + (q + b) * φ (y - H))) := by linarith
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right this hH)

end Lex.DirectiveCapture
