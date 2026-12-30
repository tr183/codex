import Lex.OrdinalSuffering
import Lex.FiniteLots

namespace Lex.CaptureChance

open Finset Contract FiniteLots

variable {p c m : ℝ}

theorem regulation_iff (hp0 : 0 < p) (hp1 : p < 1) (hm : 0 ≤ m) :
    (∀ φ, Chooser φ → φ (-m) ≤ p * φ (-c) + (1 - p) * φ 0) ↔ c ≤ m := by
  constructor
  · intro h
    have h1 := h _ (chooser_min (-m))
    simp only [min_self] at h1
    rw [min_eq_right (by linarith : -m ≤ 0)] at h1
    by_contra hc
    rw [min_eq_left (by linarith [not_le.1 hc] : -c ≤ -m)] at h1
    nlinarith [not_le.1 hc]
  · intro hcm φ hφ
    have h1 : φ (-m) ≤ φ (-c) := hφ.1 (by linarith)
    have h2 : φ (-m) ≤ φ 0 := hφ.1 (by linarith)
    nlinarith

theorem market_iff (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ φ, Chooser φ → p * φ (-c) + (1 - p) * φ 0 ≤ φ (-m)) ↔ m ≤ p * c := by
  constructor
  · intro h
    have h1 := h id chooser_id
    simp only [id] at h1
    linarith
  · intro hmc φ hφ
    have h1 := hφ.2.2 (Set.mem_univ (-c)) (Set.mem_univ (0 : ℝ)) hp0.le (by linarith : 0 ≤ 1 - p) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero] at h1
    exact h1.trans (hφ.1 (by linarith))

variable {W : World} {C : Contract W}

theorem onLots_of_agree {u v : C.State → W.Being → ℝ} {G : Finset W.Being} (hout : ∀ s b, b ∉ G → u s b = v s b) :
    OnLots C u v (C.states ×ˢ G) (fun q => C.prob q.1 * C.chance q.2) (fun q => u q.1 q.2) (fun q => v q.1 q.2) := by
  classical
  have e : ∀ (w : C.State → W.Being → ℝ) (T : ℕ) (φ : ℝ → ℝ), G ⊆ W.upto T → valueP C T φ w =
      ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * φ (w q.1 q.2) +
        ∑ s ∈ C.states, ∑ b ∈ W.upto T \ G, C.prob s * C.chance b * φ (w s b) := by
    intro w T φ hT
    unfold valueP
    rw [Finset.sum_product, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [add_comm, Finset.sum_sdiff hT]
  refine ⟨fun _ => 1, fun T φ => ∑ s ∈ C.states, ∑ b ∈ W.upto T \ G, C.prob s * C.chance b * φ (u s b),
    Filter.eventually_atTop.2 ⟨G.sup W.gen, fun T hT => ⟨one_pos, fun φ => ?_⟩⟩⟩
  have hG : G ⊆ W.upto T := fun b hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT)
  refine ⟨by rw [e u T φ hG, one_mul], ?_⟩
  rw [e v T φ hG, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b hb => by
    rw [hout s b (Finset.mem_sdiff.1 hb).2]

section Laws

variable {reg mkt : C.Law} {G : Finset W.Being} {capt : C.State → Prop}

open Classical in

structure Capture (C : Contract W) (reg mkt : C.Law) (G : Finset W.Being) (capt : C.State → Prop) (p c m : ℝ) : Prop
    where
  state : Nonempty C.State
  some : G.Nonempty
  market : ∀ s, ∀ b ∈ G, C.suffering mkt s b = m
  captured : ∀ s, ∀ b ∈ G, capt s → C.suffering reg s b = c
  free : ∀ s, ∀ b ∈ G, ¬ capt s → C.suffering reg s b = 0
  others : ∀ s b, b ∉ G → C.suffering reg s b = C.suffering mkt s b
  share : ∑ s ∈ C.states, (if capt s then C.prob s else 0) = p * ∑ s ∈ C.states, C.prob s

theorem Capture.lots (h : Capture C reg mkt G capt p c m) :
    OnLots C (negS C reg) (negS C mkt) (univ : Finset Bool) (fun i => if i then p else 1 - p)
      (fun i => if i then -c else 0) (fun _ => -m) := by
  classical
  obtain ⟨k, r, hk⟩ := onLots_of_agree (C := C) (u := negS C reg) (v := negS C mkt) (G := G) fun s b hb => by
    change -C.suffering reg s b = -C.suffering mkt s b
    rw [h.others s b hb]
  have hG : 0 < ∑ b ∈ G, C.chance b := Finset.sum_pos (fun b _ => C.chance_pos b) h.some
  have hS : 0 < ∑ s ∈ C.states, C.prob s := let ⟨s₀⟩ := h.state; mass_pos_of s₀
  have q1 : ∀ φ : ℝ → ℝ, ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * φ (negS C reg q.1 q.2) =
      (∑ s ∈ C.states, C.prob s) * (∑ b ∈ G, C.chance b) * (p * φ (-c) + (1 - p) * φ 0) := by
    intro φ
    have e1 : ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * φ (negS C reg q.1 q.2) =
        ∑ s ∈ C.states, ((if capt s then C.prob s else 0) * (φ (-c) - φ 0) + C.prob s * φ 0) * ∑ b ∈ G, C.chance b := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      change C.prob s * C.chance b * φ (-C.suffering reg s b) = _
      by_cases hc : capt s
      · rw [h.captured s b hb hc]; simp only [hc, ite_true]; ring
      · rw [h.free s b hb hc]; simp only [hc, ite_false, neg_zero]; ring
    rw [e1, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h.share]
    ring
  have q2 : ∀ φ : ℝ → ℝ, ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * φ (negS C mkt q.1 q.2) =
      (∑ s ∈ C.states, C.prob s) * (∑ b ∈ G, C.chance b) * φ (-m) := by
    intro φ
    rw [Finset.sum_product, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    change C.prob s * C.chance b * φ (-C.suffering mkt s b) = _
    rw [h.market s b hb]
  refine ⟨fun T => k T * ((∑ s ∈ C.states, C.prob s) * ∑ b ∈ G, C.chance b), r, hk.mono fun T hT =>
    ⟨mul_pos hT.1 (mul_pos hS hG), fun φ => ⟨(hT.2 φ).1.trans ?_, (hT.2 φ).2.trans ?_⟩⟩⟩
  · rw [q1 φ, Fintype.sum_bool]; simp only [ite_true, Bool.false_eq_true, ite_false]; ring
  · rw [q2 φ, Fintype.sum_bool]; simp only [ite_true, Bool.false_eq_true, ite_false]; ring

theorem regulation_superior_iff (h : Capture C reg mkt G capt p c m) (hp0 : 0 < p) (hp1 : p < 1) (hm : 0 < m) :
    SuperiorP C (negS C reg) (negS C mkt) ↔ c ≤ m := by
  have hB : ∀ φ : ℝ → ℝ, ∑ i : Bool, (if i then p else 1 - p) * φ (if i then -c else 0) = p * φ (-c) + (1 - p) * φ 0 :=
    fun φ => by simp
  have hM : ∀ φ : ℝ → ℝ, ∑ i : Bool, (if i then p else 1 - p) * φ (-m) = φ (-m) := fun φ => by simp; ring
  rw [superiorP_iff h.lots]
  constructor
  · intro hs
    refine (regulation_iff hp0 hp1 hm.le).1 fun φ hφ => ?_
    have := hs.1 φ hφ
    rwa [hB, hM] at this
  · intro hc
    refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · rw [hB, hM]; exact (regulation_iff hp0 hp1 hm.le).2 hc φ hφ
    · rw [hB id, hM id]; simp only [id]; nlinarith

theorem market_superior_iff (h : Capture C reg mkt G capt p c m) (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 < c) :
    SuperiorP C (negS C mkt) (negS C reg) ↔ m ≤ p * c := by
  have hB : ∀ φ : ℝ → ℝ, ∑ i : Bool, (if i then p else 1 - p) * φ (if i then -c else 0) = p * φ (-c) + (1 - p) * φ 0 :=
    fun φ => by simp
  have hM : ∀ φ : ℝ → ℝ, ∑ i : Bool, (if i then p else 1 - p) * φ (-m) = φ (-m) := fun φ => by simp; ring
  rw [superiorP_iff h.lots.symm]
  constructor
  · intro hs
    refine (market_iff hp0 hp1).1 fun φ hφ => ?_
    have := hs.1 φ hφ
    rwa [hB, hM] at this
  · intro hmc
    refine ⟨fun φ hφ => ?_, _, chooser_min (-(p * c)), ?_⟩
    · rw [hB, hM]; exact (market_iff hp0 hp1).2 hmc φ hφ
    · rw [hB fun x => min x (-(p * c)), hM fun x => min x (-(p * c))]
      have h1 : p * c < c := by nlinarith
      rw [min_eq_left (by linarith : -c ≤ -(p * c)), min_eq_right (by nlinarith : -(p * c) ≤ 0),
        min_eq_right (by linarith : -(p * c) ≤ -m)]
      nlinarith

theorem capture_tests (h : Capture C reg mkt G capt p c m) (hp0 : 0 < p) (hp1 : p < 1) (hm : 0 < m) (hc : 0 < c) :
    (p * c < m → SufferingTest C id {reg, mkt} reg) ∧ (m < c → SufferingTest C id {reg, mkt} mkt) := by
  refine ⟨fun h1 => OrdinalSuffering.suff_pass_not fun hs =>
    absurd ((market_superior_iff h hp0 hp1 hc).1 hs) (not_le.2 h1), fun h1 => ?_⟩
  rw [Set.pair_comm]
  exact OrdinalSuffering.suff_pass_not fun hs =>
    absurd ((regulation_superior_iff h hp0 hp1 hm).1 hs) (not_le.2 h1)

end Laws

end Lex.CaptureChance
