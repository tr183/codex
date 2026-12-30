import Lex.BareEnds
import Lex.BareHarm
import Lex.SmallTable

namespace Lex.BareRemedy

open Finset Contract Filter BareAnyTwo BareEnds

variable {W : World} {C : Contract W} {G J : Finset W.Being} {u v : C.State → W.Being → ℝ} {l l' : C.Law}

theorem net_eq_sum (S : Finset W.Being) :
    net C S u v = ∑ b ∈ S, C.chance b * ∑ s ∈ C.states, C.prob s * (u s b - v s b) := by
  unfold net
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem net_union [DecidableEq W.Being] (hd : Disjoint G J) : net C (G ∪ J) u v = net C G u v + net C J u v := by
  rw [net_eq_sum, net_eq_sum, net_eq_sum, Finset.sum_union hd]

theorem net_gain_loss [DecidableEq W.Being] {P O : Finset W.Being} {g x : C.State → W.Being → ℝ} (hd : Disjoint P O)
    (hP : ∀ s, ∀ b ∈ P, u s b = v s b + g s b) (hO : ∀ s, ∀ b ∈ O, u s b = v s b - x s b) :
    net C (P ∪ O) u v = ∑ b ∈ P, C.chance b * ∑ s ∈ C.states, C.prob s * g s b -
      ∑ b ∈ O, C.chance b * ∑ s ∈ C.states, C.prob s * x s b := by
  rw [net_union hd, net_eq_sum, net_eq_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun b hb => congrArg _ (Finset.sum_congr rfl fun s _ => by rw [hP s b hb]; ring))
    (Finset.sum_congr rfl fun b hb => ?_)
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun s _ => by rw [hO s b hb]; ring)

open Classical in

theorem remedy_prefers_iff {E E' : C.State → Prop} {m c D D' : ℝ} {q : C.State → W.Being → ℝ} (hd : Disjoint G J)
    (ho : ∀ s b, b ∉ G → b ∉ J → u s b = v s b) (hc : 0 ≤ c) (hD' : 0 ≤ D') (hcD : c ≤ D) (hDD : D' ≤ D)
    (hv : ∀ s, ∀ b ∈ G, v s b = m - if E s then D else 0) (hu : ∀ s, ∀ b ∈ G, u s b = m - if E' s then D' else c)
    (hq : ∀ s, ∀ j ∈ J, 0 ≤ q s j) (hJ : ∀ s, ∀ j ∈ J, u s j = v s j - q s j)
    (before : ∀ s, ∀ j ∈ J, 0 < q s j → m ≤ v s j) (after : ∀ s, ∀ j ∈ J, 0 < q s j → m - D ≤ v s j - q s j) :
    PrefersP C u v ↔
      (∑ b ∈ G, C.chance b) * ((Contract.mass C - chanceOf C E') * c + chanceOf C E' * D') +
        ∑ j ∈ J, C.chance j * ∑ s ∈ C.states, C.prob s * q s j ≤ (∑ b ∈ G, C.chance b) * (chanceOf C E * D) := by
  have ho' : ∀ s b, b ∉ G ∪ J → u s b = v s b := fun s b hb =>
    ho s b (fun h => hb (Finset.mem_union_left _ h)) fun h => hb (Finset.mem_union_right _ h)
  have hgain : ∀ s b, v s b < u s b → b ∈ G ∧ v s b = m - D ∧ u s b ≤ m := fun s b h => by
    by_cases hb : b ∈ G
    · refine ⟨hb, ?_, by rw [hu s b hb]; split_ifs <;> linarith⟩
      rw [hv s b hb, hu s b hb] at h
      rw [hv s b hb]
      by_cases hE : E s
      · simp [hE]
      · rw [ite_eq_right hE, sub_zero] at h
        split_ifs at h <;> linarith
    · by_cases hj : b ∈ J
      · rw [hJ s b hj] at h; linarith [hq s b hj]
      · rw [ho s b hb hj] at h; exact absurd h (lt_irrefl _)
  have hlose : ∀ s b, u s b < v s b → m - D ≤ u s b ∧ m ≤ v s b := fun s b h => by
    by_cases hb : b ∈ G
    · refine ⟨by rw [hu s b hb]; split_ifs <;> linarith, ?_⟩
      rw [hv s b hb, hu s b hb] at h
      rw [hv s b hb]
      by_cases hE : E s
      · rw [ite_eq_left hE] at h; split_ifs at h <;> linarith
      · simp [hE]
    · by_cases hj : b ∈ J
      · have hp : 0 < q s b := by rw [hJ s b hj] at h; linarith
        exact ⟨by rw [hJ s b hj]; exact after s b hj hp, before s b hj hp⟩
      · rw [ho s b hb hj] at h; exact absurd h (lt_irrefl _)
  rw [prefersP_iff_net ho' fun s b s' b' h1 h2 => by
    obtain ⟨-, a1, a2⟩ := hgain s b h1
    obtain ⟨a3, a4⟩ := hlose s' b' h2
    exact ⟨a1.le.trans a3, a2.trans a4⟩, net_union hd]
  have e1 : net C G u v = (∑ b ∈ G, C.chance b) * (chanceOf C E * D) -
      (∑ b ∈ G, C.chance b) * ((Contract.mass C - chanceOf C E') * c + chanceOf C E' * D') := by
    rw [net_eq, event_total hu, event_total hv]; ring
  have e2 : net C J u v = - ∑ j ∈ J, C.chance j * ∑ s ∈ C.states, C.prob s * q s j := by
    rw [net_eq_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun s _ => by rw [hJ s j hj]; ring)
  rw [e1, e2]
  constructor <;> intro h <;> linarith

open Classical in

theorem remedy_superior {E E' : C.State → Prop} {m c D D' : ℝ} {q : C.State → W.Being → ℝ} (hd : Disjoint G J)
    (ho : ∀ s b, b ∉ G → b ∉ J → u s b = v s b) (hc : 0 ≤ c) (hD' : 0 ≤ D') (hcD : c ≤ D) (hDD : D' ≤ D)
    (hv : ∀ s, ∀ b ∈ G, v s b = m - if E s then D else 0) (hu : ∀ s, ∀ b ∈ G, u s b = m - if E' s then D' else c)
    (hq : ∀ s, ∀ j ∈ J, 0 ≤ q s j) (hJ : ∀ s, ∀ j ∈ J, u s j = v s j - q s j)
    (before : ∀ s, ∀ j ∈ J, 0 < q s j → m ≤ v s j) (after : ∀ s, ∀ j ∈ J, 0 < q s j → m - D ≤ v s j - q s j)
    (h : (∑ b ∈ G, C.chance b) * ((Contract.mass C - chanceOf C E') * c + chanceOf C E' * D') +
        ∑ j ∈ J, C.chance j * ∑ s ∈ C.states, C.prob s * q s j < (∑ b ∈ G, C.chance b) * (chanceOf C E * D)) :
    SuperiorP C u v := by
  have hp := (remedy_prefers_iff hd ho hc hD' hcD hDD hv hu hq hJ before after).2 h.le
  have ho' : ∀ s b, b ∉ G ∪ J → u s b = v s b := fun s b hb =>
    ho s b (fun h => hb (Finset.mem_union_left _ h)) fun h => hb (Finset.mem_union_right _ h)
  refine superiorP_of_not ho' hp fun hback => ?_
  have hn := net_nonneg_of_prefersP (fun s b hb => (ho' s b hb).symm) hback
  have e1 : net C G v u = (∑ b ∈ G, C.chance b) * ((Contract.mass C - chanceOf C E') * c + chanceOf C E' * D') -
      (∑ b ∈ G, C.chance b) * (chanceOf C E * D) := by
    rw [net_eq, event_total hu, event_total hv]; ring
  have e2 : net C J v u = ∑ j ∈ J, C.chance j * ∑ s ∈ C.states, C.prob s * q s j := by
    rw [net_eq_sum]
    exact Finset.sum_congr rfl fun j hj => congrArg _ (Finset.sum_congr rfl fun s _ => by rw [hJ s j hj]; ring)
  rw [net_union hd, e1, e2] at hn
  linarith

section GainLoss

variable [DecidableEq W.Being] {P O : Finset W.Being} {g x : C.State → W.Being → ℝ}

theorem gain_loss_iff (hd : Disjoint P O) (hg : ∀ s, ∀ b ∈ P, 0 ≤ g s b) (hx : ∀ s, ∀ b ∈ O, 0 ≤ x s b)
    (hP : ∀ s, ∀ b ∈ P, u s b = v s b + g s b) (hO : ∀ s, ∀ b ∈ O, u s b = v s b - x s b)
    (ho : ∀ s b, b ∉ P → b ∉ O → u s b = v s b)
    (hlev : ∀ s s', ∀ b ∈ P, ∀ b' ∈ O, 0 < g s b → 0 < x s' b' → v s b ≤ v s' b' - x s' b' ∧ v s b + g s b ≤ v s' b') :
    PrefersP C u v ↔ ∑ b ∈ O, C.chance b * ∑ s ∈ C.states, C.prob s * x s b ≤
      ∑ b ∈ P, C.chance b * ∑ s ∈ C.states, C.prob s * g s b := by
  have h1 : ∀ s b, v s b < u s b → b ∈ P ∧ 0 < g s b := fun s b h => by
    by_cases hb : b ∈ P
    · rw [hP s b hb] at h; exact ⟨hb, by linarith⟩
    · by_cases h' : b ∈ O
      · rw [hO s b h'] at h; linarith [hx s b h']
      · rw [ho s b hb h'] at h; exact absurd h (lt_irrefl _)
  have h2 : ∀ s b, u s b < v s b → b ∈ O ∧ 0 < x s b := fun s b h => by
    by_cases hb : b ∈ O
    · rw [hO s b hb] at h; exact ⟨hb, by linarith⟩
    · by_cases h' : b ∈ P
      · rw [hP s b h'] at h; linarith [hg s b h']
      · rw [ho s b h' hb] at h; exact absurd h (lt_irrefl _)
  rw [prefersP_iff_net (S := P ∪ O) (fun s b hb => ho s b (fun h => hb (Finset.mem_union_left _ h))
      fun h => hb (Finset.mem_union_right _ h)) (fun s b s' b' a a' => by
    have := hlev s s' b (h1 s b a).1 b' (h2 s' b' a').1 (h1 s b a).2 (h2 s' b' a').2
    rw [hP s b (h1 s b a).1, hO s' b' (h2 s' b' a').1]; exact this), net_gain_loss hd hP hO]
  constructor <;> intro h <;> linarith

theorem gain_loss_superior_iff (hd : Disjoint P O) (hg : ∀ s, ∀ b ∈ P, 0 ≤ g s b) (hx : ∀ s, ∀ b ∈ O, 0 ≤ x s b)
    (hP : ∀ s, ∀ b ∈ P, u s b = v s b + g s b) (hO : ∀ s, ∀ b ∈ O, u s b = v s b - x s b)
    (ho : ∀ s b, b ∉ P → b ∉ O → u s b = v s b)
    (hlev : ∀ s s', ∀ b ∈ P, ∀ b' ∈ O, 0 < g s b → 0 < x s' b' → v s b ≤ v s' b' - x s' b' ∧ v s b + g s b ≤ v s' b')
    (hs : ∃ s, ∃ b ∈ P, 0 < g s b ∧ ∀ s', ∀ b' ∈ O, 0 < x s' b' → v s b < v s' b' - x s' b') :
    SuperiorP C u v ↔ ∑ b ∈ O, C.chance b * ∑ s ∈ C.states, C.prob s * x s b ≤
      ∑ b ∈ P, C.chance b * ∑ s ∈ C.states, C.prob s * g s b := by
  rw [← gain_loss_iff hd hg hx hP hO ho hlev]
  refine ⟨fun h => h.1, fun h => ?_⟩
  have h1 : ∀ s b, v s b < u s b → b ∈ P ∧ 0 < g s b := fun s b h => by
    by_cases hb : b ∈ P
    · rw [hP s b hb] at h; exact ⟨hb, by linarith⟩
    · by_cases h' : b ∈ O
      · rw [hO s b h'] at h; linarith [hx s b h']
      · rw [ho s b hb h'] at h; exact absurd h (lt_irrefl _)
  have h2 : ∀ s b, u s b < v s b → b ∈ O ∧ 0 < x s b := fun s b h => by
    by_cases hb : b ∈ O
    · rw [hO s b hb] at h; exact ⟨hb, by linarith⟩
    · by_cases h' : b ∈ P
      · rw [hP s b h'] at h; linarith [hg s b h']
      · rw [ho s b h' hb] at h; exact absurd h (lt_irrefl _)
  have ho' : ∀ s b, b ∉ P ∪ O → u s b = v s b := fun s b hb => ho s b (fun h => hb (Finset.mem_union_left _ h))
    fun h => hb (Finset.mem_union_right _ h)
  obtain ⟨s, b, hb, h0, hlow⟩ := hs
  refine superiorP_of_net (S := P ∪ O) ho' (fun s b s' b' a a' => ?_) (Or.inr ⟨net_nonneg_of_prefersP ho' h, s, b,
    Finset.mem_union_left _ hb, by rw [hP s b hb]; linarith, fun s' b' a' => ?_⟩)
  · have := hlev s s' b (h1 s b a).1 b' (h2 s' b' a').1 (h1 s b a).2 (h2 s' b' a').2
    rw [hP s b (h1 s b a).1, hO s' b' (h2 s' b' a').1]; exact this
  · rw [hO s' b' (h2 s' b' a').1]; exact hlow s' b' (h2 s' b' a').1 (h2 s' b' a').2

end GainLoss

theorem from_sure_iff {m : ℝ} (ho : ∀ s b, b ∉ G → u s b = v s b) (hv : ∀ s, ∀ b ∈ G, v s b = m) :
    PrefersP C u v ↔ ∀ s, ∀ b ∈ G, m ≤ u s b := by
  constructor
  · intro h s b hb
    by_contra hn
    exact below_not_prefersP ho (fun s b hb => (hv s b hb).ge) ⟨s, b, hb, not_le.1 hn⟩ h
  · intro h
    refine Eventually.of_forall fun T φ hφ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hφ.1 ?_) (C.weight_pos s b).le
    by_cases hb : b ∈ G
    · rw [hv s b hb]; exact h s b hb
    · exact (ho s b hb).ge

theorem uncertain_return_iff {m : ℝ} {ρ c : C.State → ℝ} (hG : G.Nonempty) (ho : ∀ s b, b ∉ G → u s b = v s b)
    (hv : ∀ s, ∀ b ∈ G, v s b = m) (hu : ∀ s, ∀ b ∈ G, u s b = m + ρ s - c s) : PrefersP C u v ↔ ∀ s, c s ≤ ρ s := by
  rw [from_sure_iff ho hv]
  obtain ⟨b, hb⟩ := hG
  exact ⟨fun h s => by have := h s b hb; rw [hu s b hb] at this; linarith, fun h s b hb => by rw [hu s b hb]; linarith [h s]⟩

open Classical in

theorem office_three {o : W.Being} (hact : W.actor o) {m c D H : ℝ} (hG : G.Nonempty) (ho : ∀ s b, b ∉ G → u s b = v s b)
    (hv : ∀ s, ∀ b ∈ G, v s b = m - D) (hu : ∀ s, ∀ b ∈ G, u s b = m - if C.bad s o then H else c) :
    (PrefersP C u v ↔ H ≤ D ∧ c ≤ D) ∧
      (PrefersP C v u ↔ Contract.mass C * D ≤ (Contract.mass C - pBad C o) * c + pBad C o * H) := by
  constructor
  · rw [from_sure_iff ho hv]
    obtain ⟨b, hb⟩ := hG
    constructor
    · intro h
      obtain ⟨s, hs⟩ := exists_bad (C := C) hact
      obtain ⟨s', hs'⟩ := exists_good (C := C) hact
      have h1 := h s b hb
      have h2 := h s' b hb
      rw [hu s b hb, ite_eq_left hs] at h1
      rw [hu s' b hb, ite_eq_right hs'] at h2
      constructor <;> linarith
    · rintro ⟨h1, h2⟩ s b hb
      rw [hu s b hb]; split_ifs <;> linarith
  · have eu := event_total (S := G) (E := fun s => C.bad s o) (m := m) (a := H) (c := c) hu
    have ev : ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 * v i.1 i.2 = (∑ b ∈ G, C.chance b) * (Contract.mass C * (m - D)) := by
      rw [Finset.sum_congr rfl fun i hi' => by rw [hv i.1 i.2 (Finset.mem_product.1 hi').2]]
      refine (sum_alike (S := G) fun _ => m - D).trans ?_
      rw [← Finset.sum_mul]; rfl
    have ep : chanceOf C (fun s => C.bad s o) = pBad C o := rfl
    have hχ := chance_sum_pos (C := C) hG
    constructor
    · intro h
      have hn := net_nonneg_of_prefersP (fun s b hb => (ho s b hb).symm) h
      rw [net_eq, eu, ev, ep, ← mul_sub] at hn
      have := nonneg_of_mul_nonneg_right hn hχ
      linarith
    · intro h
      refine each_prefersP fun b => ?_
      by_cases hb : b ∈ G
      · intro φ hφ
        refine BareHarm.sure_prefersP (C := C) (u := fun s _ => v s b) (v := fun s _ => u s b) (d := fun _ => m - D)
          (fun s _ => (hv s b hb).ge) (fun _ => ?_) hφ b
        have : ∑ s ∈ C.states, C.prob s * u s b = Contract.mass C * m - (pBad C o * H + (Contract.mass C - pBad C o) * c) := by
          simp only [hu _ b hb, mul_sub, Finset.sum_sub_distrib]
          rw [sum_event, ep, ← Finset.sum_mul]; rfl
        rw [this]
        change _ ≤ Contract.mass C * (m - D)
        linarith
      · intro φ _
        exact le_of_eq (Finset.sum_congr rfl fun s _ => by simp only [ho s b hb])

open Classical in

theorem office_superior_iff {o : W.Being} (hact : W.actor o) {m c D H : ℝ} (hG : G.Nonempty) (ho : ∀ s b, b ∉ G → u s b = v s b)
    (hv : ∀ s, ∀ b ∈ G, v s b = m - D) (hu : ∀ s, ∀ b ∈ G, u s b = m - if C.bad s o then H else c) :
    SuperiorP C u v ↔ H ≤ D ∧ c ≤ D ∧ (H < D ∨ c < D) := by
  have hle : H ≤ D → c ≤ D → ∀ s b, v s b ≤ u s b := fun h1 h2 s b => by
    by_cases hb : b ∈ G
    · rw [hv s b hb, hu s b hb]; split_ifs <;> linarith
    · exact (ho s b hb).ge
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (office_three hact hG ho hv hu).1.1 h.1
    refine ⟨h1, h2, ?_⟩
    obtain ⟨s, b, hlt⟩ := (BareHarm.better_superiorP_iff (hle h1 h2)).1 h
    by_cases hb : b ∈ G
    · rw [hv s b hb, hu s b hb] at hlt
      split_ifs at hlt
      · left; linarith
      · right; linarith
    · rw [ho s b hb] at hlt; exact absurd hlt (lt_irrefl _)
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨b, hb⟩ := hG
    refine (BareHarm.better_superiorP_iff (hle h1 h2)).2 ?_
    rcases h3 with h | h
    · obtain ⟨s, hs⟩ := exists_bad (C := C) hact
      exact ⟨s, b, by rw [hv s b hb, hu s b hb, ite_eq_left hs]; linarith⟩
    · obtain ⟨s, hs⟩ := exists_good (C := C) hact
      exact ⟨s, b, by rw [hv s b hb, hu s b hb, ite_eq_right hs]; linarith⟩

theorem covered_return [Nonempty C.State] {ρ c : C.State → ℝ} (hG : G.Nonempty) (ho : ∀ s b, b ∉ G → u s b = v s b)
    (hu : ∀ s, ∀ b ∈ G, u s b = v s b + ρ s - c s) (h : ∀ s, c s ≤ ρ s) :
    PrefersP C u v ∧ ¬ SuperiorP C v u ∧ (SuperiorP C u v ↔ ∃ s, c s < ρ s) := by
  have hle : ∀ s b, v s b ≤ u s b := fun s b => by
    by_cases hb : b ∈ G
    · rw [hu s b hb]; linarith [h s]
    · exact (ho s b hb).ge
  have hp : PrefersP C u v := Eventually.of_forall fun T φ hφ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hφ.1 (hle s b)) (C.weight_pos s b).le
  refine ⟨hp, ?_, ?_⟩
  · rintro ⟨-, φ, hφ, hev⟩
    obtain ⟨T, h1, h2⟩ := (hev.and hp).exists
    exact absurd (h2 φ hφ) (not_le.2 h1)
  · rw [BareHarm.better_superiorP_iff hle]
    constructor
    · rintro ⟨s, b, hlt⟩
      by_cases hb : b ∈ G
      · rw [hu s b hb] at hlt; exact ⟨s, by linarith⟩
      · rw [ho s b hb] at hlt; exact absurd hlt (lt_irrefl _)
    · rintro ⟨s, hs⟩
      obtain ⟨b, hb⟩ := hG
      exact ⟨s, b, by rw [hu s b hb]; linarith⟩

theorem breach_superior_iff {P : Finset W.Being} {B : C.State → Prop} {K V : C.State → ℝ} {α : W.Being → ℝ}
    (hα : ∀ b ∈ P, 0 < α b) (hP : P.Nonempty) (hB : ∀ s, B s → V s ≤ K s)
    (hin : ∀ s, ∀ b ∈ P, B s ∧ u s b = v s b + α b * K s - α b * V s ∨ ¬ B s ∧ u s b = v s b)
    (ho : ∀ s b, b ∉ P → u s b = v s b) : SuperiorP C u v ↔ ∃ s, B s ∧ V s < K s := by
  have hle : ∀ s b, v s b ≤ u s b := fun s b => by
    by_cases hb : b ∈ P
    · rcases hin s b hb with ⟨h1, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
      nlinarith [hα b hb, hB s h1, mul_nonneg (hα b hb).le (sub_nonneg.2 (hB s h1))]
    · exact (ho s b hb).ge
  rw [BareHarm.better_superiorP_iff hle]
  constructor
  · rintro ⟨s, b, hlt⟩
    by_cases hb : b ∈ P
    · rcases hin s b hb with ⟨h1, h2⟩ | ⟨-, h2⟩ <;> rw [h2] at hlt
      · refine ⟨s, h1, ?_⟩
        by_contra hn
        have := mul_nonneg (hα b hb).le (sub_nonneg.2 (not_lt.1 hn))
        nlinarith
      · exact absurd hlt (lt_irrefl _)
    · rw [ho s b hb] at hlt; exact absurd hlt (lt_irrefl _)
  · rintro ⟨s, hs, hlt⟩
    obtain ⟨b, hb⟩ := hP
    refine ⟨s, b, ?_⟩
    rcases hin s b hb with ⟨-, h2⟩ | ⟨h1, -⟩
    · rw [h2]; nlinarith [mul_pos (hα b hb) (sub_pos.2 hlt)]
    · exact absurd hs h1

theorem payment_exists_iff (e K : ℝ) : (∃ t, e ≤ t ∧ t ≤ K) ↔ e ≤ K :=
  ⟨fun ⟨_, h1, h2⟩ => h1.trans h2, fun h => ⟨e, le_rfl, h⟩⟩

theorem escape_superior_iff {P Q : Finset W.Being} {high : C.State → Prop} {α β : W.Being → ℝ} {K e t : ℝ}
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hα : ∀ b ∈ P, 0 < α b) (hβ : ∀ b ∈ Q, 0 < β b)
    (h1 : e ≤ t) (h2 : t ≤ K) (hu : ∀ s, high s → (∀ b ∈ P, u s b = v s b + α b * (K - t)) ∧ ∀ b ∈ Q, u s b = v s b + β b * (t - e))
    (ho : ∀ s b, ¬ high s ∨ (b ∉ P ∧ b ∉ Q) → u s b = v s b) : SuperiorP C u v ↔ e < K ∧ ∃ s, high s := by
  have hle : ∀ s b, v s b ≤ u s b := fun s b => by
    by_cases hs : high s
    · by_cases hbP : b ∈ P
      · rw [(hu s hs).1 b hbP]; linarith [mul_nonneg (hα b hbP).le (sub_nonneg.2 h2)]
      · by_cases hbQ : b ∈ Q
        · rw [(hu s hs).2 b hbQ]; linarith [mul_nonneg (hβ b hbQ).le (sub_nonneg.2 h1)]
        · exact (ho s b (Or.inr ⟨hbP, hbQ⟩)).ge
    · exact (ho s b (Or.inl hs)).ge
  rw [BareHarm.better_superiorP_iff hle]
  constructor
  · rintro ⟨s, b, hlt⟩
    have hs : high s := by by_contra hn; rw [ho s b (Or.inl hn)] at hlt; exact lt_irrefl _ hlt
    refine ⟨lt_of_le_of_ne (h1.trans h2) fun he => ?_, s, hs⟩
    have e1 : K - t = 0 := by linarith
    have e2 : t - e = 0 := by linarith
    by_cases hbP : b ∈ P
    · rw [(hu s hs).1 b hbP, e1] at hlt; simp at hlt
    · by_cases hbQ : b ∈ Q
      · rw [(hu s hs).2 b hbQ, e2] at hlt; simp at hlt
      · rw [ho s b (Or.inr ⟨hbP, hbQ⟩)] at hlt; exact lt_irrefl _ hlt
  · rintro ⟨hlt, s, hs⟩
    rcases h2.lt_or_eq with h | h
    · obtain ⟨b, hb⟩ := hP
      exact ⟨s, b, by rw [(hu s hs).1 b hb]; linarith [mul_pos (hα b hb) (sub_pos.2 h)]⟩
    · obtain ⟨b, hb⟩ := hQ
      exact ⟨s, b, by rw [(hu s hs).2 b hb]; linarith [mul_pos (hβ b hb) (show 0 < t - e by linarith)]⟩

open Classical in

theorem late_level_beaten {travel resp : ℝ} {E E' : C.State → Prop} {m c D D' : ℝ} (late : resp < travel) (hG : G.Nonempty)
    (ho : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) (hD : 0 < D) (hc : 0 ≤ c) (hD' : 0 ≤ D') (hcD : c ≤ D) (hDD : D' ≤ D)
    (unanswered : resp < travel → ∀ s, ∀ b ∈ G, C.welfare l s b = m - if E s then D else 0)
    (site : ∀ s, ∀ b ∈ G, C.welfare l' s b = m - if E' s then D' else c)
    (h : (Contract.mass C - chanceOf C E') * c + chanceOf C E' * D' < chanceOf C E * D) (hf : l' ∈ C.feasible) :
    C.Superior l' l ∧ ¬ C.Justified l := by
  have hS : C.Superior l' l := event_superior hG ho hD hc hD' hcD hDD (unanswered late) site h
  exact ⟨hS, not_justified_of_superior hf hS⟩

open Classical in

theorem fast_task_seat (V : Levels C) {delay : Place → Place → ℝ} {site : Place} {resp : ℝ} {t : C.Task} (hj : C.Justified l)
    (fast : ∀ p, p ≠ site → resp < delay p site) {E E' : C.State → Prop} {m c D D' : ℝ} (hG : G.Nonempty)
    (ho : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) (hD : 0 < D) (hc : 0 ≤ c) (hD' : 0 ≤ D') (hcD : c ≤ D) (hDD : D' ≤ D)
    (unanswered : resp < delay (V.seat (C.assigned l t)) site → ∀ s, ∀ b ∈ G, C.welfare l s b = m - if E s then D else 0)
    (atSite : ∀ s, ∀ b ∈ G, C.welfare l' s b = m - if E' s then D' else c)
    (h : (Contract.mass C - chanceOf C E') * c + chanceOf C E' * D' < chanceOf C E * D) (hf : l' ∈ C.feasible) :
    V.seat (C.assigned l t) = site := by
  by_contra hne
  exact (late_level_beaten (fast _ hne) hG ho hD hc hD' hcD hDD unanswered atSite h hf).2 hj

theorem fast_parts_split (V : Levels C) {t₁ t₂ : C.Task} {site₁ site₂ : Place} (h₁ : V.seat (C.assigned l t₁) = site₁)
    (h₂ : V.seat (C.assigned l t₂) = site₂) (hne : site₁ ≠ site₂) : C.assigned l t₁ ≠ C.assigned l t₂ := fun e =>
  hne (by rw [← h₁, ← h₂, e])

theorem own_cost_best {f : ℝ → ℝ} {R dR dρ : ℝ} (hR : ∀ d, f d - R * d ≤ f dR - R * dR) :
    f dρ - R * dρ ≤ f dR - R * dR ∧
      ((∀ d, d ≠ dR → f d - R * d < f dR - R * dR) → dρ ≠ dR → f dρ - R * dρ < f dR - R * dR) :=
  ⟨hR dρ, fun h hne => h dρ hne⟩

theorem bailout_superior_iff [Nonempty C.State] {lS lH : C.Law} {base : C.State → W.Being → ℝ} {α : W.Being → ℝ} {f : ℝ → ℝ} {R dR dρ : ℝ}
    (hR : ∀ d, f d - R * d ≤ f dR - R * dR) (hα : ∀ b ∈ G, 0 < α b) (hG : G.Nonempty)
    (soft : ∀ s, ∀ b ∈ G, C.welfare lS s b = base s b + α b * (f dρ - R * dρ))
    (hard : ∀ s, ∀ b ∈ G, C.welfare lH s b = base s b + α b * (f dR - R * dR))
    (out : ∀ s b, b ∉ G → C.welfare lH s b = C.welfare lS s b) :
    C.Superior lH lS ↔ f dρ - R * dρ < f dR - R * dR := by
  rw [BareHarm.better_superior_iff fun s b => by
    by_cases hb : b ∈ G
    · rw [soft s b hb, hard s b hb]; linarith [mul_le_mul_of_nonneg_left (hR dρ) (hα b hb).le]
    · exact (out s b hb).ge]
  constructor
  · rintro ⟨s, b, hlt⟩
    by_cases hb : b ∈ G
    · rw [soft s b hb, hard s b hb] at hlt
      exact lt_of_mul_lt_mul_left (by linarith) (hα b hb).le
    · rw [out s b hb] at hlt; exact absurd hlt (lt_irrefl _)
  · intro h
    obtain ⟨b, hb⟩ := hG
    exact ⟨Classical.arbitrary _, b, by rw [soft _ b hb, hard _ b hb]; linarith [mul_lt_mul_of_pos_left h (hα b hb)]⟩

section Numbers

open SmallTable

noncomputable def guardTab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 3 then (if l then 24 - (if s = 0 then 2 else 0) else 24) else if b = 4 then 5
  else 20 - if l then (if s = 1 then 4 else 1) else (if s = 0 then 10 else 0)

example : (mk guardTab).Superior true false := by
  classical
  have h3 : chanceOf (mk guardTab) (fun s => s = (0 : Fin 3)) = 1 := by
    rw [chance_eq (fun s : Fin 3 => if s = 0 then 1 else 0) fun s => by by_cases h : s = 0 <;> simp [h]]; simp
  have h4 : chanceOf (mk guardTab) (fun s => s = (1 : Fin 3)) = 1 := by
    rw [chance_eq (fun s : Fin 3 => if s = 1 then 1 else 0) fun s => by by_cases h : s = 1 <;> simp [h]]; simp
  have hin : ∀ b : Fin 5, b ∈ ({0, 1, 2} : Finset (Fin 5)) → b ≠ 3 ∧ b ≠ 4 := by decide
  have hJ : ∀ b : Fin 5, b ∈ ({3} : Finset (Fin 5)) → b = 3 := by decide
  have hrest : ∀ b : Fin 5, b ∉ ({0, 1, 2} : Finset (Fin 5)) → b ∉ ({3} : Finset (Fin 5)) → b = 4 := by decide
  refine remedy_superior (C := mk guardTab) (G := ({0, 1, 2} : Finset (Fin 5))) (J := ({3} : Finset (Fin 5)))
    (E := fun s => s = (0 : Fin 3)) (E' := fun s => s = (1 : Fin 3)) (m := 20) (c := 1) (D := 10) (D' := 4)
    (q := fun s _ => if s = (0 : Fin 3) then 2 else 0) (by decide) (fun s b h1 h2 => ?_) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun s b hb => ?_) (fun s b hb => ?_) (fun s j _ => ?_) (fun s j hj => ?_) (fun s j hj _ => ?_) (fun s j hj _ => ?_) ?_
  · show guardTab true s b = guardTab false s b
    rw [hrest b h1 h2]; simp [guardTab]
  · show guardTab false s b = _
    simp [guardTab, (hin b hb).1, (hin b hb).2]
  · show guardTab true s b = _
    simp [guardTab, (hin b hb).1, (hin b hb).2]
  · dsimp only; split_ifs <;> norm_num
  · show guardTab true s j = guardTab false s j - _
    rw [hJ j hj]; simp [guardTab]
  · show (20 : ℝ) ≤ guardTab false s j
    rw [hJ j hj]; norm_num [guardTab]
  · show (20 : ℝ) - 10 ≤ guardTab false s j - _
    rw [hJ j hj]; simp only [guardTab, ite_true]; split_ifs <;> norm_num
  · rw [h3, h4, mass_three]
    have e1 : ∑ b ∈ ({0, 1, 2} : Finset (Fin 5)), (mk guardTab).chance b = 3 := by
      show ∑ b ∈ ({0, 1, 2} : Finset (Fin 5)), (1 : ℝ) = 3
      norm_num
    have e2 : ∑ j ∈ ({3} : Finset (Fin 5)), (mk guardTab).chance j * ∑ s ∈ (mk guardTab).states,
        (mk guardTab).prob s * (if s = (0 : Fin 3) then (2 : ℝ) else 0) = 2 := by
      show ∑ _j ∈ ({3} : Finset (Fin 5)), (1 : ℝ) * ∑ s : Fin 3, (1 : ℝ) * (if s = (0 : Fin 3) then (2 : ℝ) else 0) = 2
      simp
    refine lt_of_eq_of_lt (congrArg₂ (· + ·) (congrArg₂ (· * ·) e1 rfl) e2) (lt_of_lt_of_eq ?_ (congrArg₂ (· * ·) e1.symm rfl))
    norm_num

noncomputable def bankTab (H : ℝ) (l : Bool) (s : Fin 3) (_ : Fin 5) : ℝ := 20 - if l then (if s = 0 then H else 0) else 2

theorem bank_three (H : ℝ) : (PrefersP (mk (bankTab H)) (bankTab H true) (bankTab H false) ↔ H ≤ 2 ∧ (0 : ℝ) ≤ 2) ∧
    (PrefersP (mk (bankTab H)) (bankTab H false) (bankTab H true) ↔
      Contract.mass (mk (bankTab H)) * 2 ≤ (Contract.mass (mk (bankTab H)) - pBad (mk (bankTab H)) (0 : Fin 5)) * 0 +
        pBad (mk (bankTab H)) (0 : Fin 5) * H) := by
  classical
  refine office_three (C := mk (bankTab H)) (G := (Finset.univ : Finset (Fin 5))) (o := (0 : Fin 5)) (m := 20) (D := 2) (c := 0) trivial
    ⟨(0 : Fin 5), Finset.mem_univ _⟩ (fun s b hb => absurd (Finset.mem_univ _) hb) (fun s b _ => ?_) fun s b _ => ?_
  · simp [bankTab]
  · have e : (mk (bankTab H)).bad s (0 : Fin 5) ↔ s = (0 : Fin 3) := by
      have h0 : ∀ s : Fin 3, GroupLift.Example.badE s 0 ↔ s = 0 := fun s => by fin_cases s <;> decide
      exact h0 s
    by_cases h : s = (0 : Fin 3)
    · rw [ite_eq_left (e.2 h)]; simp [bankTab, h]
    · rw [ite_eq_right (fun h' => h (e.1 h'))]; simp [bankTab, h]

example : PrefersP (mk (bankTab 2)) (bankTab 2 true) (bankTab 2 false) ∧ ¬ PrefersP (mk (bankTab 3)) (bankTab 3 true) (bankTab 3 false) :=
  ⟨(bank_three 2).1.2 ⟨le_rfl, by norm_num⟩, fun h => absurd ((bank_three 3).1.1 h).1 (by norm_num)⟩

noncomputable def lateTab (l : Bool) (s : Fin 3) (_ : Fin 5) : ℝ :=
  20 - if l then (if s = 1 then 6 else 1) else (if s = 2 then 0 else 9)

example : (mk lateTab).Superior true false ∧ ¬ (mk lateTab).Justified false := by
  classical
  have h1 : chanceOf (mk lateTab) (fun s => ¬ s = (2 : Fin 3)) = 2 := by
    rw [chance_eq (fun s : Fin 3 => if s = 2 then 0 else 1) fun s => by by_cases h : s = 2 <;> simp [h]]; norm_num
  have h2 : chanceOf (mk lateTab) (fun s => s = (1 : Fin 3)) = 1 := by
    rw [chance_eq (fun s : Fin 3 => if s = 1 then 1 else 0) fun s => by by_cases h : s = 1 <;> simp [h]]; simp
  refine late_level_beaten (C := mk lateTab) (travel := 182) (resp := 180) (G := (Finset.univ : Finset (Fin 5)))
    (E := fun s => ¬ s = (2 : Fin 3)) (E' := fun s => s = (1 : Fin 3)) (m := 20) (c := 1) (D := 9) (D' := 6) (by norm_num)
    ⟨(0 : Fin 5), Finset.mem_univ _⟩ (fun s b hb => absurd (Finset.mem_univ _) hb) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun _ s b _ => ?_) (fun s b _ => ?_) ?_ (Set.mem_univ _)
  · show lateTab false s b = _
    by_cases h : s = 2 <;> simp [lateTab, h]
  · show lateTab true s b = _
    by_cases h : s = 1 <;> simp [lateTab, h]
  · rw [h1, h2, mass_three]; norm_num

end Numbers

end Lex.BareRemedy
