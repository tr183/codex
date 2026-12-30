import Lex.BareWhoPays
import Lex.BareFinanceCases
import Lex.SmallTable

namespace Lex.BareWhoPaysBanks

open Finset Contract Filter FiniteLots BareAnyTwo BareEnds BareRiskCases BareWhoPays

variable {W : World} {C : Contract W} [DecidableEq W.Being] {G J : Finset W.Being} {u v : C.State → W.Being → ℝ} {l l' : C.Law}

omit [DecidableEq W.Being] in

theorem net_payers {q : C.State → W.Being → ℝ} (hJ : ∀ s, ∀ j ∈ J, u s j = v s j - q s j) :
    net C J u v = - ∑ j ∈ J, C.chance j * ∑ s ∈ C.states, C.prob s * q s j := by
  rw [BareRemedy.net_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun s _ => by rw [hJ s j hj]; ring)

open Classical in

theorem guarantee_superior {K : Type*} [Fintype K] {kind : C.State → W.Being → K} {E E' : C.State → Prop} {m c D D' : K → ℝ} {q : C.State → W.Being → ℝ}
    (hd : Disjoint G J) (hG : G.Nonempty) (hD : ∀ k, 0 < D k) (ho : ∀ s b, b ∉ G → b ∉ J → u s b = v s b)
    (hc : ∀ k, 0 ≤ c k) (hD' : ∀ k, 0 ≤ D' k) (hcD : ∀ k, c k ≤ D k) (hDD : ∀ k, D' k ≤ D k)
    (hv : ∀ s, ∀ b ∈ G, v s b = m (kind s b) - if E s then D (kind s b) else 0)
    (hu : ∀ s, ∀ b ∈ G, u s b = m (kind s b) - if E' s then D' (kind s b) else c (kind s b))
    (hq : ∀ s, ∀ j ∈ J, 0 ≤ q s j) (hJ : ∀ s, ∀ j ∈ J, u s j = v s j - q s j)
    (before : ∀ s, ∀ j ∈ J, 0 < q s j → ∀ s', ∀ b ∈ G, m (kind s' b) ≤ v s j)
    (after : ∀ s, ∀ j ∈ J, 0 < q s j → ∀ s', ∀ b ∈ G, m (kind s' b) - D (kind s' b) ≤ v s j - q s j)
    (own : ∀ k, kindWt C G kind k (fun s => ¬ E' s) * c k + kindWt C G kind k E' * D' k ≤ kindWt C G kind k E * D k)
    (total : ∑ k, (kindWt C G kind k (fun s => ¬ E' s) * c k + kindWt C G kind k E' * D' k) + ∑ j ∈ J, C.chance j * ∑ s ∈ C.states, C.prob s * q s j <
      ∑ k, kindWt C G kind k E * D k) : SuperiorP C u v := by
  have key : ∀ k, ∑ i ∈ (C.states ×ˢ G).filter (fun i => kind i.1 i.2 = k), C.prob i.1 * C.chance i.2 * u i.1 i.2 -
      ∑ i ∈ (C.states ×ˢ G).filter (fun i => kind i.1 i.2 = k), C.prob i.1 * C.chance i.2 * v i.1 i.2 =
      kindWt C G kind k E * D k - (kindWt C G kind k (fun s => ¬ E' s) * c k + kindWt C G kind k E' * D' k) := fun k => by
    unfold kindWt
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    rw [hv i.1 i.2 (Finset.mem_product.1 h1).2, hu i.1 i.2 (Finset.mem_product.1 h1).2, h2]
    by_cases h : E' i.1 <;> by_cases h' : E i.1 <;> simp [h, h'] <;> ring
  have hnG : net C G u v = ∑ k, kindWt C G kind k E * D k - ∑ k, (kindWt C G kind k (fun s => ¬ E' s) * c k + kindWt C G kind k E' * D' k) := by
    rw [net_eq, ← Finset.sum_fiberwise (C.states ×ˢ G) (fun i => kind i.1 i.2) (fun i => C.prob i.1 * C.chance i.2 * u i.1 i.2),
      ← Finset.sum_fiberwise (C.states ×ˢ G) (fun i => kind i.1 i.2) (fun i => C.prob i.1 * C.chance i.2 * v i.1 i.2), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => key k
  have hnet : 0 < net C G u v + net C J u v := by rw [hnG, net_payers hJ]; linarith
  refine (guarded_by_payers (kind := kind) (m := m) (D := D) hd hG hD ho (fun s b hb => ?_) (fun s b hb => ?_) (fun k => ?_) (fun s j hj => ?_)
    (fun s j hj h s' b hb => ?_) hnet.le).2 hnet
  · rw [hv s b hb]
    by_cases h : E s
    · right; rw [ite_eq_left h]
    · left; rw [ite_eq_right h, sub_zero]
  · rw [hu s b hb]
    by_cases h : E' s
    · rw [ite_eq_left h]; constructor <;> linarith [hD' (kind s b), hDD (kind s b)]
    · rw [ite_eq_right h]; constructor <;> linarith [hc (kind s b), hcD (kind s b)]
  · linarith [key k, own k]
  · rw [hJ s j hj]; linarith [hq s j hj]
  · have hp : 0 < q s j := by rw [hJ s j hj] at h; linarith
    exact ⟨before s j hj hp s' b hb, by rw [hJ s j hj]; exact after s j hj hp s' b hb⟩

open Classical in

theorem capital_with_owners_superior {k : W.Being} {risky : C.Action} {lG lK : C.Law} {base κ L L' : W.Being → ℝ} {q : C.State → W.Being → ℝ} {p p' : ℝ}
    (hd : Disjoint G J) (hG : G.Nonempty) (ho : ∀ s b, b ∉ G → b ∉ J → C.welfare lK s b = C.welfare lG s b)
    (alone : ∀ s, ∀ b ∈ G, C.welfare lG s b = base b - if C.act lG s k = risky then L b else 0)
    (capital : ∀ s, ∀ b ∈ G, C.welfare lK s b = base b - if C.act lK s k = risky then L' b else κ b)
    (hκ : ∀ b ∈ G, 0 ≤ κ b) (hκL : ∀ b ∈ G, κ b ≤ L' b) (hLL : ∀ b ∈ G, L' b ≤ L b) (hL : ∀ b ∈ G, 0 < L b)
    (hq : ∀ s, ∀ j ∈ J, 0 ≤ q s j) (hJ : ∀ s, ∀ j ∈ J, C.welfare lK s j = C.welfare lG s j - q s j)
    (before : ∀ s, ∀ j ∈ J, 0 < q s j → ∀ b ∈ G, base b ≤ C.welfare lG s j)
    (after : ∀ s, ∀ j ∈ J, 0 < q s j → ∀ b ∈ G, base b - L b ≤ C.welfare lG s j - q s j)
    (hp : p ≤ chanceOf C (fun s => C.act lG s k = risky)) (hp' : chanceOf C (fun s => C.act lK s k = risky) ≤ p')
    (own : ∀ b ∈ G, (Contract.mass C - p') * κ b + p' * L' b ≤ p * L b)
    (total : ∑ b ∈ G, C.chance b * ((Contract.mass C - p') * κ b + p' * L' b) + ∑ j ∈ J, C.chance j * ∑ s ∈ C.states, C.prob s * q s j <
      ∑ b ∈ G, C.chance b * (p * L b)) : C.Superior lK lG ∧ (lK ∈ C.feasible → ¬ C.Justified lG) := by
  have k1 : ∀ b ∈ G, (Contract.mass C - chanceOf C (fun s => C.act lK s k = risky)) * κ b + chanceOf C (fun s => C.act lK s k = risky) * L' b ≤
      (Contract.mass C - p') * κ b + p' * L' b := fun b hb => by nlinarith [mul_nonneg (sub_nonneg.2 hp') (sub_nonneg.2 (hκL b hb))]
  have k2 : ∀ b ∈ G, p * L b ≤ chanceOf C (fun s => C.act lG s k = risky) * L b := fun b hb => mul_le_mul_of_nonneg_right hp (hL b hb).le
  have sv : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lG s b = Contract.mass C * base b - chanceOf C (fun s => C.act lG s k = risky) * L b := fun b hb => by
    have h1 : ∀ s ∈ C.states, C.prob s * C.welfare lG s b = C.prob s * base b - C.prob s * (if C.act lG s k = risky then L b else 0) := fun s _ => by rw [alone s b hb]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, sum_event, ← Finset.sum_mul]; unfold Contract.mass; ring
  have su : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lK s b = Contract.mass C * base b -
      ((Contract.mass C - chanceOf C (fun s => C.act lK s k = risky)) * κ b + chanceOf C (fun s => C.act lK s k = risky) * L' b) := fun b hb => by
    have h1 : ∀ s ∈ C.states, C.prob s * C.welfare lK s b = C.prob s * base b - C.prob s * (if C.act lK s k = risky then L' b else κ b) := fun s _ => by rw [capital s b hb]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, sum_event, ← Finset.sum_mul]; unfold Contract.mass; ring
  have hown : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lG s b ≤ ∑ s ∈ C.states, C.prob s * C.welfare lK s b := fun b hb => by
    rw [sv b hb, su b hb]; linarith [k1 b hb, k2 b hb, own b hb]
  have hnG : ∑ b ∈ G, C.chance b * (p * L b) - ∑ b ∈ G, C.chance b * ((Contract.mass C - p') * κ b + p' * L' b) ≤ net C G (C.welfare lK) (C.welfare lG) := by
    rw [BareRemedy.net_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun b hb => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [sv b hb, su b hb]; linarith [k1 b hb, k2 b hb]
  have hnet : 0 < net C G (C.welfare lK) (C.welfare lG) + net C J (C.welfare lK) (C.welfare lG) := by rw [net_payers hJ]; linarith
  have hS : C.Superior lK lG := by
    refine (guarded_by_payers (C := C) (u := C.welfare lK) (v := C.welfare lG) (kind := fun _ b => b) (m := base) (D := fun b => if b ∈ G then L b else 1) hd hG
      (fun b => by split_ifs with h; exacts [hL b h, one_pos]) ho (fun s b hb => ?_) (fun s b hb => ?_) (fun b => ?_) (fun s j hj => ?_) (fun s j hj h s' b hb => ?_) hnet.le).2 hnet
    · rw [alone s b hb, ite_eq_left hb]
      by_cases h : C.act lG s k = risky
      · right; rw [ite_eq_left h]
      · left; rw [ite_eq_right h, sub_zero]
    · rw [capital s b hb, ite_eq_left hb]
      by_cases h : C.act lK s k = risky
      · rw [ite_eq_left h]; constructor <;> linarith [hκ b hb, hκL b hb, hLL b hb]
      · rw [ite_eq_right h]; constructor <;> linarith [hκ b hb, hκL b hb, hLL b hb]
    · by_cases hb : b ∈ G
      · have e : (C.states ×ˢ G).filter (fun i => i.2 = b) = C.states ×ˢ {b} := by
          ext ⟨s, x⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hb⟩, h.2⟩⟩
        rw [e, Finset.sum_product, Finset.sum_product]
        simp only [Finset.sum_singleton]
        have r : ∀ z : C.State → W.Being → ℝ, ∑ s ∈ C.states, C.prob s * C.chance b * z s b = C.chance b * ∑ s ∈ C.states, C.prob s * z s b := fun z => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
        rw [r, r]
        exact mul_le_mul_of_nonneg_left (hown b hb) (C.chance_pos b).le
      · have e : (C.states ×ˢ G).filter (fun i => i.2 = b) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun i hi h => hb (h ▸ (Finset.mem_product.1 hi).2)
        rw [e, Finset.sum_empty, Finset.sum_empty]
    · rw [hJ s j hj]; linarith [hq s j hj]
    · have hq0 : 0 < q s j := by rw [hJ s j hj] at h; linarith
      rw [ite_eq_left hb]
      exact ⟨before s j hj hq0 b hb, by rw [hJ s j hj]; exact after s j hj hq0 b hb⟩
  exact ⟨hS, fun hf hj => hj.2 lK hf hS⟩

#print axioms guarantee_superior
#print axioms capital_with_owners_superior

end Lex.BareWhoPaysBanks
