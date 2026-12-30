import Lex.BareTaxByClass
import Lex.BareCaseFacts

namespace Lex.BareReviewLayer

open Finset Contract Filter BareAnyTwo BareReform BareVerdicts BareTaxByClass BareCaseFacts

variable {W : World} {C : Contract W} {l l' : C.Law} {K : Type*} [DecidableEq K] {P Q : Finset W.Being} {κ : W.Being → K} {lo hi : K → ℝ} {q L n : W.Being → ℝ}
  {wr wr' : W.Being → C.State → Prop} {c : C.State → W.Being → ℝ} {E E' : ℝ}

noncomputable def classStake (C : Contract W) (P : Finset W.Being) (κ : W.Being → K) (L n : W.Being → ℝ) (k : K) : ℝ := ∑ x ∈ P with κ x = k, C.chance x * (L x * n x)

noncomputable def stake (C : Contract W) (P : Finset W.Being) (L n : W.Being → ℝ) : ℝ := ∑ x ∈ P, C.chance x * (L x * n x)

noncomputable def classCost (C : Contract W) (Q : Finset W.Being) (κ : W.Being → K) (c : C.State → W.Being → ℝ) (k : K) : ℝ := ∑ x ∈ Q with κ x = k, C.chance x * ∑ s ∈ C.states, C.prob s * c s x

noncomputable def cost (C : Contract W) (Q : Finset W.Being) (c : C.State → W.Being → ℝ) : ℝ := ∑ x ∈ Q, C.chance x * ∑ s ∈ C.states, C.prob s * c s x

open Classical in

structure Dearer (C : Contract W) (l l' : C.Law) (P Q : Finset W.Being) (κ : W.Being → K) (lo hi : K → ℝ) (q L n : W.Being → ℝ) (wr wr' : W.Being → C.State → Prop)
    (c : C.State → W.Being → ℝ) (E E' : ℝ) : Prop where
  apart : Disjoint P Q
  loss_pos : ∀ x ∈ P, 0 < L x
  cases_nonneg : ∀ x ∈ P, 0 ≤ n x
  under_l : ∀ x ∈ P, ∀ s, C.welfare l s x = q x - if wr x s then L x else 0
  under_l' : ∀ x ∈ P, ∀ s, C.welfare l' s x = q x - if wr' x s then L x else 0
  rate : ∀ x ∈ P, pr C (wr x) = E * n x
  rate' : ∀ x ∈ P, pr C (wr' x) = E' * n x
  cost_nonneg : ∀ s, ∀ x ∈ Q, 0 ≤ c s x
  pays : ∀ s, ∀ x ∈ Q, C.welfare l' s x = C.welfare l s x - c s x
  others : ∀ s x, x ∉ P → x ∉ Q → C.welfare l' s x = C.welfare l s x
  below : ∀ x ∈ P, q x - L x ≤ lo (κ x) ∧ q x ≤ hi (κ x)
  above : ∀ s, ∀ x ∈ Q, 0 < c s x → lo (κ x) ≤ C.welfare l' s x ∧ hi (κ x) ≤ C.welfare l s x
  key : ∀ k, classCost C Q κ c k = cost C Q c * (classStake C P κ L n k / stake C P L n)

theorem key_of_one_class {κ : W.Being → K} {k₀ : K} (hκ : ∀ x, κ x = k₀) (h : 0 < stake C P L n) (k : K) :
    classCost C Q κ c k = cost C Q c * (classStake C P κ L n k / stake C P L n) := by
  unfold classCost classStake
  by_cases hk : k₀ = k
  · rw [Finset.filter_true_of_mem fun x _ => (hκ x).trans hk, Finset.filter_true_of_mem fun x _ => (hκ x).trans hk]
    show cost C Q c = cost C Q c * (stake C P L n / stake C P L n)
    rw [div_self h.ne', mul_one]
  · rw [Finset.filter_false_of_mem fun x _ e => hk ((hκ x).symm.trans e), Finset.filter_false_of_mem fun x _ e => hk ((hκ x).symm.trans e)]; simp

namespace Dearer

variable (H : Dearer C l l' P Q κ lo hi q L n wr wr' c E E')

include H

theorem own_party {x : W.Being} (hx : x ∈ P) : own C (C.welfare l') (C.welfare l) x = L x * ((E - E') * n x) := by
  classical
  have h := (two_level (H.under_l x hx) (H.under_l' x hx)).2
  rw [H.rate x hx, H.rate' x hx] at h
  rw [h]; ring

theorem own_payer {x : W.Being} (hx : x ∈ Q) : own C (C.welfare l') (C.welfare l) x = - ∑ s ∈ C.states, C.prob s * c s x := by
  unfold own
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun s _ => by rw [H.pays s x hx]; ring

theorem out : ∀ s x, x ∉ P.disjUnion Q H.apart → C.welfare l' s x = C.welfare l s x := fun s x hx => by
  rw [Finset.mem_disjUnion, not_or] at hx; exact H.others s x hx.1 hx.2

theorem net_eq : net C (P.disjUnion Q H.apart) (C.welfare l') (C.welfare l) = (E - E') * stake C P L n - cost C Q c := by
  rw [net_eq_sum, Finset.sum_disjUnion, Finset.sum_congr rfl fun x hx => by rw [H.own_party hx], Finset.sum_congr (s₁ := Q) rfl fun x hx => by rw [H.own_payer hx]]
  have e1 : ∑ x ∈ P, C.chance x * (L x * ((E - E') * n x)) = (E - E') * stake C P L n := by
    unfold stake; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∑ x ∈ Q, C.chance x * -∑ s ∈ C.states, C.prob s * c s x = -cost C Q c := by
    unfold cost; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1, e2]; ring

theorem cost_nonneg' : 0 ≤ cost C Q c :=
  Finset.sum_nonneg fun x hx => mul_nonneg (C.chance_pos x).le (Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (H.cost_nonneg s x hx))

theorem term_nonneg : ∀ x ∈ P, 0 ≤ C.chance x * (L x * n x) := fun x hx => mul_nonneg (C.chance_pos x).le (mul_nonneg (H.loss_pos x hx).le (H.cases_nonneg x hx))

theorem stake_nonneg : 0 ≤ stake C P L n := Finset.sum_nonneg H.term_nonneg

theorem prefers_iff : C.Prefers l' l ↔ cost C Q c ≤ (E - E') * stake C P L n := by
  classical
  constructor
  · intro hp
    have := net_nonneg_of_prefersP (S := P.disjUnion Q H.apart) H.out hp
    rw [H.net_eq] at this; linarith
  intro hle
  have hσ := H.stake_nonneg
  have hD : ∀ x ∈ P, 0 ≤ (E - E') * n x := fun x hx => by
    rcases le_or_gt 0 (E - E') with h | h
    · exact mul_nonneg h (H.cases_nonneg x hx)
    · have h0 : stake C P L n = 0 := by nlinarith [H.cost_nonneg']
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg H.term_nonneg).1 h0 x hx
      have h2 : L x * n x = 0 := (mul_eq_zero.1 h1).resolve_left (C.chance_pos x).ne'
      rw [(mul_eq_zero.1 h2).resolve_left (H.loss_pos x hx).ne', mul_zero]
  have hnot : ∀ {x}, x ∈ Q → x ∉ P := fun hx hp => Finset.disjoint_left.1 H.apart hp hx
  let a : C.State → W.Being → ℝ := fun s x => if x ∈ P then C.welfare l' s x else C.welfare l s x
  have aP : ∀ {x}, x ∈ P → ∀ s, a s x = C.welfare l' s x := fun hx s => ite_eq_left hx
  have aQ : ∀ {x}, x ∈ Q → ∀ s, a s x = C.welfare l s x := fun hx s => ite_eq_right (hnot hx)
  have ownP : ∀ x ∈ P, own C a (C.welfare l) x = L x * ((E - E') * n x) := fun x hx => by
    rw [← H.own_party hx]; unfold own; exact Finset.sum_congr rfl fun s _ => by rw [aP hx]
  have ownQ : ∀ x ∈ Q, own C a (C.welfare l) x = 0 := fun x hx => by
    unfold own; exact Finset.sum_eq_zero fun s _ => by rw [aQ hx, sub_self, mul_zero]
  refine prefersP_of_each_class (S := P.disjUnion Q H.apart) (lo := lo) (hi := hi) (κ := κ) (γ := fun _ => κ) (ρ := fun _ => κ) (a := a) (r := a)
    (fun s x hx => (H.out s x hx).ge) ⟨fun x hx => ?_, fun s x _ => ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩, fun s x hx => ?_⟩ fun k => ?_
  · rcases Finset.mem_disjUnion.1 hx with hp | hq
    · obtain ⟨h1, h2⟩ := H.below x hp
      refine Or.inr ⟨q x - L x, q x, by linarith [H.loss_pos x hp], fun s => ⟨?_, ?_⟩, Or.inl ⟨h1, h2, ?_⟩⟩
      · rw [H.under_l x hp]; split_ifs <;> simp
      · rw [aP hp, H.under_l' x hp]; split_ifs <;> simp
      · rw [ownP x hp]; exact mul_nonneg (H.loss_pos x hp).le (hD x hp)
    · exact move_of_eq fun s => aQ hq s
  · rcases Finset.mem_disjUnion.1 hx with hp | hq
    · rw [aP hp]; exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
    · rw [aQ hq, H.pays s x hq]
      refine ⟨by linarith [H.cost_nonneg s x hq], fun h => ?_⟩
      have := H.above s x hq (by linarith)
      rw [H.pays s x hq] at this; exact this
  · have e1 : paid C (P.disjUnion Q H.apart) (fun _ => κ) a (C.welfare l') k = classCost C Q κ c k := by
      unfold paid classCost
      rw [Finset.sum_filter, Finset.sum_product_right, Finset.sum_disjUnion, Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun s _ => by
        show (if κ x = k then C.prob s * C.chance x * (a s x - C.welfare l' s x) else 0) = 0
        rw [aP hx, sub_self, mul_zero, ite_self], zero_add, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x hx => ?_
      by_cases hk : κ x = k
      · rw [ite_eq_left hk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [ite_eq_left (by exact hk), aQ hx, H.pays s x hx]; ring
      · rw [ite_eq_right hk]; exact Finset.sum_eq_zero fun s _ => ite_eq_right (by exact hk)
    have e2 : spared C (P.disjUnion Q H.apart) κ (fun _ => κ) (C.welfare l) a a k = (E - E') * classStake C P κ L n k := by
      unfold spared classStake
      rw [Finset.sum_eq_zero (s := (C.states ×ˢ P.disjUnion Q H.apart).filter _) fun i _ => by rw [sub_self, mul_zero], add_zero, Finset.sum_filter, Finset.sum_disjUnion,
        Finset.sum_eq_zero (s := Q) fun x hx => by rw [ownQ x hx, mul_zero, ite_self], add_zero, ← Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx => by rw [ownP x (Finset.mem_filter.1 hx).1]; ring
    rw [e1, e2, H.key k]
    have hk0 : 0 ≤ classStake C P κ L n k := Finset.sum_nonneg fun x hx => H.term_nonneg x (Finset.mem_filter.1 hx).1
    rcases hσ.eq_or_lt with h0 | h0
    · have h1 : classStake C P κ L n k = 0 := by
        refine Finset.sum_eq_zero fun x hx => (Finset.sum_eq_zero_iff_of_nonneg H.term_nonneg).1 h0.symm x (Finset.mem_filter.1 hx).1
      rw [h1]; simp
    · rw [← mul_div_assoc, div_le_iff₀ h0]
      calc cost C Q c * classStake C P κ L n k ≤ (E - E') * stake C P L n * classStake C P κ L n k := mul_le_mul_of_nonneg_right hle hk0
        _ = (E - E') * classStake C P κ L n k * stake C P L n := by ring

end Dearer

def OnePartyLow (C : Contract W) (l' : C.Law) (P Q : Finset W.Being) (q L n : W.Being → ℝ) (c : C.State → W.Being → ℝ) : Prop :=
  ∃ x ∈ P, 0 < n x ∧ ∃ m, q x - L x < m ∧ ∀ s, ∀ y ∈ Q, 0 < c s y → m ≤ C.welfare l' s y

namespace Dearer

variable (H : Dearer C l l' P Q κ lo hi q L n wr wr' c E E') (hlow : OnePartyLow C l' P Q q L n c)

include H hlow

theorem stake_pos : 0 < stake C P L n := by
  obtain ⟨x, hx, hn, -⟩ := hlow
  exact Finset.sum_pos' H.term_nonneg ⟨x, hx, mul_pos (C.chance_pos x) (mul_pos (H.loss_pos x hx) hn)⟩

theorem cheaper_fails (h : E' < E) : ¬ C.Superior l l' := by
  classical
  obtain ⟨x, hx, hn, m, hm, hpay⟩ := hlow
  refine (undoing_not_superior (P := P) H.loss_pos H.under_l H.under_l' (fun b hb => ?_) hx ?_ hm fun s y hy hlt => ?_).2.2
  · rw [H.rate b hb, H.rate' b hb]; exact mul_le_mul_of_nonneg_right h.le (H.cases_nonneg b hb)
  · rw [H.rate x hx, H.rate' x hx]; exact mul_lt_mul_of_pos_right h hn
  · by_cases hyQ : y ∈ Q
    · exact hpay s y hyQ (by rw [H.pays s y hyQ] at hlt; linarith)
    · rw [H.others s y hy hyQ] at hlt; exact absurd hlt (lt_irrefl _)

theorem superior_iff : C.Superior l' l ↔ cost C Q c ≤ (E - E') * stake C P L n ∧ (0 < cost C Q c ∨ E' < E) := by
  have hσ := H.stake_pos hlow
  constructor
  · intro hs
    have h1 := H.prefers_iff.1 hs.1
    refine ⟨h1, ?_⟩
    by_contra hn
    push Not at hn
    obtain ⟨hc, hE⟩ := hn
    have hc0 : cost C Q c = 0 := le_antisymm hc H.cost_nonneg'
    have hEE : E = E' := by
      refine le_antisymm hE ?_
      rw [hc0] at h1
      by_contra h
      push Not at h
      exact absurd h1 (not_le.2 (mul_neg_of_neg_of_pos (sub_neg.2 h) hσ))
    have hback : C.Prefers l l' := by
      refine Prefers.of_forall fun T φ hφ => ?_
      have hz : ∀ x ∈ Q, ∀ s, c s x = 0 := fun x hx s => by
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx => mul_nonneg (C.chance_pos x).le (Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (H.cost_nonneg s x hx))).1 hc0 x hx
        have h3 := (mul_eq_zero.1 h2).resolve_left (C.chance_pos x).ne'
        have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (H.cost_nonneg s x hx)).1 h3 s (C.mem_states s)
        exact (mul_eq_zero.1 h4).resolve_left (C.prob_pos s).ne'
      have hx : ∀ x, Contract.expect C φ l' x = Contract.expect C φ l x := fun x => by
        by_cases hxP : x ∈ P
        · classical
          have hφ' : ∀ (k : C.Law) (w : W.Being → C.State → Prop), (∀ s, C.welfare k s x = q x - if w x s then L x else 0) →
              Contract.expect C φ k x = φ (q x) * ∑ s ∈ C.states, C.prob s + (φ (q x - L x) - φ (q x)) * pr C (w x) := fun k w hw => by
            unfold Contract.expect pr
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun s _ => by rw [hw s]; split_ifs <;> simp <;> ring
          rw [hφ' l' wr' (H.under_l' x hxP), hφ' l wr (H.under_l x hxP), H.rate x hxP, H.rate' x hxP, hEE]
        · unfold Contract.expect
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hxQ : x ∈ Q
          · rw [H.pays s x hxQ, hz x hxQ s, sub_zero]
          · rw [H.others s x hxP hxQ]
      unfold Contract.value
      rw [Finset.sum_comm, Finset.sum_comm (s := C.states)]
      refine Finset.sum_le_sum fun x _ => le_of_eq ?_
      have e : ∀ k : C.Law, ∑ s ∈ C.states, C.prob s * C.chance x * φ (C.welfare k s x) = C.chance x * Contract.expect C φ k x := fun k => by
        unfold Contract.expect; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [e, e, hx]
    obtain ⟨-, ψ, hψ, hev⟩ := hs
    obtain ⟨T, h2, h3⟩ := (hev.and (hback.apply ψ hψ)).exists
    exact absurd h2 (not_lt.2 h3)
  · rintro ⟨h1, h2⟩
    have hE : E' < E := by
      rcases h2 with h2 | h2
      · exact sub_pos.1 (pos_of_mul_pos_left (h2.trans_le h1) hσ.le)
      · exact h2
    refine ⟨H.prefers_iff.2 h1, ?_⟩
    classical
    obtain ⟨x, hx, hnx, m, hm, hpay⟩ := hlow
    have hk := undoing_not_superior (P := P) H.loss_pos H.under_l H.under_l' (fun b hb => by rw [H.rate b hb, H.rate' b hb]; exact mul_le_mul_of_nonneg_right hE.le (H.cases_nonneg b hb)) hx
      (by rw [H.rate x hx, H.rate' x hx]; exact mul_lt_mul_of_pos_right hE hnx) hm fun s y hy hlt => by
        by_cases hyQ : y ∈ Q
        · exact hpay s y hyQ (by rw [H.pays s y hyQ] at hlt; linarith)
        · rw [H.others s y hy hyQ] at hlt; exact absurd hlt (lt_irrefl _)
    exact back_chooser hk.1 hk.2.1

theorem cheaper_superior_iff : C.Superior l l' ↔ E ≤ E' ∧ (0 < cost C Q c ∨ E < E') := by
  classical
  have hσ := H.stake_pos hlow
  constructor
  · intro hs
    have h1 : E ≤ E' := not_lt.1 fun h => H.cheaper_fails hlow h hs
    refine ⟨h1, ?_⟩
    by_contra hn
    push Not at hn
    have hE : E = E' := le_antisymm h1 hn.2
    have hc0 : cost C Q c = 0 := le_antisymm hn.1 H.cost_nonneg'
    have : C.Prefers l' l := H.prefers_iff.2 (by rw [hc0, hE, sub_self, zero_mul])
    obtain ⟨-, ψ, hψ, hev⟩ := hs
    obtain ⟨T, h2, h3⟩ := (hev.and (this.apply ψ hψ)).exists
    exact absurd h2 (not_lt.2 h3)
  · rintro ⟨h1, h2⟩
    have hle : ∀ φ, Chooser φ → ∀ x, Contract.expect C φ l' x ≤ Contract.expect C φ l x := fun φ hφ x => by
      by_cases hxP : x ∈ P
      · have hφ' : ∀ (k : C.Law) (w : W.Being → C.State → Prop), (∀ s, C.welfare k s x = q x - if w x s then L x else 0) →
            Contract.expect C φ k x = φ (q x) * ∑ s ∈ C.states, C.prob s + (φ (q x - L x) - φ (q x)) * pr C (w x) := fun k w hw => by
          unfold Contract.expect pr
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ => by rw [hw s]; split_ifs <;> simp <;> ring
        rw [hφ' l' wr' (H.under_l' x hxP), hφ' l wr (H.under_l x hxP), H.rate x hxP, H.rate' x hxP]
        have h3 : φ (q x - L x) - φ (q x) ≤ 0 := sub_nonpos.2 (hφ.1 (by linarith [H.loss_pos x hxP]))
        have h4 := mul_le_mul_of_nonneg_right h1 (H.cases_nonneg x hxP)
        linarith [mul_le_mul_of_nonpos_left h4 h3]
      · unfold Contract.expect
        refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 ?_) (C.prob_pos s).le
        by_cases hxQ : x ∈ Q
        · rw [H.pays s x hxQ]; linarith [H.cost_nonneg s x hxQ]
        · rw [H.others s x hxP hxQ]
    refine ⟨Prefers.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
    · have e : ∀ k : C.Law, C.value T φ k = ∑ x ∈ W.upto T, C.chance x * Contract.expect C φ k x := fun k => by
        unfold Contract.value Contract.expect
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [e, e]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hle φ hφ x) (C.chance_pos x).le
    · have hv := BareAnyTwo.value_id_sub (C := C) (S := P.disjUnion Q H.apart) (l := l) (l' := l') H.out
      filter_upwards [hv] with T hT
      rw [H.net_eq] at hT
      have : (E - E') * stake C P L n - cost C Q c < 0 := by
        rcases h2 with h2 | h2
        · linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h1) hσ.le]
        · linarith [mul_neg_of_neg_of_pos (sub_neg.2 h2) hσ, H.cost_nonneg']
      linarith

end Dearer

theorem layer_iff {e r z : ℝ} (H : Dearer C l l' P Q κ lo hi q L n wr wr' c e (e * (1 - r) + (1 - e) * z)) :
    C.Prefers l' l ↔ cost C Q c ≤ (e * r - (1 - e) * z) * stake C P L n := by
  rw [H.prefers_iff, show e - (e * (1 - r) + (1 - e) * z) = e * r - (1 - e) * z by ring]

theorem best_justified {err bur : C.Law → ℝ} {σ : ℝ} (hl : l ∈ C.feasible)
    (hbest : ∀ k ∈ C.feasible, err l * σ + bur l ≤ err k * σ + bur k) (hacc : ∀ k ∈ C.feasible, err k * σ + bur k = err l * σ + bur l → err l ≤ err k)
    (hmenu : ∀ k ∈ C.feasible, k ≠ l → ∃ (P Q : Finset W.Being) (κ : W.Being → K) (lo hi : K → ℝ) (q L n : W.Being → ℝ) (wr wr' : W.Being → C.State → Prop)
      (c : C.State → W.Being → ℝ), stake C P L n = σ ∧
        ((bur l ≤ bur k ∧ cost C Q c = bur k - bur l ∧ Dearer C l k P Q κ lo hi q L n wr wr' c (err l) (err k) ∧ OnePartyLow C k P Q q L n c) ∨
          (bur k ≤ bur l ∧ cost C Q c = bur l - bur k ∧ Dearer C k l P Q κ lo hi q L n wr wr' c (err k) (err l) ∧ OnePartyLow C l P Q q L n c))) : C.Justified l := by
  refine ⟨hl, fun k hk hs => ?_⟩
  by_cases hkl : k = l
  · subst hkl; exact superior_irrefl _ hs
  obtain ⟨P, Q, κ, lo, hi, q, L, n, wr, wr', c, hσ, ⟨hb, hc, H, hlow⟩ | ⟨hb, hc, H, hlow⟩⟩ := hmenu k hk hkl
  · have hpos := H.stake_pos hlow
    obtain ⟨h1, h2⟩ := (H.superior_iff hlow).1 hs
    rw [hσ] at hpos h1
    have h3 := hbest k hk
    have h4 : err l ≤ err k := hacc k hk (by linarith)
    have h5 : (err l - err k) * σ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h4) hpos.le
    rcases h2 with h2 | h2
    · linarith
    · exact absurd h2 (not_lt.2 h4)
  · have hpos := H.stake_pos hlow
    obtain ⟨h1, h2⟩ := (H.cheaper_superior_iff hlow).1 hs
    rw [hσ] at hpos
    have h3 := hbest k hk
    have h5 : (err k - err l) * σ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h1) hpos.le
    rcases h2 with h2 | h2
    · linarith
    · linarith [mul_neg_of_neg_of_pos (sub_neg.2 h2) hpos]

section Numbers

open SmallTable

noncomputable def tab (bad l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if s = 0 ∨ (l = bad ∧ s = 1) then 4 else 10) else if b = 1 then (if s = 0 ∨ (l = bad ∧ s = 1) then 70 else 100)
  else if b = 2 then (if l then 19 else 20) else if b = 3 then (if l then 195 else 200) else 50

def rich (b : Fin 5) : Bool := b = 1 ∨ b = 3

noncomputable def full (b : Fin 5) : ℝ := if b = 0 then 10 else 100

noncomputable def loss (b : Fin 5) : ℝ := if b = 0 then 6 else 30

noncomputable def fee (b : Fin 5) : ℝ := if b = 2 then 1 else 5

def wrong (bad l : Bool) (s : Fin 3) : Prop := s = 0 ∨ (l = bad ∧ s = 1)

theorem tab_stake (bad : Bool) : stake (mk (tab bad)) ({0, 1} : Finset (Fin 5)) loss (fun _ => 3) = 108 := by
  unfold stake
  rw [Finset.sum_pair (by decide)]
  show (1 : ℝ) * (loss 0 * 3) + 1 * (loss 1 * 3) = 108
  norm_num [loss]

theorem tab_cost (bad : Bool) : cost (mk (tab bad)) ({2, 3} : Finset (Fin 5)) (fun _ b => fee b) = 18 := by
  unfold cost
  rw [Finset.sum_pair (by decide)]
  show (1 : ℝ) * ∑ _s : Fin 3, 1 * fee 2 + 1 * ∑ _s : Fin 3, 1 * fee 3 = 18
  norm_num [fee]

theorem tab_dearer (bad : Bool) : Dearer (mk (tab bad)) false true ({0, 1} : Finset (Fin 5)) ({2, 3} : Finset (Fin 5)) rich (fun k => if k then 70 else 4) (fun k => if k then 100 else 10) full loss (fun _ => 3)
    (fun _ s => wrong bad false s) (fun _ s => wrong bad true s) (fun _ b => fee b) (if bad then 1 / 3 else 2 / 3) (if bad then 2 / 3 else 1 / 3) := by
  classical
  have hpr : ∀ A : Fin 3 → Prop, pr (mk (tab bad)) A = (if A 0 then 1 else 0) + (if A 1 then 1 else 0) + if A 2 then 1 else 0 := fun A => by
    show ∑ s : Fin 3, (1 : ℝ) * _ = _
    rw [Fin.sum_univ_three]; simp only [one_mul]
  refine ⟨by decide, fun x _ => ?_, fun _ _ => by norm_num, fun x hx s => ?_, fun x hx s => ?_, fun x _ => ?_, fun x _ => ?_, fun s x _ => ?_, fun s x hx => ?_, fun s x h1 h2 => ?_, fun x hx => ?_,
    fun s x hx _ => ?_, fun k => ?_⟩
  · unfold loss; split_ifs <;> norm_num
  · rw [Finset.mem_insert, Finset.mem_singleton] at hx
    show tab bad false s x = full x - if wrong bad false s then loss x else 0
    unfold tab full loss wrong; cases bad <;> rcases hx with rfl | rfl <;> fin_cases s <;> norm_num
  · rw [Finset.mem_insert, Finset.mem_singleton] at hx
    show tab bad true s x = full x - if wrong bad true s then loss x else 0
    unfold tab full loss wrong; cases bad <;> rcases hx with rfl | rfl <;> fin_cases s <;> norm_num
  · rw [hpr]; cases bad <;> norm_num [wrong]
  · rw [hpr]; cases bad <;> norm_num [wrong]
  · unfold fee; split_ifs <;> norm_num
  · rw [Finset.mem_insert, Finset.mem_singleton] at hx
    show tab bad true s x = tab bad false s x - fee x
    unfold tab fee; rcases hx with rfl | rfl <;> norm_num
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
    show tab bad true s x = tab bad false s x
    simp [tab, h1.1, h1.2, h2.1, h2.2]
  · rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> norm_num [full, loss, rich]
  · rw [Finset.mem_insert, Finset.mem_singleton] at hx
    show (if rich x then (70 : ℝ) else 4) ≤ tab bad true s x ∧ (if rich x then (100 : ℝ) else 10) ≤ tab bad false s x
    rcases hx with rfl | rfl <;> norm_num [tab, rich]
  · rw [tab_stake, tab_cost]
    unfold classCost classStake
    cases k
    · rw [show ({2, 3} : Finset (Fin 5)).filter (fun x => rich x = false) = {2} by decide, show ({0, 1} : Finset (Fin 5)).filter (fun x => rich x = false) = {0} by decide,
        Finset.sum_singleton, Finset.sum_singleton]
      show (1 : ℝ) * ∑ _s : Fin 3, 1 * fee 2 = 18 * (1 * (loss 0 * 3) / 108)
      norm_num [fee, loss]
    · rw [show ({2, 3} : Finset (Fin 5)).filter (fun x => rich x = true) = {3} by decide, show ({0, 1} : Finset (Fin 5)).filter (fun x => rich x = true) = {1} by decide,
        Finset.sum_singleton, Finset.sum_singleton]
      show (1 : ℝ) * ∑ _s : Fin 3, 1 * fee 3 = 18 * (1 * (loss 1 * 3) / 108)
      norm_num [fee, loss]

theorem tab_low (bad : Bool) : OnePartyLow (mk (tab bad)) true ({0, 1} : Finset (Fin 5)) ({2, 3} : Finset (Fin 5)) full loss (fun _ => 3) (fun _ b => fee b) := by
  refine ⟨(0 : Fin 5), by decide, by norm_num, 19, by norm_num [full, loss], fun s y hy _ => ?_⟩
  rw [Finset.mem_insert, Finset.mem_singleton] at hy
  show 19 ≤ tab bad true s y
  rcases hy with rfl | rfl <;> norm_num [tab]

example : (mk (tab false)).Prefers true false ∧ (mk (tab false)).Superior true false := by
  refine ⟨(layer_iff (e := 2 / 3) (r := 3 / 4) (z := 1 / 2) (by rw [show (2 / 3 * (1 - 3 / 4) + (1 - 2 / 3) * (1 / 2) : ℝ) = 1 / 3 by norm_num]; simpa using tab_dearer false)).2 ?_, ((tab_dearer false).superior_iff (tab_low false)).2 ⟨?_, ?_⟩⟩
  · rw [tab_stake, tab_cost]; norm_num
  · rw [tab_stake, tab_cost]; norm_num
  · exact Or.inr (by norm_num)

example : (mk (tab true)).Superior false true :=
  ((tab_dearer true).cheaper_superior_iff (tab_low true)).2 ⟨by norm_num, Or.inr (by norm_num)⟩

example : (mk (tab false)).Justified true := by
  refine best_justified (C := mk (tab false)) (K := Bool) (l := true) (err := fun k => if k then 1 / 3 else 2 / 3) (bur := fun k => if k then 18 else 0) (σ := 108) trivial (fun k _ => ?_) (fun k _ h => ?_) fun k _ hk => ?_
  · cases k <;> norm_num
  · cases k
    · norm_num
    · exact le_rfl
  · cases k
    · exact ⟨_, _, _, _, _, _, _, _, _, _, _, tab_stake false, Or.inr ⟨by norm_num, by rw [tab_cost]; norm_num, by simpa using tab_dearer false, tab_low false⟩⟩
    · exact absurd rfl hk

end Numbers

end Lex.BareReviewLayer

#print axioms Lex.BareReviewLayer.Dearer.prefers_iff
#print axioms Lex.BareReviewLayer.Dearer.superior_iff
#print axioms Lex.BareReviewLayer.Dearer.cheaper_superior_iff
#print axioms Lex.BareReviewLayer.layer_iff
#print axioms Lex.BareReviewLayer.best_justified
