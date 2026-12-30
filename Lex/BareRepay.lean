import Lex.BareTransfers
import Lex.APGAssoc

namespace Lex.BareRepay

open Finset Contract BareTransfers

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {w D : C.State → ℝ}

def PaidBack (C : Contract W) (G : Finset W.Being) (w : C.State → ℝ) (l l' : C.Law) : Prop :=
  ∃ l'' ∈ C.feasible, ∃ τ : C.State → W.Being → ℝ, (∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l'' s b) ∧
    (∀ s, ∀ b ∈ G, C.welfare l' s b + τ s b ≤ C.welfare l'' s b) ∧
    (∀ b ∈ G, (∀ s, (C.welfare l' s b < C.welfare l s b → C.welfare l s b - C.welfare l' s b ≤ τ s b) ∧
        (C.welfare l s b ≤ C.welfare l' s b → -τ s b ≤ C.welfare l' s b - C.welfare l s b)) ∨
      ∃ c, (∀ s, c ≤ C.welfare l' s b + τ s b) ∧ ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c) ∧
    ∑ s ∈ C.states, C.prob s * -∑ b ∈ G, τ s b ≤ ∑ s ∈ C.states, C.prob s * w s

theorem PaidBack.levels (h : PaidBack C G w l l') : ∃ l'' ∈ C.feasible,
    (∀ b, (∀ s, C.welfare l s b ≤ C.welfare l'' s b) ∨
      ∃ c, (∀ s, c ≤ C.welfare l'' s b) ∧ ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c) ∧
    ∑ s ∈ C.states, C.prob s * (total C G l' s - w s) ≤ ∑ s ∈ C.states, C.prob s * total C G l'' s := by
  obtain ⟨l'', hl'', τ, ho, hm, hin, hw⟩ := h
  refine ⟨l'', hl'', fun b => ?_, ?_⟩
  · by_cases hb : b ∈ G
    · rcases hin b hb with h | ⟨c, h1, h2⟩
      · refine Or.inl fun s => ?_
        rcases lt_or_ge (C.welfare l' s b) (C.welfare l s b) with h3 | h3
        · linarith [(h s).1 h3, hm s b hb]
        · linarith [(h s).2 h3, hm s b hb]
      · exact Or.inr ⟨c, fun s => (h1 s).trans (hm s b hb), h2⟩
    · exact Or.inl fun s => ho s b hb
  · have h1 : ∀ s, total C G l' s + ∑ b ∈ G, τ s b ≤ total C G l'' s := fun s => by
      unfold total
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun b hb => hm s b hb
    have h2 : ∑ s ∈ C.states, C.prob s * (total C G l' s + ∑ b ∈ G, τ s b) ≤ ∑ s ∈ C.states, C.prob s * total C G l'' s :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h1 s) (C.prob_pos s).le
    have e1 : ∑ s ∈ C.states, C.prob s * (total C G l' s + ∑ b ∈ G, τ s b) =
        ∑ s ∈ C.states, C.prob s * total C G l' s - ∑ s ∈ C.states, C.prob s * -∑ b ∈ G, τ s b := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
    have e2 : ∑ s ∈ C.states, C.prob s * (total C G l' s - w s) =
        ∑ s ∈ C.states, C.prob s * total C G l' s - ∑ s ∈ C.states, C.prob s * w s := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
    linarith

theorem paidBack_iff : PaidBack C G w l l' ↔ ∃ l'' ∈ C.feasible, (∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l'' s b) ∧
    (∀ b ∈ G, (∀ s, C.welfare l s b ≤ C.welfare l'' s b) ∨
      ∃ c, (∀ s, c ≤ C.welfare l'' s b) ∧ ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c) ∧
    ∑ s ∈ C.states, C.prob s * (total C G l' s - w s) ≤ ∑ s ∈ C.states, C.prob s * total C G l'' s := by
  constructor
  · rintro ⟨l'', hl'', τ, ho, hm, hin, hw⟩
    refine ⟨l'', hl'', ho, fun b hb => ?_, ?_⟩
    · rcases hin b hb with h | ⟨c, h1, h2⟩
      · refine Or.inl fun s => ?_
        rcases lt_or_ge (C.welfare l' s b) (C.welfare l s b) with h3 | h3
        · linarith [(h s).1 h3, hm s b hb]
        · linarith [(h s).2 h3, hm s b hb]
      · exact Or.inr ⟨c, fun s => (h1 s).trans (hm s b hb), h2⟩
    · have h1 : ∀ s, total C G l' s + ∑ b ∈ G, τ s b ≤ total C G l'' s := fun s => by
        unfold total
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun b hb => hm s b hb
      have h2 : ∑ s ∈ C.states, C.prob s * (total C G l' s + ∑ b ∈ G, τ s b) ≤ ∑ s ∈ C.states, C.prob s * total C G l'' s :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h1 s) (C.prob_pos s).le
      simp only [mul_add, mul_sub, mul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at h2 hw ⊢
      linarith
  · rintro ⟨l'', hl'', ho, hin, hw⟩
    refine ⟨l'', hl'', fun s b => C.welfare l'' s b - C.welfare l' s b, ho, fun s b _ => by linarith, fun b hb => ?_, ?_⟩
    · rcases hin b hb with h | ⟨c, h1, h2⟩
      · exact Or.inl fun s => ⟨fun _ => by linarith [h s], fun _ => by linarith [h s]⟩
      · exact Or.inr ⟨c, fun s => by linarith [h1 s], h2⟩
    · have e : ∀ s, ∑ b ∈ G, (C.welfare l'' s b - C.welfare l' s b) = total C G l'' s - total C G l' s := fun s => by
        rw [Finset.sum_sub_distrib]; rfl
      simp only [e]
      simp only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hw ⊢
      linarith

theorem apgProfile_mono {u v : C.State → W.Being → ℝ} (cap : W.Being → Prop) {b : W.Being} (h : ∀ s, v s b ≤ u s b) (s : C.State) :
    C.apgProfile cap v s b ≤ C.apgProfile cap u s b := by
  unfold apgProfile
  split_ifs
  · rw [conductPart_eq, conductPart_eq]
    refine div_le_div_of_nonneg_right ?_ (C.classWeight_pos s).le
    unfold classSum
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (C.prob_pos x).le
  · exact h s

theorem le_apgProfile {u : C.State → W.Being → ℝ} (cap : W.Being → Prop) {b : W.Being} {c : ℝ} (h : ∀ s, c ≤ u s b) (s : C.State) :
    c ≤ C.apgProfile cap u s b := by
  unfold apgProfile
  split_ifs
  · rw [conductPart_eq, le_div_iff₀ (C.classWeight_pos s)]
    unfold classSum classWeight
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (h x) (C.prob_pos x).le
  · exact h s

theorem not_justified_of_levels {l'' : C.Law} (hl'' : l'' ∈ C.feasible) (hall : ∀ b, (∀ s, C.welfare l s b ≤ C.welfare l'' s b) ∨
      ∃ c, (∀ s, c ≤ C.welfare l'' s b) ∧ ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c)
    (hlt : ∃ b, C.expWelfare l b < C.expWelfare l'' b) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l := by
  classical
  refine ⟨not_justified_of_prospectsWhole (prospectsWhole_of_sure hl'' hall hlt), fun cap => ?_⟩
  obtain ⟨b₀, hb₀⟩ := hlt
  have e : ∀ (φ : ℝ → ℝ) (m : C.Law) (T : ℕ), C.valueAPG cap T φ m =
      ∑ b ∈ W.upto T, C.chance b * ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare m) s b) := fun φ m T => by
    unfold valueAPG valueP
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have key : ∀ φ, Chooser φ → ∀ b, ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare l) s b) ≤
      ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare l'') s b) := fun φ hφ b => by
    rcases hall b with h | ⟨c, h1, h2⟩
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (apgProfile_mono cap h s)) (C.prob_pos s).le
    · obtain ⟨m, hm0, hm⟩ := chooser_supergradient hφ c
      have h3 : ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare l) s b) ≤
          ∑ s ∈ C.states, C.prob s * (φ c + m * (C.apgProfile cap (C.welfare l) s b - c)) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hm _) (C.prob_pos s).le
      have h4 : ∑ s ∈ C.states, C.prob s * (φ c + m * (C.apgProfile cap (C.welfare l) s b - c)) =
          mass C * φ c + m * (∑ s ∈ C.states, C.prob s * C.welfare l s b - mass C * c) := by
        rw [← sum_prob_apgProfile cap (C.welfare l) b, mass, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      have h5 : mass C * φ c ≤ ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare l'') s b) := by
        rw [mass, Finset.sum_mul]
        exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (le_apgProfile cap h1 s)) (C.prob_pos s).le
      nlinarith [mul_nonneg hm0 (sub_nonneg.2 h2)]
  intro hj
  refine hj.2 l'' hl'' ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [e, e]
    exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (key φ hφ b) (C.chance_pos b).le
  · filter_upwards [Filter.eventually_ge_atTop (W.gen b₀)] with T hT
    rw [e, e]
    refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (key id chooser_id b) (C.chance_pos b).le)
      ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.chance_pos b₀)⟩
    show ∑ s ∈ C.states, C.prob s * C.apgProfile cap (C.welfare l) s b₀ < ∑ s ∈ C.states, C.prob s * C.apgProfile cap (C.welfare l'') s b₀
    rw [sum_prob_apgProfile, sum_prob_apgProfile]
    exact hb₀

theorem rejected (hP : PaidBack C G w l l')
    (hD : ∑ s ∈ C.states, C.prob s * D s ≤ ∑ s ∈ C.states, C.prob s * (total C G l' s - total C G l s))
    (hw : ∑ s ∈ C.states, C.prob s * w s < ∑ s ∈ C.states, C.prob s * D s) : ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l := by
  obtain ⟨l'', hl'', hall, hsum⟩ := hP.levels
  refine not_justified_of_levels hl'' hall ?_
  have h1 : ∑ s ∈ C.states, C.prob s * total C G l s < ∑ s ∈ C.states, C.prob s * total C G l'' s := by
    simp only [mul_sub, Finset.sum_sub_distrib] at hD hsum
    linarith
  rw [sum_prob_total, sum_prob_total] at h1
  obtain ⟨b, -, hb⟩ := Finset.exists_lt_of_sum_lt h1
  exact ⟨b, hb⟩

theorem mean_le {D E : C.State → ℝ} (h : ∀ s, D s ≤ E s) : ∑ s ∈ C.states, C.prob s * D s ≤ ∑ s ∈ C.states, C.prob s * E s :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (C.prob_pos s).le

theorem mean_lt {D E : C.State → ℝ} (h : ∀ s, D s ≤ E s) (hlt : ∃ s, D s < E s) :
    ∑ s ∈ C.states, C.prob s * D s < ∑ s ∈ C.states, C.prob s * E s :=
  let ⟨s, hs⟩ := hlt
  Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (h s) (C.prob_pos s).le)
    ⟨s, C.mem_states s, mul_lt_mul_of_pos_left hs (C.prob_pos s)⟩

theorem paidBack_of_levy {l'' : C.Law} {θ : C.State → ℝ} {r : C.State → W.Being → ℝ} (hl'' : l'' ∈ C.feasible)
    (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l'' s b)
    (hin : ∀ s, ∀ b ∈ G, C.welfare l' s b + (r s b - θ s * max (C.welfare l' s b - C.welfare l s b) 0) ≤ C.welfare l'' s b)
    (hθ : ∀ s, θ s ≤ 1) (hr0 : ∀ s, ∀ b ∈ G, 0 ≤ r s b)
    (hr : ∀ s, ∀ b ∈ G, C.welfare l' s b < C.welfare l s b → C.welfare l s b - C.welfare l' s b ≤ r s b) :
    PaidBack C G (fun s => θ s * gainOf C G l l' s - ∑ b ∈ G, r s b) l l' := by
  refine ⟨l'', hl'', fun s b => r s b - θ s * max (C.welfare l' s b - C.welfare l s b) 0, hout, hin, fun b hb => Or.inl fun s =>
    ⟨fun h => ?_, fun h => ?_⟩, le_of_eq (Finset.sum_congr rfl fun s _ => ?_)⟩
  · show _ ≤ r s b - θ s * max (C.welfare l' s b - C.welfare l s b) 0
    rw [max_eq_right (sub_nonpos.2 h.le), mul_zero, sub_zero]; exact hr s b hb h
  · show -(r s b - θ s * max (C.welfare l' s b - C.welfare l s b) 0) ≤ _
    rw [max_eq_left (sub_nonneg.2 h)]
    nlinarith [hθ s, hr0 s b hb, mul_nonneg (sub_nonneg.2 (hθ s)) (sub_nonneg.2 h)]
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    show C.prob s * -(∑ b ∈ G, r s b - θ s * gainOf C G l l' s) = _
    ring

theorem rejected_of_levy {l'' : C.Law} {θ : C.State → ℝ} {r : C.State → W.Being → ℝ} (hl'' : l'' ∈ C.feasible)
    (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l'' s b)
    (hin : ∀ s, ∀ b ∈ G, C.welfare l' s b + (r s b - θ s * max (C.welfare l' s b - C.welfare l s b) 0) ≤ C.welfare l'' s b)
    (hθ : ∀ s, θ s ≤ 1) (hr0 : ∀ s, ∀ b ∈ G, 0 ≤ r s b)
    (hr : ∀ s, ∀ b ∈ G, C.welfare l' s b < C.welfare l s b → C.welfare l s b - C.welfare l' s b ≤ r s b)
    {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G) (hs₀ : θ s₀ < 1) (hg : C.welfare l s₀ b₀ < C.welfare l' s₀ b₀) :
    ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l := by
  have hle : ∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l'' s b := fun s b hb => by
    refine le_trans ?_ (hin s b hb)
    rcases lt_or_ge (C.welfare l' s b) (C.welfare l s b) with h | h
    · rw [max_eq_right (sub_nonpos.2 h.le)]; linarith [hr s b hb h]
    · rw [max_eq_left (sub_nonneg.2 h)]; nlinarith [hr0 s b hb, mul_nonneg (sub_nonneg.2 (hθ s)) (sub_nonneg.2 h)]
  refine not_justified_of_levels hl'' (fun b => Or.inl fun s => ?_) ⟨b₀, ?_⟩
  · by_cases hb : b ∈ G
    exacts [hle s b hb, hout s b hb]
  · refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hle s b₀ hb₀) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left (lt_of_lt_of_le ?_ (hin s₀ b₀ hb₀)) (C.prob_pos s₀)⟩
    rw [max_eq_left (sub_nonneg.2 hg.le)]
    nlinarith [hr0 s₀ b₀ hb₀, mul_pos (sub_pos.2 hs₀) (sub_pos.2 hg)]

theorem rate_enough {lam : ℝ} {s : C.State} (hpos : 0 < gainOf C G l l' s) :
    lam * lossOf C G l l' s / gainOf C G l l' s * gainOf C G l l' s = lam * lossOf C G l l' s ∧
      (lam * lossOf C G l l' s / gainOf C G l l' s < 1 ↔ lam * lossOf C G l l' s < gainOf C G l l' s) :=
  ⟨div_mul_cancel₀ _ hpos.ne', div_lt_one hpos⟩

open Classical in

theorem paidBack_of_class {l'' : C.Law} {P R : Finset W.Being} {f r : C.State → ℝ} (hPG : P ⊆ G) (hRG : R ⊆ G) (hPR : Disjoint P R)
    (hl'' : l'' ∈ C.feasible) (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l'' s b)
    (hin : ∀ s, ∀ b ∈ G, C.welfare l' s b + ((if b ∈ R then r s else 0) - if b ∈ P then f s else 0) ≤ C.welfare l'' s b)
    (hf : ∀ s, ∀ b ∈ P, f s ≤ C.welfare l' s b - C.welfare l s b) (hf0 : ∀ s, 0 ≤ f s) (hr0 : ∀ s, 0 ≤ r s)
    (hr : ∀ s, ∀ b ∈ R, C.welfare l s b - C.welfare l' s b ≤ r s) (hno : ∀ s, ∀ b ∈ G, b ∉ R → C.welfare l s b ≤ C.welfare l' s b) :
    PaidBack C G (fun s => P.card * f s - R.card * r s) l l' := by
  have hd : ∀ b ∈ P, b ∉ R := fun b hb hb' => Finset.disjoint_left.1 hPR hb hb'
  refine ⟨l'', hl'', fun s b => (if b ∈ R then r s else 0) - if b ∈ P then f s else 0, hout, hin, fun b hb => Or.inl fun s =>
    ⟨fun h => ?_, fun h => ?_⟩, le_of_eq (Finset.sum_congr rfl fun s _ => ?_)⟩
  · have hbR : b ∈ R := by
      by_contra hn; exact absurd (hno s b hb hn) (not_le.2 h)
    show _ ≤ (if b ∈ R then r s else 0) - if b ∈ P then f s else 0
    rw [if_pos hbR, if_neg fun hP => hd b hP hbR, sub_zero]; exact hr s b hbR
  · show -((if b ∈ R then r s else 0) - if b ∈ P then f s else 0) ≤ _
    by_cases hbP : b ∈ P
    · rw [if_pos hbP, if_neg (hd b hbP)]; linarith [hf s b hbP]
    · rw [if_neg hbP]
      split_ifs <;> linarith [hr0 s]
  · have e1 : ∑ b ∈ G, (if b ∈ R then r s else 0) = R.card * r s := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hRG, Finset.sum_const, nsmul_eq_mul]
    have e2 : ∑ b ∈ G, (if b ∈ P then f s else 0) = P.card * f s := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hPG, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, e1, e2]; ring

theorem paidBack_of_repaid {lam : ℝ} (h : Repaid C G lam l l') (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) :
    PaidBack C G (fun s => (lam - 1) * lossOf C G l l' s) l l' := by
  obtain ⟨l'', hl'', ho, hin, hsum⟩ := h
  exact paidBack_iff.2 ⟨l'', hl'', fun s b hb => (hout s b hb).trans (ho s b hb), hin, hsum⟩

theorem paidBack_of_costly {lam : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) (hcover : ∀ s, lam * lossOf C G l l' s ≤ gainOf C G l l' s) :
    PaidBack C G (fun s => (lam - 1) * lossOf C G l l' s) l l' :=
  paidBack_of_repaid ((payback_of_costly hT hlam hl hl' hcover).repaid hlam hcover) hout

theorem paidBack_of_sharesGain (h : SharesGain C G l l') (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) :
    PaidBack C G (fun _ => 0) l l' := by
  obtain ⟨l'', hl'', ho, hin, hsum⟩ := repaid_of_sharesGain h
  exact paidBack_iff.2 ⟨l'', hl'', fun s b hb => (hout s b hb).trans (ho s b hb), hin, by simpa using hsum⟩

theorem lost_lt_of_cover {lam L d : ℝ} (hL : ∀ s, lossOf C G l l' s ≤ L) (hc : max (lam - 1) 0 * L < d) (s : C.State) :
    (lam - 1) * lossOf C G l l' s < d :=
  lt_of_le_of_lt ((mul_le_mul_of_nonneg_right (le_max_left _ _) (lossOf_nonneg s)).trans
    (mul_le_mul_of_nonneg_left (hL s) (le_max_right _ _))) hc

namespace Models

open Worlds.Gen3 (world B3 econS)
open BareTransfers.Models (cTwo gain_two loss_two)

theorem not_provable {w : cTwo.State → ℝ} (hw : ∑ s ∈ cTwo.states, cTwo.prob s * w s < ∑ s ∈ cTwo.states, cTwo.prob s * (3 / 2)) :
    ¬ PaidBack cTwo {0, 1} w false true ∧ cTwo.Justified false ∧ cTwo.Justified true := by
  refine ⟨fun h => (rejected h (mean_le fun s => ?_) hw).1 BareTransfers.Models.not_provable.2.2.2.1,
    BareTransfers.Models.not_provable.2.2.2⟩
  rw [← gainOf_sub_lossOf, gain_two, loss_two]; norm_num

noncomputable def wClass (l : Option Bool) (s : Fin 3) (b : B3) : ℝ :=
  l.elim (![![3 / 2, 9 / 2, 9 / 2] s, ![4, 4, 6] s, 0] b) fun l =>
    if l then ![![5, 8, 8] s, ![1, 1, 3] s, 0] b else ![1, ![2, 4, 4] s, 0] b

noncomputable abbrev cClass : Contract world := econS (Option Bool) Set.univ wClass

theorem by_class : PaidBack cClass {0, 1} (fun _ => 1 / 2) (some false) (some true) ∧
    ¬ cClass.Justified (some false) ∧ ∀ cap, ¬ cClass.JustifiedAPG cap (some false) := by
  classical
  have hP : PaidBack cClass {0, 1} (fun _ => 1 / 2) (some false) (some true) := by
    have h := paidBack_of_class (C := cClass) (G := {0, 1}) (l := some false) (l' := some true) (l'' := none) (P := {0}) (R := {1})
      (f := fun _ => 7 / 2) (r := fun _ => 3) (by decide) (by decide) (by decide) (Set.mem_univ _)
      (fun s b hb => by
        fin_cases b
        · simp at hb
        · simp at hb
        · norm_num [wClass])
      (fun s b hb => by
        change Fin 3 at s
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> fin_cases s <;> norm_num [wClass])
      (fun s b hb => by
        change Fin 3 at s
        rw [Finset.mem_singleton.1 hb]; fin_cases s <;> norm_num [wClass])
      (fun _ => by norm_num) (fun _ => by norm_num)
      (fun s b hb => by
        change Fin 3 at s
        rw [Finset.mem_singleton.1 hb]; fin_cases s <;> norm_num [wClass])
      (fun s b hb hn => by
        change Fin 3 at s
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb hn
        rcases hb with rfl | rfl
        · fin_cases s <;> norm_num [wClass]
        · exact absurd rfl hn)
    have e : (fun s : cClass.State => (({0} : Finset B3).card : ℝ) * (7 / 2) - (({1} : Finset B3).card : ℝ) * 3) = fun _ => 1 / 2 := by
      funext s; norm_num
    rwa [e] at h
  refine ⟨hP, rejected (D := fun _ => 3) hP (mean_le fun s => ?_) (mean_lt (fun _ => by norm_num) ⟨(0 : Fin 3), by norm_num⟩)⟩
  change Fin 3 at s
  unfold total
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  fin_cases s <;> norm_num [wClass]

end Models

end Lex.BareRepay
