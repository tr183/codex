import Lex.DrawRanges
import Lex.ExchangeMoves
import Lex.GeneralTheorems
import Lex.SmallTable

namespace Lex.BareThirdSide

open Contract Finset

variable {W : World} {C : Contract W}

theorem exchange_pairs {l l' : C.Law} {P : Finset (C.State × W.Being)}
    (hx : ∀ i ∈ P, ∀ j ∈ P, C.welfare l' i.1 i.2 < C.welfare l i.1 i.2 → C.welfare l j.1 j.2 < C.welfare l' j.1 j.2 →
      C.welfare l' i.1 i.2 ≤ C.welfare l j.1 j.2 ∧ C.welfare l i.1 i.2 ≤ C.welfare l' j.1 j.2)
    (hm : ∑ i ∈ P, C.prob i.1 * C.chance i.2 * C.welfare l' i.1 i.2 ≤ ∑ i ∈ P, C.prob i.1 * C.chance i.2 * C.welfare l i.1 i.2)
    {φ : ℝ → ℝ} (hφ : Chooser φ) :
    0 ≤ ∑ i ∈ P, C.prob i.1 * C.chance i.2 * (φ (C.welfare l i.1 i.2) - φ (C.welfare l' i.1 i.2)) := by
  have h := ExchangeMoves.exchange_weak (P := P) (w := fun i => C.prob i.1 * C.chance i.2)
    (x := fun i => C.welfare l i.1 i.2) (y := fun i => C.welfare l' i.1 i.2) (fun i _ => (C.weight_pos i.1 i.2).le) hx hm φ hφ
  simp only [mul_sub, sum_sub_distrib]
  linarith

section Minimum

variable {pay claim : C.Law} {N : Finset W.Being} {K : C.State → Finset W.Being} {σ c : C.State → ℝ}

open Classical in

def Forms (C : Contract W) (pay claim : C.Law) (N : Finset W.Being) (K : C.State → Finset W.Being) (σ c : C.State → ℝ) : Prop :=
  (∀ s, ∀ b ∈ N, C.welfare pay s b = C.welfare claim s b + (if b ∈ K s then σ s else 0) - c s) ∧
  (∀ s b, b ∉ N → C.welfare pay s b = C.welfare claim s b) ∧ ∀ s, K s ⊆ N

theorem total_state (h : Forms C pay claim N K σ c) (s : C.State) :
    ∑ b ∈ N, C.chance b * (C.welfare pay s b - C.welfare claim s b) = σ s * ∑ b ∈ K s, C.chance b - c s * ∑ b ∈ N, C.chance b := by
  classical
  rw [mul_sum, mul_sum, ← sum_filter_add_sum_filter_not N (· ∈ K s) fun b => c s * C.chance b, ← sum_filter_add_sum_filter_not N (· ∈ K s),
    filter_mem_eq_inter, inter_eq_right.2 (h.2.2 s), ← sub_sub, ← sum_sub_distrib, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun b hb => by rw [h.1 s b (h.2.2 s hb), ite_eq_left hb]; ring
  · exact sum_congr rfl fun b hb => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hb
      rw [h.1 s b h1, ite_eq_right h2]; ring

theorem pay_state (h : Forms C pay claim N K σ c) (hc : ∀ s, 0 ≤ c s)
    (hlow : ∀ s, ∀ i ∈ K s, ∀ j ∈ N, j ∉ K s → C.welfare pay s i ≤ C.welfare pay s j)
    (hd : ∀ s, c s * ∑ b ∈ N, C.chance b ≤ σ s * ∑ b ∈ K s, C.chance b) {φ : ℝ → ℝ} (hφ : Chooser φ) (s : C.State) :
    0 ≤ ∑ b ∈ N, C.prob s * C.chance b * (φ (C.welfare pay s b) - φ (C.welfare claim s b)) := by
  classical
  have h1 : ∀ i ∈ N, C.welfare claim s i < C.welfare pay s i → i ∈ K s ∧ c s < σ s := fun i hi hlt => by
    by_contra hn
    rw [h.1 s i hi] at hlt
    split_ifs at hlt with hk
    · exact hn ⟨hk, by linarith⟩
    · linarith [hc s]
  have h2 : ∀ j ∈ N, C.welfare pay s j < C.welfare claim s j → c s < σ s → j ∉ K s := fun j hj hlt hlt' hk => by
    rw [h.1 s j hj, ite_eq_left hk] at hlt; linarith
  have key := ExchangeMoves.exchange_weak (P := N) (w := fun b => C.prob s * C.chance b) (x := fun b => C.welfare pay s b)
    (y := fun b => C.welfare claim s b) (fun b _ => (C.weight_pos s b).le) (fun i hi j hj hij hji => by
      obtain ⟨a1, a2⟩ := h1 i hi hij
      have a3 := hlow s i a1 j hj (h2 j hj hji a2)
      exact ⟨hij.le.trans a3, a3.trans hji.le⟩) (by
      have ht := total_state h s
      have := mul_nonneg (C.prob_pos s).le (show 0 ≤ ∑ b ∈ N, C.chance b * (C.welfare pay s b - C.welfare claim s b) by
        rw [ht]; linarith [hd s])
      rw [mul_sum] at this
      rw [← sub_nonneg, ← sum_sub_distrib]
      refine this.trans_eq (sum_congr rfl fun b _ => by ring)) φ hφ
  simp only [mul_sub, sum_sub_distrib]
  linarith

theorem pay_prefers (h : Forms C pay claim N K σ c) (hc : ∀ s, 0 ≤ c s)
    (hlow : ∀ s, ∀ i ∈ K s, ∀ j ∈ N, j ∉ K s → C.welfare pay s i ≤ C.welfare pay s j)
    (hd : ∀ s, c s * ∑ b ∈ N, C.chance b ≤ σ s * ∑ b ∈ K s, C.chance b) : C.Prefers pay claim :=
  (General.prefers_iff_delta N h.2.1).2 fun _ hφ => sum_nonneg fun s _ => pay_state h hc hlow hd hφ s

theorem pay_superior (h : Forms C pay claim N K σ c) (hc : ∀ s, 0 ≤ c s)
    (hlow : ∀ s, ∀ i ∈ K s, ∀ j ∈ N, j ∉ K s → C.welfare pay s i ≤ C.welfare pay s j)
    (hd : ∀ s, c s * ∑ b ∈ N, C.chance b ≤ σ s * ∑ b ∈ K s, C.chance b) (hf : pay ∈ C.feasible)
    (hg : ∃ s, (K s).Nonempty ∧ c s < σ s) : C.Superior pay claim ∧ ¬ C.Justified claim := by
  classical
  have key : C.Superior pay claim := by
    obtain ⟨s₀, ⟨i₀, hi₀⟩, hlt⟩ := hg
    refine (General.superior_iff_delta N h.2.1).2 ⟨(General.prefers_iff_delta N h.2.1).1 (pay_prefers h hc hlow hd),
      fun x => min x (C.welfare pay s₀ i₀), chooser_min _, ?_⟩
    refine sum_pos' (fun s _ => pay_state h hc hlow hd (chooser_min _) s) ⟨s₀, C.mem_states _, ?_⟩
    have hi₁ := h.2.2 s₀ hi₀
    refine sum_pos' (fun b hb => mul_nonneg (C.weight_pos s₀ b).le (sub_nonneg.2 ?_)) ⟨i₀, hi₁, mul_pos (C.weight_pos s₀ i₀) (sub_pos.2 ?_)⟩
    · by_cases hk : b ∈ K s₀
      · exact min_le_min_right _ (by rw [h.1 s₀ b hb, ite_eq_left hk]; linarith)
      · show min _ _ ≤ min _ _
        rw [min_eq_right (hlow s₀ i₀ hi₀ b hb hk)]; exact min_le_right _ _
    · show min _ _ < min _ _
      have e := h.1 s₀ i₀ hi₁
      rw [ite_eq_left hi₀] at e
      rw [min_self, min_eq_left (by linarith)]; linarith
  exact ⟨key, fun hj => hj.2 pay hf key⟩

theorem claim_prefers (h : Forms C pay claim N K σ c) (hc : ∀ s, 0 ≤ c s) (hd : ∀ s, σ s ≤ c s) : C.Prefers claim pay :=
  C.prefers_of_le fun s b => by
    by_cases hb : b ∈ N
    · rw [h.1 s b hb]
      split_ifs <;> linarith [hc s, hd s]
    · exact (h.2.1 s b hb).le

theorem claim_superior (h : Forms C pay claim N K σ c) (hc : ∀ s, 0 ≤ c s) (hd : ∀ s, σ s ≤ c s) (hf : claim ∈ C.feasible)
    (hg : ∃ s, ∃ b ∈ N, C.welfare pay s b < C.welfare claim s b) : C.Superior claim pay ∧ ¬ C.Justified pay := by
  have hp := claim_prefers h hc hd
  have key : C.Superior claim pay := by
    obtain ⟨s₀, b₀, hb₀, hlt⟩ := hg
    refine (General.superior_iff_delta N fun s b hb => (h.2.1 s b hb).symm).2
      ⟨(General.prefers_iff_delta N fun s b hb => (h.2.1 s b hb).symm).1 hp, id, chooser_id, ?_⟩
    have hle : ∀ s, ∀ b ∈ N, C.welfare pay s b ≤ C.welfare claim s b := fun s b hb => by
      rw [h.1 s b hb]; split_ifs <;> linarith [hc s, hd s]
    exact sum_pos' (fun s _ => sum_nonneg fun b hb => mul_nonneg (C.weight_pos s b).le (sub_nonneg.2 (hle s b hb)))
      ⟨s₀, C.mem_states _, sum_pos' (fun b hb => mul_nonneg (C.weight_pos s₀ b).le (sub_nonneg.2 (hle s₀ b hb)))
        ⟨b₀, hb₀, mul_pos (C.weight_pos s₀ b₀) (sub_pos.2 hlt)⟩⟩
  exact ⟨key, fun hj => hj.2 claim hf key⟩

theorem pay_and_claim_split (h : Forms C pay claim N K σ c)
    (hd : ∑ s ∈ C.states, C.prob s * (σ s * ∑ b ∈ K s, C.chance b) < ∑ s ∈ C.states, C.prob s * (c s * ∑ b ∈ N, C.chance b))
    (hs : ∀ s, c s ≤ σ s) {s₀ : C.State} {i₀ : W.Being} (hi₀ : i₀ ∈ K s₀) (hlt : c s₀ < σ s₀)
    (hlow : ∀ s, ∀ j ∈ N, j ∉ K s → C.welfare pay s₀ i₀ ≤ C.welfare pay s j) :
    ¬ C.Superior pay claim ∧ ¬ C.Superior claim pay := by
  classical
  constructor
  · intro hS
    have h1 := (General.prefers_iff_delta N h.2.1).1 hS.1 id chooser_id
    have h2 : Contract.delta C N id pay claim =
        ∑ s ∈ C.states, C.prob s * (σ s * ∑ b ∈ K s, C.chance b) - ∑ s ∈ C.states, C.prob s * (c s * ∑ b ∈ N, C.chance b) := by
      unfold Contract.delta
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [← mul_sub, ← total_state h s, mul_sum]
      exact sum_congr rfl fun b _ => by simp only [id]; ring
    linarith
  · intro hS
    have h1 := (General.prefers_iff_delta N fun s b hb => (h.2.1 s b hb).symm).1 hS.1 _ (chooser_min (C.welfare pay s₀ i₀))
    have hle : ∀ s, ∀ b ∈ N, min (C.welfare claim s b) (C.welfare pay s₀ i₀) ≤ min (C.welfare pay s b) (C.welfare pay s₀ i₀) :=
      fun s b hb => by
        by_cases hk : b ∈ K s
        · exact min_le_min_right _ (by rw [h.1 s b hb, ite_eq_left hk]; linarith [hs s])
        · rw [min_eq_right (hlow s b hb hk)]; exact min_le_right _ _
    refine absurd h1 (not_le.2 (sum_neg' (fun s _ => sum_nonpos fun b hb => mul_nonpos_of_nonneg_of_nonpos (C.weight_pos s b).le
      (sub_nonpos.2 (hle s b hb))) ⟨s₀, C.mem_states _, sum_neg' (fun b hb => mul_nonpos_of_nonneg_of_nonpos (C.weight_pos s₀ b).le
      (sub_nonpos.2 (hle s₀ b hb))) ⟨i₀, h.2.2 s₀ hi₀, mul_neg_of_pos_of_neg (C.weight_pos s₀ i₀) (sub_neg.2 ?_)⟩⟩))
    show min _ _ < min _ _
    have e := h.1 s₀ i₀ (h.2.2 s₀ hi₀)
    rw [ite_eq_left hi₀] at e
    rw [min_self, min_eq_left (by linarith)]; linarith

end Minimum

section Loan

variable {ban loan : C.Law} {b l : W.Being} {O : Finset W.Being} {rep : C.State → Prop} [DecidablePred rep] {y z g u v : ℝ} {x D : W.Being → ℝ}

noncomputable def pr (C : Contract W) (rep : C.State → Prop) [DecidablePred rep] : ℝ := ∑ s ∈ C.states, if rep s then C.prob s else 0

structure Loan (C : Contract W) (ban loan : C.Law) (b l : W.Being) (O : Finset W.Being) (rep : C.State → Prop) [DecidablePred rep]
    (y z g u v : ℝ) (x D : W.Being → ℝ) : Prop where
  apart : b ≠ l
  borrower : b ∉ O
  lender : l ∉ O
  ban_b : ∀ s, C.welfare ban s b = y
  ban_l : ∀ s, C.welfare ban s l = z
  ban_o : ∀ s, ∀ o ∈ O, C.welfare ban s o = x o
  loan_b : ∀ s, C.welfare loan s b = y + if rep s then g else 0
  loan_l : ∀ s, C.welfare loan s l = z + if rep s then u else -v
  loan_o : ∀ s, ∀ o ∈ O, C.welfare loan s o = x o - if rep s then 0 else D o
  rest : ∀ s a, a ≠ b → a ≠ l → a ∉ O → C.welfare ban s a = C.welfare loan s a

theorem Loan.delta_eq [DecidableEq W.Being] (h : Loan C ban loan b l O rep y z g u v x D) (φ : ℝ → ℝ) :
    Contract.delta C (insert l (insert b O)) φ ban loan =
      (∑ i ∈ C.states ×ˢ ({l} : Finset W.Being), C.prob i.1 * C.chance i.2 * (φ (C.welfare ban i.1 i.2) - φ (C.welfare loan i.1 i.2))) +
      ∑ i ∈ C.states ×ˢ insert b O, C.prob i.1 * C.chance i.2 * (φ (C.welfare ban i.1 i.2) - φ (C.welfare loan i.1 i.2)) := by
  rw [sum_product, sum_product, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by
    rw [sum_singleton, sum_insert (by simpa [h.apart.symm] using h.lender)]

theorem Loan.outside [DecidableEq W.Being] (h : Loan C ban loan b l O rep y z g u v x D) (s : C.State) (a : W.Being)
    (ha : a ∉ insert l (insert b O)) : C.welfare ban s a = C.welfare loan s a := by
  simp only [mem_insert, not_or] at ha
  exact h.rest s a ha.2.1 ha.1 ha.2.2

theorem Loan.totals [DecidableEq W.Being] (h : Loan C ban loan b l O rep y z g u v x D) :
    (∑ i ∈ C.states ×ˢ ({l} : Finset W.Being), C.prob i.1 * C.chance i.2 * (C.welfare ban i.1 i.2 - C.welfare loan i.1 i.2) =
      C.chance l * (pr C (fun s => ¬ rep s) * v - pr C rep * u)) ∧
    ∑ i ∈ C.states ×ˢ insert b O, C.prob i.1 * C.chance i.2 * (C.welfare ban i.1 i.2 - C.welfare loan i.1 i.2) =
      pr C (fun s => ¬ rep s) * ∑ o ∈ O, C.chance o * D o - pr C rep * (C.chance b * g) := by
  unfold pr
  constructor
  · rw [sum_product, sum_mul, sum_mul, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_singleton, h.ban_l, h.loan_l]
    by_cases hr : rep s <;> simp [hr] <;> ring
  · rw [sum_product, sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_insert h.borrower, h.ban_b, h.loan_b]
    have e : ∑ o ∈ O, C.prob s * C.chance o * (C.welfare ban s o - C.welfare loan s o) =
        (if ¬ rep s then C.prob s else 0) * ∑ o ∈ O, C.chance o * D o := by
      rw [mul_sum]
      exact sum_congr rfl fun o ho => by rw [h.ban_o s o ho, h.loan_o s o ho]; by_cases hr : rep s <;> simp [hr] <;> ring
    rw [e]
    by_cases hr : rep s <;> simp [hr] <;> ring

theorem Loan.lender_part (h : Loan C ban loan b l O rep y z g u v x D)
    (hl : pr C rep * u ≤ pr C (fun s => ¬ rep s) * v) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    0 ≤ ∑ i ∈ C.states ×ˢ ({l} : Finset W.Being), C.prob i.1 * C.chance i.2 * (φ (C.welfare ban i.1 i.2) - φ (C.welfare loan i.1 i.2)) := by
  classical
  refine exchange_pairs (fun i hi j hj h1 h2 => ?_) ?_ hφ
  · obtain ⟨-, hi⟩ := mem_product.1 hi
    obtain ⟨-, hj⟩ := mem_product.1 hj
    rw [mem_singleton] at hi hj
    rw [hi, h.ban_l, h.loan_l] at h1 ⊢
    rw [hj, h.ban_l, h.loan_l] at h2 ⊢
    exact ⟨h1.le, h2.le⟩
  · have := h.totals.1
    simp only [mul_sub, sum_sub_distrib] at this
    have h3 := mul_nonneg (C.chance_pos l).le (sub_nonneg.2 hl)
    linarith

theorem ban_prefers (h : Loan C ban loan b l O rep y z g u v x D) (hg : 0 ≤ g) (hD : ∀ o ∈ O, 0 ≤ D o)
    (hx : ∀ o ∈ O, x o ≤ y) (hb : pr C rep * (C.chance b * g) ≤ pr C (fun s => ¬ rep s) * ∑ o ∈ O, C.chance o * D o)
    (hl : pr C rep * u ≤ pr C (fun s => ¬ rep s) * v) : C.Prefers ban loan := by
  classical
  refine (General.prefers_iff_delta _ h.outside).2 fun φ hφ => ?_
  rw [h.delta_eq]
  refine add_nonneg (h.lender_part hl hφ) (exchange_pairs (fun i hi j hj h1 h2 => ?_) ?_ hφ)
  · obtain ⟨-, hi⟩ := mem_product.1 hi
    obtain ⟨-, hj⟩ := mem_product.1 hj
    have h3 : i.2 ∈ O := by
      rcases mem_insert.1 hi with e | e
      · rw [e, h.ban_b, h.loan_b] at h1; split_ifs at h1 <;> linarith
      · exact e
    have h4 : j.2 = b := by
      rcases mem_insert.1 hj with e | e
      · exact e
      · rw [h.ban_o _ _ e, h.loan_o _ _ e] at h2
        have := hD _ e
        split_ifs at h2 <;> linarith
    have h5 := hx _ h3
    rw [h.ban_o _ _ h3, h.loan_o _ _ h3] at h1 ⊢
    rw [h4, h.ban_b, h.loan_b] at h2 ⊢
    exact ⟨h1.le.trans h5, h5.trans h2.le⟩
  · have := h.totals.2
    simp only [mul_sub, sum_sub_distrib] at this
    linarith

theorem ban_superior (h : Loan C ban loan b l O rep y z g u v x D) (hg : 0 ≤ g) (hD : ∀ o ∈ O, 0 ≤ D o)
    (hx : ∀ o ∈ O, x o ≤ y) (hb : pr C rep * (C.chance b * g) ≤ pr C (fun s => ¬ rep s) * ∑ o ∈ O, C.chance o * D o)
    (hl : pr C rep * u ≤ pr C (fun s => ¬ rep s) * v) (hf : ban ∈ C.feasible) (hs : ∃ s, ¬ rep s) (ho : ∃ o ∈ O, 0 < D o) :
    C.Superior ban loan ∧ ¬ C.Justified loan := by
  classical
  have key : C.Superior ban loan := by
    refine (General.superior_iff_delta _ h.outside).2 ⟨(General.prefers_iff_delta _ h.outside).1 (ban_prefers h hg hD hx hb hl),
      fun t => min t y, chooser_min y, ?_⟩
    rw [h.delta_eq]
    refine add_pos_of_nonneg_of_pos (h.lender_part hl (chooser_min y)) ?_
    obtain ⟨s₀, hs₀⟩ := hs
    obtain ⟨o₀, ho₀, hD₀⟩ := ho
    refine sum_pos' (fun i hi => mul_nonneg (C.weight_pos i.1 i.2).le (sub_nonneg.2 ?_))
      ⟨(s₀, o₀), mem_product.2 ⟨C.mem_states _, mem_insert_of_mem ho₀⟩, mul_pos (C.weight_pos s₀ o₀) (sub_pos.2 ?_)⟩
    · show min _ _ ≤ min _ _
      rcases mem_insert.1 (mem_product.1 hi).2 with e | e
      · rw [e, h.ban_b, min_self]; exact min_le_right _ _
      · rw [h.ban_o _ _ e, h.loan_o _ _ e]
        have := hD _ e
        exact min_le_min_right _ (by split_ifs <;> linarith)
    · show min _ _ < min _ _
      have := hx _ ho₀
      rw [h.ban_o _ _ ho₀, h.loan_o _ _ ho₀, ite_eq_right hs₀, min_eq_left (by linarith), min_eq_left this]; linarith
  exact ⟨key, fun hj => hj.2 ban hf key⟩

theorem loan_total (h : Loan C ban loan b l O rep y z g u v x D) :
    ((∀ᶠ T in Filter.atTop, C.value T id loan ≤ C.value T id ban) ↔
      pr C rep * (C.chance b * g + C.chance l * u) ≤ pr C (fun s => ¬ rep s) * (∑ o ∈ O, C.chance o * D o + C.chance l * v)) ∧
    (pr C (fun s => ¬ rep s) * (∑ o ∈ O, C.chance o * D o + C.chance l * v) < pr C rep * (C.chance b * g + C.chance l * u) →
      ¬ C.Prefers ban loan) := by
  classical
  have e : Contract.delta C (insert l (insert b O)) id ban loan =
      pr C (fun s => ¬ rep s) * (∑ o ∈ O, C.chance o * D o + C.chance l * v) - pr C rep * (C.chance b * g + C.chance l * u) := by
    have h1 := h.totals
    rw [h.delta_eq]
    simp only [id]
    rw [h1.1, h1.2]; ring
  constructor
  · have hv := C.eventually_value_sub (insert l (insert b O)) h.outside id
    constructor
    · intro hh
      obtain ⟨T, hT, hT'⟩ := (hh.and hv).exists
      linarith
    · intro hh
      filter_upwards [hv] with T hT
      linarith
  · intro hlt hp
    have := (General.prefers_iff_delta _ h.outside).1 hp id chooser_id
    linarith

end Loan

section Finding

variable {find dismiss : C.Law} {w d : W.Being} {seen valid : C.State → Prop} [DecidablePred seen] [DecidablePred valid] {a h m f g : ℝ}

structure Finds (C : Contract W) (find dismiss : C.Law) (w d : W.Being) (seen valid : C.State → Prop) [DecidablePred seen]
    [DecidablePred valid] (a h m f g : ℝ) : Prop where
  apart : w ≠ d
  dismiss_w : ∀ s, seen s → C.welfare dismiss s w = a - if valid s then h else 0
  find_w : ∀ s, seen s → C.welfare find s w = a - if valid s then 0 else m
  dismiss_d : ∀ s, seen s → C.welfare dismiss s d = f
  find_d : ∀ s, seen s → C.welfare find s d = f - if valid s then 0 else g
  rest : ∀ s b, (¬ seen s ∨ (b ≠ w ∧ b ≠ d)) → C.welfare dismiss s b = C.welfare find s b

theorem finding_superior (H : Finds C find dismiss w d seen valid a h m f g) (h0 : 0 ≤ h) (g0 : 0 ≤ g) (m0 : 0 ≤ m) (hfa : f ≤ a)
    (hend : f - g ≤ a - h) (hf : dismiss ∈ C.feasible)
    (hp : pr C (fun s => seen s ∧ valid s) * (C.chance w * h) < pr C (fun s => seen s ∧ ¬ valid s) * (C.chance d * g)) :
    C.Superior dismiss find ∧ ¬ C.Justified find := by
  classical
  have hout : ∀ s b, b ∉ ({w, d} : Finset W.Being) → C.welfare dismiss s b = C.welfare find s b := fun s b hb => by
    simp only [mem_insert, mem_singleton, not_or] at hb
    exact H.rest s b (Or.inr hb)
  set P : Finset (C.State × W.Being) := (C.states ×ˢ ({w, d} : Finset W.Being)).filter
    fun i => seen i.1 ∧ (i.2 = w → valid i.1) with hP
  have hsplit : ∀ φ : ℝ → ℝ, Contract.delta C {w, d} φ dismiss find =
      ∑ i ∈ P, C.prob i.1 * C.chance i.2 * (φ (C.welfare dismiss i.1 i.2) - φ (C.welfare find i.1 i.2)) +
      ∑ i ∈ (C.states ×ˢ ({w, d} : Finset W.Being)).filter (fun i => ¬ (seen i.1 ∧ (i.2 = w → valid i.1))),
        C.prob i.1 * C.chance i.2 * (φ (C.welfare dismiss i.1 i.2) - φ (C.welfare find i.1 i.2)) := fun φ => by
    rw [hP, sum_filter_add_sum_filter_not, sum_product]; rfl
  have hrest : ∀ i ∈ (C.states ×ˢ ({w, d} : Finset W.Being)).filter (fun i => ¬ (seen i.1 ∧ (i.2 = w → valid i.1))),
      C.welfare find i.1 i.2 ≤ C.welfare dismiss i.1 i.2 := fun i hi => by
    obtain ⟨-, h2⟩ := mem_filter.1 hi
    by_cases hs : seen i.1
    · have h3 : i.2 = w ∧ ¬ valid i.1 := by
        by_contra hn
        exact h2 ⟨hs, fun e => by by_contra hv; exact hn ⟨e, hv⟩⟩
      rw [h3.1, H.dismiss_w _ hs, H.find_w _ hs, ite_eq_right h3.2, ite_eq_right h3.2]; linarith
    · exact (H.rest _ _ (Or.inl hs)).ge
  have htot : ∑ i ∈ P, C.prob i.1 * C.chance i.2 * (C.welfare dismiss i.1 i.2 - C.welfare find i.1 i.2) =
      pr C (fun s => seen s ∧ ¬ valid s) * (C.chance d * g) - pr C (fun s => seen s ∧ valid s) * (C.chance w * h) := by
    unfold pr
    rw [hP, sum_filter, sum_product, sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_pair H.apart]
    by_cases hs : seen s
    · rw [H.dismiss_w s hs, H.find_w s hs, H.dismiss_d s hs, H.find_d s hs]
      by_cases hv : valid s <;> simp [hs, hv, H.apart.symm] <;> ring
    · simp [hs]
  have hweak : ∀ φ, Chooser φ →
      0 ≤ ∑ i ∈ P, C.prob i.1 * C.chance i.2 * (φ (C.welfare dismiss i.1 i.2) - φ (C.welfare find i.1 i.2)) := fun φ hφ => by
    refine exchange_pairs (fun i hi j hj h1 h2 => ?_) ?_ hφ
    · obtain ⟨hi1, hi2, hi3⟩ := mem_filter.1 hi
      obtain ⟨hj1, hj2, hj3⟩ := mem_filter.1 hj
      have h4 : i.2 = d := by
        rcases mem_insert.1 (mem_product.1 hi1).2 with e | e
        · rw [e, H.dismiss_w _ hi2, H.find_w _ hi2, ite_eq_left (hi3 e), ite_eq_left (hi3 e)] at h1; linarith
        · exact mem_singleton.1 e
      have h5 : j.2 = w := by
        rcases mem_insert.1 (mem_product.1 hj1).2 with e | e
        · exact e
        · rw [mem_singleton.1 e, H.dismiss_d _ hj2, H.find_d _ hj2] at h2
          split_ifs at h2 <;> linarith
      rw [h4, H.dismiss_d _ hi2, H.find_d _ hi2] at h1 ⊢
      rw [h5, H.dismiss_w _ hj2, H.find_w _ hj2, ite_eq_left (hj3 h5), ite_eq_left (hj3 h5)] at h2 ⊢
      refine ⟨?_, by linarith⟩
      split_ifs at h1 ⊢ <;> linarith
    · simp only [mul_sub, sum_sub_distrib] at htot
      linarith
  have key : C.Superior dismiss find := by
    refine (General.superior_iff_delta _ hout).2 ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · rw [hsplit]
      exact add_nonneg (hweak φ hφ) (sum_nonneg fun i hi => mul_nonneg (C.weight_pos _ _).le (sub_nonneg.2 (hφ.1 (hrest i hi))))
    · rw [hsplit]
      refine add_pos_of_pos_of_nonneg ?_ (sum_nonneg fun i hi => mul_nonneg (C.weight_pos _ _).le (sub_nonneg.2 (hrest i hi)))
      simp only [id]
      rw [htot]; linarith
  exact ⟨key, fun hj => hj.2 dismiss hf key⟩

theorem line_iff {q₁ q₀ A B : ℝ} (h1 : 0 ≤ q₁) (h0 : 0 < q₀) (hA : 0 < A) (hB : 0 < B) :
    q₁ / (q₁ + q₀) < (B / A) / (1 + B / A) ↔ q₁ * A < q₀ * B := by
  have e : (B / A) / (1 + B / A) = B / (A + B) := by field_simp
  rw [e, div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

end Finding

section Draws

open DrawRanges Set

variable {R : (ℝ → ℝ) → ℝ} {s₁ b₁ d₁ s₂ b₂ d₂ s₃ z k : ℝ}

def threeVal (R : (ℝ → ℝ) → ℝ) (s₁ b₁ d₁ s₂ b₂ d₂ s₃ z k : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  R φ + s₁ * φ (b₁ + t * d₁) + s₂ * φ (b₂ - t * d₂) + s₃ * φ (z - t * k)

theorem up_weak (h1 : 0 < s₁) (h2 : 0 < s₂) (h3 : 0 < s₃) {a a' e e' o o' : ℝ} (he : e' ≤ e) (ho : o' ≤ o) (hae : a' ≤ e')
    (hao : a' ≤ o') (hm : s₂ * (e - e') + s₃ * (o - o') ≤ s₁ * (a' - a)) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    s₁ * φ a + s₂ * φ e + s₃ * φ o ≤ s₁ * φ a' + s₂ * φ e' + s₃ * φ o' := by
  have := ExchangeMoves.exchange_weak (P := (Finset.univ : Finset (Fin 3))) (w := ![s₁, s₂, s₃]) (x := ![a', e', o']) (y := ![a, e, o])
    (fun i _ => by fin_cases i <;> simp <;> linarith)
    (fun i _ j _ hi hj => by
      fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> first | linarith | (constructor <;> linarith))
    (by simp [Fin.sum_univ_three]; linarith) φ hφ
  simpa [Fin.sum_univ_three] using this

theorem permitted_iff_up (h1 : 0 < s₁) (h2 : 0 < s₂) (h3 : 0 < s₃) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hk : 0 ≤ k) (hz : b₁ + d₁ ≤ z - k)
    (htot : s₂ * d₂ + s₃ * k < s₁ * d₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (threeVal R s₁ b₁ d₁ s₂ b₂ d₂ s₃ z k) t ↔ clamp01 (cross b₁ d₁ b₂ d₂) ≤ t := by
  have hd : 0 < d₁ + d₂ := by linarith
  have hc : ∀ t : ℝ, t ≤ cross b₁ d₁ b₂ d₂ ↔ b₁ + t * d₁ ≤ b₂ - t * d₂ := fun t => by
    unfold cross; rw [le_div_iff₀ hd]; constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨-, hn⟩
    by_contra hlt
    rw [not_le] at hlt
    set u := clamp01 (cross b₁ d₁ b₂ d₂) with hu
    have hu0 : 0 ≤ u := le_max_left _ _
    have hu1 : u ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have huc : u ≤ cross b₁ d₁ b₂ d₂ := by
      have hpos : 0 < u := ht.1.trans_lt hlt
      have : u ≤ min 1 (cross b₁ d₁ b₂ d₂) := by
        rcases max_choice 0 (min 1 (cross b₁ d₁ b₂ d₂)) with h | h
        · rw [hu, clamp01, h] at hpos; exact absurd hpos (lt_irrefl _)
        · exact h.le
      exact this.trans (min_le_right _ _)
    have hcu := (hc u).1 huc
    refine hn u ⟨hu0, hu1⟩ ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · have := up_weak (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) h1 h2 h3 (a := b₁ + t * d₁) (a' := b₁ + u * d₁) (e := b₂ - t * d₂) (e' := b₂ - u * d₂)
        (o := z - t * k) (o' := z - u * k) (by nlinarith) (by nlinarith) hcu (by nlinarith) (by nlinarith) hφ
      unfold threeVal; linarith
    · unfold threeVal; simp only [id]; nlinarith
  · intro hle
    refine ⟨ht, fun u hu hb => ?_⟩
    rcases lt_trichotomy u t with h | rfl | h
    · have := hb.1 id chooser_id
      unfold threeVal at this; simp only [id] at this; nlinarith
    · obtain ⟨φ, -, hh⟩ := hb.2
      exact lt_irrefl _ hh
    · have hct : cross b₁ d₁ b₂ d₂ ≤ t := by
        by_contra hn
        rw [not_le] at hn
        have : t < min 1 (cross b₁ d₁ b₂ d₂) := lt_min (h.trans_le hu.2) hn
        exact absurd (this.trans_le (le_max_right _ _)) (not_lt.2 hle)
      have hge : b₂ - t * d₂ ≤ b₁ + t * d₁ := by
        unfold cross at hct; rw [div_le_iff₀ hd] at hct; linarith
      have := hb.1 _ (chooser_min (b₂ - t * d₂))
      unfold threeVal at this
      simp only at this
      have ht1 := ht.2
      have hu1 := hu.2
      rw [min_eq_right (a := b₁ + t * d₁) hge, min_eq_right (a := b₁ + u * d₁) (by nlinarith), min_self, min_eq_left (a := b₂ - u * d₂) (by nlinarith),
        min_eq_right (a := z - t * k) (by nlinarith), min_eq_right (a := z - u * k) (by nlinarith)] at this
      linarith [mul_pos h2 (mul_pos (sub_pos.2 h) hd₂)]

theorem permitted_all (h2 : 0 < s₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hk : 0 ≤ k) (hz : b₁ + d₁ ≤ z - k)
    (hlo : s₂ * d₂ < s₁ * d₁) (hhi : s₁ * d₁ < s₂ * d₂ + s₃ * k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (threeVal R s₁ b₁ d₁ s₂ b₂ d₂ s₃ z k) t := by
  refine ⟨ht, fun u hu hb => ?_⟩
  rcases lt_trichotomy u t with h | rfl | h
  · have := hb.1 _ (chooser_min (b₁ + d₁))
    unfold threeVal at this
    simp only at this
    have ht1 := ht.2
    have hu1 := hu.2
    have hu0 := hu.1
    rw [min_eq_left (a := b₁ + t * d₁) (by nlinarith), min_eq_left (a := b₁ + u * d₁) (by nlinarith),
      min_eq_right (a := z - t * k) (by nlinarith), min_eq_right (a := z - u * k) (by nlinarith)] at this
    have h4 : min (b₂ - u * d₂) (b₁ + d₁) - min (b₂ - t * d₂) (b₁ + d₁) ≤ (t - u) * d₂ := by
      have h5 : 0 ≤ (t - u) * d₂ := mul_nonneg (by linarith) hd₂.le
      rcases min_choice (b₂ - t * d₂) (b₁ + d₁) with e | e <;> rw [e]
      · have := min_le_left (b₂ - u * d₂) (b₁ + d₁); linarith
      · have := min_le_right (b₂ - u * d₂) (b₁ + d₁); linarith
    have h6 := mul_le_mul_of_nonneg_left h4 h2.le
    nlinarith
  · obtain ⟨φ, -, hh⟩ := hb.2
    exact lt_irrefl _ hh
  · have := hb.1 id chooser_id
    unfold threeVal at this; simp only [id] at this; nlinarith

theorem permitted_iff_down (h1 : 0 < s₁) (h2 : 0 < s₂) (h3 : 0 < s₃) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hk : 0 ≤ k) (hz : b₁ + d₁ ≤ z - k)
    (htot : s₁ * d₁ < s₂ * d₂) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (threeVal R s₁ b₁ d₁ s₂ b₂ d₂ s₃ z k) t ↔ t ≤ clamp01 (cross b₁ d₁ b₂ d₂) := by
  have hd : 0 < d₁ + d₂ := by linarith
  have h3k : 0 ≤ s₃ * k := mul_nonneg h3.le hk
  constructor
  · rintro ⟨-, hn⟩
    by_contra hlt
    rw [not_le] at hlt
    set u := clamp01 (cross b₁ d₁ b₂ d₂) with hu
    have hu0 : 0 ≤ u := le_max_left _ _
    have hu1 : u ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have huc : cross b₁ d₁ b₂ d₂ ≤ u := by
      by_contra hn'
      rw [not_le] at hn'
      rcases le_total 1 (cross b₁ d₁ b₂ d₂) with h | h
      · have : u = 1 := by rw [hu, clamp01, min_eq_left h, max_eq_right zero_le_one]
        exact absurd hlt (not_lt.2 (this ▸ ht.2))
      · have : cross b₁ d₁ b₂ d₂ ≤ u := by rw [hu, clamp01, min_eq_right h]; exact le_max_right _ _
        exact absurd hn' (not_lt.2 this)
    have hcu : b₂ - u * d₂ ≤ b₁ + u * d₁ := by
      unfold cross at huc; rw [div_le_iff₀ hd] at huc; linarith
    refine hn u ⟨hu0, hu1⟩ ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · have := ExchangeMoves.exchange_weak (P := (Finset.univ : Finset (Fin 2))) (w := ![s₁, s₂]) (x := ![b₁ + u * d₁, b₂ - u * d₂])
        (y := ![b₁ + t * d₁, b₂ - t * d₂]) (fun i _ => by fin_cases i <;> simp <;> linarith)
        (fun i _ j _ hi hj => by
          fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> first | nlinarith | (constructor <;> nlinarith))
        (by simp [Fin.sum_univ_two]; nlinarith) φ hφ
      simp [Fin.sum_univ_two] at this
      have h4 := mul_le_mul_of_nonneg_left (hφ.1 (show z - t * k ≤ z - u * k by nlinarith)) h3.le
      unfold threeVal; linarith
    · unfold threeVal; simp only [id]; nlinarith
  · intro hle
    refine ⟨ht, fun u hu hb => ?_⟩
    rcases lt_trichotomy u t with h | rfl | h
    · have hct : t ≤ cross b₁ d₁ b₂ d₂ := by
        have : t ≤ min 1 (cross b₁ d₁ b₂ d₂) := by
          rcases max_choice 0 (min 1 (cross b₁ d₁ b₂ d₂)) with e | e
          · rw [clamp01, e] at hle; linarith [hu.1]
          · rwa [clamp01, e] at hle
        exact this.trans (min_le_right _ _)
      have hge : b₁ + t * d₁ ≤ b₂ - t * d₂ := by
        unfold cross at hct; rw [le_div_iff₀ hd] at hct; linarith
      have := hb.1 _ (chooser_min (b₁ + t * d₁))
      unfold threeVal at this
      simp only at this
      have ht1 := ht.2
      have hu1 := hu.2
      rw [min_self, min_eq_left (a := b₁ + u * d₁) (by nlinarith), min_eq_right (a := b₂ - t * d₂) hge, min_eq_right (a := b₂ - u * d₂) (by nlinarith),
        min_eq_right (a := z - t * k) (by nlinarith), min_eq_right (a := z - u * k) (by nlinarith)] at this
      linarith [mul_pos h1 (mul_pos (sub_pos.2 h) hd₁)]
    · obtain ⟨φ, -, hh⟩ := hb.2
      exact lt_irrefl _ hh
    · have := hb.1 id chooser_id
      unfold threeVal at this; simp only [id] at this; nlinarith

theorem calendar_from_fifth {r : ℝ} (hr : 2 * r ∈ Icc (0 : ℝ) 1) :
    Permitted (twoVal R 1 70 9 2 74 1) (2 * r) ↔ 1 / 5 ≤ r := by
  rw [twoGroup_permitted_iff one_pos two_pos (by norm_num) one_pos (by norm_num) hr]
  norm_num [clamp01, cross]
  constructor <;> intro h <;> linarith

end Draws

namespace Example

open Lex.Checks.TwoOffices (world)

noncomputable def forms (x : Fin 5 → ℝ) (K : Finset (Fin 5)) (σ c : ℝ) (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  x b + if l = true ∧ b ≠ 4 then (if b ∈ K then σ else 0) - c else 0

theorem forms_are (x : Fin 5 → ℝ) {K : Finset (Fin 5)} (hK : K ⊆ {0, 1, 2, 3}) (σ c : ℝ) :
    Forms (SmallTable.mk (forms x K σ c)) true false ({0, 1, 2, 3} : Finset (Fin 5)) (fun _ => K) (fun _ => σ) (fun _ => c) := by
  classical
  refine ⟨fun s b hb => ?_, fun s b hb => ?_, fun _ => hK⟩
  · show forms x K σ c true s b = forms x K σ c false s b + _ - c
    have hb4 : b ≠ (4 : Fin 5) := by rintro rfl; exact absurd hb (by decide)
    have e1 : forms x K σ c true s b = x b + ((if b ∈ K then σ else 0) - c) := by unfold forms; rw [ite_eq_left ⟨rfl, hb4⟩]
    have e2 : forms x K σ c false s b = x b := by unfold forms; rw [ite_eq_right fun h => absurd h.1 (by decide), add_zero]
    rw [e1, e2, add_sub_assoc]
    congr!
  · show forms x K σ c true s b = forms x K σ c false s b
    have hb4 : b = (4 : Fin 5) := by
      revert hb; fin_cases b <;> simp
    unfold forms
    rw [ite_eq_right (by simp [hb4]), ite_eq_right (by simp)]

theorem numbers_pay : (SmallTable.mk (forms ![1, 4, 4, 4, 9] {0} 2 (1 / 4))).Superior true false := by
  refine (pay_superior (forms_are _ (by decide) _ _) (fun _ => by norm_num) (fun s i hi j hj hn => ?_) (fun s => ?_) (Set.mem_univ _)
    ⟨(0 : Fin 3), ⟨(0 : Fin 5), mem_singleton_self _⟩, by norm_num⟩).1
  · show forms ![1, 4, 4, 4, 9] {0} 2 (1 / 4) true s i ≤ forms ![1, 4, 4, 4, 9] {0} 2 (1 / 4) true s j
    rw [show i = (0 : Fin 5) from mem_singleton.1 hi]
    revert hj hn
    fin_cases j <;> simp [forms] <;> norm_num
  · show (1 / 4 : ℝ) * ∑ _b ∈ ({0, 1, 2, 3} : Finset (Fin 5)), (1 : ℝ) ≤ 2 * ∑ _b ∈ ({0} : Finset (Fin 5)), (1 : ℝ)
    norm_num

theorem numbers_claim : (SmallTable.mk (forms ![1, 4, 4, 4, 9] {0} 2 3)).Superior false true ∧
    ¬ (SmallTable.mk (forms ![1, 4, 4, 4, 9] {0} 2 1)).Superior true false ∧
    ¬ (SmallTable.mk (forms ![1, 4, 4, 4, 9] {0} 2 1)).Superior false true := by
  refine ⟨(claim_superior (forms_are _ (by decide) _ _) (fun _ => by norm_num) (fun _ => by norm_num) (Set.mem_univ _)
    ⟨(0 : Fin 3), (1 : Fin 5), by decide, ?_⟩).1, pay_and_claim_split (forms_are _ (by decide) _ _) ?_ (fun _ => by norm_num)
    (s₀ := (0 : Fin 3)) (i₀ := (0 : Fin 5)) (mem_singleton_self _) (by norm_num) (fun s j hj hn => ?_)⟩
  · show forms ![1, 4, 4, 4, 9] {0} 2 3 true 0 1 < forms ![1, 4, 4, 4, 9] {0} 2 3 false 0 1
    simp [forms]
  · show ∑ _s : Fin 3, (1 : ℝ) * (2 * ∑ _b ∈ ({0} : Finset (Fin 5)), (1 : ℝ)) <
      ∑ _s : Fin 3, (1 : ℝ) * (1 * ∑ _b ∈ ({0, 1, 2, 3} : Finset (Fin 5)), (1 : ℝ))
    norm_num
  · show forms ![1, 4, 4, 4, 9] {0} 2 1 true 0 0 ≤ forms ![1, 4, 4, 4, 9] {0} 2 1 true s j
    revert hj hn
    fin_cases j <;> simp [forms] <;> norm_num

theorem numbers_needed : (31 / 16 : ℝ) * 4 ≤ 4 * 2 ∧
    ¬ (SmallTable.mk (forms ![3 / 4, 3 / 2, 7 / 4, 3, 9] {0, 1} 4 (31 / 16))).Prefers true false := by
  refine ⟨by norm_num, fun h => ?_⟩
  obtain ⟨T, hT⟩ := Filter.Eventually.exists h
  replace hT := hT _ (chooser_min (3 / 4))
  rw [SmallTable.value_eq, SmallTable.value_eq] at hT
  simp only [Fin.sum_univ_three, Fin.sum_univ_five] at hT
  norm_num [forms, min_def] at hT

noncomputable def loans (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 4 then 9 else if b = 1 then 10 + (if l then 0 else if s = 0 then 2 else -1)
    else if b = 0 then 5 + (if l then 0 else if s = 0 then 10 else 0) else 5 - (if l then 0 else if s = 0 then 0 else 3)

theorem numbers_loan : (SmallTable.mk loans).Superior true false := by
  classical
  have h : Loan (SmallTable.mk loans) true false (0 : Fin 5) (1 : Fin 5) ({2, 3} : Finset (Fin 5)) (fun s : Fin 3 => s = 0) 5 10 10 2 1
      (fun _ => 5) (fun _ => 3) := by
    refine ⟨by decide, by decide, by decide, fun s => ?_, fun s => ?_, fun s o ho => ?_, fun s => ?_, fun s => ?_, fun s o ho => ?_, fun s a h1 h2 h3 => ?_⟩
    · show loans true s 0 = 5; simp [loans]
    · show loans true s 1 = 10; simp [loans]
    · show loans true s o = 5; revert ho; fin_cases o <;> simp [loans]
    · show loans false s 0 = _; simp [loans]
    · show loans false s 1 = _; simp [loans]
    · show loans false s o = _; revert ho; fin_cases o <;> simp [loans]
    · show loans true s a = loans false s a
      revert h1 h2 h3; fin_cases a <;> simp [loans]
  have q1 : pr (SmallTable.mk loans) (fun s : Fin 3 => s = 0) = 1 := by
    show ∑ s : Fin 3, (if s = 0 then (1 : ℝ) else 0) = 1
    simp
  have q0 : pr (SmallTable.mk loans) (fun s : Fin 3 => ¬ s = 0) = 2 := by
    show ∑ s : Fin 3, (if ¬ s = 0 then (1 : ℝ) else 0) = 2
    simp [Fin.sum_univ_three]; norm_num
  refine (ban_superior h (by norm_num) (fun _ _ => by norm_num) (fun _ _ => le_rfl) ?_ ?_ (Set.mem_univ _)
    ⟨(1 : Fin 3), by decide⟩ ⟨(2 : Fin 5), by decide, by norm_num⟩).1
  · rw [q1, q0]
    show (1 : ℝ) * (1 * 10) ≤ 2 * ∑ _o ∈ ({2, 3} : Finset (Fin 5)), (1 : ℝ) * 3
    norm_num
  · rw [q1, q0]; norm_num

noncomputable def findings (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  5 - if b = 0 then (if l then (if s = 0 then 1 else 0) else if s = 0 then 0 else 3) else if b = 1 then (if l ∨ s = 0 then 0 else 1) else 0

theorem numbers_finding : (SmallTable.mk findings).Superior true false := by
  classical
  have h : Finds (SmallTable.mk findings) false true (0 : Fin 5) (1 : Fin 5) (fun _ : Fin 3 => True) (fun s : Fin 3 => s = 0) 5 1 3 5 1 := by
    refine ⟨by decide, fun s _ => ?_, fun s _ => ?_, fun s _ => ?_, fun s _ => ?_, fun s b hb => ?_⟩
    · show findings true s 0 = _; simp [findings]
    · show findings false s 0 = _; simp [findings]
    · show findings true s 1 = _; simp [findings]
    · show findings false s 1 = _; simp [findings]
    · show findings true s b = findings false s b
      rcases hb with hb | ⟨h1, h2⟩
      · exact absurd trivial hb
      · simp only [findings, ite_eq_right h1, ite_eq_right h2]
  refine (finding_superior h (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl (Set.mem_univ _) ?_).1
  have q1 : pr (SmallTable.mk findings) (fun s : Fin 3 => True ∧ s = 0) = 1 := by
    show ∑ s : Fin 3, (if True ∧ s = 0 then (1 : ℝ) else 0) = 1
    simp
  have q0 : pr (SmallTable.mk findings) (fun s : Fin 3 => True ∧ ¬ s = 0) = 2 := by
    show ∑ s : Fin 3, (if True ∧ ¬ s = 0 then (1 : ℝ) else 0) = 2
    simp [Fin.sum_univ_three]; norm_num
  rw [q1, q0]
  show (1 : ℝ) * (1 * 1) < 2 * (1 * 1)
  norm_num

theorem numbers_draws {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (DrawRanges.Permitted (threeVal (fun _ => 0) 1 8 6 1 9 2 1 20 1) t ↔ 1 / 8 ≤ t) ∧
      DrawRanges.Permitted (threeVal (fun _ => 0) 1 8 6 1 9 2 1 20 5) t := by
  refine ⟨?_, permitted_all one_pos (by norm_num) two_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht⟩
  rw [permitted_iff_up one_pos one_pos one_pos (by norm_num) two_pos (by norm_num) (by norm_num) (by norm_num) ht]
  norm_num [DrawRanges.clamp01, DrawRanges.cross]

end Example

end Lex.BareThirdSide
