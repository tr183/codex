import Lex.BurdensFunds
import Lex.SmallTable

namespace Lex.BareErringCheck

open Finset Contract

variable {W : World} {C : Contract W} {check free : C.Law} {T Q : Finset W.Being} {harmed : W.Being → C.State → Prop}
  {c : C.State → W.Being → ℝ} {w H : ℝ}

structure Checked (C : Contract W) (check free : C.Law) (T Q : Finset W.Being) (harmed : W.Being → C.State → Prop)
    (c : C.State → W.Being → ℝ) (w H : ℝ) : Prop where
  apart : Disjoint T Q
  struck : ∀ x ∈ T, ∀ s, harmed x s → C.welfare free s x = w - H
  sound : ∀ x ∈ T, ∀ s, ¬ harmed x s → C.welfare free s x = w
  ward : ∀ x ∈ T, ∀ s, C.welfare check s x = w - c s x
  payer : ∀ y ∈ Q, ∀ s, C.welfare check s y = C.welfare free s y - c s y
  above : ∀ y ∈ Q, ∀ s, 0 < c s y → w ≤ C.welfare free s y
  loss : ∀ s x, 0 ≤ c s x
  others : ∀ s x, x ∉ T → x ∉ Q → C.welfare check s x = C.welfare free s x

noncomputable def abuse (C : Contract W) (T : Finset W.Being) (harmed : W.Being → C.State → Prop) : ℝ :=
  open Classical in ∑ s ∈ C.states, ∑ x ∈ T, C.prob s * C.chance x * if harmed x s then 1 else 0

noncomputable def lost (C : Contract W) (G : Finset W.Being) (c : C.State → W.Being → ℝ) : ℝ :=
  ∑ s ∈ C.states, ∑ x ∈ G, C.prob s * C.chance x * c s x

noncomputable def slack (φ : ℝ → ℝ) (w H b c : ℝ) : ℝ := (φ w - φ (w - H)) * c - H * (φ b - φ (b - c))

theorem slack_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) {b k : ℝ} (hH : 0 < H) (hk : 0 ≤ k) (hb : 0 < k → w ≤ b)
    (he : 0 < k → w - H ≤ b - k) : 0 ≤ slack φ w H b k := by
  unfold slack
  rcases hk.eq_or_lt with e | q
  · rw [← e]; simp
  · have := Chooser.secant_le hφ (x₁ := w - H) (y₁ := w) (x₂ := b - k) (y₂ := b) (by linarith) (by linarith) (he q) (hb q)
    rw [sub_sub_cancel, sub_sub_cancel] at this
    linarith

theorem capped {k : ℝ} : Chooser fun y => min y k :=
  ⟨fun _ _ h => min_le_min_right _ h, (concaveOn_id convex_univ).inf (concaveOn_const _ convex_univ)⟩

theorem slack_pos {b k : ℝ} (hH : 0 < H) (hk : 0 < k) (hb : w ≤ b) (he : w - H ≤ b - k) (hne : ¬ (b = w ∧ k = H)) :
    ∃ φ, Chooser φ ∧ 0 < slack φ w H b k := by
  rcases hb.eq_or_lt with e | q
  · subst e
    have hkH : k < H := lt_of_le_of_ne (by linarith) fun r => hne ⟨rfl, r⟩
    refine ⟨_, capped (k := w - k), ?_⟩
    have e1 : min w (w - k) = w - k := min_eq_right (by linarith)
    have e2 : min (w - H) (w - k) = w - H := min_eq_left (by linarith)
    have e3 : slack (fun y => min y (w - k)) w H w k = (H - k) * k := by
      unfold slack; beta_reduce; rw [e1, e2, min_self]; ring
    rw [e3]; exact mul_pos (by linarith) hk
  · refine ⟨_, capped (k := w), ?_⟩
    have e2 : min (w - H) w = w - H := min_eq_left (by linarith)
    have e3 : slack (fun y => min y w) w H b k = H * (min (b - k) w - (w - k)) := by
      unfold slack; beta_reduce; rw [e2, min_self, min_eq_right hb]; ring
    rw [e3]; exact mul_pos hH (sub_pos.2 (lt_min (by linarith) (by linarith)))

theorem Checked.outside (h : Checked C check free T Q harmed c w H) (s : C.State) (x : W.Being)
    (hx : x ∉ T.disjUnion Q h.apart) : C.welfare check s x = C.welfare free s x := by
  rw [mem_disjUnion, not_or] at hx; exact h.others s x hx.1 hx.2

noncomputable def base (C : Contract W) (free : C.Law) (T : Finset W.Being) (w : ℝ) (s : C.State) (x : W.Being) : ℝ :=
  open Classical in if x ∈ T then w else C.welfare free s x

theorem Checked.delta_eq (h : Checked C check free T Q harmed c w H) (φ : ℝ → ℝ) :
    H * delta C (T.disjUnion Q h.apart) φ check free =
      (φ w - φ (w - H)) * (abuse C T harmed * H - (lost C T c + lost C Q c)) +
        ∑ s ∈ C.states, ∑ x ∈ T.disjUnion Q h.apart, C.prob s * C.chance x * slack φ w H (base C free T w s x) (c s x) := by
  classical
  unfold delta abuse lost
  have e : ∀ (A B : C.State → ℝ) (D : C.State → ℝ), (φ w - φ (w - H)) * ((∑ s ∈ C.states, A s) * H -
      ((∑ s ∈ C.states, B s) + ∑ s ∈ C.states, D s)) = ∑ s ∈ C.states, (φ w - φ (w - H)) * (A s * H - (B s + D s)) := by
    intro A B D
    rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_mul]
  rw [e, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_disjUnion, sum_disjUnion, mul_add]
  have e1 : H * ∑ x ∈ T, C.prob s * C.chance x * (φ (C.welfare check s x) - φ (C.welfare free s x)) =
      (φ w - φ (w - H)) * ((∑ x ∈ T, C.prob s * C.chance x * if harmed x s then 1 else 0) * H - ∑ x ∈ T, C.prob s * C.chance x * c s x) +
        ∑ x ∈ T, C.prob s * C.chance x * slack φ w H (base C free T w s x) (c s x) := by
    rw [sum_mul, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [h.ward x hx s, base, ite_eq_left hx]
    unfold slack
    by_cases q : harmed x s
    · rw [h.struck x hx s q, ite_eq_left q]; ring
    · rw [h.sound x hx s q, ite_eq_right q]; ring
  have e2 : H * ∑ x ∈ Q, C.prob s * C.chance x * (φ (C.welfare check s x) - φ (C.welfare free s x)) =
      (φ w - φ (w - H)) * (0 - ∑ x ∈ Q, C.prob s * C.chance x * c s x) +
        ∑ x ∈ Q, C.prob s * C.chance x * slack φ w H (base C free T w s x) (c s x) := by
    rw [zero_sub, ← sum_neg_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [h.payer x hx s, base, ite_eq_right (disjoint_right.1 h.apart hx)]
    unfold slack; ring
  rw [e1, e2]; ring

def Within (C : Contract W) (free : C.Law) (T Q : Finset W.Being) (harmed : W.Being → C.State → Prop) (c : C.State → W.Being → ℝ)
    (w H : ℝ) : Prop :=
  (∀ x ∈ T, ∀ s, c s x ≤ H) ∧ (∀ y ∈ Q, ∀ s, 0 < c s y → w - H ≤ C.welfare free s y - c s y) ∧
    lost C T c + lost C Q c ≤ abuse C T harmed * H

def Same (C : Contract W) (free : C.Law) (T Q : Finset W.Being) (harmed : W.Being → C.State → Prop) (c : C.State → W.Being → ℝ)
    (w H : ℝ) : Prop :=
  (∀ x ∈ T, ∀ s, 0 < c s x → c s x = H) ∧ (∀ y ∈ Q, ∀ s, 0 < c s y → C.welfare free s y = w ∧ c s y = H) ∧
    lost C T c + lost C Q c = abuse C T harmed * H

theorem Checked.slacks (h : Checked C check free T Q harmed c w H) (hH : 0 < H)
    (h1 : ∀ x ∈ T, ∀ s, c s x ≤ H) (h2 : ∀ y ∈ Q, ∀ s, 0 < c s y → w - H ≤ C.welfare free s y - c s y)
    {φ : ℝ → ℝ} (hφ : Chooser φ) (s : C.State) (x : W.Being) (hx : x ∈ T.disjUnion Q h.apart) :
    0 ≤ C.prob s * C.chance x * slack φ w H (base C free T w s x) (c s x) := by
  classical
  refine mul_nonneg (mul_pos (C.prob_pos s) (C.chance_pos x)).le ?_
  rcases mem_disjUnion.1 hx with q | q
  · rw [base, ite_eq_left q]
    exact slack_nonneg hφ hH (h.loss s x) (fun _ => le_rfl) fun _ => by linarith [h1 x q s]
  · rw [base, ite_eq_right (disjoint_right.1 h.apart q)]
    exact slack_nonneg hφ hH (h.loss s x) (h.above x q s) (h2 x q s)

theorem Checked.prefers_iff (h : Checked C check free T Q harmed c w H) (hH : 0 < H) :
    C.Prefers check free ↔ Within C free T Q harmed c w H := by
  classical
  rw [BurdensFunds.prefers_iff_delta _ h.outside]
  constructor
  · intro k
    have hcap := k _ (capped (k := w - H))
    have hterm : ∀ s ∈ C.states, ∀ x ∈ T.disjUnion Q h.apart,
        C.prob s * C.chance x * (min (C.welfare check s x) (w - H) - min (C.welfare free s x) (w - H)) ≤ 0 := by
      intro s _ x hx
      refine mul_nonpos_of_nonneg_of_nonpos (mul_pos (C.prob_pos s) (C.chance_pos x)).le ?_
      rcases mem_disjUnion.1 hx with q | q
      · have : w - H ≤ C.welfare free s x := by
          by_cases r : harmed x s
          · rw [h.struck x q s r]
          · rw [h.sound x q s r]; linarith
        rw [min_eq_right this]; linarith [min_le_right (C.welfare check s x) (w - H)]
      · rw [h.payer x q s]
        linarith [min_le_min_right (w - H) (sub_le_self (C.welfare free s x) (h.loss s x))]
    have hsum : ∀ s ∈ C.states, ∑ x ∈ T.disjUnion Q h.apart,
        C.prob s * C.chance x * (min (C.welfare check s x) (w - H) - min (C.welfare free s x) (w - H)) ≤ 0 :=
      fun s hs => sum_nonpos (hterm s hs)
    have hz : ∀ s ∈ C.states, ∀ x ∈ T.disjUnion Q h.apart,
        C.prob s * C.chance x * (min (C.welfare check s x) (w - H) - min (C.welfare free s x) (w - H)) = 0 := by
      intro s hs
      exact (sum_eq_zero_iff_of_nonpos (hterm s hs)).1
        ((sum_eq_zero_iff_of_nonpos hsum).1 (le_antisymm (sum_nonpos hsum) hcap) s hs)
    have hz' : ∀ s, ∀ x ∈ T.disjUnion Q h.apart, min (C.welfare check s x) (w - H) = min (C.welfare free s x) (w - H) := by
      intro s x hx
      have := (mul_eq_zero.1 (hz s (C.mem_states s) x hx)).resolve_left (mul_pos (C.prob_pos s) (C.chance_pos x)).ne'
      linarith
    have a1 : ∀ x ∈ T, ∀ s, c s x ≤ H := by
      intro x hx s
      have q := hz' s x (mem_disjUnion.2 (Or.inl hx))
      have : w - H ≤ C.welfare free s x := by
        by_cases r : harmed x s
        · rw [h.struck x hx s r]
        · rw [h.sound x hx s r]; linarith
      rw [min_eq_right this, h.ward x hx s] at q
      linarith [min_le_left (w - c s x) (w - H)]
    have a2 : ∀ y ∈ Q, ∀ s, 0 < c s y → w - H ≤ C.welfare free s y - c s y := by
      intro y hy s hs
      have q := hz' s y (mem_disjUnion.2 (Or.inr hy))
      rw [h.payer y hy s, min_eq_right (by linarith [h.above y hy s hs] : w - H ≤ C.welfare free s y)] at q
      linarith [min_le_left (C.welfare free s y - c s y) (w - H)]
    refine ⟨a1, a2, ?_⟩
    have hid := k id chooser_id
    have e := h.delta_eq id
    have e0 : ∀ b k : ℝ, slack id w H b k = 0 := fun b k => by simp only [slack, id]; ring
    simp only [e0, mul_zero, sum_const_zero, add_zero, id, sub_sub_cancel] at e
    have : 0 ≤ H * (abuse C T harmed * H - (lost C T c + lost C Q c)) := e ▸ mul_nonneg hH.le hid
    linarith [nonneg_of_mul_nonneg_right this hH]
  · rintro ⟨h1, h2, h3⟩ φ hφ
    refine nonneg_of_mul_nonneg_right (?_ : 0 ≤ H * _) hH
    rw [h.delta_eq φ]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 (hφ.1 (by linarith))) (sub_nonneg.2 h3))
      (sum_nonneg fun s _ => sum_nonneg fun x hx => h.slacks hH h1 h2 hφ s x hx)

theorem Checked.superior_iff (h : Checked C check free T Q harmed c w H) (hH : 0 < H) :
    C.Superior check free ↔ Within C free T Q harmed c w H ∧ ¬ Same C free T Q harmed c w H := by
  classical
  rw [BurdensFunds.superior_iff_delta _ h.outside, ← BurdensFunds.prefers_iff_delta _ h.outside, h.prefers_iff hH]
  refine and_congr_right fun hw => ?_
  obtain ⟨h1, h2, h3⟩ := hw
  constructor
  · rintro ⟨φ, -, k⟩ ⟨s1, s2, s3⟩
    have e := h.delta_eq φ
    rw [s3, sub_self, mul_zero, zero_add] at e
    have z : ∑ s ∈ C.states, ∑ x ∈ T.disjUnion Q h.apart,
        C.prob s * C.chance x * slack φ w H (base C free T w s x) (c s x) = 0 := by
      refine sum_eq_zero fun s _ => sum_eq_zero fun x hx => ?_
      rcases (h.loss s x).eq_or_lt with q | q
      · rw [← q]; simp [slack]
      · rcases mem_disjUnion.1 hx with r | r
        · rw [base, ite_eq_left r, s1 x r s q]; unfold slack; ring
        · rw [base, ite_eq_right (disjoint_right.1 h.apart r), (s2 x r s q).1, (s2 x r s q).2]; unfold slack; ring
    rw [z] at e
    linarith [mul_pos hH k]
  · intro hs
    by_cases e3 : lost C T c + lost C Q c = abuse C T harmed * H
    · by_cases hall : ∀ s, ∀ x ∈ T.disjUnion Q h.apart, 0 < c s x → base C free T w s x = w ∧ c s x = H
      · refine absurd ⟨fun x hx s q => (hall s x (mem_disjUnion.2 (Or.inl hx)) q).2, fun y hy s q => ?_, e3⟩ hs
        have := hall s y (mem_disjUnion.2 (Or.inr hy)) q
        rwa [base, ite_eq_right (disjoint_right.1 h.apart hy)] at this
      · push Not at hall
        obtain ⟨s, x, hx, q, hne⟩ := hall
        have hb : w ≤ base C free T w s x ∧ w - H ≤ base C free T w s x - c s x := by
          rcases mem_disjUnion.1 hx with r | r
          · rw [base, ite_eq_left r]; exact ⟨le_rfl, by linarith [h1 x r s]⟩
          · rw [base, ite_eq_right (disjoint_right.1 h.apart r)]; exact ⟨h.above x r s q, h2 x r s q⟩
        obtain ⟨φ, hφ, hp⟩ := slack_pos hH q hb.1 hb.2 fun r => hne r.1 r.2
        refine ⟨φ, hφ, ?_⟩
        have e := h.delta_eq φ
        rw [e3, sub_self, mul_zero, zero_add] at e
        have : 0 < H * delta C (T.disjUnion Q h.apart) φ check free := e ▸ sum_pos'
          (fun s _ => sum_nonneg fun x hx => h.slacks hH h1 h2 hφ s x hx)
          ⟨s, C.mem_states s, sum_pos' (fun x hx => h.slacks hH h1 h2 hφ s x hx)
            ⟨x, hx, mul_pos (mul_pos (C.prob_pos s) (C.chance_pos x)) hp⟩⟩
        exact (mul_pos_iff_of_pos_left hH).1 this
    · refine ⟨id, chooser_id, ?_⟩
      have e := h.delta_eq id
      have e0 : ∀ b k : ℝ, slack id w H b k = 0 := fun b k => by simp only [slack, id]; ring
      simp only [e0, mul_zero, sum_const_zero, add_zero, id, sub_sub_cancel] at e
      have : 0 < H * (abuse C T harmed * H - (lost C T c + lost C Q c)) := mul_pos hH (by
        have := lt_of_le_of_ne h3 e3; linarith)
      rw [← e] at this
      exact (mul_pos_iff_of_pos_left hH).1 this

noncomputable def table (b k : ℝ) (l : Bool) (s : Fin 3) (y : Fin 5) : ℝ :=
  if y = 2 then (if l then (if s.val = 1 then 5 / 2 else 3) else if s.val = 0 then 0 else 3)
  else if y = 3 then (if l then b - k else b) else 4

noncomputable def loses (k : ℝ) (s : Fin 3) (y : Fin 5) : ℝ :=
  if y = 2 then (if s.val = 1 then 1 / 2 else 0) else if y = 3 then k else 0

theorem table_checked {b k : ℝ} (hk : 0 ≤ k) (hb : 3 ≤ b) : Checked (SmallTable.mk (table b k)) true false
    ({(2 : Fin 5)} : Finset (Fin 5)) ({(3 : Fin 5)} : Finset (Fin 5)) (fun _ (s : Fin 3) => s.val = 0) (loses k) 3 3 := by
  have q : ¬ ((3 : Fin 5) = (2 : Fin 5)) := by decide
  refine ⟨by decide, fun x hx s hs => ?_, fun x hx s hs => ?_, fun x hx s => ?_, fun y hy s => ?_, fun y hy s _ => ?_,
    fun s y => ?_, fun s y h2 h3 => ?_⟩
  · rw [mem_singleton.1 hx]; show table b k false s 2 = _
    simp [table, hs]
  · rw [mem_singleton.1 hx]; show table b k false s 2 = _
    simp [table, hs]
  · rw [mem_singleton.1 hx]; show table b k true s 2 = 3 - loses k s 2
    by_cases r : s.val = 1 <;> simp [table, loses, r]; norm_num
  · rw [mem_singleton.1 hy]; show table b k true s 3 = table b k false s 3 - loses k s 3
    simp [table, loses, q]
  · rw [mem_singleton.1 hy]; show 3 ≤ table b k false s 3
    simpa [table, q] using hb
  · unfold loses; split_ifs <;> first | exact hk | norm_num
  · rw [mem_singleton] at h2 h3
    show table b k true s y = table b k false s y
    simp [table, h2, h3]

theorem erring_example : (SmallTable.mk (table 5 (1 / 2))).Superior true false := by
  have q : ¬ ((3 : Fin 5) = (2 : Fin 5)) := by decide
  have h := table_checked (b := 5) (k := 1 / 2) (by norm_num) (by norm_num)
  have a1 : lost (SmallTable.mk (table 5 (1 / 2))) ({(2 : Fin 5)} : Finset (Fin 5)) (loses (1 / 2)) = 1 / 2 := by
    show ∑ s : Fin 3, ∑ x ∈ ({(2 : Fin 5)} : Finset (Fin 5)), (1 : ℝ) * 1 * loses (1 / 2) s x = _
    simp [Fin.sum_univ_three, loses]
  have a2 : lost (SmallTable.mk (table 5 (1 / 2))) ({(3 : Fin 5)} : Finset (Fin 5)) (loses (1 / 2)) = 3 / 2 := by
    show ∑ s : Fin 3, ∑ x ∈ ({(3 : Fin 5)} : Finset (Fin 5)), (1 : ℝ) * 1 * loses (1 / 2) s x = _
    simp [loses, q]; norm_num
  have a3 : abuse (SmallTable.mk (table 5 (1 / 2))) ({(2 : Fin 5)} : Finset (Fin 5)) (fun _ (s : Fin 3) => s.val = 0) = 1 := by
    have e : abuse (SmallTable.mk (table 5 (1 / 2))) ({(2 : Fin 5)} : Finset (Fin 5)) (fun _ (s : Fin 3) => s.val = 0) =
        ∑ s : Fin 3, if s.val = 0 then 1 else 0 := by
      unfold abuse
      refine sum_congr rfl fun s _ => ?_
      rw [sum_singleton]
      show (1 : ℝ) * 1 * _ = _
      by_cases r : s.val = 0
      · rw [ite_eq_left r, ite_eq_left r]; norm_num
      · rw [ite_eq_right r, ite_eq_right r]; norm_num
    rw [e]; simp
  refine (h.superior_iff (by norm_num)).2 ⟨⟨fun x hx s => ?_, fun y hy s _ => ?_, by rw [a1, a2, a3]; norm_num⟩, fun k => ?_⟩
  · unfold loses; split_ifs <;> norm_num
  · rw [mem_singleton.1 hy]
    show (3 : ℝ) - 3 ≤ table 5 (1 / 2) false s 3 - loses (1 / 2) s 3
    simp [table, loses, q]; norm_num
  · have := k.2.2
    rw [a1, a2, a3] at this; norm_num at this

theorem lower_payer : ¬ (SmallTable.mk (table 1 (3 / 4))).Prefers true false := by
  have q : ¬ ((3 : Fin 5) = (2 : Fin 5)) := by decide
  rw [BurdensFunds.prefers_iff_delta ({(2 : Fin 5), (3 : Fin 5)} : Finset (Fin 5)) fun s y hy => by
    have h2 : y ≠ (2 : Fin 5) := fun e => hy (by simp [e])
    have h3 : y ≠ (3 : Fin 5) := fun e => hy (by simp [e])
    show table 1 (3 / 4) true s y = table 1 (3 / 4) false s y
    simp [table, h2, h3]]
  intro k
  have h := k _ (capped (k := 1))
  have e : delta (SmallTable.mk (table 1 (3 / 4))) ({(2 : Fin 5), (3 : Fin 5)} : Finset (Fin 5)) (fun y => min y 1) true false =
      ∑ s : Fin 3, ∑ y ∈ ({(2 : Fin 5), (3 : Fin 5)} : Finset (Fin 5)),
        (1 : ℝ) * 1 * (min (table 1 (3 / 4) true s y) 1 - min (table 1 (3 / 4) false s y) 1) := rfl
  rw [e] at h
  simp only [Fin.sum_univ_three, sum_pair (show (2 : Fin 5) ≠ 3 by decide), table, q, ite_true, ite_false] at h
  norm_num at h

end Lex.BareErringCheck
