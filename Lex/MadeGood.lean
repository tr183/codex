import Lex.PaidInstead
import Lex.SmallTable

namespace Lex.MadeGood

open Finset Contract FiniteLots

variable {W : World} {C : Contract W}

theorem option_superior {ban opt : C.Law} {z : W.Being} {g q : C.State → ℝ}
    (hz : ∀ s, C.welfare opt s z = C.welfare ban s z + max (g s - q s) 0)
    (ho : ∀ s b, b ≠ z → C.welfare ban s b ≤ C.welfare opt s b) (hs : ∃ s, q s < g s) : C.Superior opt ban := by
  refine superior_of_paretoBetter ⟨fun s b => ?_, ?_⟩
  · by_cases h : b = z
    · rw [h, hz]; linarith [le_max_right (g s - q s) 0]
    · exact ho s b h
  · obtain ⟨s, hs⟩ := hs
    exact ⟨s, z, by rw [hz]; linarith [le_max_left (g s - q s) 0]⟩

theorem pay_or_stay {ban opt : C.Law} {z : W.Being} {g q : C.State → ℝ}
    (hz : ∀ s, C.welfare opt s z = C.welfare ban s z + max (g s - q s) 0)
    (ho : ∀ s b, b ≠ z → C.welfare opt s b = C.welfare ban s b) :
    C.Prefers opt ban ∧ (C.Superior opt ban ↔ ∃ s, q s < g s) := by
  have hle : ∀ s b, C.welfare ban s b ≤ C.welfare opt s b := fun s b => by
    by_cases h : b = z
    · rw [h, hz]; linarith [le_max_right (g s - q s) 0]
    · exact (ho s b h).ge
  refine ⟨prefers_of_le hle, fun hsup => ?_, option_superior hz fun s b h => (ho s b h).ge⟩
  by_contra hn
  push Not at hn
  refine not_superior_of_le (fun s b => ?_) hsup
  by_cases h : b = z
  · rw [h, hz, max_eq_right (sub_nonpos.2 (hn s)), add_zero]
  · exact (ho s b h).le

theorem pay_instead_iff {a h y k : ℝ} (hh : 0 ≤ h) (hk : 0 < k) :
    (∀ φ, Chooser φ → φ (a - h) + φ y ≤ φ a + φ (y - k)) ↔ a - h ≤ y - k ∧ k ≤ h := by
  have e := LossForLoss.loss_iff (p := 1) (q := 1) (a := y) (b := a) (c := k) (h := h) one_pos zero_le_one hk hh
  simp only [one_mul] at e
  rw [show (∀ φ, Chooser φ → φ (a - h) + φ y ≤ φ a + φ (y - k)) ↔
    ∀ φ, Chooser φ → φ y - φ (y - k) ≤ φ a - φ (a - h) from
      forall₂_congr fun φ _ => by constructor <;> intro H <;> linarith, e]
  exact ⟨fun H => ⟨H.1, H.2.1⟩, fun H => ⟨H.1, H.2, by linarith [H.1]⟩⟩

theorem enforcement_not_preferred {p g q r x : ℝ} (hg : 0 < g) (hr : p < r - x) :
    ¬ ∀ φ, Chooser φ → φ (p + g) + φ q + φ (r - x) ≤ φ p + φ q + φ r := fun H =>
  PaidInstead.support_not_beaten hg hr fun φ hφ => by linarith [H φ hφ]

theorem tax_instead_iff {κ : Type*} {F : Finset κ} {w f L : κ → ℝ} {m r x : ℝ} (hw : ∀ j ∈ F, 0 ≤ w j)
    (hL : ∀ j ∈ F, 0 ≤ L j) (hx : 0 < x) (high : ∀ j ∈ F, f j ≤ r - x) :
    (∀ φ, Chooser φ → m * φ r + ∑ j ∈ F, w j * φ (f j - L j) ≤ m * φ (r - x) + ∑ j ∈ F, w j * φ (f j)) ↔
      m * x ≤ ∑ j ∈ F, w j * L j := by
  rw [← PaidInstead.many_spared_iff (p := m) hw hL hx high]
  refine forall₂_congr fun φ _ => ?_
  simp only [mul_sub, sum_sub_distrib]
  constructor <;> intro H <;> linarith

theorem one_level_prefers_iff {a b : C.Law} {G : Finset W.Being} (hG : G.Nonempty) (s₀ : C.State) {x y : ℝ}
    (ha : ∀ s, ∀ z ∈ G, C.welfare a s z = x) (hb : ∀ s, ∀ z ∈ G, C.welfare b s z = y)
    (ho : ∀ s z, z ∉ G → C.welfare a s z = C.welfare b s z) :
    (C.Prefers a b ↔ y ≤ x) ∧ (C.Superior a b ↔ y < x) := by
  have up : ∀ {a b : C.Law} {x y : ℝ}, (∀ s, ∀ z ∈ G, C.welfare a s z = x) → (∀ s, ∀ z ∈ G, C.welfare b s z = y) →
      (∀ s z, z ∉ G → C.welfare a s z = C.welfare b s z) → y ≤ x → ∀ s z, C.welfare b s z ≤ C.welfare a s z :=
    fun ha hb ho h s z => by
      by_cases hz : z ∈ G
      · rw [ha s z hz, hb s z hz]; exact h
      · exact (ho s z hz).ge
  have strict : ∀ {a b : C.Law} {x y : ℝ}, (∀ s, ∀ z ∈ G, C.welfare a s z = x) → (∀ s, ∀ z ∈ G, C.welfare b s z = y) →
      (∀ s z, z ∉ G → C.welfare a s z = C.welfare b s z) → y < x → C.Superior a b := fun ha hb ho h => by
    obtain ⟨z, hz⟩ := hG
    exact superior_of_paretoBetter ⟨up ha hb ho h.le, s₀, z, by rw [ha s₀ z hz, hb s₀ z hz]; exact h⟩
  refine ⟨⟨fun hp => ?_, fun h => prefers_of_le (up ha hb ho h)⟩, fun hs => ?_, strict ha hb ho⟩
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨-, φ, hφ, h⟩ := strict hb ha (fun s z hz => (ho s z hz).symm) hlt
    obtain ⟨T, h1, h2⟩ := (h.and hp).exists
    exact absurd h1 (not_lt.2 (h2 φ hφ))
  · by_contra hge
    rw [not_lt] at hge
    exact not_superior_of_le (up hb ha (fun s z hz => (ho s z hz).symm) hge) hs

theorem whole_loss_iff {a d l k n : ℝ} (hn : 0 ≤ n) (hl : 0 ≤ l) :
    a - (1 + l) * d / (n + 1 + l) - k / (n + 1) ≤ a - (1 + l) * d / (n + 1) ↔ l * (1 + l) * d / (n + 1 + l) ≤ k := by
  have h1 : 0 < n + 1 := by linarith
  have h2 : 0 < n + 1 + l := by linarith
  have e : a - (1 + l) * d / (n + 1) - (a - (1 + l) * d / (n + 1 + l) - k / (n + 1)) =
      (k - l * (1 + l) * d / (n + 1 + l)) / (n + 1) := by field_simp; ring
  rw [← sub_nonneg, e]
  refine ⟨fun H => ?_, fun H => div_nonneg (sub_nonneg.2 H) h1.le⟩
  have := mul_nonneg H h1.le
  rw [div_mul_cancel₀ _ h1.ne'] at this
  exact sub_nonneg.1 this

theorem ballot_fund_prefers {ban ballot : C.Law} {G : Finset W.Being} {t : C.State → ℝ}
    (h : ∀ s, ∀ b ∈ G, C.welfare ballot s b = C.welfare ban s b + max (t s) 0 / G.card)
    (ho : ∀ s b, b ∉ G → C.welfare ban s b ≤ C.welfare ballot s b) :
    C.Prefers ballot ban ∧ (G.Nonempty → (∃ s, 0 < t s) → C.Superior ballot ban) := by
  have hle : ∀ s b, C.welfare ban s b ≤ C.welfare ballot s b := fun s b => by
    by_cases hb : b ∈ G
    · rw [h s b hb]; linarith [div_nonneg (le_max_right (t s) 0) (Nat.cast_nonneg (α := ℝ) G.card)]
    · exact ho s b hb
  refine ⟨prefers_of_le hle, fun ⟨b, hb⟩ ⟨s, hs⟩ => superior_of_paretoBetter ⟨hle, s, b, ?_⟩⟩
  rw [h s b hb]
  have := div_pos (lt_of_lt_of_le hs (le_max_left (t s) 0)) (Nat.cast_pos (α := ℝ).2 (card_pos.2 ⟨b, hb⟩))
  linarith

theorem insured_prefers_iff {insured careful : C.Law} {z : W.Being} (s₀ : C.State) {a P i L c : ℝ}
    (h1 : ∀ s, C.welfare insured s z = a - P * (1 + i) * L) (h2 : ∀ s, C.welfare careful s z = a - c)
    (ho : ∀ s b, b ≠ z → C.welfare insured s b = C.welfare careful s b) :
    C.Prefers insured careful ↔ P * (1 + i) * L ≤ c := by
  rw [(one_level_prefers_iff (G := {z}) (singleton_nonempty z) s₀ (x := a - P * (1 + i) * L) (y := a - c)
    (fun s b hb => by rw [mem_singleton.1 hb]; exact h1 s) (fun s b hb => by rw [mem_singleton.1 hb]; exact h2 s)
    fun s b hb => ho s b fun e => hb (mem_singleton.2 e)).1]
  exact sub_le_sub_iff_left a

theorem wait_for_court_iff {p w H D x : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hw : 0 < w * H) (hD : 0 ≤ D) :
    (∀ φ, Chooser φ → p * φ x + (1 - p) * φ (x - D) ≤ p * φ (x - w * H) + (1 - p) * φ x) ↔
      w * H ≤ D ∧ p * (w * H) ≤ (1 - p) * D := by
  have h := LossForLoss.loss_iff (p := p) (q := 1 - p) (a := x) (b := x) (c := w * H) (h := D) hp (by linarith) hw hD
  rw [show (∀ φ, Chooser φ → p * φ x + (1 - p) * φ (x - D) ≤ p * φ (x - w * H) + (1 - p) * φ x) ↔
    ∀ φ, Chooser φ → p * (φ x - φ (x - w * H)) ≤ (1 - p) * (φ x - φ (x - D)) from
      forall₂_congr fun φ _ => by constructor <;> intro K <;> linarith, h, sub_sub_cancel]
  exact ⟨fun K => ⟨by linarith [K.1], K.2.1⟩, fun K => ⟨by linarith [K.1], K.2, K.2⟩⟩

section LastDay

variable {q : ℕ → ℝ} {h c : ℝ}

noncomputable def worth (q : ℕ → ℝ) (h c : ℝ) (T : ℕ) : ℝ := ∑ t ∈ range T, (∏ u ∈ range t, (1 - q u)) * (q t * h - c)

theorem last_day_best (hq : Antitone q) (h01 : ∀ t, q t ≤ 1) (h0 : 0 ≤ h) {T : ℕ} (before : ∀ t < T, c ≤ q t * h)
    (after : q T * h < c) (T' : ℕ) : worth q h c T' ≤ worth q h c T := by
  have hp : ∀ t, 0 ≤ ∏ u ∈ range t, (1 - q u) := fun t => prod_nonneg fun u _ => sub_nonneg.2 (h01 u)
  rcases le_total T' T with hle | hle
  · refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hle) fun t ht _ => ?_
    exact mul_nonneg (hp t) (sub_nonneg.2 (before t (mem_range.1 ht)))
  · unfold worth
    rw [← sum_range_add_sum_Ico _ hle]
    have : ∑ t ∈ Ico T T', (∏ u ∈ range t, (1 - q u)) * (q t * h - c) ≤ 0 := sum_nonpos fun t ht => by
      refine mul_nonpos_of_nonneg_of_nonpos (hp t) ?_
      linarith [mul_le_mul_of_nonneg_right (hq (mem_Ico.1 ht).1) h0]
    linarith

theorem no_time_iff (hq : Antitone q) (h01 : ∀ t, q t ≤ 1) (h0 : 0 ≤ h) :
    (∀ T, worth q h c T ≤ worth q h c 0) ↔ q 0 * h ≤ c := by
  have hp : ∀ t, 0 ≤ ∏ u ∈ range t, (1 - q u) := fun t => prod_nonneg fun u _ => sub_nonneg.2 (h01 u)
  constructor
  · intro H
    have := H 1
    simp only [worth, range_one, sum_singleton, range_zero, prod_empty, sum_empty, one_mul] at this
    linarith
  · intro H T
    unfold worth
    rw [range_zero, sum_empty]
    refine sum_nonpos fun t _ => mul_nonpos_of_nonneg_of_nonpos (hp t) ?_
    linarith [mul_le_mul_of_nonneg_right (hq (Nat.zero_le t)) h0]

end LastDay

theorem rescue_unseen_iff {a v d k : ℝ} :
    (∀ φ, Chooser φ → 1 / 2 * (φ (a - d) + φ v) + 1 / 2 * (φ a + φ (v - d)) ≤
      1 / 2 * (φ a + φ (v - k)) + 1 / 2 * (φ (a - k) + φ v)) ↔ k ≤ d := by
  constructor
  · intro H
    have := H id chooser_id
    simp only [id] at this
    linarith
  · intro H φ hφ
    linarith [hφ.1 (by linarith : a - d ≤ a - k), hφ.1 (by linarith : v - d ≤ v - k)]

theorem soft_with_harm_iff {x l c h p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (∀ φ, Chooser φ → p * φ (x - c - h) + (1 - p) * φ (x - c) ≤ φ (x - l)) ↔ l ≤ c + p * h := by
  constructor
  · intro H
    have := H id chooser_id
    simp only [id] at this
    linarith
  · intro H φ hφ
    have hJ := hφ.2.2 (Set.mem_univ (x - c - h)) (Set.mem_univ (x - c)) h0 (by linarith : 0 ≤ 1 - p) (by ring)
    simp only [smul_eq_mul] at hJ
    exact hJ.trans (hφ.1 (by linarith))

noncomputable def exTie (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then 3 + (if l then max ((if s = 0 then 5 else 1) - 2) 0 else 0) else 6

example : (SmallTable.mk exTie).Superior true false :=
  (pay_or_stay (C := SmallTable.mk exTie) (ban := false) (opt := true) (z := (0 : Fin 5))
    (g := fun s : Fin 3 => if s = 0 then 5 else 1) (q := fun _ => 2)
    (fun s => by show exTie true s 0 = exTie false s 0 + _; simp [exTie])
    fun s b hb => by
      have hb' : b ≠ (0 : Fin 5) := hb
      show exTie true s b = exTie false s b
      unfold exTie; rw [ite_eq_right hb', ite_eq_right hb']).2.2 ⟨(0 : Fin 3), by norm_num⟩

example : ∀ φ, Chooser φ → φ (6 - 4) + φ 9 ≤ φ 6 + φ (9 - 3) :=
  (pay_instead_iff (by norm_num) (by norm_num)).2 (by norm_num)

example : ¬ ∀ φ, Chooser φ → φ (2 + 3) + φ 7 + φ (9 - 4) ≤ φ 2 + φ 7 + φ 9 :=
  enforcement_not_preferred (by norm_num) (by norm_num)

example : ∀ φ, Chooser φ → 1 * φ 20 + ∑ _j : Fin 3, 1 * φ (5 - 2) ≤ 1 * φ (20 - 6) + ∑ _j : Fin 3, 1 * φ 5 :=
  (tax_instead_iff (F := univ) (w := fun _ : Fin 3 => 1) (f := fun _ => 5) (L := fun _ => 2) (fun _ _ => zero_le_one)
    (fun _ _ => by norm_num) (by norm_num) fun _ _ => by norm_num).2 (by norm_num)

example : (20 - (1 + 1 / 2) * 1335 / (1000 + 1 + 1 / 2) - 1 / (1000 + 1) ≤ 20 - (1 + 1 / 2) * 1335 / (1000 + 1 : ℝ)) ∧
    ¬ 20 - (1 + 1 / 2) * 1336 / (1000 + 1 + 1 / 2) - 1 / (1000 + 1) ≤ 20 - (1 + 1 / 2) * 1336 / (1000 + 1 : ℝ) :=
  ⟨(whole_loss_iff (by norm_num) (by norm_num)).2 (by norm_num),
    fun H => absurd ((whole_loss_iff (by norm_num) (by norm_num)).1 H) (by norm_num)⟩

noncomputable def exStrike (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 ∨ b = 1 then 5 + (if l then max (if s = 2 then 4 else -1) 0 / 2 else 0) else 9

example : (SmallTable.mk exStrike).Superior true false := by
  have hc : (({0, 1} : Finset (Fin 5)).card : ℝ) = 2 := by norm_num
  refine (ballot_fund_prefers (C := SmallTable.mk exStrike) (ban := false) (ballot := true) (G := ({0,
      1} : Finset (Fin 5)))
    (t := fun s : Fin 3 => if s = 2 then 4 else -1) (fun s b hb => ?_) (fun s b hb => ?_)).2 ⟨0, by simp⟩
      ⟨(2 : Fin 3), by norm_num⟩
  · have hb' : b = (0 : Fin 5) ∨ b = (1 : Fin 5) := by simpa using hb
    show exStrike true s b = exStrike false s b + _
    rw [hc]; unfold exStrike; simp [hb']
  · have hb' : ¬ (b = (0 : Fin 5) ∨ b = (1 : Fin 5)) := by simpa using hb
    show exStrike false s b ≤ exStrike true s b
    unfold exStrike; rw [ite_eq_right hb', ite_eq_right hb']

noncomputable def exIns (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then 10 - 1 / 50 * (1 + 1 / 5) * 100 else 10 - 3) else 6

example : (SmallTable.mk exIns).Prefers true false :=
  (insured_prefers_iff (C := SmallTable.mk exIns) (z := (0 : Fin 5)) (0 : Fin 3) (a := 10) (P := 1 / 50) (i := 1 / 5)
    (L := 100) (c := 3) (fun s => by show exIns true s 0 = _; simp [exIns])
    (fun s => by show exIns false s 0 = _; simp [exIns])
    fun s b hb => by
      have hb' : b ≠ (0 : Fin 5) := hb
      show exIns true s b = exIns false s b
      unfold exIns; rw [ite_eq_right hb', ite_eq_right hb']).2 (by norm_num)

example : ∀ φ, Chooser φ → 1 / 2 * φ 5 + (1 - 1 / 2) * φ (5 - 10) ≤ 1 / 2 * φ (5 - 1 / 10 * 30) + (1 - 1 / 2) * φ 5 :=
  (wait_for_court_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example (T' : ℕ) : worth (fun t => (1 / 2 : ℝ) ^ (t + 1)) 10 2 T' ≤ worth (fun t => (1 / 2 : ℝ) ^ (t + 1)) 10 2 2 :=
  last_day_best (fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    (fun _ => pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
    (fun t ht => by interval_cases t <;> norm_num) (by norm_num) T'

example : ∀ φ, Chooser φ → 1 / 2 * (φ (3 - 5) + φ 9) + 1 / 2 * (φ 3 + φ (9 - 5)) ≤
    1 / 2 * (φ 3 + φ (9 - 1)) + 1 / 2 * (φ (3 - 1) + φ 9) := rescue_unseen_iff.2 (by norm_num)

example : ∀ φ, Chooser φ → 3 / 10 * φ (10 - 0 - 10) + (1 - 3 / 10) * φ (10 - 0) ≤ φ (10 - 2) :=
  (soft_with_harm_iff (by norm_num) (by norm_num)).2 (by norm_num)

example : ∀ T, worth (fun _ => 1 / 2) 1 1 T ≤ worth (fun _ => 1 / 2) 1 1 0 :=
  (no_time_iff antitone_const (fun _ => by norm_num) zero_le_one).2 (by norm_num)

end Lex.MadeGood
