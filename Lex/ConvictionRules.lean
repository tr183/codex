import Lex.ExchangeMoves
import Lex.LossForLoss
import Lex.DueProcess
import Lex.SmallTable

namespace Lex.ConvictionRules

open Finset Contract FiniteLots

variable {ι : Type*} {P : Finset ι} {w : ι → ℝ} {n n' v v' S S' H a b : ℝ}

private theorem shallow_deep {α β s h dS dH : ℝ} (hs : 0 ≤ s) (hdS : 0 ≤ dS) (hdH : 0 ≤ dH) (hz : s = 0 → dS = 0)
    (ratio : h * dS ≤ s * dH) (hβ : 0 ≤ β) (tot : 0 ≤ α * s + β * h) : 0 ≤ α * dS + β * dH := by
  rcases hs.eq_or_lt with e | hs0
  · rw [hz e.symm, mul_zero, zero_add]; exact mul_nonneg hβ hdH
  · refine (mul_nonneg_iff_of_pos_left hs0).1 ?_
    have h1 := mul_le_mul_of_nonneg_left ratio hβ
    have h2 := mul_nonneg hdS tot
    calc (0 : ℝ) ≤ dS * (α * s + β * h) := h2
      _ = s * (α * dS) + β * (h * dS) := by ring
      _ ≤ s * (α * dS) + β * (s * dH) := by linarith
      _ = s * (α * dS + β * dH) := by ring

private theorem deeper_iff {α β s h : ℝ} (hs : 0 ≤ s) (hsh : s ≤ h) :
    (∀ φ, Chooser φ → 0 ≤ α * (φ a - φ (a - s)) + β * (φ a - φ (a - h))) ↔
      0 ≤ α * s + β * h ∧ 0 ≤ β * (h - s) := by
  constructor
  · intro G
    have h1 := G id chooser_id
    have h2 := G _ (chooser_min (a - s))
    rw [min_eq_right (by linarith : a - s ≤ a), min_self, min_eq_left (by linarith : a - h ≤ a - s)] at h2
    simp only [id] at h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ φ hφ
    have hdS : 0 ≤ φ a - φ (a - s) := sub_nonneg.2 (hφ.1 (by linarith))
    have hdH : 0 ≤ φ a - φ (a - h) := sub_nonneg.2 (hφ.1 (by linarith))
    have ratio := Chooser.drop_ratio hφ a hs hsh
    have hz : s = 0 → φ a - φ (a - s) = 0 := fun e => by rw [e, sub_zero, sub_self]
    rcases hsh.eq_or_lt with e | hlt
    · subst e
      have : 0 ≤ (α + β) * (φ a - φ (a - s)) := by
        rcases hs.eq_or_lt with e0 | hs0
        · rw [hz e0.symm, mul_zero]
        · refine mul_nonneg ?_ hdS
          have : 0 ≤ s * (α + β) := by linarith
          exact (mul_nonneg_iff_of_pos_left hs0).1 this
      linarith
    · refine shallow_deep hs hdS hdH hz ratio ?_ h1
      rw [mul_comm] at h2
      exact (mul_nonneg_iff_of_pos_left (sub_pos.2 hlt)).1 h2

theorem rules_iff (hS : 0 ≤ S) (hH : 0 ≤ H) :
    (∀ φ, Chooser φ → n * (φ a - φ (a - S)) + v * (φ a - φ (a - H)) ≤ n' * (φ a - φ (a - S)) + v' * (φ a - φ (a - H))) ↔
      n * S + v * H ≤ n' * S + v' * H ∧
        n * (S - min S H) + v * (H - min S H) ≤ n' * (S - min S H) + v' * (H - min S H) := by
  rcases le_total S H with h | h
  · rw [min_eq_left h]
    have key := deeper_iff (a := a) (α := n' - n) (β := v' - v) hS h
    constructor
    · intro G
      have := key.1 fun φ hφ => by linarith [G φ hφ]
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · rintro ⟨h1, h2⟩ φ hφ
      linarith [key.2 ⟨by linarith, by linarith⟩ φ hφ]
  · rw [min_eq_right h]
    have key := deeper_iff (a := a) (α := v' - v) (β := n' - n) hH h
    constructor
    · intro G
      have := key.1 fun φ hφ => by linarith [G φ hφ]
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · rintro ⟨h1, h2⟩ φ hφ
      linarith [key.2 ⟨by linarith, by linarith⟩ φ hφ]

theorem acquit_iff (hH : 0 ≤ H) (hHS : H ≤ S) (hn : 0 ≤ n) :
    (∀ φ, Chooser φ → v * (φ a - φ (a - H)) ≤ n * (φ a - φ (a - S))) ↔ v * H ≤ n * S := by
  have := rules_iff (a := a) (n := 0) (v := v) (n' := n) (v' := 0) (hH.trans hHS) hH
  simp only [zero_mul, zero_add, add_zero, min_eq_right hHS, sub_self, mul_zero] at this
  rw [this]
  exact and_iff_left (mul_nonneg hn (sub_nonneg.2 hHS))

theorem convict_refused (hH : 0 ≤ H) (hHS : H < S) (hn : 0 < n) :
    ¬ ∀ φ, Chooser φ → n * (φ a - φ (a - S)) ≤ v * (φ a - φ (a - H)) := fun G => by
  have := (rules_iff (a := a) (n := n) (v := 0) (n' := 0) (v' := v) (hH.trans hHS.le) hH).1 fun φ hφ => by
    linarith [G φ hφ]
  have h2 := this.2
  simp only [zero_mul, add_zero, min_eq_right hHS.le, sub_self, mul_zero] at h2
  linarith [mul_pos hn (sub_pos.2 hHS)]

theorem convict_iff (hS : 0 ≤ S) (hSH : S ≤ H) (hv : 0 ≤ v) :
    (∀ φ, Chooser φ → n * (φ a - φ (a - S)) ≤ v * (φ a - φ (a - H))) ↔ n * S ≤ v * H :=
  acquit_iff hS hSH hv

theorem acquit_refused (hS : 0 ≤ S) (hSH : S < H) (hv : 0 < v) :
    ¬ ∀ φ, Chooser φ → v * (φ a - φ (a - H)) ≤ n * (φ a - φ (a - S)) :=
  convict_refused hS hSH hv

theorem acquit_levels_iff (hn : 0 ≤ n) (hv : 0 < v) (hS : 0 ≤ S) (hH : 0 < H) (start : a ≤ b) (end_ : a - S ≤ b - H) :
    (∀ φ, Chooser φ → v * (φ b - φ (b - H)) ≤ n * (φ a - φ (a - S))) ↔ v * H ≤ n * S := by
  rw [LossForLoss.loss_iff hv hn hH hS]
  exact ⟨fun h => h.2.1, fun h => ⟨end_, h, h.trans (mul_le_mul_of_nonneg_left (by linarith) hn)⟩⟩

theorem lower_sanction_prefers (hS' : 0 ≤ S') (hSS : S' ≤ S) (hH : 0 ≤ H) (hn' : 0 ≤ n') (all : n' * S' ≤ n * S)
    (harmed : v' ≤ v) : ∀ φ, Chooser φ →
      n' * (φ a - φ (a - S')) + v' * (φ a - φ (a - H)) ≤ n * (φ a - φ (a - S)) + v * (φ a - φ (a - H)) := by
  intro φ hφ
  have h1 := mul_le_mul_of_nonneg_right harmed (sub_nonneg.2 (hφ.1 (by linarith : a - H ≤ a)))
  have hd : 0 ≤ φ a - φ (a - S) := sub_nonneg.2 (hφ.1 (by linarith))
  have h2 : n' * (φ a - φ (a - S')) ≤ n * (φ a - φ (a - S)) := by
    rcases (hS'.trans hSS).eq_or_lt with e | hS0
    · have : S' = 0 := le_antisymm (by linarith) hS'
      rw [this, ← e]; simp
    · refine le_of_mul_le_mul_left ?_ hS0
      have h3 := mul_le_mul_of_nonneg_left (Chooser.drop_ratio hφ a hS' hSS) hn'
      have h4 := mul_le_mul_of_nonneg_right all hd
      calc S * (n' * (φ a - φ (a - S'))) = n' * (S * (φ a - φ (a - S'))) := by ring
        _ ≤ n' * (S' * (φ a - φ (a - S))) := h3
        _ = n' * S' * (φ a - φ (a - S)) := by ring
        _ ≤ n * S * (φ a - φ (a - S)) := h4
        _ = _ := by ring
  linarith

theorem no_conviction_gains {c₁ c₂ g i : ℝ} (h1 : 0 < c₁) (h2 : c₂ < 0) (hg : 0 ≤ g) (hi : 0 ≤ i) (occurs : 0 < g + i) :
    c₂ * g - c₁ * i < 0 := by
  rcases hg.eq_or_lt with h | h
  · rw [← h, zero_add] at occurs
    rw [← h, mul_zero, zero_sub]
    exact neg_lt_zero.2 (mul_pos h1 occurs)
  · linarith [mul_neg_of_neg_of_pos h2 h, mul_nonneg h1.le hi]

theorem no_conviction_gains_in_trial {W : World} {C : Contract W} {ε : Type} [DecidableEq ε] (T : DueProcess.Trial C ε) {φ : ℝ → ℝ} {e : ε}
    (h1 : 0 < T.cost₁ φ) (h2 : T.cost₂ φ < 0) (occurs : 0 < T.pG e + T.pI e) : T.net φ e < 0 :=
  no_conviction_gains h1 h2 (T.pG_nonneg e) (T.pI_nonneg e) occurs

theorem certain_guilt_iff {c₁ c₂ g i : ℝ} (certain : i = 0) (occurs : 0 < g) : 0 < c₂ * g - c₁ * i ↔ 0 < c₂ := by
  rw [certain, mul_zero, sub_zero]
  exact mul_pos_iff_of_pos_right occurs

def Passes (a b A B : ℝ) (m k : ℕ) : Prop := A * (b ^ k * (1 - b) ^ (m - k)) < B * (a ^ k * (1 - a) ^ (m - k))

theorem quota_mono {A B : ℝ} {m k : ℕ} (hb : 0 < b) (hba : b < a) (ha : a < 1) (hB : 0 ≤ B) (hk : k < m)
    (h : Passes a b A B m k) : Passes a b A B m (k + 1) := by
  unfold Passes at h ⊢
  obtain ⟨j, rfl⟩ : ∃ j, m = k + 1 + j := ⟨m - (k + 1), by omega⟩
  rw [show k + 1 + j - k = j + 1 by omega, pow_succ (1 - b), pow_succ (1 - a)] at h
  rw [show k + 1 + j - (k + 1) = j by omega, pow_succ b, pow_succ a]
  have hY : 0 ≤ B * (a ^ k * (1 - a) ^ j) :=
    mul_nonneg hB (mul_nonneg (pow_nonneg (hb.trans hba).le _) (pow_nonneg (by linarith) _))
  have h1 : A * (b ^ k * (1 - b) ^ j) * (1 - b) < B * (a ^ k * (1 - a) ^ j) * (1 - a) := by linarith
  have h2 : A * (b ^ k * (1 - b) ^ j) < B * (a ^ k * (1 - a) ^ j) := by
    refine lt_of_mul_lt_mul_right (h1.trans_le ?_) (by linarith : (0 : ℝ) ≤ 1 - b)
    exact mul_le_mul_of_nonneg_left (by linarith) hY
  calc A * (b ^ k * b * (1 - b) ^ j) = A * (b ^ k * (1 - b) ^ j) * b := by ring
    _ < B * (a ^ k * (1 - a) ^ j) * b := mul_lt_mul_of_pos_right h2 hb
    _ ≤ B * (a ^ k * (1 - a) ^ j) * a := mul_le_mul_of_nonneg_left hba.le hY
    _ = B * (a ^ k * a * (1 - a) ^ j) := by ring

theorem majority_needed {A B : ℝ} {m k : ℕ} (ha : 1 / 2 ≤ a) (ha1 : a < 1) (hB : 0 ≤ B) (prior : B ≤ A) (hk : k ≤ m)
    (h : Passes a (1 - a) A B m k) : m < 2 * k := by
  by_contra hno
  obtain ⟨j, rfl⟩ : ∃ j, m = k + (k + j) := ⟨m - 2 * k, by omega⟩
  unfold Passes at h
  rw [show k + (k + j) - k = k + j by omega, sub_sub_cancel, pow_add a, pow_add (1 - a)] at h
  have hq : 0 ≤ (1 - a) ^ k * a ^ k := mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have hj : (1 - a) ^ j ≤ a ^ j := pow_le_pow_left₀ (by linarith) (by linarith) j
  have hj0 : 0 ≤ a ^ j := pow_nonneg (by linarith) _
  have h1 : B * (a ^ k * ((1 - a) ^ k * (1 - a) ^ j)) ≤ A * ((1 - a) ^ k * (a ^ k * a ^ j)) :=
    calc B * (a ^ k * ((1 - a) ^ k * (1 - a) ^ j)) = (1 - a) ^ k * a ^ k * (B * (1 - a) ^ j) := by ring
      _ ≤ (1 - a) ^ k * a ^ k * (A * a ^ j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul prior hj (pow_nonneg (by linarith) _) (hB.trans prior)) hq
      _ = _ := by ring
  linarith

section InContract

variable {conv harmed conv' harmed' : ι → Prop} [DecidablePred conv] [DecidablePred harmed] [DecidablePred conv']
  [DecidablePred harmed']

def level (a S H : ℝ) (conv harmed : ι → Prop) [DecidablePred conv] [DecidablePred harmed] (i : ι) : ℝ :=
  a - if conv i then S else if harmed i then H else 0

def convicted (P : Finset ι) (w : ι → ℝ) (conv : ι → Prop) [DecidablePred conv] : ℝ := ∑ i ∈ P, if conv i then w i else 0

def harms (P : Finset ι) (w : ι → ℝ) (conv harmed : ι → Prop) [DecidablePred conv] [DecidablePred harmed] : ℝ :=
  ∑ i ∈ P, if ¬ conv i ∧ harmed i then w i else 0

theorem sum_level (φ : ℝ → ℝ) : ∑ i ∈ P, w i * φ (level a S H conv harmed i) = ∑ i ∈ P, w i * φ a -
    (convicted P w conv * (φ a - φ (a - S)) + harms P w conv harmed * (φ a - φ (a - H))) := by
  unfold convicted harms level
  rw [sum_mul, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h1 : conv i
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right fun h => h.1 h1]; ring
  · by_cases h2 : harmed i
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left ⟨h1, h2⟩]; ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right fun h => h2 h.2, sub_zero]; ring

theorem rules_weak_iff (hS : 0 ≤ S) (hH : 0 ≤ H) :
    Weak P w (level a S H conv harmed) (level a S H conv' harmed') ↔
      convicted P w conv * S + harms P w conv harmed * H ≤ convicted P w conv' * S + harms P w conv' harmed' * H ∧
        convicted P w conv * (S - min S H) + harms P w conv harmed * (H - min S H) ≤
          convicted P w conv' * (S - min S H) + harms P w conv' harmed' * (H - min S H) := by
  rw [← rules_iff (a := a) hS hH]
  unfold Weak
  simp only [sum_level]
  exact forall₂_congr fun φ _ => by constructor <;> intro h <;> linarith

theorem never_convicting_superior {W : World} {C : Contract W} {never rule : C.Law}
    (hL : OnLots C (C.welfare never) (C.welfare rule) P w (level a S H (fun _ => False) harmed) (level a S H conv harmed'))
    (hw : ∀ i ∈ P, 0 ≤ w i) (hH : 0 ≤ H) (hHS : H ≤ S)
    (less : harms P w (fun _ => False) harmed * H < convicted P w conv * S + harms P w conv harmed' * H) :
    C.Superior never rule ∧ (never ∈ C.feasible → ¬ C.Justified rule) := by
  have none : convicted P w (fun _ : ι => False) = 0 := by simp [convicted]
  have hc : 0 ≤ convicted P w conv := sum_nonneg fun i hi => by split_ifs; exacts [hw i hi, le_rfl]
  have h : C.Superior never rule := by
    rw [superior_iff hL]
    refine ⟨(rules_weak_iff (hH.trans hHS) hH).2 ⟨by rw [none]; linarith, ?_⟩, id, chooser_id, ?_⟩
    · rw [none, min_eq_right hHS, sub_self, mul_zero, mul_zero, zero_mul, add_zero, add_zero]
      exact mul_nonneg hc (sub_nonneg.2 hHS)
    · rw [sum_level, sum_level, none]
      simp only [id]
      linarith
  exact ⟨h, fun hf hJ => hJ.2 never hf h⟩

theorem lower_sanction_superior {W : World} {C : Contract W} {new old : C.Law} {S' : ℝ}
    (hL : OnLots C (C.welfare new) (C.welfare old) P w (level a S' H conv' harmed') (level a S H conv harmed))
    (hw : ∀ i ∈ P, 0 ≤ w i) (hS' : 0 ≤ S') (hSS : S' ≤ S) (hH : 0 < H)
    (all : convicted P w conv' * S' ≤ convicted P w conv * S)
    (few : harms P w conv' harmed' ≤ harms P w conv harmed)
    (less : convicted P w conv' * S' < convicted P w conv * S ∨ harms P w conv' harmed' < harms P w conv harmed) :
    C.Superior new old := by
  rw [superior_iff hL]
  have hc : 0 ≤ convicted P w conv' := sum_nonneg fun i hi => by split_ifs; exacts [hw i hi, le_rfl]
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [sum_level, sum_level]
    linarith [lower_sanction_prefers (a := a) hS' hSS hH.le hc all few φ hφ]
  · rw [sum_level, sum_level]
    simp only [id]
    have h2 := mul_le_mul_of_nonneg_right few hH.le
    rcases less with h | h
    · linarith
    · linarith [mul_lt_mul_of_pos_right h hH]

end InContract

example : (∀ φ, Chooser φ → 1 / 2 * (φ 0 - φ (0 - 2)) ≤ 1 * (φ 0 - φ (0 - 3))) ∧
    ¬ ∀ φ, Chooser φ → 1 * (φ 0 - φ (0 - 3)) ≤ 2 * (φ 0 - φ (0 - 2)) :=
  ⟨(acquit_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    convict_refused (by norm_num) (by norm_num) (by norm_num)⟩

example : (∀ φ, Chooser φ → 10 * (φ 0 - φ (0 - 2)) ≤ 1 * (φ 0 - φ (0 - 32))) ∧
    ¬ ∀ φ, Chooser φ → 1 * (φ 0 - φ (0 - 32)) ≤ 10 * (φ 0 - φ (0 - 2)) :=
  ⟨(convict_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    acquit_refused (by norm_num) (by norm_num) (by norm_num)⟩

example : (∀ φ, Chooser φ → 10 * (φ 3 - φ (3 - 2)) ≤ 1 * (φ 5 - φ (5 - 32))) ∧
    ∀ φ, Chooser φ → 1 * (φ 5 - φ (5 - 2)) ≤ 1 * (φ 3 - φ (3 - 3)) :=
  ⟨(LossForLoss.loss_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    (acquit_levels_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)⟩

example : ∀ φ, Chooser φ → 6 * (φ 0 - φ (0 - 5)) + 2 * (φ 0 - φ (0 - 4)) ≤ 4 * (φ 0 - φ (0 - 8)) + 3 * (φ 0 - φ (0 - 4)) :=
  lower_sanction_prefers (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem one_vote_can_do : Passes (1 / 2) (1 / 100) (3 / 4) (1 / 4) 3 1 := by unfold Passes; norm_num

example : Passes (9 / 10) (1 - 9 / 10) (3 / 4) (1 / 4) 5 4 ∧ ¬ Passes (9 / 10) (1 - 9 / 10) (3 / 4) (1 / 4) 5 2 :=
  ⟨quota_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold Passes; norm_num),
    fun h => absurd (majority_needed (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h) (by norm_num)⟩

def exRule (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if l then 9 - (if False then 3 else if b = 1 ∧ s ≠ 2 then 2 else 0)
  else 9 - if b = 0 ∧ s = 0 then 3 else if b = 1 ∧ s = 0 then 2 else 0

example : (SmallTable.mk exRule).Superior true false := by
  have hL : OnLots (SmallTable.mk exRule) ((SmallTable.mk exRule).welfare true) ((SmallTable.mk exRule).welfare false)
      (univ : Finset (Fin 3 × Fin 5)) (fun _ => 1) (level 9 3 2 (fun _ => False) fun i => i.2 = 1 ∧ i.1 ≠ 2)
      (level 9 3 2 (fun i => i.2 = 0 ∧ i.1 = 0) fun i => i.2 = 1 ∧ i.1 = 0) := ExchangeMoves.table_onLots exRule true false
  refine (never_convicting_superior hL (fun _ _ => zero_le_one) (by norm_num) (by norm_num) ?_).1
  have e1 : harms (univ : Finset (Fin 3 × Fin 5)) (fun _ => 1) (fun _ => False) (fun i => i.2 = 1 ∧ i.1 ≠ 2) = 2 := by
    unfold harms; rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_three, Fin.sum_univ_five]; norm_num
  have e2 : convicted (univ : Finset (Fin 3 × Fin 5)) (fun _ => 1) (fun i => i.2 = 0 ∧ i.1 = 0) = 1 := by
    unfold convicted; rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_three, Fin.sum_univ_five]; norm_num
  have e3 : 0 ≤ harms (univ : Finset (Fin 3 × Fin 5)) (fun _ => 1) (fun i => i.2 = 0 ∧ i.1 = 0)
      (fun i => i.2 = 1 ∧ i.1 = 0) - 1 := by
    unfold harms; rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_three, Fin.sum_univ_five]; norm_num
  rw [e1, e2]
  linarith

example : ∀ φ, Chooser φ → 1 * (φ 9 - φ (9 - 1)) + 2 * (φ 9 - φ (9 - 2)) ≤ 0 * (φ 9 - φ (9 - 1)) + 3 * (φ 9 - φ (9 - 2)) :=
  (rules_iff (by norm_num) (by norm_num)).2 (by norm_num)

example : (∀ φ, Chooser φ → 1 * (φ a - φ (a - 3)) + 0 * (φ a - φ (a - 3)) ≤ 0 * (φ a - φ (a - 3)) + 10 * (φ a - φ (a - 3))) ∧
    (¬ ∀ φ, Chooser φ → 0 * (φ a - φ (a - 5)) + 3 * (φ a - φ (a - 3)) ≤ 1 * (φ a - φ (a - 5)) + 0 * (φ a - φ (a - 3))) ∧
    ¬ ∀ φ, Chooser φ → 1 * (φ a - φ (a - 5)) + 0 * (φ a - φ (a - 3)) ≤ 0 * (φ a - φ (a - 5)) + 3 * (φ a - φ (a - 3)) := by
  rw [rules_iff (by norm_num) (by norm_num), rules_iff (by norm_num) (by norm_num), rules_iff (by norm_num) (by norm_num)]
  norm_num

example : ((¬ ∀ φ, Chooser φ → 3 / 10 * (φ a - φ (a - 1)) + 0 * (φ a - φ (a - 2)) ≤ 0 * (φ a - φ (a - 1)) + 1 / 10 * (φ a - φ (a - 2))) ∧
      ¬ ∀ φ, Chooser φ → 0 * (φ a - φ (a - 1)) + 1 / 10 * (φ a - φ (a - 2)) ≤ 3 / 10 * (φ a - φ (a - 1)) + 0 * (φ a - φ (a - 2))) ∧
    (∀ φ, Chooser φ → 1 / 5 * (φ a - φ (a - 1)) + 0 * (φ a - φ (a - 2)) ≤ 0 * (φ a - φ (a - 1)) + 1 / 10 * (φ a - φ (a - 2))) ∧
      ¬ ∀ φ, Chooser φ → 0 * (φ a - φ (a - 1)) + 1 / 10 * (φ a - φ (a - 2)) ≤ 1 / 5 * (φ a - φ (a - 1)) + 0 * (φ a - φ (a - 2)) := by
  rw [rules_iff (by norm_num) (by norm_num), rules_iff (by norm_num) (by norm_num), rules_iff (by norm_num) (by norm_num),
    rules_iff (by norm_num) (by norm_num)]
  norm_num

example : (∀ φ, Chooser φ → 1 * (φ 10 - φ (10 - 3)) ≤ 2 * (φ 8 - φ (8 - 2))) ∧
    (¬ ∀ φ, Chooser φ → 1 * (φ 0 - φ (0 - 3)) + 0 * (φ 0 - φ (0 - 2)) ≤ 0 * (φ 0 - φ (0 - 3)) + 2 * (φ 0 - φ (0 - 2))) ∧
      ¬ ∀ φ, Chooser φ → 0 * (φ 0 - φ (0 - 3)) + 2 * (φ 0 - φ (0 - 2)) ≤ 1 * (φ 0 - φ (0 - 3)) + 0 * (φ 0 - φ (0 - 2)) := by
  refine ⟨(LossForLoss.loss_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num), ?_⟩
  rw [rules_iff (by norm_num) (by norm_num), rules_iff (by norm_num) (by norm_num)]
  norm_num

example : (-1 : ℝ) * (1 / 4) - 3 * (1 / 8) < 0 ∧ ¬ (0 : ℝ) < -1 * (1 / 4) - 3 * 0 :=
  ⟨no_conviction_gains (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fun h => absurd ((certain_guilt_iff rfl (by norm_num)).1 h) (by norm_num)⟩

def exLower (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if l then 9 - (if b = 0 ∧ s ≠ 2 then 1 else if b = 1 ∧ s = 0 then 2 else 0)
  else 9 - if b = 0 ∧ s = 0 then 3 else if b = 1 ∧ s = 0 then 2 else 0

example : (SmallTable.mk exLower).Superior true false := by
  have hL : OnLots (SmallTable.mk exLower) ((SmallTable.mk exLower).welfare true) ((SmallTable.mk exLower).welfare false)
      (univ : Finset (Fin 3 × Fin 5)) (fun _ => 1) (level 9 1 2 (fun i => i.2 = 0 ∧ i.1 ≠ 2) fun i => i.2 = 1 ∧ i.1 = 0)
      (level 9 3 2 (fun i => i.2 = 0 ∧ i.1 = 0) fun i => i.2 = 1 ∧ i.1 = 0) := ExchangeMoves.table_onLots exLower true false
  have e1 : convicted (univ : Finset (Fin 3 × Fin 5)) (fun _ => 1) (fun i => i.2 = 0 ∧ i.1 ≠ 2) = 2 := by
    unfold convicted; rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_three, Fin.sum_univ_five]; norm_num
  have e2 : convicted (univ : Finset (Fin 3 × Fin 5)) (fun _ => 1) (fun i => i.2 = 0 ∧ i.1 = 0) = 1 := by
    unfold convicted; rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_three, Fin.sum_univ_five]; norm_num
  refine lower_sanction_superior hL (fun _ _ => zero_le_one) (by norm_num) (by norm_num) (by norm_num) (by rw [e1, e2]; norm_num) ?_
    (Or.inl (by rw [e1, e2]; norm_num))
  unfold harms; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; simp only [Fin.sum_univ_three, Fin.sum_univ_five]; norm_num

end Lex.ConvictionRules
