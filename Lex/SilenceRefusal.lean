import Lex.FiniteLots

namespace Lex.SilenceRefusal

open Finset Contract FiniteLots

structure Answers (ι : Type*) where

  ans : ι → ℕ

  yes : ι → Prop

  good : ι → Prop

variable {ι : Type*} {τ r d d' : ℕ} (o : Answers ι)

def Held (τ r d : ℕ) (i : ι) : Prop := ¬ (o.yes i ∧ o.ans i ≤ d) ∧ min (o.ans i) d + r ≤ τ

def Granted (τ r d : ℕ) (i : ι) : Prop := (o.yes i ∧ o.ans i ≤ τ) ∨ (o.good i ∧ Held o τ r d i)

noncomputable def pick (p : Prop) (a b : ℝ) : ℝ := by
  classical
  exact if p then a else b

theorem pick_pos {p : Prop} {a b : ℝ} (h : p) : pick p a b = a := by unfold pick; exact ite_eq_left h

theorem pick_neg {p : Prop} {a b : ℝ} (h : ¬ p) : pick p a b = b := by unfold pick; exact ite_eq_right h

@[simp] theorem pick_true (a b : ℝ) : pick True a b = a := pick_pos trivial

@[simp] theorem pick_false (a b : ℝ) : pick False a b = b := pick_neg id

theorem pick_congr {p q : Prop} {a b : ℝ} (h : p ↔ q) : pick p a b = pick q a b := by rw [propext h]

noncomputable def left (lev loss pay cost : ι → ℝ) (τ r d : ℕ) (q : ι × Bool) : ℝ :=
  if q.2 then lev q.1 - pick (Granted o τ r d q.1) 0 (loss q.1) else pay q.1 - pick (Held o τ r d q.1) (cost q.1) 0

theorem left_true (o : Answers ι) (lev loss pay cost : ι → ℝ) (τ r d : ℕ) (i : ι) :
    left o lev loss pay cost τ r d (i, true) = lev i - pick (Granted o τ r d i) 0 (loss i) := rfl

theorem left_false (o : Answers ι) (lev loss pay cost : ι → ℝ) (τ r d : ℕ) (i : ι) :
    left o lev loss pay cost τ r d (i, false) = pay i - pick (Held o τ r d i) (cost i) 0 := rfl

variable {o} {P : Finset (ι × Bool)} {w : ι × Bool → ℝ} {lev loss pay cost : ι → ℝ}

theorem granted_iff (h : d + r ≤ τ) (i : ι) : Granted o τ r d i ↔ (o.yes i ∧ o.ans i ≤ τ) ∨ o.good i := by
  unfold Granted Held
  have h1 : min (o.ans i) d + r ≤ τ := (Nat.add_le_add_right (min_le_right _ _) r).trans h
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr h.1
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hy : o.yes i ∧ o.ans i ≤ d
      · exact Or.inl ⟨hy.1, hy.2.trans (by omega)⟩
      · exact Or.inr ⟨h, hy, h1⟩

theorem held_iff (h : d + r ≤ τ) (i : ι) : Held o τ r d i ↔ ¬ (o.yes i ∧ o.ans i ≤ d) :=
  ⟨fun H => H.1, fun H => ⟨H, (Nat.add_le_add_right (min_le_right _ _) r).trans h⟩⟩

theorem earlier_day_le (hc : ∀ i, 0 ≤ cost i) (hdd : d ≤ d') (h : d' + r ≤ τ) (q : ι × Bool) :
    left o lev loss pay cost τ r d q ≤ left o lev loss pay cost τ r d' q := by
  have h0 : d + r ≤ τ := by omega
  rcases q with ⟨i, _ | _⟩
  · rw [left_false, left_false, pick_congr (held_iff h0 i), pick_congr (held_iff h i)]
    refine sub_le_sub_left ?_ _
    by_cases h1 : o.yes i ∧ o.ans i ≤ d
    · rw [pick_neg (not_not.2 h1), pick_neg (not_not.2 ⟨h1.1, h1.2.trans hdd⟩)]
    · rw [pick_pos h1]
      by_cases h2 : o.yes i ∧ o.ans i ≤ d'
      · rw [pick_neg (not_not.2 h2)]; exact hc i
      · rw [pick_pos h2]
  · rw [left_true, left_true, pick_congr (granted_iff h0 i), pick_congr (granted_iff h i)]

theorem earlier_day_weak (hw : ∀ q ∈ P, 0 ≤ w q) (hc : ∀ i, 0 ≤ cost i) (hdd : d ≤ d') (h : d' + r ≤ τ) :
    Weak P w (left o lev loss pay cost τ r d') (left o lev loss pay cost τ r d) := fun _ hφ =>
  sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hφ.1 (earlier_day_le hc hdd h q)) (hw q hq)

theorem earlier_day_sup_iff (hw : ∀ q ∈ P, 0 ≤ w q) (hc : ∀ i, 0 ≤ cost i) (hdd : d ≤ d') (h : d' + r ≤ τ) :
    Sup P w (left o lev loss pay cost τ r d') (left o lev loss pay cost τ r d) ↔
      ∃ i, (i, false) ∈ P ∧ 0 < w (i, false) ∧ 0 < cost i ∧ o.yes i ∧ d < o.ans i ∧ o.ans i ≤ d' := by
  have h0 : d + r ≤ τ := by omega
  constructor
  · intro hS
    by_contra hno
    push Not at hno
    refine not_sup_of_same (fun q hq hne => ?_) hS
    have hpos : 0 < w q := (hw q hq).lt_of_ne' hne
    rcases q with ⟨i, _ | _⟩
    · rw [left_false, left_false, pick_congr (held_iff h0 i), pick_congr (held_iff h i)]
      congr 1
      by_cases h1 : o.yes i ∧ o.ans i ≤ d
      · rw [pick_neg (not_not.2 h1), pick_neg (not_not.2 ⟨h1.1, h1.2.trans hdd⟩)]
      · rw [pick_pos h1]
        by_cases h2 : o.yes i ∧ o.ans i ≤ d'
        · rw [pick_neg (not_not.2 h2)]
          rcases (hc i).eq_or_lt with e | e
          · exact e
          · exact absurd h2.2 (not_le.2 (hno i hq hpos e h2.1 (not_le.1 fun hh => h1 ⟨h2.1, hh⟩)))
        · rw [pick_pos h2]
    · rw [left_true, left_true, pick_congr (granted_iff h0 i), pick_congr (granted_iff h i)]
  · rintro ⟨i, hi, hwi, hci, hy, h1, h2⟩
    refine sup_of_le hw (fun q _ => earlier_day_le hc hdd h q) hi hwi ?_
    rw [left_false, left_false, pick_congr (held_iff h0 i), pick_congr (held_iff h i),
      pick_pos (fun hh : o.yes i ∧ o.ans i ≤ d => absurd hh.2 (not_le.2 h1)), pick_neg (not_not.2 ⟨hy, h2⟩)]
    linarith

theorem later_days_alike (h : τ < d + r) (h' : τ < d' + r) :
    left o lev loss pay cost τ r d = left o lev loss pay cost τ r d' := by
  have half : ∀ {d d' : ℕ}, τ < d + r → τ < d' + r → ∀ i, Held o τ r d i → Held o τ r d' i := by
    intro d d' h h' i ⟨h1, h2⟩
    have h3 : o.ans i + r ≤ τ := by
      rcases le_total (o.ans i) d with e | e
      · rwa [min_eq_left e] at h2
      · rw [min_eq_right e] at h2; omega
    exact ⟨fun hy => h1 ⟨hy.1, by omega⟩, (Nat.add_le_add_right (min_le_left _ _) r).trans h3⟩
  have hH : ∀ i, Held o τ r d i ↔ Held o τ r d' i := fun i => ⟨half h h' i, half h' h i⟩
  funext q
  rcases q with ⟨i, _ | _⟩
  · rw [left_false, left_false, pick_congr (hH i)]
  · rw [left_true, left_true]
    exact congrArg _ (pick_congr (or_congr_right (and_congr_right fun _ => hH i)))

def silent (o : Answers ι) (τ : ℕ) : Answers ι := ⟨fun _ => τ + 1, fun _ => False, o.good⟩

def refuses (o : Answers ι) (d : ℕ) : Answers ι := ⟨fun _ => d, fun _ => False, o.good⟩

noncomputable def unreviewed (o : Answers ι) (lev loss pay : ι → ℝ) (τ : ℕ) (q : ι × Bool) : ℝ :=
  if q.2 then lev q.1 - pick (o.yes q.1 ∧ o.ans q.1 ≤ τ) 0 (loss q.1) else pay q.1

theorem silence_is_refusal (h : d + r ≤ τ) (hdd : d ≤ d') :
    left (silent o τ) lev loss pay cost τ r d = left (refuses o d) lev loss pay cost τ r d' := by
  have hH : ∀ i, Held (silent o τ) τ r d i ↔ Held (refuses o d) τ r d' i := fun i => by
    unfold Held silent refuses
    simp only [false_and, not_false_eq_true, true_and]
    rw [min_eq_right (by omega : d ≤ τ + 1), min_eq_left hdd]
  funext q
  rcases q with ⟨i, _ | _⟩
  · rw [left_false, left_false, pick_congr (hH i)]
  · rw [left_true, left_true]
    refine congrArg _ (pick_congr ⟨fun hh => ?_, fun hh => ?_⟩)
    · rcases hh with hh | hh
      · exact absurd hh.1 id
      · exact Or.inr ⟨hh.1, (hH i).1 hh.2⟩
    · rcases hh with hh | hh
      · exact absurd hh.1 id
      · exact Or.inr ⟨hh.1, (hH i).2 hh.2⟩

theorem silence_escapes (h' : τ < d' + r) :
    left (silent o τ) lev loss pay cost τ r d' = unreviewed (refuses o d) lev loss pay τ := by
  have hH : ∀ i, ¬ Held (silent o τ) τ r d' i := fun i hh => by
    have h2 := hh.2
    unfold silent at h2
    simp only at h2
    rcases le_total (τ + 1) d' with e | e
    · rw [min_eq_left e] at h2; omega
    · rw [min_eq_right e] at h2; omega
  funext q
  rcases q with ⟨i, _ | _⟩
  · rw [left_false, pick_neg (hH i), sub_zero]; rfl
  · rw [left_true, pick_neg]
    · show _ = lev i - pick _ 0 (loss i)
      rw [pick_neg fun hh => hh.1]
    · rintro (hh | hh)
      · exact hh.1
      · exact hH i hh.2

theorem review_of_silence_iff (h : d + r ≤ τ) (h' : τ < d' + r) :
    Sup P w (left (silent o τ) lev loss pay cost τ r d) (left (silent o τ) lev loss pay cost τ r d') ↔
      Sup P w (left (refuses o d) lev loss pay cost τ r d') (unreviewed (refuses o d) lev loss pay τ) := by
  rw [silence_is_refusal h (by omega : d ≤ d'), silence_escapes (d := d) h']

section Limit

variable {κ : Type*} {Q : Finset κ} {Δ : Finset ℕ} {v heard unheard : κ → ℝ} {x : κ → ℕ} {L : ℕ}

noncomputable def byHanding (heard unheard : κ → ℝ) (x : κ → ℕ) (L : ℕ) (p : κ × ℕ) : ℝ :=
  if x p.1 ≤ L then heard p.1 else unheard p.1

noncomputable def byEntry (heard unheard : κ → ℝ) (x : κ → ℕ) (L : ℕ) (p : κ × ℕ) : ℝ :=
  if x p.1 + p.2 ≤ L then heard p.1 else unheard p.1

theorem handing_in_iff (hΔ : ∃ δ ∈ Δ, L < δ) :
    (∀ g : ℕ → ℕ → ℝ, (∀ y δ, 0 ≤ g y δ) →
        Weak (Q ×ˢ Δ) (fun p => v p.1 * g (x p.1) p.2) (byHanding heard unheard x L) (byEntry heard unheard x L)) ↔
      ∀ y ≤ L, Weak (Q.filter fun j => x j = y) v heard unheard := by
  classical
  constructor
  · intro H y hy φ hφ
    obtain ⟨δ, hδ, hlt⟩ := hΔ
    have h1 := H (fun y' δ' => if y' = y ∧ δ' = δ then 1 else 0) (fun y' δ' => by split_ifs <;> norm_num) φ hφ
    rw [sum_product, sum_product] at h1
    have e : ∀ (f : κ × ℕ → ℝ), ∑ j ∈ Q, ∑ δ' ∈ Δ, v j * (if x j = y ∧ δ' = δ then (1 : ℝ) else 0) * φ (f (j, δ')) =
        ∑ j ∈ Q.filter (fun j => x j = y), v j * φ (f (j, δ)) := fun f => by
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : x j = y
      · rw [ite_eq_left hj, sum_eq_single_of_mem δ hδ fun δ' _ hne => ?_]
        · rw [ite_eq_left ⟨hj, rfl⟩, mul_one]
        · rw [ite_eq_right fun h => hne h.2, mul_zero, zero_mul]
      · rw [ite_eq_right hj]
        exact sum_eq_zero fun δ' _ => by rw [ite_eq_right fun h => hj h.1, mul_zero, zero_mul]
    rw [e, e] at h1
    refine (le_of_eq ?_).trans (h1.trans (le_of_eq ?_)) <;> refine sum_congr rfl fun j hj => ?_
    · have hj := (mem_filter.1 hj).2
      unfold byEntry
      rw [ite_eq_right (by simp only [not_le]; omega)]
    · have hj := (mem_filter.1 hj).2
      unfold byHanding
      rw [ite_eq_left (by simp only; omega)]
  · intro H g hg φ hφ
    rw [← sub_nonneg, ← sum_sub_distrib, sum_product, sum_comm]
    refine sum_nonneg fun δ _ => ?_

    have e : ∑ j ∈ Q, (v j * g (x j) δ * φ (byHanding heard unheard x L (j, δ)) -
        v j * g (x j) δ * φ (byEntry heard unheard x L (j, δ))) =
        ∑ y ∈ (range (L + 1)).filter (fun y => L < y + δ), g y δ *
          (∑ j ∈ Q.filter (fun j => x j = y), v j * φ (heard j) - ∑ j ∈ Q.filter (fun j => x j = y),
            v j * φ (unheard j)) := by
      have e1 : ∀ y, g y δ * (∑ j ∈ Q.filter (fun j => x j = y), v j * φ (heard j) -
          ∑ j ∈ Q.filter (fun j => x j = y), v j * φ (unheard j)) =
          ∑ j ∈ Q, if x j = y then v j * g (x j) δ * (φ (heard j) - φ (unheard j)) else 0 := fun y => by
        rw [← sum_sub_distrib, mul_sum, sum_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : x j = y
        · rw [ite_eq_left hj, ite_eq_left hj, hj]; ring
        · rw [ite_eq_right hj, ite_eq_right hj]
      simp only [e1]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_ite_eq]
      unfold byHanding byEntry
      simp only [mem_filter, mem_range]
      by_cases h1 : x j ≤ L
      · by_cases h2 : x j + δ ≤ L
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right (by omega), sub_self]
        · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (by omega)]; ring
      · rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
    rw [e]
    refine sum_nonneg fun y hy => mul_nonneg (hg y δ) (sub_nonneg.2 (H y ?_ φ hφ))
    have := mem_range.1 (mem_filter.1 hy).1
    omega

end Limit

def exO : Answers (Fin 2) := ⟨![6, 11], ![True, False], ![False, True]⟩

example : Sup univ (fun _ => 1 / 4) (left exO (fun _ => 9) (fun _ => 8) (fun _ => 20) (fun _ => 1) 10 3 7)
    (left exO (fun _ => 9) (fun _ => 8) (fun _ => 20) (fun _ => 1) 10 3 5) :=
  (earlier_day_sup_iff (fun _ _ => by norm_num) (fun _ => by norm_num) (by norm_num) (by norm_num)).2
    ⟨0, mem_univ _, by norm_num, by norm_num, trivial, by simp [exO], by simp [exO]⟩

example : Sup (univ : Finset (Fin 2 × Bool)) (fun _ => 1 / 4)
    (left (silent exO 10) (fun _ => 9) (fun _ => 8) (fun _ => 20) (fun _ => 1) 10 3 7)
    (left (silent exO 10) (fun _ => 9) (fun _ => 8) (fun _ => 20) (fun _ => 1) 10 3 8) := by
  rw [review_of_silence_iff (by norm_num) (by norm_num)]
  have h1 : ∀ i b, left (refuses exO 7) (fun _ => 9) (fun _ => 8) (fun _ => 20) (fun _ => 1) 10 3 8 (i, b) =
      if b then (if i = 1 then 9 else 1) else 19 := by
    intro i b
    fin_cases i <;> cases b <;> simp [left, Granted, Held, refuses, exO] <;> norm_num
  have h2 : ∀ i b, unreviewed (refuses exO 7) (fun _ => (9 : ℝ)) (fun _ => 8) (fun _ => 20) 10 (i, b) =
      if b then 1 else 20 := by
    intro i b
    fin_cases i <;> cases b <;> simp [unreviewed, refuses] <;> norm_num
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [← univ_product_univ, sum_product, sum_product]
    simp only [Fin.sum_univ_two, Fintype.sum_bool, h1, h2]
    have h3 := Chooser.secant_le hφ (x₁ := 1) (y₁ := 9) (x₂ := 19) (y₂ := 20) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have h4 := hφ.1 (by norm_num : (19 : ℝ) ≤ 20)
    simp
    linarith
  · rw [← univ_product_univ, sum_product, sum_product]
    simp only [Fin.sum_univ_two, Fintype.sum_bool, h1, h2]
    norm_num

example (g : ℕ → ℕ → ℝ) (hg : ∀ y δ, 0 ≤ g y δ) :
    Weak ((univ : Finset Bool) ×ˢ range 9) (fun p => 1 * g ((fun _ => 4) p.1) p.2)
      (byHanding (fun b => if b then 8 else 9) (fun b => if b then 2 else 10) (fun _ => 4) 5)
      (byEntry (fun b => if b then 8 else 9) (fun b => if b then 2 else 10) (fun _ => 4) 5) := by
  refine (handing_in_iff (v := fun _ => 1) ⟨8, by simp, by norm_num⟩).2 (fun y _ φ hφ => ?_) g hg
  rw [sum_filter, sum_filter]
  simp only [Fintype.sum_bool]
  by_cases hy : 4 = y
  · simp only [hy, ite_true, one_mul]
    have h3 := Chooser.secant_le hφ (x₁ := 2) (y₁ := 8) (x₂ := 9) (y₂ := 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have h4 := hφ.1 (by norm_num : (9 : ℝ) ≤ 10)
    simp
    linarith
  · simp [hy]

end Lex.SilenceRefusal
