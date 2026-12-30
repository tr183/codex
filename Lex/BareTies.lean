import Lex.ScarceLots
import Lex.EveryLot

namespace Lex.BareTies

open Finset Contract FiniteLots ScarceLots

section Many

variable {ι : Type*} [Fintype ι] {b g : ℝ} {p : ι → ℝ}

theorem even_sum [Nonempty ι] : ∑ _i : ι, (1 / Fintype.card ι : ℝ) = 1 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hn]

theorem level_even [Nonempty ι] (hg : 0 < g) :
    levelChances (fun _ : ι => b) g (b + g / Fintype.card ι) = fun _ => (1 / Fintype.card ι : ℝ) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  funext i
  unfold levelChances
  rw [show b + g / (Fintype.card ι : ℝ) - b = g / Fintype.card ι by ring, max_eq_left (div_pos hg hn).le]
  field_simp

theorem even_sup [Nonempty ι] (hg : 0 < g) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hne : p ≠ fun _ => (1 / Fintype.card ι : ℝ)) :
    Sup univ (fun _ : ι => 1) (fun _ => b + 1 / Fintype.card ι * g) (fun i => b + p i * g) := by
  have h := leveling_sup (b := fun _ : ι => b) (c := b + g / Fintype.card ι) hg (by rw [level_even hg]; exact even_sum)
    hp0 hp1 (by rw [level_even hg]; exact hne)
  rwa [level_even hg] at h

variable {W : World} {C : Contract W} {cap : W.Being → Prop} {law : (ι → ℝ) → C.Law}

theorem even_alone [Nonempty ι] (hg : 0 < g)
    (hL : ∀ p p' : ι → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, 0 ≤ p' i) → ∑ i, p' i = 1 →
      OnLots C (C.apgProfile cap (C.welfare (law p))) (C.apgProfile cap (C.welfare (law p'))) univ
        (fun _ : ι => 1) (fun i => b + p i * g) (fun i => b + p' i * g))
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    (∀ p', (∀ i, 0 ≤ p' i) → ∑ i, p' i = 1 → ¬ C.SuperiorAPG cap (law p') (law p)) ↔
      p = fun _ => (1 / Fintype.card ι : ℝ) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have e0 : ∀ _ : ι, (0 : ℝ) ≤ 1 / Fintype.card ι := fun _ => (div_pos one_pos hn).le
  constructor
  · intro h
    by_contra hne
    exact h _ e0 even_sum ((superiorP_iff (hL _ _ e0 even_sum hp0 hp1)).2 (even_sup hg hp0 hp1 hne))
  · rintro rfl p' h0 h1 hs
    have hs' := (superiorP_iff (hL _ _ h0 h1 hp0 hp1)).1 hs
    by_cases he : p' = fun _ => (1 / Fintype.card ι : ℝ)
    · rw [he] at hs'; exact not_sup_self hs'
    · exact (even_sup hg h0 h1 he).not_symm hs'

theorem even_never_beaten [Nonempty ι] [DecidableEq ι] (hg : 0 < g) (hp1 : ∑ i, p i = 1)
    (hne : p ≠ fun _ => (1 / Fintype.card ι : ℝ)) (b : ι → ℝ) :
    ∃ σ : Equiv.Perm ι, ¬ Weak univ (fun _ : ι => 1) (fun i => b (σ i) + p i * g)
      (fun i => b (σ i) + 1 / Fintype.card ι * g) := by
  obtain ⟨i, hi⟩ : ∃ i, p i < 1 / Fintype.card ι := by
    by_contra hc
    push Not at hc
    have h := (sum_eq_sum_iff_of_le fun i _ => hc i).1 (by rw [hp1]; exact even_sum)
    exact hne (funext fun i => (h i (mem_univ i)).symm)
  obtain ⟨m, -, hm⟩ := univ.exists_min_image b ⟨i, mem_univ i⟩
  refine ⟨Equiv.swap i m, fun h => ?_⟩
  have h1 := weak_iff_caps.1 h (b m + 1 / Fintype.card ι * g)
  simp only [one_mul] at h1
  refine absurd h1 (not_le.2 (sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, ?_⟩))
  · exact (min_le_right _ _).trans (le_min (by linarith [hm (Equiv.swap i m j) (mem_univ _)]) le_rfl)
  · rw [Equiv.swap_apply_left, min_self]
    exact (min_le_left _ _).trans_lt (by nlinarith)

end Many

section Two

variable {b g D p q : ℝ}

def BeatsInAll (b g D q p : ℝ) : Prop :=
  ∀ e, |e| ≤ D → Sup univ (fun _ => 1) (pair b e g q) (pair b e g p)

theorem kept_iff (hg : 0 < g) (hD : 0 ≤ D) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (∀ q ∈ Set.Icc (0 : ℝ) 1, ¬ BeatsInAll b g D q p) ↔ |p - 1 / 2| ≤ D / (2 * g) := by
  have hg2 : 0 < 2 * g := by linarith
  have e1 : D / (2 * g) * (2 * g) = D := div_mul_cancel₀ _ hg2.ne'
  have h0 : 0 ≤ D / (2 * g) := div_nonneg hD hg2.le
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rcases le_or_gt (1 / 2) p with hp2 | hp2
    · rw [abs_of_nonneg (by linarith)] at hc
      refine h (1 / 2 + D / (2 * g)) ⟨by linarith, by linarith [hp.2]⟩ fun e he => past_sup hg (by linarith) ?_
      have := (abs_le.1 he).2
      nlinarith
    · rw [abs_of_neg (by linarith)] at hc
      refine h (1 / 2 - D / (2 * g)) ⟨by linarith [hp.1], by linarith⟩ fun e he => closer_sup hg (by linarith) ?_
      have := (abs_le.1 he).1
      nlinarith
  · intro h q _ hq
    obtain ⟨h1, h2⟩ := abs_le.1 h
    rcases lt_trichotomy q p with hlt | rfl | hlt
    · refine (closer_sup (b := b) (d := D) hg hlt ?_).not_symm (hq D (abs_of_nonneg hD).le)
      nlinarith
    · exact not_sup_self (hq 0 (by rw [abs_zero]; exact hD))
    · refine (past_sup (b := b) (d := -D) hg hlt ?_).not_symm (hq (-D) (by rw [abs_neg, abs_of_nonneg hD]))
      nlinarith

theorem even_kept (hg : 0 < g) (hD : 0 ≤ D) : ∀ q ∈ Set.Icc (0 : ℝ) 1, ¬ BeatsInAll b g D q (1 / 2) :=
  (kept_iff hg hD ⟨by norm_num, by norm_num⟩).2 (by rw [sub_self, abs_zero]; positivity)

theorem pick_kept_iff (hg : 0 < g) (hD : 0 ≤ D) (hp : p = 0 ∨ p = 1) :
    (∀ q ∈ Set.Icc (0 : ℝ) 1, ¬ BeatsInAll b g D q p) ↔ g ≤ D := by
  have e : |p - 1 / 2| = 1 / 2 := by rcases hp with rfl | rfl <;> norm_num [abs_of_neg, abs_of_pos]
  rw [kept_iff hg hD (by rcases hp with rfl | rfl <;> norm_num), e, div_le_div_iff₀ two_pos (by linarith)]
  constructor <;> intro h <;> linarith

theorem only_even_iff (hg : 0 < g) (hD : 0 ≤ D) :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, (∀ q ∈ Set.Icc (0 : ℝ) 1, ¬ BeatsInAll b g D q p) → p = 1 / 2) ↔ D = 0 := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hne)
    have hx : 0 < min (1 / 2) (D / (2 * g)) := lt_min (by norm_num) (div_pos hpos (by linarith))
    have hm : (1 / 2 + min (1 / 2) (D / (2 * g))) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith, by linarith [min_le_left (1 / 2) (D / (2 * g))]⟩
    have := h _ hm ((kept_iff hg hD hm).2 (by rw [add_sub_cancel_left, abs_of_pos hx]; exact min_le_right _ _))
    linarith
  · rintro rfl p hp h
    have h' := (kept_iff hg le_rfl hp).1 h
    rw [zero_div] at h'
    linarith [abs_eq_zero.1 (le_antisymm h' (abs_nonneg _))]

end Two

section Limits

theorem even_beaten_of_known {b d g : ℝ} (hg : 0 < g) (hd : 0 < d) :
    Sup univ (fun _ => 1) (pair b d g (toLower d g)) (pair b d g (1 / 2)) := by
  refine two_sup hg (by norm_num) (ne_of_lt ?_)
  exact lt_min (by norm_num) (by have := div_pos hd (by linarith : (0 : ℝ) < 2 * g); linarith)

theorem reading_beats_even {b g e : ℝ} (hg : 0 < g) (he : e ≠ 0) :
    ∃ q ∈ Set.Icc (0 : ℝ) 1, Sup univ (fun _ => 1) (pair b e g q) (pair b e g (1 / 2)) := by
  have h2 : 0 < 2 * g := by linarith
  have e1 : e / (2 * g) * (2 * g) = e := div_mul_cancel₀ _ h2.ne'
  rcases lt_or_gt_of_ne he with h | h
  · have hneg : e / (2 * g) < 0 := div_neg_of_neg_of_pos h h2
    refine ⟨max 0 (1 / 2 + e / (2 * g)), ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩, past_sup hg (max_lt (by norm_num) (by linarith)) ?_⟩
    have := le_max_right 0 (1 / 2 + e / (2 * g))
    nlinarith
  · have hpos : 0 < e / (2 * g) := div_pos h h2
    refine ⟨min 1 (1 / 2 + e / (2 * g)), ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩, closer_sup hg (lt_min (by norm_num) (by linarith)) ?_⟩
    have := min_le_right 1 (1 / 2 + e / (2 * g))
    nlinarith

def three (p : Fin 3 → ℝ) : Fin 2 → ℝ := ![10 * p 0 + 4 * p 2, 10 * p 1 + 4 * p 2]

theorem even_of_three_beaten :
    Sup univ (fun _ => 1) (three ![1 / 2, 1 / 2, 0]) (three fun _ => 1 / 3) := by
  rw [sup_iff_caps]
  simp only [one_mul, Fin.sum_univ_two, three]
  refine ⟨fun k => ?_, 5, by norm_num⟩
  have h : ∀ x y : ℝ, x ≤ y → min x k ≤ min y k := fun x y h => min_le_min_right k h
  refine add_le_add (h _ _ ?_) (h _ _ ?_) <;> norm_num

theorem none_beats :
    ¬ Sup univ (fun _ => 1) (three ![1, 0, 0]) (three ![0, 0, 1]) ∧ ¬ Sup univ (fun _ => 1) (three ![0, 0, 1]) (three ![1, 0, 0]) ∧
    ¬ Sup univ (fun _ => 1) (three ![0, 1, 0]) (three ![0, 0, 1]) ∧ ¬ Sup univ (fun _ => 1) (three ![0, 0, 1]) (three ![0, 1, 0]) ∧
    ¬ Sup univ (fun _ => 1) (three ![1, 0, 0]) (three ![0, 1, 0]) ∧ ¬ Sup univ (fun _ => 1) (three ![0, 1, 0]) (three ![1, 0, 0]) := by
  have s : ∀ {x y : Fin 2 → ℝ}, (∃ k, ∑ i, min (x i) k < ∑ i, min (y i) k) → ¬ Sup univ (fun _ => 1) x y := by
    rintro x y ⟨k, hk⟩ h
    have := (sup_iff_caps.1 h).1 k
    simp only [one_mul] at this
    linarith
  refine ⟨s ⟨4, ?_⟩, s ⟨10, ?_⟩, s ⟨4, ?_⟩, s ⟨10, ?_⟩, fun h => ?_, fun h => ?_⟩
  · norm_num [three]
  · norm_num [three]
  · norm_num [three]
  · norm_num [three]
  · obtain ⟨k, hk⟩ := (sup_iff_caps.1 h).2
    simp [three] at hk; linarith
  · obtain ⟨k, hk⟩ := (sup_iff_caps.1 h).2
    simp [three] at hk; linarith

theorem average_not_enough :
    ¬ Sup univ (fun _ => 1) (![5 + 1, 5 + 1, 0 + 1, 10 + 1] : Fin 4 → ℝ) ![5, 5, 0 + 2, 10 + 2] := by
  intro h
  have := (sup_iff_caps.1 h).1 2
  simp [Fin.sum_univ_four] at this
  norm_num at this

theorem even_of_matched {J : Type*} [Fintype J] [Nonempty J] {b g : J → ℝ} {p : ℝ} (hg : ∀ j, 0 < g j) (hp : p ≠ 1 / 2) :
    Sup univ (fun _ : J × Fin 2 => 1) (fun x => b x.1 + 1 / 2 * g x.1) (fun x => b x.1 + (if x.2 = 0 then p else 1 - p) * g x.1) := by
  rw [sup_iff_caps]
  simp only [one_mul, Fintype.sum_prod_type, Fin.sum_univ_two]
  have key : ∀ j k, min (b j + p * g j) k + min (b j + (1 - p) * g j) k ≤ min (b j + 1 / 2 * g j) k + min (b j + 1 / 2 * g j) k := by
    intro j k
    rcases min_cases (b j + p * g j) k with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;> rcases min_cases (b j + (1 - p) * g j) k with ⟨e2, f2⟩ | ⟨e2, f2⟩ <;>
      rcases min_cases (b j + 1 / 2 * g j) k with ⟨e3, f3⟩ | ⟨e3, f3⟩ <;> rw [e1, e2, e3] <;> nlinarith
  refine ⟨fun k => sum_le_sum fun j _ => by simpa using key j k, ?_⟩
  obtain ⟨j0⟩ := ‹Nonempty J›
  refine ⟨b j0 + 1 / 2 * g j0, sum_lt_sum (fun j _ => by simpa using key j _) ⟨j0, mem_univ _, ?_⟩⟩
  have := hg j0
  simp only [ite_true, one_ne_zero, ite_false, min_self]
  rcases lt_or_gt_of_ne hp with h | h
  · have h1 : b j0 + p * g j0 < b j0 + 1 / 2 * g j0 := by nlinarith
    have := min_le_right (b j0 + (1 - p) * g j0) (b j0 + 1 / 2 * g j0)
    have := min_le_left (b j0 + p * g j0) (b j0 + 1 / 2 * g j0)
    linarith
  · have h1 : b j0 + (1 - p) * g j0 < b j0 + 1 / 2 * g j0 := by nlinarith
    have := min_le_left (b j0 + (1 - p) * g j0) (b j0 + 1 / 2 * g j0)
    have := min_le_right (b j0 + p * g j0) (b j0 + 1 / 2 * g j0)
    linarith

end Limits

namespace Example

open Checks.TwoOffices (world)

noncomputable def tab (p : Fin 3 → ℝ) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then 0 + p 0 * 3 else if b = 1 then 0 + p 1 * 3 else if b = 2 then 0 + p 2 * 3 else 0

theorem lots (cap : world.Being → Prop) (p p' : Fin 3 → ℝ) :
    OnLots (SmallTable.mk tab) ((SmallTable.mk tab).apgProfile cap ((SmallTable.mk tab).welfare p))
      ((SmallTable.mk tab).apgProfile cap ((SmallTable.mk tab).welfare p')) univ (fun _ : Fin 3 => 1)
      (fun i => 0 + p i * 3) (fun i => 0 + p' i * 3) := by
  rw [EveryLot.apg, EveryLot.apg]
  have key : ∀ (p : Fin 3 → ℝ) (φ : ℝ → ℝ) T, (SmallTable.mk tab).valueP T φ ((SmallTable.mk tab).welfare p) =
      3 * ∑ i, 1 * φ (0 + p i * 3) + 6 * φ 0 := fun p φ T => by
    refine (SmallTable.valueP_eq T φ (tab p)).trans ?_
    simp only [Fin.sum_univ_three, Fin.sum_univ_five]
    simp [tab]
    ring
  exact ⟨fun _ => 3, fun _ φ => 6 * φ 0, Filter.Eventually.of_forall fun T => ⟨three_pos, fun φ => ⟨key p φ T, key p' φ T⟩⟩⟩

example (cap : world.Being → Prop) {p : Fin 3 → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    (∀ p', (∀ i, 0 ≤ p' i) → ∑ i, p' i = 1 → ¬ (SmallTable.mk tab).SuperiorAPG cap p' p) ↔
      p = fun _ => (1 / Fintype.card (Fin 3) : ℝ) :=
  even_alone (C := SmallTable.mk tab) (cap := cap) (b := 0) (g := 3) (law := fun p => p) three_pos (fun p p' _ _ _ _ => lots cap p p') hp0 hp1

example (cap : world.Being → Prop) :
    (SmallTable.mk tab).SuperiorAPG cap (fun _ => (1 / Fintype.card (Fin 3) : ℝ)) (![1, 0, 0] : Fin 3 → ℝ) :=
  (superiorP_iff (lots cap _ _)).2 (even_sup (b := 0) (g := 3) three_pos (by intro i; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three])
    fun h => by have := congrFun h 0; norm_num at this)

example : (∀ q ∈ Set.Icc (0 : ℝ) 1, ¬ BeatsInAll 10 4 1 q (5 / 8)) ∧ ¬ (∀ q ∈ Set.Icc (0 : ℝ) 1, ¬ BeatsInAll 10 4 1 q (6 / 8)) ∧
    ¬ (∀ q ∈ Set.Icc (0 : ℝ) 1, ¬ BeatsInAll 10 4 1 q 0) :=
  ⟨(kept_iff four_pos zero_le_one ⟨by norm_num, by norm_num⟩).2 (by norm_num [abs_of_pos]),
    fun h => absurd ((kept_iff four_pos zero_le_one ⟨by norm_num, by norm_num⟩).1 h) (by norm_num [abs_of_pos]),
    fun h => absurd ((pick_kept_iff four_pos zero_le_one (Or.inl rfl)).1 h) (by norm_num)⟩

end Example

namespace ThreeLaws

open Checks.TwoOffices (world)

noncomputable def tab (p : Fin 3 → ℝ) (_ : Fin 3) (b : Fin 5) : ℝ := if b = 0 then three p 0 else if b = 1 then three p 1 else 0

theorem lots (cap : world.Being → Prop) (p p' : Fin 3 → ℝ) :
    OnLots (SmallTable.mk tab) ((SmallTable.mk tab).apgProfile cap ((SmallTable.mk tab).welfare p))
      ((SmallTable.mk tab).apgProfile cap ((SmallTable.mk tab).welfare p')) univ (fun _ : Fin 2 => 1) (three p) (three p') := by
  rw [EveryLot.apg, EveryLot.apg]
  have key : ∀ (p : Fin 3 → ℝ) (φ : ℝ → ℝ) T, (SmallTable.mk tab).valueP T φ ((SmallTable.mk tab).welfare p) =
      3 * ∑ i, 1 * φ (three p i) + 9 * φ 0 := fun p φ T => by
    refine (SmallTable.valueP_eq T φ (tab p)).trans ?_
    simp only [Fin.sum_univ_three, Fin.sum_univ_five, Fin.sum_univ_two]
    simp [tab]
    ring
  exact ⟨fun _ => 3, fun _ φ => 9 * φ 0, Filter.Eventually.of_forall fun T => ⟨three_pos, fun φ => ⟨key p φ T, key p' φ T⟩⟩⟩

theorem even_of_three_beaten_in_contract (cap : world.Being → Prop) :
    (SmallTable.mk tab).SuperiorAPG cap (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) (fun _ => 1 / 3 : Fin 3 → ℝ) :=
  (superiorP_iff (lots cap _ _)).2 even_of_three_beaten

end ThreeLaws

end Lex.BareTies

#print axioms Lex.BareTies.even_sup
#print axioms Lex.BareTies.even_alone
#print axioms Lex.BareTies.even_never_beaten
#print axioms Lex.BareTies.kept_iff
#print axioms Lex.BareTies.pick_kept_iff
#print axioms Lex.BareTies.only_even_iff
#print axioms Lex.BareTies.even_beaten_of_known
#print axioms Lex.BareTies.reading_beats_even
#print axioms Lex.BareTies.even_of_three_beaten
#print axioms Lex.BareTies.none_beats
#print axioms Lex.BareTies.average_not_enough
#print axioms Lex.BareTies.even_of_matched
#print axioms Lex.BareTies.ThreeLaws.even_of_three_beaten_in_contract
