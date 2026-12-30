import Lex.OneHarm
import Lex.ClampedLeveling

namespace Lex.UnequalPayers

open Finset Contract FiniteLots

variable {κ ι : Type*} {I : Finset κ} {J : Finset ι} {w d g : κ → ℝ} {v y c : ι → ℝ}

def lostTo (J : Finset ι) (v y c : ι → ℝ) (z : ℝ) : ℝ := ∑ j ∈ J, v j * (min (y j) z - min (y j - c j) z)

def wonTo (I : Finset κ) (w d g : κ → ℝ) (z : ℝ) : ℝ := ∑ i ∈ I, w i * (min (d i + g i) z - min (d i) z)

def Accepted (I : Finset κ) (w d g : κ → ℝ) (J : Finset ι) (v y c : ι → ℝ) : Prop :=
  ∀ φ, Chooser φ → ∑ j ∈ J, v j * (φ (y j) - φ (y j - c j)) ≤ ∑ i ∈ I, w i * (φ (d i + g i) - φ (d i))

private theorem sum_table (φ : ℝ → ℝ) (a : κ → ℝ) (b : ι → ℝ) :
    ∑ k ∈ I.disjSum J, Sum.elim w v k * φ (Sum.elim a b k) = ∑ i ∈ I, w i * φ (a i) + ∑ j ∈ J, v j * φ (b j) := by
  rw [sum_disjSum]; rfl

theorem accepted_iff_weak : Accepted I w d g J v y c ↔
    Weak (I.disjSum J) (Sum.elim w v) (Sum.elim (fun i => d i + g i) fun j => y j - c j) (Sum.elim d y) := by
  refine forall₂_congr fun φ _ => ?_
  rw [sum_table, sum_table]
  simp only [mul_sub, sum_sub_distrib]
  constructor <;> intro h <;> linarith

private theorem at_level (z : ℝ) : (∑ k ∈ I.disjSum J, Sum.elim w v k * min (Sum.elim d y k) z ≤
    ∑ k ∈ I.disjSum J, Sum.elim w v k * min (Sum.elim (fun i => d i + g i) (fun j => y j - c j) k) z) ↔
    lostTo J v y c z ≤ wonTo I w d g z := by
  rw [sum_table (fun x => min x z), sum_table (fun x => min x z)]
  simp only [lostTo, wonTo, mul_sub, sum_sub_distrib]
  constructor <;> intro h <;> linarith

theorem accepted_iff_caps : Accepted I w d g J v y c ↔ ∀ z, lostTo J v y c z ≤ wonTo I w d g z := by
  rw [accepted_iff_weak, weak_iff_caps]
  exact forall_congr' at_level

theorem levels_iff (hw : ∀ i ∈ I, 0 < w i) (hv : ∀ j ∈ J, 0 < v j) : Accepted I w d g J v y c ↔
    (∀ i ∈ I, lostTo J v y c (d i) ≤ wonTo I w d g (d i)) ∧ ∀ j ∈ J, lostTo J v y c (y j) ≤ wonTo I w d g (y j) := by
  rw [accepted_iff_weak, OneHarm.weak_iff_levels]
  · constructor
    · exact fun h => ⟨fun i hi => (at_level _).1 (h (Sum.inl i) (inl_mem_disjSum.2 hi)),
        fun j hj => (at_level _).1 (h (Sum.inr j) (inr_mem_disjSum.2 hj))⟩
    · rintro ⟨h1, h2⟩ (i | j) hk
      · exact (at_level _).2 (h1 i (inl_mem_disjSum.1 hk))
      · exact (at_level _).2 (h2 j (inr_mem_disjSum.1 hk))
  · rintro (i | j) hk
    · exact hw i (inl_mem_disjSum.1 hk)
    · exact hv j (inr_mem_disjSum.1 hk)

theorem lostTo_of_le {z : ℝ} (hc : ∀ j ∈ J, 0 ≤ c j) (h : ∀ j ∈ J, z ≤ y j - c j) : lostTo J v y c z = 0 :=
  sum_eq_zero fun j hj => by rw [min_eq_right (h j hj), min_eq_right (by linarith [h j hj, hc j hj]), sub_self, mul_zero]

theorem lostTo_le (hv : ∀ j ∈ J, 0 ≤ v j) (hc : ∀ j ∈ J, 0 ≤ c j) (z : ℝ) : lostTo J v y c z ≤ ∑ j ∈ J, v j * c j :=
  sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (by
    have := hc j hj
    rcases le_total (y j) z with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]; linarith
    · rw [min_eq_right h]
      rcases le_total (y j - c j) z with h' | h'
      · rw [min_eq_left h']; linarith
      · rw [min_eq_right h']; linarith) (hv j hj)

theorem wonTo_mono (hw : ∀ i ∈ I, 0 ≤ w i) (hg : ∀ i ∈ I, 0 ≤ g i) : Monotone (wonTo I w d g) := fun z z' h =>
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (by
    have := hg i hi
    simp only [min_def]; split_ifs <;> linarith) (hw i hi)

theorem wonTo_nonneg (hw : ∀ i ∈ I, 0 ≤ w i) (hg : ∀ i ∈ I, 0 ≤ g i) (z : ℝ) : 0 ≤ wonTo I w d g z :=
  sum_nonneg fun i hi => mul_nonneg (hw i hi) (sub_nonneg.2 (min_le_min_right _ (by linarith [hg i hi])))

theorem payers_above_iff (hw : ∀ i ∈ I, 0 < w i) (hv : ∀ j ∈ J, 0 < v j) (hg : ∀ i ∈ I, 0 ≤ g i) (hc : ∀ j ∈ J, 0 ≤ c j)
    (above : ∀ i ∈ I, ∀ j ∈ J, d i ≤ y j - c j) :
    Accepted I w d g J v y c ↔ ∀ j ∈ J, lostTo J v y c (y j) ≤ wonTo I w d g (y j) := by
  rw [levels_iff hw hv]
  refine ⟨fun h => h.2, fun h => ⟨fun i hi => ?_, h⟩⟩
  rw [lostTo_of_le hc (above i hi)]
  exact wonTo_nonneg (fun i hi => (hw i hi).le) hg _

theorem one_protected_iff {p a G : ℝ} (hp : 0 < p) (hG : 0 ≤ G) (hv : ∀ j ∈ J, 0 < v j) (hc : ∀ j ∈ J, 0 < c j) :
    (∀ φ, Chooser φ → ∑ j ∈ J, v j * (φ (y j) - φ (y j - c j)) ≤ p * (φ (a + G) - φ a)) ↔
      (∀ j ∈ J, a ≤ y j - c j) ∧ ∀ k ∈ J, lostTo J v y c (y k) ≤ p * min G (y k - a) := by
  have e : (∀ φ, Chooser φ → ∑ j ∈ J, v j * (φ (y j) - φ (y j - c j)) ≤ p * (φ (a + G) - φ a)) ↔
      Accepted (univ : Finset Unit) (fun _ => p) (fun _ => a) (fun _ => G) J v y c :=
    forall₂_congr fun φ _ => by simp
  have won : ∀ z, a ≤ z → wonTo (univ : Finset Unit) (fun _ => p) (fun _ => a) (fun _ => G) z = p * min G (z - a) := fun z hz => by
    simp only [wonTo, univ_unique, sum_singleton]
    rw [min_eq_left hz, ← min_sub_sub_right, add_sub_cancel_left]
  have hc' : ∀ j ∈ J, 0 ≤ c j := fun j hj => (hc j hj).le
  constructor
  · intro H
    have H' := accepted_iff_caps.1 (e.1 H)
    have h1 : ∀ j ∈ J, a ≤ y j - c j := by
      by_contra hn
      push Not at hn
      obtain ⟨j, hj, hlt⟩ := hn
      have h0 := H' a
      rw [won a le_rfl, sub_self, min_eq_right hG, mul_zero] at h0
      refine absurd h0 (not_le.2 (sum_pos' (fun i hi => mul_nonneg (hv i hi).le (sub_nonneg.2 (min_le_min_right _ (by linarith [hc i hi]))))
        ⟨j, hj, mul_pos (hv j hj) (sub_pos.2 ?_)⟩))
      rw [min_eq_left hlt.le]
      exact lt_min (by linarith [hc j hj]) hlt
    exact ⟨h1, fun k hk => (H' _).trans_eq (won _ (by linarith [h1 k hk, hc k hk]))⟩
  · rintro ⟨h1, h2⟩
    exact e.2 ((payers_above_iff (fun _ _ => hp) hv (fun _ _ => hG) hc' fun _ _ => h1).2 fun k hk =>
      (h2 k hk).trans_eq (won _ (by linarith [h1 k hk, hc k hk])).symm)

theorem of_lowest_payer {m : ℝ} (hw : ∀ i ∈ I, 0 < w i) (hv : ∀ j ∈ J, 0 < v j) (hg : ∀ i ∈ I, 0 ≤ g i) (hc : ∀ j ∈ J, 0 ≤ c j)
    (above : ∀ i ∈ I, ∀ j ∈ J, d i ≤ y j - c j) (hm : ∀ j ∈ J, m ≤ y j) (h : ∑ j ∈ J, v j * c j ≤ wonTo I w d g m) :
    Accepted I w d g J v y c :=
  (payers_above_iff hw hv hg hc above).2 fun k hk =>
    (lostTo_le (fun j hj => (hv j hj).le) hc _).trans (h.trans (wonTo_mono (fun i hi => (hw i hi).le) hg (hm k hk)))

theorem one_level_iff {m : ℝ} (hJ : J.Nonempty) (hw : ∀ i ∈ I, 0 < w i) (hv : ∀ j ∈ J, 0 < v j) (hg : ∀ i ∈ I, 0 ≤ g i)
    (hc : ∀ j ∈ J, 0 ≤ c j) (above : ∀ i ∈ I, ∀ j ∈ J, d i ≤ m - c j) :
    Accepted I w d g J v (fun _ => m) c ↔ ∑ j ∈ J, v j * c j ≤ wonTo I w d g m := by
  refine ⟨fun h => ?_, of_lowest_payer hw hv hg hc above fun _ _ => le_rfl⟩
  obtain ⟨k, hk⟩ := hJ
  refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_)) (accepted_iff_caps.1 h m)
  rw [min_self, min_eq_left (by linarith [hc j hj]), sub_sub_cancel]

theorem high_payers_iff (hw : ∀ i ∈ I, 0 < w i) (hv : ∀ j ∈ J, 0 < v j) (hg : ∀ i ∈ I, 0 ≤ g i) (hc : ∀ j ∈ J, 0 ≤ c j)
    (above : ∀ i ∈ I, ∀ j ∈ J, d i ≤ y j - c j ∧ d i + g i ≤ y j) :
    Accepted I w d g J v y c ↔ ∑ j ∈ J, v j * c j ≤ ∑ i ∈ I, w i * g i := by
  refine ⟨fun h => by simpa using h id chooser_id, fun h => ?_⟩
  refine (payers_above_iff hw hv hg hc fun i hi j hj => (above i hi j hj).1).2 fun k hk =>
    (lostTo_le (fun j hj => (hv j hj).le) hc _).trans (h.trans_eq (sum_congr rfl fun i hi => ?_))
  have := above i hi k hk
  rw [min_eq_left this.2, min_eq_left (by linarith [hg i hi]), add_sub_cancel_left]

theorem superior_of_less (h : Accepted I w d g J v y c) (less : ∑ j ∈ J, v j * c j < ∑ i ∈ I, w i * g i) :
    Sup (I.disjSum J) (Sum.elim w v) (Sum.elim (fun i => d i + g i) fun j => y j - c j) (Sum.elim d y) := by
  refine ⟨accepted_iff_weak.1 h, id, chooser_id, ?_⟩
  rw [sum_table id, sum_table id]
  simp only [id, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  linarith

theorem highest_first {L : ℝ} (hv : ∀ j ∈ J, 0 ≤ v j) (hc : ∀ j ∈ J, 0 ≤ c j)
    (paid : ∑ j ∈ J, v j * (y j - min (y j) L) ≤ ∑ j ∈ J, v j * c j) (h : Accepted I w d g J v y c) :
    Accepted I w d g J v y fun j => y j - min (y j) L := by
  intro φ hφ
  refine le_trans ?_ (h φ hφ)
  by_cases hs : ∃ j ∈ J, 0 < v j ∧ y j - c j ≠ min (y j) L
  · have k := (ClampedLeveling.lower_highest_sup (x := fun j => y j - c j) (a := y) hv (fun j hj => by linarith [hc j hj])
      (by simp only [mul_sub, sum_sub_distrib] at paid ⊢; linarith) hs).1 φ hφ
    simp only [sub_sub_cancel, mul_sub, sum_sub_distrib]
    linarith
  · push Not at hs
    refine le_of_eq (sum_congr rfl fun j hj => ?_)
    rcases (hv j hj).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [sub_sub_cancel, hs j hj h0]

theorem some_division_iff {L R : ℝ} (hv : ∀ j ∈ J, 0 ≤ v j) (paid : ∑ j ∈ J, v j * (y j - min (y j) L) = R) :
    (∃ c : ι → ℝ, (∀ j ∈ J, 0 ≤ c j) ∧ R ≤ ∑ j ∈ J, v j * c j ∧ Accepted I w d g J v y c) ↔
      Accepted I w d g J v y fun j => y j - min (y j) L :=
  ⟨fun ⟨_, hc, hR, h⟩ => highest_first hv hc (paid.trans_le hR) h,
    fun h => ⟨_, fun _ _ => sub_nonneg.2 (min_le_left _ _), paid.ge, h⟩⟩

theorem top_levy_iff {L R : ℝ} (hw : ∀ i ∈ I, 0 < w i) (hv : ∀ j ∈ J, 0 < v j) (hg : ∀ i ∈ I, 0 ≤ g i)
    (paid : ∑ j ∈ J, v j * (y j - min (y j) L) = R) (carry : ∀ i ∈ I, d i + g i ≤ L) :
    Accepted I w d g J v y (fun j => y j - min (y j) L) ↔ R ≤ ∑ i ∈ I, w i * g i := by
  rw [← paid]
  refine ⟨fun h => by simpa using h id chooser_id, fun h => accepted_iff_caps.2 fun z => ?_⟩
  rcases le_total z L with hz | hz
  · refine le_trans (le_of_eq (sum_eq_zero fun j _ => ?_)) (wonTo_nonneg (fun i hi => (hw i hi).le) hg _)
    rw [sub_sub_cancel, min_assoc, min_eq_right hz, sub_self, mul_zero]
  · refine (lostTo_le (fun j hj => (hv j hj).le) (fun j _ => sub_nonneg.2 (min_le_left _ _)) _).trans
      (h.trans_eq (sum_congr rfl fun i hi => ?_))
    have h1 := carry i hi
    rw [min_eq_left (h1.trans hz), min_eq_left (by linarith [hg i hi]), add_sub_cancel_left]

section InContract

variable {W : World} {C : Contract W} {f h : C.State → W.Being → ℝ} {G : Finset W.Being}

theorem group_prefers_iff (out : ∀ s b, b ∉ G → f s b = h s b) : PrefersP C f h ↔ ∀ s₀, ∀ b₀ ∈ G,
    ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * min (h s b) (h s₀ b₀) ≤
      ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * min (f s b) (h s₀ b₀) := by
  rw [prefersP_iff (OneHarm.onLots_of_group out), OneHarm.weak_iff_levels fun q _ => mul_pos (C.prob_pos _) (C.chance_pos _)]
  simp only [sum_product]
  exact ⟨fun H s b hb => H (s, b) (mem_product.2 ⟨C.mem_states s, hb⟩), fun H q hq => H q.1 q.2 (mem_product.1 hq).2⟩

theorem group_superior {a b : C.Law} (out : ∀ s x, x ∉ G → C.welfare a s x = C.welfare b s x)
    (high : ∀ s, ∀ x ∈ G, ∀ s', ∀ x' ∈ G, C.welfare b s x < C.welfare a s x → C.welfare a s' x' < C.welfare b s' x' →
      C.welfare b s x ≤ C.welfare a s' x' ∧ C.welfare a s x ≤ C.welfare b s' x')
    (total : ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * C.welfare b q.1 q.2 <
      ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * C.welfare a q.1 q.2) :
    C.Superior a b ∧ (a ∈ C.feasible → ¬ C.Justified b) :=
  ExchangeMoves.superior_of_exchange (OneHarm.onLots_of_group out) (fun _ _ => (mul_pos (C.prob_pos _) (C.chance_pos _)).le)
    (fun _ hq _ hq' => high _ _ (mem_product.1 hq).2 _ _ (mem_product.1 hq').2) total.le (Or.inl total)

theorem rival_refused {a b : C.Law} {k : ℝ} {s₀ : C.State} {x₀ : W.Being} (h0 : C.welfare b s₀ x₀ < k)
    (hup : C.welfare b s₀ x₀ < C.welfare a s₀ x₀) (hk : ∀ s x, C.welfare a s x < C.welfare b s x → k ≤ C.welfare a s x) :
    ¬ C.Prefers b a := by
  refine not_prefers_of_cap k (fun s x => ?_) ⟨s₀, x₀, ?_⟩
  · rcases le_or_gt (C.welfare b s x) (C.welfare a s x) with h | h
    · exact min_le_min_right _ h
    · rw [min_eq_right (hk s x h)]; exact min_le_right _ _
  · rw [min_eq_left h0.le]; exact lt_min hup h0

end InContract

section Example

example : ∀ φ, Chooser φ → ∑ j : Fin 2, (1 : ℝ) * (φ (![4, 10] j) - φ (![4, 10] j - ![1, 3] j)) ≤ 1 * (φ (0 + 6) - φ 0) :=
  (one_protected_iff (J := univ) (v := fun _ => 1) (y := ![4, 10]) (c := ![1, 3]) one_pos (by norm_num) (fun _ _ => one_pos)
    fun j _ => by fin_cases j <;> norm_num).2 ⟨fun j _ => by fin_cases j <;> norm_num,
      fun k _ => by fin_cases k <;> norm_num [lostTo, Fin.sum_univ_two, min_def]⟩

example : ¬ Accepted (univ : Finset (Fin 1)) (fun _ => 1) (fun _ => 1) (fun _ => 6) (univ : Finset (Fin 2)) (fun _ => 1) (fun _ => 2)
    (fun _ => 1) := by
  rw [one_level_iff univ_nonempty (fun _ _ => one_pos) (fun _ _ => one_pos) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    fun _ _ _ _ => by norm_num]
  norm_num [wonTo]

example : ¬ Accepted (univ : Finset (Fin 1)) (fun _ => 1) (fun _ => 0) (fun _ => 3) (univ : Finset (Fin 3)) (fun _ => 1) ![2, 2, 10]
      ![3 / 2, 3 / 2, 0] ∧
    Accepted (univ : Finset (Fin 1)) (fun _ => 1) (fun _ => 0) (fun _ => 3) (univ : Finset (Fin 3)) (fun _ => 1) ![2, 2, 10]
      fun j => ![2, 2, 10] j - min (![2, 2, 10] j) 7 := by
  constructor
  · intro h
    have := accepted_iff_caps.1 h 2
    norm_num [lostTo, wonTo, Fin.sum_univ_three, min_def] at this
  · refine (top_levy_iff (R := 3) (fun _ _ => one_pos) (fun _ _ => one_pos) (fun _ _ => by norm_num) ?_ fun _ _ => by norm_num).2 (by simp)
    norm_num [Fin.sum_univ_three, min_def]

example : ∃ c : Fin 3 → ℝ, (∀ j ∈ (univ : Finset (Fin 3)), 0 ≤ c j) ∧ (3 : ℝ) ≤ ∑ j, 1 * c j ∧
    Accepted (univ : Finset (Fin 1)) (fun _ => 1) (fun _ => 0) (fun _ => 3) (univ : Finset (Fin 3)) (fun _ => 1) ![2, 2, 10] c := by
  have paid : ∑ j : Fin 3, (1 : ℝ) * (![2, 2, 10] j - min (![2, 2, 10] j) 7) = 3 := by norm_num [Fin.sum_univ_three, min_def]
  exact (some_division_iff (fun _ _ => zero_le_one) paid).2 ((top_levy_iff (fun _ _ => one_pos) (fun _ _ => one_pos)
    (fun _ _ => by norm_num) paid fun _ _ => by norm_num).2 (by simp))

def tab (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := (if l then ![4, 8, 4, 9, 9] else ![0, 9, 6, 9, 9]) b

example : (SmallTable.mk tab).Superior true false ∧ ¬ (SmallTable.mk tab).Prefers false true := by
  constructor
  · refine (group_superior (C := SmallTable.mk tab) (G := {0, 1, 2}) (fun s x hx => ?_) (fun s x hx s' x' hx' => ?_) ?_).1
    · fin_cases x <;> simp_all [tab]
    · fin_cases x <;> fin_cases x' <;> norm_num [tab]
    · rw [sum_product, sum_product]
      refine sum_lt_sum_of_nonempty ⟨(0 : Fin 3), (SmallTable.mk tab).mem_states _⟩ fun s _ => ?_
      rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, sum_insert (by decide), sum_insert (by decide), sum_singleton]
      norm_num [tab, SmallTable.mk]
  · exact rival_refused (C := SmallTable.mk tab) (k := 4) (s₀ := (0 : Fin 3)) (x₀ := (0 : Fin 5)) (by norm_num [tab]) (by norm_num [tab])
      fun s x => by fin_cases x <;> norm_num [tab]

end Example

end Lex.UnequalPayers
