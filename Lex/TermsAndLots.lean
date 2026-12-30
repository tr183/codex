import Lex.LossForLoss
import Lex.SureTable

namespace Lex.TermsAndLots

open Finset Contract FiniteLots

variable {a t k q x y H Ls Lm Ll : ℝ}

theorem term_iff (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (∀ φ, Chooser φ → (1 - t) * φ (a - Ls) + t * φ (a - Ll) ≤ φ (a - Lm)) ↔ Lm ≤ (1 - t) * Ls + t * Ll := by
  constructor
  · intro G
    have := G id chooser_id
    simp only [id] at this
    linarith
  · intro h φ hφ
    have key := hφ.2.2 (Set.mem_univ (a - Ls)) (Set.mem_univ (a - Ll)) (sub_nonneg.2 h1) h0 (by ring)
    simp only [smul_eq_mul] at key
    exact key.trans (hφ.1 (by linarith))

theorem lot_refused (h0 : 0 < t) (h1 : t ≤ 1) (longer : Lm < Ll) :
    ¬ ∀ φ, Chooser φ → φ (a - Lm) ≤ (1 - t) * φ (a - Ls) + t * φ (a - Ll) := fun G => by
  have g := G _ (chooser_min (a - Lm))
  rw [min_self, min_eq_left (by linarith : a - Ll ≤ a - Lm)] at g
  have h2 := mul_le_mul_of_nonneg_left (min_le_right (a - Ls) (a - Lm)) (sub_nonneg.2 h1)
  have h3 := mul_lt_mul_of_pos_left longer h0
  linarith

section Averaged

variable {ι : Type*} {P : Finset ι} {w l : ι → ℝ}

theorem averaged_cases (hw : ∀ i ∈ P, 0 < w i) (some : P.Nonempty) :
    (Lm < (1 - t) * Ls + t * Ll →
      Sup P w (fun i => l i - Lm) fun i => (1 - t) * (l i - Ls) + t * (l i - Ll)) ∧
    ((1 - t) * Ls + t * Ll < Lm →
      Sup P w (fun i => (1 - t) * (l i - Ls) + t * (l i - Ll)) fun i => l i - Lm) ∧
    (Lm = (1 - t) * Ls + t * Ll → (fun i => l i - Lm) = fun i => (1 - t) * (l i - Ls) + t * (l i - Ll)) := by
  have e : ∀ i, (1 - t) * (l i - Ls) + t * (l i - Ll) = l i - ((1 - t) * Ls + t * Ll) := fun i => by ring
  simp only [e]
  obtain ⟨i, hi⟩ := some
  refine ⟨fun h => ?_, fun h => ?_, fun h => by rw [h]⟩
  · exact sup_of_le (fun j hj => (hw j hj).le) (fun j _ => by linarith) hi (hw i hi) (by linarith)
  · exact sup_of_le (fun j hj => (hw j hj).le) (fun j _ => by linarith) hi (hw i hi) (by linarith)

theorem averaged_superior {W : World} {C : Contract W} {cap : W.Being → Prop} {term lot : C.Law} (hw : ∀ i ∈ P, 0 < w i)
    (some : P.Nonempty) (hL : OnLots C (C.apgProfile cap (C.welfare term)) (C.apgProfile cap (C.welfare lot)) P w
      (fun i => l i - Lm) fun i => (1 - t) * (l i - Ls) + t * (l i - Ll))
    (hL' : OnLots C (C.apgProfile cap (C.welfare lot)) (C.apgProfile cap (C.welfare term)) P w
      (fun i => (1 - t) * (l i - Ls) + t * (l i - Ll)) fun i => l i - Lm) :
    (Lm < (1 - t) * Ls + t * Ll → C.SuperiorAPG cap term lot) ∧ ((1 - t) * Ls + t * Ll < Lm → C.SuperiorAPG cap lot term) :=
  ⟨fun h => (superiorP_iff hL).2 ((averaged_cases hw some).1 h),
    fun h => (superiorP_iff hL').2 ((averaged_cases hw some).2.1 h)⟩

end Averaged

theorem record_iff (hk : 0 < k) (hq : 0 ≤ q) (hH : 0 ≤ H) :
    (∀ φ, Chooser φ → φ x + q * φ (y - H) + (1 - q) * φ y ≤ φ (x - k) + φ y) ↔
      y - H ≤ x - k ∧ k ≤ q * H ∧ k ≤ q * (x - (y - H)) := by
  have key := LossForLoss.loss_iff (p := 1) (a := x) (b := y) one_pos hq hk hH
  simp only [one_mul] at key
  rw [← key]
  exact forall₂_congr fun φ _ => by constructor <;> intro G <;> linarith

theorem record_tie_iff (hk : 0 < k) (hq : 0 < q) (hq1 : q ≤ 1) (hH : 0 ≤ H) (tie : q * H = k) :
    (∀ φ, Chooser φ → φ x + q * φ (y - H) + (1 - q) * φ y ≤ φ (x - k) + φ y) ↔ y ≤ x := by
  rw [record_iff hk hq.le hH]
  have small : k ≤ H := by rw [← tie]; exact mul_le_of_le_one_left hH hq1
  constructor
  · rintro ⟨-, -, h⟩
    have h2 : q * H ≤ q * (x - (y - H)) := by rw [tie]; exact h
    have := le_of_mul_le_mul_left h2 hq
    linarith
  · intro h
    refine ⟨by linarith, tie.ge, ?_⟩
    calc k = q * H := tie.symm
      _ ≤ q * (x - (y - H)) := mul_le_mul_of_nonneg_left (by linarith) hq.le

section Mix

variable {ι κ : Type*} {I : Finset ι} {J : Finset κ} {w l : ι → ℝ} {v z c c' : κ → ℝ} {p p' s s' : ℝ}

theorem cheaper_mix_sup (hw : ∀ i ∈ I, 0 ≤ w i) (hv : ∀ j ∈ J, 0 ≤ v j) (alike : p * s = p' * s')
    (cheaper : ∀ j ∈ J, c j ≤ c' j) {j : κ} (hj : j ∈ J) (hvj : 0 < v j) (less : c j < c' j) :
    Sup (I.disjSum J) (Sum.elim w v)
      (Sum.elim (fun i => p * (l i - s) + (1 - p) * l i) fun j => z j - c j)
      (Sum.elim (fun i => p' * (l i - s') + (1 - p') * l i) fun j => z j - c' j) := by
  have e : ∀ i, p * (l i - s) + (1 - p) * l i = p' * (l i - s') + (1 - p') * l i := fun i => by linear_combination -alike
  refine sup_of_le (j := Sum.inr j) (fun i hi => ?_) (fun i hi => ?_) (inr_mem_disjSum.2 hj) hvj ?_
  · rcases i with i | i
    · exact hw i (inl_mem_disjSum.1 hi)
    · exact hv i (inr_mem_disjSum.1 hi)
  · rcases i with i | i
    · exact (e i).ge
    · exact sub_le_sub_left (cheaper i (inr_mem_disjSum.1 hi)) _
  · exact sub_lt_sub_left less _

end Mix

theorem mixes_split : (∃ φ, Chooser φ ∧ 1 / 2 * φ (-2) + 1 / 2 * φ 0 + φ (5 - 1) < 1 / 4 * φ (-4) + 3 / 4 * φ 0 + φ 5) ∧
    ∃ φ, Chooser φ ∧ 1 / 4 * φ (-4) + 3 / 4 * φ 0 + φ 5 < 1 / 2 * φ (-2) + 1 / 2 * φ 0 + φ (5 - 1) :=
  ⟨⟨id, chooser_id, by norm_num⟩, _, chooser_min (-2), by norm_num⟩

example : (∀ φ, Chooser φ → (1 - 1 / 2) * φ (0 - 1) + 1 / 2 * φ (0 - 5) ≤ φ (0 - 3)) ∧
    (¬ ∀ φ, Chooser φ → (1 - 1 / 2) * φ (0 - 1) + 1 / 2 * φ (0 - 4) ≤ φ (0 - 3)) ∧
      ¬ ∀ φ, Chooser φ → φ (0 - 3) ≤ (1 - 1 / 2) * φ (0 - 1) + 1 / 2 * φ (0 - 4) :=
  ⟨(term_iff (by norm_num) (by norm_num)).2 (by norm_num),
    fun h => by have := (term_iff (by norm_num) (by norm_num)).1 h; norm_num at this,
    lot_refused (by norm_num) (by norm_num) (by norm_num)⟩

example : Sup univ (fun _ : Fin 2 => (1 : ℝ)) (fun i => (1 - 1 / 2) * (![0, 6] i - 1) + 1 / 2 * (![0, 6] i - 4))
      (fun i => ![0, 6] i - 3) ∧
    Sup univ (fun _ : Fin 2 => (1 : ℝ)) (fun i => ![0, 6] i - 3)
      fun i => (1 - 1 / 2) * (![0, 6] i - 1) + 1 / 2 * (![0, 6] i - 6) :=
  ⟨(averaged_cases (fun _ _ => one_pos) univ_nonempty).2.1 (by norm_num),
    (averaged_cases (fun _ _ => one_pos) univ_nonempty).1 (by norm_num)⟩

example : (∀ φ, Chooser φ → φ 6 + 1 / 10 * φ (5 - 10) + (1 - 1 / 10) * φ 5 ≤ φ (6 - 1) + φ 5) ∧
    ¬ ∀ φ, Chooser φ → φ 5 + 1 / 10 * φ (6 - 10) + (1 - 1 / 10) * φ 6 ≤ φ (5 - 1) + φ 6 :=
  ⟨(record_tie_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num), fun h => by
    have := (record_tie_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h
    norm_num at this⟩

example : Sup ((univ : Finset (Fin 1)).disjSum (univ : Finset (Fin 1))) (Sum.elim (fun _ => (1 : ℝ)) fun _ => 1)
    (Sum.elim (fun _ => 1 / 4 * ((0 : ℝ) - 4) + (1 - 1 / 4) * 0) fun _ => 5 - 0)
    (Sum.elim (fun _ => 1 / 2 * ((0 : ℝ) - 2) + (1 - 1 / 2) * 0) fun _ => 5 - 1) :=
  cheaper_mix_sup (l := fun _ => 0) (z := fun _ => 5) (c := fun _ => 0) (c' := fun _ => 1) (fun _ _ => zero_le_one)
    (fun _ _ => zero_le_one) (by norm_num) (fun _ _ => zero_le_one) (mem_univ 0) one_pos (by norm_num)

example : ∀ φ, Chooser φ → φ 9 + 1 / 2 * φ (5 - 5) + (1 - 1 / 2) * φ 5 ≤ φ (9 - 1) + φ 5 :=
  (record_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

noncomputable def exTerms (l : Bool) (b : Fin 5) : ℝ :=
  if l then ![0, 6, 1, 2, 3] b - 3 else (1 - 1 / 2) * (![0, 6, 1, 2, 3] b - 1) + 1 / 2 * (![0, 6, 1, 2, 3] b - 4)

theorem exTerms_term : exTerms true = fun b => ![0, 6, 1, 2, 3] b - 3 := funext fun _ => ite_eq_left rfl

theorem exTerms_lot : exTerms false = fun b => (1 - 1 / 2) * (![0, 6, 1, 2, 3] b - 1) + 1 / 2 * (![0, 6, 1, 2, 3] b - 4) :=
  funext fun _ => ite_eq_right Bool.false_ne_true

example (cap : Checks.TwoOffices.world.Being → Prop) : (SureTable.con exTerms).SuperiorAPG cap false true := by
  have h := SureTable.onLots (tab := exTerms) cap true false
  have h' := SureTable.onLots (tab := exTerms) cap false true
  rw [exTerms_term, exTerms_lot] at h h'
  exact (averaged_superior (fun _ _ => one_pos) univ_nonempty h h').2 (by norm_num)

end Lex.TermsAndLots
