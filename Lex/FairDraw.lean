import Lex.OneGainsOneLoses

namespace Lex.FairDraw

open Finset Contract FiniteLots

variable {ι β : Type*} {P : Finset ι} {S : Finset β} {w q : ι → ℝ} {e L R M c μ : ℝ}

noncomputable def val (e : ℝ) (q : ι → ℝ) (x : ℝ) (i : ι) : ℝ := e - |x - q i|

theorem draw_is_its_mean {i : ι} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hLR : L ≤ R) (h : q i ≤ L ∨ R ≤ q i) :
    t * val e q L i + (1 - t) * val e q R i = val e q (t * L + (1 - t) * R) i := by
  have h2 : L ≤ t * L + (1 - t) * R := by nlinarith
  have h3 : t * L + (1 - t) * R ≤ R := by nlinarith
  unfold val
  rcases h with h | h
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring

structure Best (P : Finset ι) (w q : ι → ℝ) (e M c : ℝ) : Prop where
  top : ∀ i ∈ P, val e q M i ≤ c
  total : ∀ x, ∑ i ∈ P, w i * val e q x i ≤ ∑ i ∈ P, w i * val e q M i
  strict : ∀ x, x ≠ M → ∑ i ∈ P, w i * min (val e q x i) c < ∑ i ∈ P, w i * val e q M i

structure Tied (P : Finset ι) (w q : ι → ℝ) (L R : ℝ) : Prop where
  lt : L < R
  side : ∀ i ∈ P, q i ≤ L ∨ R ≤ q i
  even : ∑ i ∈ P, (if q i ≤ L then w i else -w i) = 0
  low : ∃ i ∈ P, q i = L
  high : ∃ i ∈ P, q i = R

private noncomputable def bound (e : ℝ) (q : ι → ℝ) (L x : ℝ) (i : ι) : ℝ := e - if q i ≤ L then x - q i else q i - x

private theorem le_bound (x : ℝ) (i : ι) : val e q x i ≤ bound e q L x i := by
  unfold val bound
  split_ifs
  · linarith [le_abs_self (x - q i)]
  · linarith [neg_abs_le (x - q i)]

private theorem bound_total (h : Tied P w q L R) (x y : ℝ) : ∑ i ∈ P, w i * bound e q L x i = ∑ i ∈ P, w i * bound e q L y i := by
  have : ∑ i ∈ P, w i * bound e q L x i - ∑ i ∈ P, w i * bound e q L y i = (y - x) * ∑ i ∈ P, (if q i ≤ L then w i else -w i) := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold bound; split_ifs <;> ring
  rw [h.even, mul_zero] at this
  linarith

theorem tied (hw : ∀ i ∈ P, 0 < w i) (h : Tied P w q L R) : Best P w q e ((L + R) / 2) (e - (R - L) / 2) := by
  have hlt := h.lt
  have at_mid : ∀ i ∈ P, val e q ((L + R) / 2) i = bound e q L ((L + R) / 2) i := fun i hi => by
    unfold val bound
    split_ifs with h1
    · rw [abs_of_nonneg (by linarith)]
    · have := (h.side i hi).resolve_left h1
      rw [abs_of_nonpos (by linarith), neg_sub]
  have mid : ∑ i ∈ P, w i * val e q ((L + R) / 2) i = ∑ i ∈ P, w i * bound e q L ((L + R) / 2) i := sum_congr rfl fun i hi => by rw [at_mid i hi]
  refine ⟨fun i hi => ?_, fun x => ?_, fun x hx => ?_⟩
  · unfold val
    rcases h.side i hi with h1 | h1
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [mid, ← bound_total h x]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le_bound x i) (hw i hi).le
  · rw [mid, ← bound_total h x]
    obtain ⟨j, hj, hs⟩ : ∃ j ∈ P, e - (R - L) / 2 < bound e q L x j := by
      rcases lt_or_gt_of_ne hx with h1 | h1
      · obtain ⟨j, hj, hq⟩ := h.low
        refine ⟨j, hj, ?_⟩
        unfold bound; rw [ite_eq_left hq.le, hq]; linarith
      · obtain ⟨j, hj, hq⟩ := h.high
        refine ⟨j, hj, ?_⟩
        unfold bound; rw [ite_eq_right (by rw [hq]; exact not_le.2 hlt), hq]; linarith
    exact sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (le_bound x i)) (hw i hi).le) ⟨j, hj, mul_lt_mul_of_pos_left ((min_le_right _ _).trans_lt hs) (hw j hj)⟩

theorem single (hw : ∀ i ∈ P, 0 < w i) (up : 0 < ∑ i ∈ P, (if q i ≤ μ then w i else -w i)) (down : 0 < ∑ i ∈ P, (if μ ≤ q i then w i else -w i)) : Best P w q e μ e := by
  have key : ∀ x, x ≠ μ → ∑ i ∈ P, w i * val e q x i < ∑ i ∈ P, w i * val e q μ i := fun x hx => by
    rcases lt_or_gt_of_ne hx with h | h
    · have h1 : ∑ i ∈ P, w i * val e q x i ≤ ∑ i ∈ P, w i * val e q μ i - (μ - x) * ∑ i ∈ P, (if μ ≤ q i then w i else -w i) := by
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_le_sum fun i hi => ?_
        have := hw i hi
        unfold val
        split_ifs with h2
        · rw [abs_of_nonpos (by linarith : x - q i ≤ 0), abs_of_nonpos (by linarith : μ - q i ≤ 0)]; exact le_of_eq (by ring)
        · rw [abs_of_pos (by linarith : 0 < μ - q i)]; nlinarith [le_abs_self (x - q i)]
      nlinarith [mul_pos (sub_pos.2 h) down]
    · have h1 : ∑ i ∈ P, w i * val e q x i ≤ ∑ i ∈ P, w i * val e q μ i - (x - μ) * ∑ i ∈ P, (if q i ≤ μ then w i else -w i) := by
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_le_sum fun i hi => ?_
        have := hw i hi
        unfold val
        split_ifs with h2
        · rw [abs_of_nonneg (by linarith : 0 ≤ x - q i), abs_of_nonneg (by linarith : 0 ≤ μ - q i)]; exact le_of_eq (by ring)
        · rw [abs_of_neg (by linarith : μ - q i < 0)]; nlinarith [neg_abs_le (x - q i)]
      nlinarith [mul_pos (sub_pos.2 h) up]
  refine ⟨fun i _ => by unfold val; linarith [abs_nonneg (μ - q i)], fun x => ?_, fun x hx => ?_⟩
  · rcases eq_or_ne x μ with rfl | hx
    · exact le_rfl
    · exact (key x hx).le
  · exact (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i hi).le).trans_lt (key x hx)

theorem not_outdone {π : β → ℝ} {peak : β → ι → ℝ} {lev mid top f : β → ℝ} (hπ : ∀ b ∈ S, 0 < π b) (hw : ∀ i ∈ P, 0 < w i) (best : ∀ b ∈ S, Best P w (peak b) (lev b) (mid b) (top b))
    (departs : ∃ b ∈ S, f b ≠ mid b) :
    ¬ Weak (S ×ˢ P) (fun r => π r.1 * w r.2) (fun r => val (lev r.1) (peak r.1) (f r.1) r.2) fun r => val (lev r.1) (peak r.1) (mid r.1) r.2 := by
  classical
  obtain ⟨b₀, hb₀, hmax⟩ := exists_max_image (S.filter fun b => f b ≠ mid b) top (by obtain ⟨b, hb, h⟩ := departs; exact ⟨b, mem_filter.2 ⟨hb, h⟩⟩)
  obtain ⟨hbS, hne⟩ := mem_filter.1 hb₀
  intro hW
  have h := hW _ (chooser_min (top b₀))
  have form : ∀ g : β → ℝ, ∑ r ∈ S ×ˢ P, π r.1 * w r.2 * min (val (lev r.1) (peak r.1) (g r.1) r.2) (top b₀) = ∑ b ∈ S, π b * ∑ i ∈ P, w i * min (val (lev b) (peak b) (g b) i) (top b₀) := fun g => by
    rw [sum_product]; exact sum_congr rfl fun b _ => by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [form, form] at h
  have capped : ∀ b ∈ S, f b ≠ mid b → ∑ i ∈ P, w i * min (val (lev b) (peak b) (mid b) i) (top b₀) = ∑ i ∈ P, w i * val (lev b) (peak b) (mid b) i := fun b hb hd =>
    sum_congr rfl fun i hi => by rw [min_eq_left (((best b hb).top i hi).trans (hmax b (mem_filter.2 ⟨hb, hd⟩)))]
  refine absurd h (not_le.2 (sum_lt_sum (fun b hb => mul_le_mul_of_nonneg_left ?_ (hπ b hb).le) ⟨b₀, hbS, mul_lt_mul_of_pos_left ?_ (hπ b₀ hbS)⟩))
  · by_cases hd : f b = mid b
    · rw [hd]
    · rw [capped b hb hd]
      exact (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i hi).le).trans ((best b hb).total _)
  · rw [capped b₀ hbS hne]
    exact (best b₀ hbS).strict _ hne

theorem middle_iff {a x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : (∀ φ, Chooser φ → φ (a - y) + φ a ≤ φ (a - x) + φ (a - x)) ↔ 2 * x ≤ y := by
  have h := OneGainsOneLoses.equal_sides (a := a - y) (g := y - x) (b := a - x) (d := x) (by linarith) hx
  rw [show a - x + x = a by ring, show a - y + (y - x) = a - x by ring] at h
  rw [h]
  exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith, by linarith⟩⟩

theorem slower_loss : (¬ ∀ φ, Chooser φ → φ (0 - 7 / 5) + φ 0 ≤ φ (0 - 1) + φ (0 - 1)) ∧ ¬ ∀ φ, Chooser φ → φ (0 - 1) + φ (0 - 1) ≤ φ (0 - 7 / 5) + φ 0 := by
  refine ⟨by rw [middle_iff one_pos (by norm_num)]; norm_num, fun h => ?_⟩
  have h1 := h _ (chooser_min (0 - 1))
  norm_num at h1

example : Best univ (fun _ : Fin 4 => 1) ![-5, 0, 4, 9] 10 2 8 := by
  have h : Tied univ (fun _ : Fin 4 => (1 : ℝ)) ![-5, 0, 4, 9] 0 4 := ⟨by norm_num, fun i _ => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_four], ⟨1, mem_univ _, by simp⟩, ⟨2, mem_univ _, by simp⟩⟩
  have := tied (e := 10) (fun _ _ => one_pos) h
  norm_num at this
  exact this

end Lex.FairDraw
