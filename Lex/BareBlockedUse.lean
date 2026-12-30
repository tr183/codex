import Lex.BareEqualCost

namespace Lex.BareBlockedUse

open Finset Contract Filter Classical

variable {W : World} {C : Contract W} {l l' : C.Law} {G : Finset W.Being} {hurt hurt' blocked blocked' : C.State → W.Being → Prop} {g H L c : ℝ}

noncomputable def share (C : Contract W) (G : Finset W.Being) (A : C.State → W.Being → Prop) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * if A s b then 1 else 0

theorem sum_levels {k : C.Law} {A B : C.State → W.Being → Prop} {z x y : ℝ} (hk : ∀ s, ∀ b ∈ G, C.welfare k s b = g - if A s b then x else if B s b then y else z)
    (hAB : ∀ s, ∀ b ∈ G, A s b → ¬ B s b) (φ : ℝ → ℝ) : ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * φ (C.welfare k s b) =
      share C G A * φ (g - x) + share C G B * φ (g - y) + (share C G (fun _ _ => True) - share C G A - share C G B) * φ (g - z) := by
  unfold share
  simp only [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b hb => ?_
  rw [hk s b hb]
  by_cases hA : A s b
  · have hB := hAB s b hb hA
    simp only [hA, hB, ite_true, ite_false]; ring
  · by_cases hB : B s b <;> simp only [hA, hB, ite_true, ite_false] <;> ring

theorem value_of_group (ho : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {φ : ℝ → ℝ} (hφ : Chooser φ) {T : ℕ} (hT : G ⊆ W.upto T) :
    ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * φ (C.welfare l' s b) - ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * φ (C.welfare l s b) ≤
      C.value T φ l' - C.value T φ l := by
  unfold Contract.value
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum_of_subset_of_nonneg hT fun b _ hb => sub_nonneg.2 ?_
  exact mul_le_mul_of_nonneg_left (hφ.1 (ho s b hb)) (mul_pos (C.prob_pos s) (C.chance_pos b)).le

theorem second_check_blocks (hl : ∀ s, ∀ b ∈ G, C.welfare l s b = g - if hurt s b then H else if blocked s b then L else 0)
    (hl' : ∀ s, ∀ b ∈ G, C.welfare l' s b = g - if hurt' s b then H else if blocked' s b then L else c) (ho : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (apart : ∀ s, ∀ b ∈ G, hurt s b → ¬ blocked s b) (apart' : ∀ s, ∀ b ∈ G, hurt' s b → ¬ blocked' s b) (hH : 0 < H) (h0 : 0 ≤ c) (hcH : c ≤ H) (hL : 0 ≤ L) (hLH : L ≤ H)
    (hP : share C G hurt' < share C G hurt) (hB : share C G blocked ≤ share C G blocked')
    (hc : (share C G (fun _ _ => True) - share C G hurt' - share C G blocked') * c + (share C G blocked' - share C G blocked) * L ≤ (share C G hurt - share C G hurt') * H) :
    C.Prefers l' l ∧ (c < H → L < H → C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l)) := by
  have hN : 0 ≤ share C G (fun _ _ => True) - share C G hurt' - share C G blocked' := by
    unfold share
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun s _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun b hb => ?_
    have hw := (mul_pos (C.prob_pos s) (C.chance_pos b)).le
    by_cases hA : hurt' s b
    · simp [hA, apart' s b hb hA]
    · by_cases hB' : blocked' s b <;> simp [hA, hB', hw]
  have hev : ∀ᶠ T in atTop, G ⊆ W.upto T := by
    filter_upwards [eventually_ge_atTop (G.sup W.gen)] with T hT b hb
    exact W.mem_upto.2 ((Finset.le_sup hb).trans hT)
  have key : ∀ {φ : ℝ → ℝ} {T : ℕ}, Chooser φ → G ⊆ W.upto T → (share C G hurt - share C G hurt') * (φ g - φ (g - H)) - (share C G blocked' - share C G blocked) * (φ g - φ (g - L)) -
      (share C G (fun _ _ => True) - share C G hurt' - share C G blocked') * (φ g - φ (g - c)) ≤ C.value T φ l' - C.value T φ l := fun {φ T} hφ hT => by
    refine le_trans (le_of_eq ?_) (value_of_group ho hφ hT)
    rw [sum_levels hl' apart' φ, sum_levels hl apart φ, sub_zero]; ring
  have hpref : C.Prefers l' l := by
    filter_upwards [hev] with T hT φ hφ
    have h1 := key hφ hT
    have h2 : 0 ≤ φ g - φ (g - H) := sub_nonneg.2 (hφ.1 (by linarith))
    have line : ∀ x, 0 ≤ x → x ≤ H → φ g - φ (g - x) ≤ (φ g - φ (g - H)) / H * x := fun x hx hxH => by
      have := BareEqualCost.line_le hφ (a := g - H) (b := g) (x := g - x) (by linarith) (by linarith) (by linarith)
      rw [show g - (g - H) = H by ring, show g - x - (g - H) = H - x by ring, mul_sub, div_mul_cancel₀ _ hH.ne'] at this
      linarith
    have a1 := mul_le_mul_of_nonneg_left (line c h0 hcH) hN
    have a2 := mul_le_mul_of_nonneg_left (line L hL hLH) (sub_nonneg.2 hB)
    have a3 := mul_le_mul_of_nonneg_left hc (div_nonneg h2 hH.le)
    have e : (φ g - φ (g - H)) / H * ((share C G hurt - share C G hurt') * H) = (share C G hurt - share C G hurt') * (φ g - φ (g - H)) := by field_simp
    rw [e] at a3
    linarith
  refine ⟨hpref, fun h1 h2 => ?_⟩
  have hs : C.Superior l' l := by
    refine ⟨hpref, _, chooser_min (g - max c L), ?_⟩
    filter_upwards [hev] with T hT
    have h3 := key (chooser_min (g - max c L)) hT
    have hm : max c L < H := max_lt h1 h2
    have m0 : 0 ≤ max c L := h0.trans (le_max_left _ _)
    beta_reduce at h3
    rw [min_eq_right (by linarith : g - max c L ≤ g), min_eq_left (by linarith : g - H ≤ g - max c L), min_eq_right (by linarith [le_max_right c L] : g - max c L ≤ g - L),
      min_eq_right (by linarith [le_max_left c L] : g - max c L ≤ g - c)] at h3
    have h4 := mul_pos (sub_pos.2 hP) (by linarith : 0 < g - max c L - (g - H))
    linarith
  exact ⟨hs, fun hf hj => hj.2 l' hf hs⟩

section Numbers

open SmallTable

noncomputable def tab (two : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if s = 0 then 40 else if two then 49 else 50) else if b = 1 then (if two then 49 else if s = 1 then 40 else 50) else if b = 2 then (if two then (if s = 2 then 47 else 49) else 50) else 7

def h1 (s : Fin 3) (b : Fin 5) : Prop := (s = 0 ∧ b = 0) ∨ (s = 1 ∧ b = 1)
def h2 (s : Fin 3) (b : Fin 5) : Prop := s = 0 ∧ b = 0
def b1 (_ : Fin 3) (_ : Fin 5) : Prop := False
def b2 (s : Fin 3) (b : Fin 5) : Prop := s = 2 ∧ b = 2

theorem tab_one (s : Fin 3) (b : Fin 5) (hb : b = 0 ∨ b = 1 ∨ b = 2) : tab false s b = 50 - if h1 s b then 10 else if b1 s b then 3 else 0 := by
  unfold tab h1 b1; rcases hb with rfl | rfl | rfl <;> fin_cases s <;> norm_num

theorem tab_two (s : Fin 3) (b : Fin 5) (hb : b = 0 ∨ b = 1 ∨ b = 2) : tab true s b = 50 - if h2 s b then 10 else if b2 s b then 3 else 1 := by
  unfold tab h2 b2; rcases hb with rfl | rfl | rfl <;> fin_cases s <;> norm_num

theorem share_tab (A : Fin 3 → Fin 5 → Prop) : share (mk tab) ({0, 1, 2} : Finset (Fin 5)) A = ∑ s : Fin 3, ((if A s 0 then 1 else 0) + ((if A s 1 then 1 else 0) + if A s 2 then 1 else 0)) := by
  unfold share
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  show (1 : ℝ) * 1 * _ + (1 * 1 * _ + 1 * 1 * _) = _
  simp only [one_mul]

theorem share_h1 : share (mk tab) ({0, 1, 2} : Finset (Fin 5)) h1 = 2 := by rw [share_tab, Fin.sum_univ_three]; norm_num [h1]
theorem share_h2 : share (mk tab) ({0, 1, 2} : Finset (Fin 5)) h2 = 1 := by rw [share_tab, Fin.sum_univ_three]; norm_num [h2]
theorem share_b1 : share (mk tab) ({0, 1, 2} : Finset (Fin 5)) b1 = 0 := by rw [share_tab, Fin.sum_univ_three]; norm_num [b1]
theorem share_b2 : share (mk tab) ({0, 1, 2} : Finset (Fin 5)) b2 = 1 := by rw [share_tab, Fin.sum_univ_three]; norm_num [b2]
theorem share_all : share (mk tab) ({0, 1, 2} : Finset (Fin 5)) (fun _ _ => True) = 9 := by rw [share_tab, Fin.sum_univ_three]; norm_num

example : (mk tab).Superior true false := by
  have hm : ∀ {b : Fin 5}, b ∈ ({0, 1, 2} : Finset (Fin 5)) → b = 0 ∨ b = 1 ∨ b = 2 := fun h => by simpa using h
  refine ((second_check_blocks (C := mk tab) (G := ({0, 1, 2} : Finset (Fin 5))) (l := false) (l' := true) (g := 50) (H := 10) (L := 3) (c := 1) (hurt := h1) (hurt' := h2) (blocked := b1) (blocked' := b2)
    (fun s b hb => (tab_one s b (hm hb)).trans (by congr)) (fun s b hb => (tab_two s b (hm hb)).trans (by congr)) (fun s b hb => ?_) (fun s b _ _ h => h) (fun s b _ h h' => ?_)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_).2 (by norm_num) (by norm_num)).1
  · have h : ¬ (b = (0 : Fin 5) ∨ b = (1 : Fin 5) ∨ b = (2 : Fin 5)) := fun h => hb (by simpa using h)
    rw [not_or, not_or] at h
    show tab false s b ≤ tab true s b
    simp [tab, h.1, h.2.1, h.2.2]
  · exact absurd (h.2.symm.trans h'.2) (by decide)
  · rw [share_h1, share_h2]; norm_num
  · rw [share_b1, share_b2]; norm_num
  · rw [share_h1, share_h2, share_b1, share_b2, share_all]; norm_num

end Numbers

end Lex.BareBlockedUse

#print axioms Lex.BareBlockedUse.second_check_blocks
