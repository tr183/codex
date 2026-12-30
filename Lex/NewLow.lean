import Lex.SureTable

namespace Lex.NewLow

open Finset Contract FiniteLots

variable {ι : Type*} {P : Finset ι} {w x y : ι → ℝ}

theorem not_weak_of_new_low {c : ℝ} (hw : ∀ i ∈ P, 0 ≤ w i) (h : ∀ i ∈ P, x i = y i ∨ c ≤ y i)
    {j : ι} (hj : j ∈ P) (hwj : 0 < w j) (hy : c ≤ y j) (hx : x j < c) : ¬ Weak P w x y := by
  intro hW
  have h1 := weak_iff_caps.1 hW c
  refine absurd h1 (not_le.2 (sum_lt_sum (fun i hi => ?_) ⟨j, hj, ?_⟩))
  · rcases h i hi with e | e
    · rw [e]
    · rw [min_eq_right e]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hw i hi)
  · rw [min_eq_right hy, min_eq_left hx.le]
    exact mul_lt_mul_of_pos_left hx hwj

theorem not_sup_of_new_low {c : ℝ} (hw : ∀ i ∈ P, 0 ≤ w i) (h : ∀ i ∈ P, x i = y i ∨ c ≤ y i)
    {j : ι} (hj : j ∈ P) (hwj : 0 < w j) (hy : c ≤ y j) (hx : x j < c) : ¬ Sup P w x y :=
  fun hS => not_weak_of_new_low hw h hj hwj hy hx hS.1

section Checks

variable {σ β : Type*} {St : Finset σ} {B : Finset β} {p : σ → β → ℝ} {s H cost : β → ℝ} {bad stop : σ → β → Prop}
  [∀ a b, Decidable (bad a b)] [∀ a b, Decidable (stop a b)]

def unchecked (s H : β → ℝ) (bad : σ → β → Prop) [∀ a b, Decidable (bad a b)] (q : σ × β) : ℝ :=
  s q.2 - if bad q.1 q.2 then H q.2 else 0

def checked (s H cost : β → ℝ) (bad stop : σ → β → Prop) [∀ a b, Decidable (bad a b)] [∀ a b, Decidable (stop a b)]
    (q : σ × β) : ℝ := s q.2 - cost q.2 - if bad q.1 q.2 ∧ ¬ stop q.1 q.2 then H q.2 else 0

theorem unchecked_kept (hp : ∀ a ∈ St, ∀ b ∈ B, 0 ≤ p a b) (hH : ∀ b ∈ B, 0 ≤ H b) (hc : ∀ b ∈ B, 0 ≤ cost b)
    (free : ∀ a ∈ St, ∀ b ∈ B, cost b = 0 → bad a b → ¬ stop a b) {a₀ : σ} {b₀ : β} (ha : a₀ ∈ St) (hb : b₀ ∈ B)
    (hp₀ : 0 < p a₀ b₀) (hc₀ : 0 < cost b₀) (hbad : bad a₀ b₀) (hfail : ¬ stop a₀ b₀)
    (low : ∀ b ∈ B, 0 < cost b → s b₀ - H b₀ ≤ s b - H b) :
    ¬ Weak (St ×ˢ B) (fun q => p q.1 q.2) (checked s H cost bad stop) (unchecked s H bad) := by
  refine not_weak_of_new_low (c := s b₀ - H b₀) (j := (a₀, b₀)) (fun q hq => ?_) (fun q hq => ?_)
    (mem_product.2 ⟨ha, hb⟩) hp₀ ?_ ?_
  · exact hp _ (mem_product.1 hq).1 _ (mem_product.1 hq).2
  · obtain ⟨hq1, hq2⟩ := mem_product.1 hq
    rcases (hc _ hq2).eq_or_lt with h0 | h0
    · left
      unfold checked unchecked
      rw [← h0, sub_zero]
      by_cases hbd : bad q.1 q.2
      · rw [ite_eq_left ⟨hbd, free _ hq1 _ hq2 h0.symm hbd⟩, ite_eq_left hbd]
      · rw [ite_eq_right (fun h => hbd h.1), ite_eq_right hbd]
    · right
      refine (low _ hq2 h0).trans ?_
      unfold unchecked
      split_ifs
      · exact le_rfl
      · linarith [hH _ hq2]
  · simp [unchecked, hbad]
  · simp [checked, hbad, hfail, hc₀]

theorem unchecked_kept_of_all (hp : ∀ a ∈ St, ∀ b ∈ B, 0 < p a b) (hH : ∀ b ∈ B, 0 ≤ H b) (hc : ∀ b ∈ B, 0 ≤ cost b)
    (free : ∀ a ∈ St, ∀ b ∈ B, cost b = 0 → bad a b → ¬ stop a b) (pays : ∃ b ∈ B, 0 < cost b)
    (fail : ∀ b ∈ B, 0 < cost b → ∃ a ∈ St, bad a b ∧ ¬ stop a b) :
    ¬ Weak (St ×ˢ B) (fun q => p q.1 q.2) (checked s H cost bad stop) (unchecked s H bad) := by
  classical
  obtain ⟨b₁, hb₁, hc₁⟩ := pays
  obtain ⟨b₀, hb₀, hmin⟩ := exists_min_image (B.filter fun b => 0 < cost b) (fun b => s b - H b)
    ⟨b₁, mem_filter.2 ⟨hb₁, hc₁⟩⟩
  rw [mem_filter] at hb₀
  obtain ⟨a₀, ha₀, hbad, hfail⟩ := fail b₀ hb₀.1 hb₀.2
  exact unchecked_kept (fun a ha b hb => (hp a ha b hb).le) hH hc free ha₀ hb₀.1 (hp _ ha₀ _ hb₀.1) hb₀.2 hbad hfail
    fun b hb h => hmin b (mem_filter.2 ⟨hb, h⟩)

theorem unchecked_kept_suffering {m m' : σ × β → ℝ} (hp : ∀ a ∈ St, ∀ b ∈ B, 0 ≤ p a b) {a₀ : σ} {b₀ : β} (ha : a₀ ∈ St)
    (hb : b₀ ∈ B) (hp₀ : 0 < p a₀ b₀) (more : m' (a₀, b₀) < m (a₀, b₀))
    (low : ∀ q ∈ St ×ˢ B, m' q = m q ∨ m (a₀, b₀) ≤ m q) :
    ¬ Weak (St ×ˢ B) (fun q => p q.1 q.2) m' m :=
  not_weak_of_new_low (c := m (a₀, b₀)) (j := (a₀, b₀)) (fun _ hq => hp _ (mem_product.1 hq).1 _ (mem_product.1 hq).2)
    low (mem_product.2 ⟨ha, hb⟩) hp₀ le_rfl more

end Checks

theorem unchecked_justified {W : World} {C : Contract W} {cap : W.Being → Prop} {l₀ : C.Law} (hf : l₀ ∈ C.feasible)
    (h : ∀ l ∈ C.feasible, l ≠ l₀ → ∃ c, (∀ s b, C.apgProfile cap (C.welfare l) s b = C.apgProfile cap (C.welfare l₀) s b ∨
      c ≤ C.apgProfile cap (C.welfare l₀) s b) ∧ ∃ s b, C.apgProfile cap (C.welfare l) s b < c ∧
      c ≤ C.apgProfile cap (C.welfare l₀) s b) : C.JustifiedAPG cap l₀ := by
  refine ⟨hf, fun l hl hs => ?_⟩
  by_cases e : l = l₀
  · rw [e, superiorAPG_iff] at hs
    obtain ⟨-, φ, -, hlt⟩ := hs
    obtain ⟨T, hT⟩ := hlt.exists
    exact lt_irrefl _ hT
  obtain ⟨c, hall, s, b, hlt, hge⟩ := h l hl e
  rw [superiorAPG_iff] at hs
  obtain ⟨T, h1, h2⟩ := (hs.1.and (Filter.eventually_ge_atTop (W.gen b))).exists
  have key : ∀ s' b', min (C.apgProfile cap (C.welfare l) s' b') c ≤ min (C.apgProfile cap (C.welfare l₀) s' b') c :=
    fun s' b' => by
      rcases hall s' b' with e | e
      · rw [e]
      · rw [min_eq_right e]; exact min_le_right _ _
  refine absurd (h1 _ (chooser_min c)) (not_le.2 (Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun b' _ =>
    mul_le_mul_of_nonneg_left (key s' b') (C.weight_pos s' b').le) ⟨s, C.mem_states s, Finset.sum_lt_sum (fun b' _ =>
      mul_le_mul_of_nonneg_left (key s b') (C.weight_pos s b').le) ⟨b, W.mem_upto.2 h2, ?_⟩⟩))
  refine mul_lt_mul_of_pos_left ?_ (C.weight_pos s b)
  show min (C.apgProfile cap (C.welfare l) s b) c < min (C.apgProfile cap (C.welfare l₀) s b) c
  rw [min_eq_left hlt.le, min_eq_right hge]; exact hlt

example : ¬ Weak ((univ : Finset (Bool × Bool)) ×ˢ (univ : Finset Bool)) (fun _ => 1 / 8)
    (checked (fun b => if b then 40 else 20) (fun b => if b then 10 else 2) (fun _ => 1)
      (fun a b => (if b then a.1 else a.2) = true) fun a b => (if b then a.2 else a.1) = false)
    (unchecked (fun b => if b then 40 else 20) (fun b => if b then 10 else 2)
      fun a b => (if b then a.1 else a.2) = true) :=
  unchecked_kept_of_all (p := fun _ _ => 1 / 8) (fun _ _ _ _ => by norm_num)
    (fun b _ => by cases b <;> norm_num) (fun _ _ => zero_le_one) (fun _ _ _ _ h => absurd h one_ne_zero)
    ⟨true, mem_univ _, one_pos⟩ fun b _ _ => ⟨(true, true), mem_univ _, by cases b <;> simp⟩

example : ¬ Weak ((univ : Finset Bool) ×ˢ (univ : Finset (Fin 1))) (fun _ => 1 / 2)
    (fun q => if q.1 then -4 else 0) fun q => if q.1 then -3 else -1 :=
  unchecked_kept_suffering (p := fun _ _ => 1 / 2) (a₀ := true) (b₀ := 0) (fun _ _ _ _ => by norm_num) (mem_univ _)
    (mem_univ _) (by norm_num) (by norm_num) fun q _ => Or.inr (by rcases q with ⟨a, b⟩; cases a <;> norm_num)

example (cap : Lex.Checks.TwoOffices.world.Being → Prop) :
    (SureTable.con fun (l : Bool) => if l then ![0, 4, 4, 4, 5] else ![1, 4, 4, 4, 4]).JustifiedAPG cap false := by
  refine unchecked_justified (Set.mem_univ _) fun l _ hl => ⟨1, fun s b => Or.inr ?_, (0 : Fin 3), (0 : Fin 5), ?_, ?_⟩
  · rw [SureTable.apg_eq]
    change Fin 5 at b
    fin_cases b <;> norm_num
  · rw [SureTable.apg_eq]
    cases l
    · exact absurd rfl hl
    · norm_num
  · rw [SureTable.apg_eq]; norm_num

end Lex.NewLow
