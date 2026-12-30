import Lex.UnequalPayers
import Lex.ChooserFacts

namespace Lex.OfficeAndContest

open Finset Contract FiniteLots UnequalPayers

variable {κ ι : Type*}

theorem removal_iff {I : Finset κ} {π H : κ → ℝ} {a L : ℝ} (hπ : ∀ i ∈ I, 0 < π i) (hH : ∀ i ∈ I, 0 ≤ H i) (hL : 0 ≤ L) :
    (∀ φ, Chooser φ → φ a - φ (a - L) ≤ ∑ i ∈ I, π i * (φ a - φ (a - H i))) ↔ L ≤ ∑ i ∈ I, π i * H i ∧ ∀ k ∈ I, L - H k ≤ ∑ i ∈ I, π i * max (H i - H k) 0 := by
  have h := levels_iff (I := I) (w := π) (d := fun i => a - H i) (g := H) (J := (univ : Finset Unit)) (v := fun _ => 1) (y := fun _ => a) (c := fun _ => L) hπ fun _ _ => one_pos
  have e : (∀ φ, Chooser φ → φ a - φ (a - L) ≤ ∑ i ∈ I, π i * (φ a - φ (a - H i))) ↔ Accepted I π (fun i => a - H i) H (univ : Finset Unit) (fun _ => 1) (fun _ => a) fun _ => L := by
    unfold Accepted; simp
  have d : ∀ x k : ℝ, min a (a - k) - min (a - x) (a - k) = min a (a - k) - a + max x k := fun x k => by
    rcases le_total x k with h | h
    · rw [max_eq_right h, min_eq_right (by linarith : a - k ≤ a - x)]; ring
    · rw [max_eq_left h, min_eq_left (by linarith : a - x ≤ a - k)]; ring
  have l : ∀ {x k : ℝ}, 0 ≤ k → min a (a - k) - min (a - x) (a - k) = max (x - k) 0 := fun {x k} hk => by
    rw [d, min_eq_right (by linarith : a - k ≤ a)]
    rcases le_total x k with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  rw [e, h, and_comm]
  refine and_congr ?_ (forall₂_congr fun k hk => ?_)
  · have w : wonTo I π (fun i => a - H i) H a = ∑ i ∈ I, π i * H i := sum_congr rfl fun i hi => by
      rw [sub_add_cancel, min_self, min_eq_left (by linarith [hH i hi])]; ring
    simp only [lostTo, univ_unique, sum_singleton, one_mul, w, min_self]
    rw [min_eq_left (by linarith : a - L ≤ a), sub_sub_cancel]
    exact ⟨fun H => H () (mem_singleton_self _), fun H _ _ => H⟩
  · have w : wonTo I π (fun i => a - H i) H (a - H k) = ∑ i ∈ I, π i * max (H i - H k) 0 := sum_congr rfl fun i _ => by
      rw [sub_add_cancel, l (hH k hk)]
    simp only [lostTo, univ_unique, sum_singleton, one_mul, w]
    rw [l (hH k hk), max_le_iff]
    exact and_iff_left (sum_nonneg fun i hi => mul_nonneg (hπ i hi).le (le_max_right _ _))

theorem custody_bar_iff {q b e H c₁ c₂ : ℝ} (h0 : 0 < q) (h1 : q < 1) (hbe : b ≤ e) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (h1H : c₁ ≤ H) (h2H : c₂ ≤ H) :
    (∀ φ, Chooser φ → (1 - q) * (φ b - φ (b - c₁)) + (1 - q) * (φ e - φ (e - c₂)) ≤ q * (φ b - φ (b - H))) ↔ (1 - q) * (c₁ + c₂) ≤ q * H := by
  have h := high_payers_iff (I := (univ : Finset Unit)) (w := fun _ => q) (d := fun _ => b - H) (g := fun _ => H) (J := (univ : Finset Bool)) (v := fun _ => 1 - q) (y := fun j => if j then b else e) (c := fun j => if j then c₁ else c₂)
    (fun _ _ => h0) (fun _ _ => sub_pos.2 h1) (fun _ _ => hc₁.trans h1H) (fun j _ => by cases j <;> simpa) fun _ _ j _ => by
      cases j
      · simp only [Bool.false_eq_true, ↓reduceIte]; constructor <;> linarith
      · simp only [↓reduceIte]; constructor <;> linarith
  simp only [Accepted, Fintype.sum_bool, univ_unique, sum_singleton, ↓reduceIte, Bool.false_eq_true, sub_add_cancel] at h
  rw [h, mul_add]

theorem custody_bar_not_refused {q b e H c₁ c₂ : ℝ} (h0 : 0 < q) (hbe : b ≤ e) (hc₁ : 0 ≤ c₁) (h1H : c₁ < H) (h2H : c₂ < H) :
    ¬ ∀ φ, Chooser φ → q * (φ b - φ (b - H)) ≤ (1 - q) * (φ b - φ (b - c₁)) + (1 - q) * (φ e - φ (e - c₂)) := by
  intro h
  have hm : max c₁ c₂ < H := max_lt h1H h2H
  have := h _ (chooser_min (b - max c₁ c₂))
  rw [min_eq_right (by linarith [le_max_left c₁ c₂]), min_eq_left (by linarith : b - H ≤ b - max c₁ c₂), min_eq_right (by linarith [le_max_left c₁ c₂] : b - max c₁ c₂ ≤ b - c₁),
    min_eq_right (by linarith [le_max_left c₁ c₂]), min_eq_right (by linarith [le_max_right c₁ c₂] : b - max c₁ c₂ ≤ e - c₂)] at this
  nlinarith [mul_pos h0 (sub_pos.2 hm)]

section Contest

variable {G : Finset ι} {w v₀ v₁ : ι → ℝ} {p c ρ : ℝ}

theorem rule_iff (hG : G.Nonempty) (hw : ∀ b ∈ G, 0 < w b) (h0 : 0 ≤ p) (h1 : p ≤ 1) (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (low : ∀ b ∈ G, v₁ b ≤ v₀ b) :
    (∀ φ, Chooser φ → ∑ b ∈ G, w b * (p * φ (v₁ b - c) + (1 - p) * φ (v₀ b)) ≤ ∑ b ∈ G, w b * (p * φ (v₁ b - ρ) + (1 - p) * φ (v₀ b - ρ))) ↔ ρ ≤ p * c := by
  constructor
  · intro H
    have h := H id chooser_id
    have e : ∑ b ∈ G, w b * (p * id (v₁ b - ρ) + (1 - p) * id (v₀ b - ρ)) - ∑ b ∈ G, w b * (p * id (v₁ b - c) + (1 - p) * id (v₀ b)) = (∑ b ∈ G, w b) * (p * c - ρ) := by
      rw [← sum_sub_distrib, sum_mul]; exact sum_congr rfl fun b _ => by simp only [id]; ring
    have h2 : 0 ≤ (∑ b ∈ G, w b) * (p * c - ρ) := e ▸ sub_nonneg.2 h
    linarith [nonneg_of_mul_nonneg_right h2 (sum_pos hw hG)]
  · intro H φ hφ
    refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (hw b hb).le
    rcases hρ.eq_or_lt with h | h
    · rw [← h, sub_zero, sub_zero]
      linarith [mul_le_mul_of_nonneg_left (hφ.1 (show v₁ b - c ≤ v₁ b by linarith)) h0]
    · have hcρ : ρ ≤ c := H.trans (by nlinarith)
      have k := Chooser.secant_le' hφ (x₁ := v₁ b - c) (y₁ := v₁ b - ρ) (x₂ := v₀ b - ρ) (y₂ := v₀ b) (by linarith) (by linarith) (by linarith [low b hb]) (by linarith [low b hb])
      have e1 : v₁ b - ρ - (v₁ b - c) = c - ρ := by ring
      have e2 : v₀ b - (v₀ b - ρ) = ρ := by ring
      rw [e1, e2] at k
      have hA : 0 ≤ φ (v₀ b) - φ (v₀ b - ρ) := sub_nonneg.2 (hφ.1 (by linarith))
      have k2 : (1 - p) * (φ (v₀ b) - φ (v₀ b - ρ)) * ρ ≤ p * (φ (v₁ b - ρ) - φ (v₁ b - c)) * ρ := by
        have := mul_le_mul_of_nonneg_right (show (1 - p) * ρ ≤ p * (c - ρ) by linarith) hA
        nlinarith [mul_le_mul_of_nonneg_left k h0]
      linarith [le_of_mul_le_mul_right k2 h]

theorem contest_iff (hG : G.Nonempty) (hw : ∀ b ∈ G, 0 < w b) (h0 : 0 < p) (h1 : p ≤ 1) (hρ : 0 ≤ ρ) (low : ∀ b ∈ G, v₁ b ≤ v₀ b) :
    (∀ φ, Chooser φ → ∑ b ∈ G, w b * (p * φ (v₁ b - ρ) + (1 - p) * φ (v₀ b - ρ)) ≤ ∑ b ∈ G, w b * (p * φ (v₁ b - c) + (1 - p) * φ (v₀ b))) ↔ c ≤ ρ := by
  constructor
  · intro H
    by_contra hn
    rw [not_le] at hn
    obtain ⟨m, hm, hmin⟩ := exists_min_image G v₁ hG
    have h := H _ (chooser_min (v₁ m - ρ))
    refine absurd h (not_le.2 (sum_lt_sum (fun b hb => mul_le_mul_of_nonneg_left ?_ (hw b hb).le) ⟨m, hm, mul_lt_mul_of_pos_left ?_ (hw m hm)⟩))
    · have q1 : min (v₁ b - ρ) (v₁ m - ρ) = v₁ m - ρ := min_eq_right (by linarith [hmin b hb])
      have q2 : min (v₀ b - ρ) (v₁ m - ρ) = v₁ m - ρ := min_eq_right (by linarith [hmin b hb, low b hb])
      have q3 : min (v₀ b) (v₁ m - ρ) = v₁ m - ρ := min_eq_right (by linarith [hmin b hb, low b hb])
      rw [q1, q2, q3]
      linarith [mul_le_mul_of_nonneg_left (min_le_right (v₁ b - c) (v₁ m - ρ)) h0.le]
    · have q1 : min (v₁ m - c) (v₁ m - ρ) = v₁ m - c := min_eq_left (by linarith)
      have q2 : min (v₀ m - ρ) (v₁ m - ρ) = v₁ m - ρ := min_eq_right (by linarith [low m hm])
      have q3 : min (v₀ m) (v₁ m - ρ) = v₁ m - ρ := min_eq_right (by linarith [low m hm])
      rw [min_self, q1, q2, q3]
      linarith [mul_lt_mul_of_pos_left (show v₁ m - c < v₁ m - ρ by linarith) h0]
  · intro H φ hφ
    refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hφ.1 (by linarith)) h0.le) (mul_le_mul_of_nonneg_left (hφ.1 (by linarith)) (sub_nonneg.2 h1))) (hw b hb).le

end Contest

section Announced

variable {x : ι → ℝ} {eff : ι → ι → ℝ} {acts : Finset ι} {gain fine : ι → ℝ}

def level (x : ι → ℝ) (eff : ι → ι → ℝ) (A : Finset ι) (b : ι) : ℝ := x b + ∑ a ∈ A, eff a b

theorem announced_better (own : ∀ a ∈ acts, eff a a = gain a - fine a) (others : ∀ a ∈ acts, ∀ b, b ≠ a → eff a b ≤ 0) (b : ι) :
    level x eff acts b ≤ level x eff (acts.filter fun a => fine a < gain a) b := by
  unfold level
  rw [← sum_filter_add_sum_filter_not acts fun a => fine a < gain a]
  have : ∑ a ∈ acts with ¬ fine a < gain a, eff a b ≤ 0 := sum_nonpos fun a ha => by
    obtain ⟨h1, h2⟩ := mem_filter.1 ha
    by_cases e : b = a
    · rw [e, own a h1]; linarith [not_lt.1 h2]
    · exact others a h1 b e
  linarith

theorem announced_strict (own : ∀ a ∈ acts, eff a a = gain a - fine a) (others : ∀ a ∈ acts, ∀ b, b ≠ a → eff a b ≤ 0) {a b : ι} (ha : a ∈ acts) (prevented : gain a ≤ fine a) (cost : eff a b < 0) :
    level x eff acts b < level x eff (acts.filter fun a => fine a < gain a) b := by
  unfold level
  rw [← sum_filter_add_sum_filter_not acts fun a => fine a < gain a]
  have : ∑ a ∈ acts with ¬ fine a < gain a, eff a b < 0 := sum_neg' (fun a' ha' => by
    obtain ⟨h1, h2⟩ := mem_filter.1 ha'
    by_cases e : b = a'
    · rw [e, own a' h1]; linarith [not_lt.1 h2]
    · exact others a' h1 b e) ⟨a, mem_filter.2 ⟨ha, not_lt.2 prevented⟩, cost⟩
  linarith

end Announced

section Split

variable {W : World} {C : Contract W} {a b : C.Law} {G : Finset W.Being} {k : ℝ} {s₀ : C.State} {x₀ : W.Being}

theorem neither_superior (out : ∀ s x, x ∉ G → C.welfare a s x = C.welfare b s x)
    (total : ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * C.welfare b q.1 q.2 < ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * C.welfare a q.1 q.2)
    (low : C.welfare a s₀ x₀ < k) (less : C.welfare a s₀ x₀ < C.welfare b s₀ x₀) (above : ∀ s x, C.welfare b s x < C.welfare a s x → k ≤ C.welfare b s x) :
    ¬ C.Superior a b ∧ ¬ C.Superior b a :=
  ⟨fun h => rival_refused low less above h.1, fun h => absurd (((superior_iff (OneHarm.onLots_of_group fun s x hx => (out s x hx).symm)).1 h).1.mean) (not_le.2 total)⟩

theorem both_justified (menu : C.feasible = {a, b}) (out : ∀ s x, x ∉ G → C.welfare a s x = C.welfare b s x)
    (total : ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * C.welfare b q.1 q.2 < ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * C.welfare a q.1 q.2)
    (low : C.welfare a s₀ x₀ < k) (less : C.welfare a s₀ x₀ < C.welfare b s₀ x₀) (above : ∀ s x, C.welfare b s x < C.welfare a s x → k ≤ C.welfare b s x) :
    C.Justified a ∧ C.Justified b := by
  obtain ⟨h1, h2⟩ := neither_superior out total low less above
  have irr : ∀ l, ¬ C.Superior l l := fun l h => by
    obtain ⟨T, hT⟩ := h.2.choose_spec.2.exists
    exact lt_irrefl _ hT
  constructor
  · refine ⟨menu ▸ Or.inl rfl, fun l hl h => ?_⟩
    rcases menu ▸ hl with rfl | rfl
    · exact irr _ h
    · exact h2 h
  · refine ⟨menu ▸ Or.inr rfl, fun l hl h => ?_⟩
    rcases menu ▸ hl with rfl | rfl
    · exact h1 h
    · exact irr _ h

end Split

theorem two_losses_not_enough : (29 / 10 : ℝ) < 1 / 4 * 4 + 1 * 2 ∧ ¬ Accepted (univ : Finset (Fin 2)) ![1 / 4, 1] ![0, 2] ![4, 2] (univ : Finset Unit) (fun _ => 1) (fun _ => 4) fun _ => 29 / 10 := by
  refine ⟨by norm_num, fun h => ?_⟩
  have := h _ (chooser_min 2)
  norm_num [Fin.sum_univ_two, min_def] at this

section Example

example : ∀ φ, Chooser φ → φ 10 - φ (10 - 3) ≤ ∑ i : Fin 2, (![1 / 2, 3 / 4] : Fin 2 → ℝ) i * (φ 10 - φ (10 - ![4, 2] i)) :=
  (removal_iff (fun i _ => by fin_cases i <;> norm_num) (fun i _ => by fin_cases i <;> norm_num) (by norm_num)).2 ⟨by norm_num [Fin.sum_univ_two], fun k _ => by fin_cases k <;> norm_num [Fin.sum_univ_two]⟩

example : ¬ ∀ φ, Chooser φ → φ 10 - φ (10 - 3) ≤ ∑ _i : Fin 10, (1 : ℝ) * (φ 10 - φ (10 - 1)) := by
  rw [removal_iff (π := fun _ : Fin 10 => 1) (H := fun _ => 1) (fun _ _ => one_pos) (fun _ _ => zero_le_one) (by norm_num)]
  rintro ⟨-, h⟩
  have := h 0 (mem_univ _)
  norm_num at this

example : (∀ φ, Chooser φ → ∑ b : Fin 2, (1 : ℝ) * (1 / 10 * φ (![8, 3] b - 5) + (1 - 1 / 10) * φ (![9, 4] b)) ≤ ∑ b : Fin 2, (1 : ℝ) * (1 / 10 * φ (![8, 3] b - 1 / 2) + (1 - 1 / 10) * φ (![9, 4] b - 1 / 2))) :=
  (rule_iff (G := (univ : Finset (Fin 2))) (w := fun _ => 1) (v₁ := ![8, 3]) (v₀ := ![9, 4]) univ_nonempty (fun _ _ => one_pos) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun b _ => by fin_cases b <;> norm_num).2 (by norm_num)

example : level (fun _ : Fin 3 => (10 : ℝ)) (fun a b => if b = a then ![1, 5, 0] a - 3 else if b = 2 then -2 else 0) {0, 1} 2 <
    level (fun _ : Fin 3 => (10 : ℝ)) (fun a b => if b = a then ![1, 5, 0] a - 3 else if b = 2 then -2 else 0) (({0, 1} : Finset (Fin 3)).filter fun a => (fun _ => (3 : ℝ)) a < ![1, 5, 0] a) 2 :=
  announced_strict (gain := ![1, 5, 0]) (fine := fun _ => 3) (fun _ _ => by simp) (fun a _ b h => by simp only [h, ↓reduceIte]; split_ifs <;> norm_num) (a := 0) (by simp) (by norm_num) (by norm_num)

def tabK (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := (if l then ![9, 9, 1, 9, 9] else ![5, 5, 5, 9, 9]) b

example : ¬ (SmallTable.mk tabK).Superior true false ∧ ¬ (SmallTable.mk tabK).Superior false true := by
  refine neither_superior (G := (univ : Finset (Fin 5))) (k := 5) (s₀ := (0 : Fin 3)) (x₀ := (2 : Fin 5)) (fun _ x h => absurd (mem_univ x) h) ?_ ?_ ?_ fun s x h => ?_
  · rw [sum_product, sum_product]
    show ∑ s : Fin 3, ∑ b : Fin 5, (1 : ℝ) * 1 * tabK false s b < ∑ s : Fin 3, ∑ b : Fin 5, (1 : ℝ) * 1 * tabK true s b
    norm_num [Fin.sum_univ_five, Fin.sum_univ_three, tabK]
  · show tabK true 0 2 < 5; norm_num [tabK]
  · show tabK true 0 2 < tabK false 0 2; norm_num [tabK]
  · show 5 ≤ tabK false s x
    revert x; intro x _; fin_cases x <;> norm_num [tabK]

end Example

end Lex.OfficeAndContest
