import Lex.OneHarm
import Lex.SmallTable

namespace Lex.ThirdLaw

open Finset Contract FiniteLots Filter

theorem beats_both_iff {ι : Type*} {P : Finset ι} {w x y z : ι → ℝ} (hw : ∀ i ∈ P, 0 < w i) :
    Weak P w z x ∧ Weak P w z y ↔ ∀ j ∈ P,
      ∑ i ∈ P, w i * min (x i) (x j) ≤ ∑ i ∈ P, w i * min (z i) (x j) ∧
        ∑ i ∈ P, w i * min (y i) (y j) ≤ ∑ i ∈ P, w i * min (z i) (y j) := by
  rw [OneHarm.weak_iff_levels hw, OneHarm.weak_iff_levels hw]
  exact ⟨fun h j hj => ⟨h.1 j hj, h.2 j hj⟩, fun h => ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩⟩

section Payment

variable {a₁ a₂ b₁ b₂ c₁ c₂ lam z p q : ℝ}

theorem pair_iff : (∀ φ, Chooser φ → φ b₁ + φ b₂ ≤ φ c₁ + φ c₂) ↔ min b₁ b₂ ≤ min c₁ c₂ ∧ b₁ + b₂ ≤ c₁ + c₂ := by
  constructor
  · intro H
    refine ⟨?_, H id chooser_id⟩
    have h := H _ (chooser_min (min b₁ b₂))
    simp only [min_eq_right (min_le_left b₁ b₂), min_eq_right (min_le_right b₁ b₂)] at h
    have h1 := min_le_right c₁ (min b₁ b₂)
    have h2 := min_le_right c₂ (min b₁ b₂)
    exact le_min (by linarith [min_le_left c₁ (min b₁ b₂)]) (by linarith [min_le_left c₂ (min b₁ b₂)])
  · rintro ⟨hm, ht⟩
    have key := weak_iff_caps (P := (univ : Finset (Fin 2))) (w := fun _ => 1) (x := ![c₁, c₂]) (y := ![b₁, b₂])
    unfold Weak at key
    simp only [Fin.sum_univ_two, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at key
    refine key.2 fun k => ?_
    have hc1 := hm.trans (min_le_left c₁ c₂)
    have hc2 := hm.trans (min_le_right c₁ c₂)
    have l1 := min_le_left b₁ k
    have l2 := min_le_left b₂ k
    have r1 := min_le_right b₁ k
    have r2 := min_le_right b₂ k
    have low : min b₁ k + min b₂ k ≤ min b₁ b₂ + k := by
      rcases min_choice b₁ b₂ with e | e <;> rw [e] <;> linarith
    rcases le_total c₁ k with g1 | g1 <;> rcases le_total c₂ k with g2 | g2 <;>
      simp only [min_eq_left, min_eq_right, g1, g2] <;> linarith

theorem payment_iff (hlam : 1 ≤ lam) :
    (∃ z, 0 ≤ z ∧ ∀ φ, Chooser φ → φ b₁ + φ b₂ ≤ φ (a₁ - lam * z) + φ (a₂ + z)) ↔
      min b₁ b₂ ≤ a₁ - lam * max 0 (min b₁ b₂ - a₂) ∧ b₁ + b₂ ≤ a₁ + a₂ - (lam - 1) * max 0 (min b₁ b₂ - a₂) := by
  constructor
  · rintro ⟨z, hz, H⟩
    obtain ⟨hm, ht⟩ := pair_iff.1 H
    have h1 := hm.trans (min_le_left _ _)
    have h2 := hm.trans (min_le_right _ _)
    have hz0 : max 0 (min b₁ b₂ - a₂) ≤ z := max_le hz (by linarith)
    have e1 := mul_le_mul_of_nonneg_left hz0 (by linarith : 0 ≤ lam)
    have e2 := mul_le_mul_of_nonneg_left hz0 (by linarith : 0 ≤ lam - 1)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨_, le_max_left _ _, pair_iff.2 ⟨le_min h1 ?_, by linarith⟩⟩
    linarith [le_max_right 0 (min b₁ b₂ - a₂)]

theorem free_payment (low : a₂ ≤ min b₁ b₂) (total : b₁ + b₂ ≤ a₁ + a₂) :
    ∃ z, 0 ≤ z ∧ ∀ φ, Chooser φ → φ b₁ + φ b₂ ≤ φ (a₁ - z) + φ (a₂ + z) := by
  have := (payment_iff (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) (le_refl (1 : ℝ))).2 (by
    rw [max_eq_right (sub_nonneg.2 low)]
    exact ⟨by linarith [min_le_left b₁ b₂, min_le_right b₁ b₂], by linarith⟩)
  simpa only [one_mul] using this

theorem free_payment_beats_both (total : b₁ + b₂ ≤ a₁ + a₂) (low : a₂ ≤ min b₁ b₂) (h1 : min b₁ b₂ - a₂ ≤ z)
    (h2 : z ≤ a₁ - min b₁ b₂) :
    (∀ φ, Chooser φ → φ b₁ + φ b₂ ≤ φ (a₁ - z) + φ (a₂ + z)) ∧
      ∀ φ, Chooser φ → φ a₁ + φ a₂ ≤ φ (a₁ - z) + φ (a₂ + z) :=
  ⟨pair_iff.2 ⟨le_min (by linarith) (by linarith), by linarith⟩,
    pair_iff.2 ⟨(min_le_right _ _).trans (le_min (by linarith) (by linarith)), by linarith⟩⟩

theorem costly_payment_leaves_efficient (hlam : 1 < lam) (hz : 0 < z) :
    ¬ ∀ φ, Chooser φ → φ a₁ + φ a₂ ≤ φ (a₁ - lam * z) + φ (a₂ + z) := fun H => by
  have h := H id chooser_id
  simp only [id] at h
  linarith [mul_pos (sub_pos.2 hlam) hz]

theorem sides_iff (hp : 0 < p) (hq : 0 < q) (hlam : 1 ≤ lam) (hb : b₂ ≤ b₁) (low : a₂ < b₂) :
    (∃ z, 0 ≤ z ∧ ∀ φ, Chooser φ → p * φ b₁ + q * φ b₂ ≤ p * φ (a₁ - lam * q * z / p) + q * φ (a₂ + z)) ↔
      lam * (q * (b₂ - a₂)) ≤ p * (a₁ - b₁) := by
  constructor
  · rintro ⟨z, hz, H⟩
    have hz0 : b₂ - a₂ ≤ z := by
      by_contra hlt
      rw [not_le] at hlt
      have h := H _ (chooser_min b₂)
      simp only [min_eq_right hb, min_self] at h
      rw [min_eq_left (by linarith : a₂ + z ≤ b₂)] at h
      have h1 := mul_le_mul_of_nonneg_left (min_le_right (a₁ - lam * q * z / p) b₂) hp.le
      have h2 := mul_pos hq (by linarith : 0 < b₂ - (a₂ + z))
      linarith
    have h := H id chooser_id
    simp only [id] at h
    have e : p * (a₁ - lam * q * z / p) = p * a₁ - lam * q * z := by field_simp
    rw [e] at h
    have e2 := mul_le_mul_of_nonneg_left hz0 (mul_nonneg (by linarith : 0 ≤ lam - 1) hq.le)
    nlinarith
  · intro H
    refine ⟨b₂ - a₂, by linarith, fun φ hφ => ?_⟩
    rw [show a₂ + (b₂ - a₂) = b₂ by ring]
    refine add_le_add (mul_le_mul_of_nonneg_left (hφ.1 ?_) hp.le) le_rfl
    have : lam * q * (b₂ - a₂) / p ≤ a₁ - b₁ := by rw [div_le_iff₀ hp]; linarith
    linarith

theorem allowed_on_payment_iff {x y g c mu : ℝ} :
    (∀ φ, Chooser φ → φ x + φ y ≤ φ (x + g - mu * c) + φ (y - c + c)) ↔ mu * c ≤ g := by
  constructor
  · intro G
    have := G id chooser_id
    simp only [id] at this
    linarith
  · intro h φ hφ
    rw [sub_add_cancel]
    linarith [hφ.1 (by linarith : x ≤ x + g - mu * c)]

theorem allowed_on_part_payment {x y g c k mu : ℝ} (up : x ≤ y) (lift : x - y + c ≤ k) (part : k ≤ c)
    (nets : (mu - 1) * k ≤ g - c) : ∀ φ, Chooser φ → φ x + φ y ≤ φ (x + g - mu * k) + φ (y - c + k) :=
  pair_iff.2 ⟨by
    rw [min_eq_left up]
    exact le_min (by linarith) (by linarith), by linarith⟩

theorem ban_beats_unpaid {x y g c : ℝ} (low : y - c ≤ x) (hc : 0 ≤ c) (net : g < c) :
    (∀ φ, Chooser φ → φ (x + g) + φ (y - c) ≤ φ x + φ y) ∧ ∃ φ, Chooser φ ∧ φ (x + g) + φ (y - c) < φ x + φ y :=
  ⟨pair_iff.2 ⟨(min_le_right _ _).trans (le_min low (by linarith)), by linarith⟩, id, chooser_id, by
    show x + g + (y - c) < x + y; linarith⟩

theorem enforcement_refused {p₀ q₀ r g x : ℝ} (hg : 0 < g) (able : p₀ + g ≤ r - x) (hx : 0 ≤ x) :
    ¬ ∀ φ, Chooser φ → φ (p₀ + g) + φ q₀ + φ (r - x) ≤ φ p₀ + φ q₀ + φ r := fun G => by
  have h := G _ (chooser_min (p₀ + g))
  rw [min_self, min_eq_right able, min_eq_right (by linarith : p₀ + g ≤ r), min_eq_left (by linarith : p₀ ≤ p₀ + g)] at h
  linarith

end Payment

section InContract

variable {W : World} {C : Contract W} {m a b d n l : C.Law}

theorem neither_justified (hm : m ∈ C.feasible) (ha : C.Superior m a) (hb : C.Superior m b) :
    ¬ C.Justified a ∧ ¬ C.Justified b := ⟨fun h => h.2 m hm ha, fun h => h.2 m hm hb⟩

theorem justified_iff_of_winner (hm : m ∈ C.feasible) (best : ∀ l ∈ C.feasible, C.Prefers m l) (l : C.Law) :
    C.Justified l ↔ l ∈ C.feasible ∧ ¬ C.Superior m l :=
  ⟨fun h => ⟨h.1, h.2 m hm⟩, fun h => ⟨h.1, fun l' hl' hs => h.2 (Contract.superior_of_prefers_of_superior (best l' hl') hs)⟩⟩

theorem menu_of_winner (hm : m ∈ C.feasible) (ha : C.Superior m a) (hb : C.Superior m b) (l : C.Law) :
    C.JustifiedWithin {m, a, b} l ↔ l = m := by
  constructor
  · rintro ⟨-, hl, h⟩
    rcases hl with rfl | rfl | rfl
    · rfl
    · exact absurd ha (h m hm (Or.inl rfl))
    · exact absurd hb (h m hm (Or.inl rfl))
  · rintro rfl
    refine ⟨hm, Or.inl rfl, ?_⟩
    rintro l' - (rfl | rfl | rfl) hs
    · exact Contract.superior_irrefl _ hs
    · exact Contract.superior_irrefl _ (Contract.superior_trans hs ha)
    · exact Contract.superior_irrefl _ (Contract.superior_trans hs hb)

theorem order_of_winner (hm : m ∈ C.feasible) (ha : C.Superior m a) (hb : C.Superior m b)
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (compt : C.State → W.Being → Prop) (t : ℝ) :
    OrderOfDecision C A {l | C.JustifiedWithin {m, a, b} l} compt t = {m} := by
  have : {l | C.JustifiedWithin {m, a, b} l} = ({m} : Set C.Law) := Set.ext fun l => menu_of_winner hm ha hb l
  rw [this]
  exact od_singleton m

theorem cost_added (h : C.Prefers d n) (worse : ∀ s x, C.welfare l s x ≤ C.welfare n s x) : C.Prefers d l :=
  Contract.prefers_trans h (Contract.prefers_of_le worse)

theorem cost_added_superior (h : C.Prefers d n) (worse : ∀ s x, C.welfare l s x ≤ C.welfare n s x)
    (cost : ∃ s x, C.welfare l s x < C.welfare n s x) : C.Superior d l :=
  Contract.superior_of_prefers_of_superior h (Contract.superior_of_paretoBetter ⟨worse, cost⟩)

theorem case_by_case (H : ∀ s ∈ C.states, ∀ᶠ T in atTop, ∀ φ, Chooser φ →
      ∑ x ∈ W.upto T, C.chance x * φ (C.welfare a s x) ≤ ∑ x ∈ W.upto T, C.chance x * φ (C.welfare d s x)) :
    C.Prefers d a := by
  refine ((eventually_all_finset C.states).2 H).mono fun T hT φ hφ => sum_le_sum fun s hs => ?_
  have := mul_le_mul_of_nonneg_left (hT s hs φ hφ) (C.prob_pos s).le
  simp only [mul_sum, ← mul_assoc] at this
  exact this

theorem case_by_case_superior (H : ∀ s ∈ C.states, ∀ᶠ T in atTop, ∀ φ, Chooser φ →
      ∑ x ∈ W.upto T, C.chance x * φ (C.welfare a s x) ≤ ∑ x ∈ W.upto T, C.chance x * φ (C.welfare d s x))
    {s₀ : C.State} {x₀ : W.Being} (fine : ∀ x, C.welfare a s₀ x ≤ C.welfare d s₀ x)
    (more : C.welfare a s₀ x₀ < C.welfare d s₀ x₀) : C.Superior d a := by
  refine ⟨case_by_case H, id, chooser_id, ?_⟩
  filter_upwards [(eventually_all_finset C.states).2 H, eventually_ge_atTop (W.gen x₀)] with T hT hTN
  refine sum_lt_sum (fun s hs => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · have := mul_le_mul_of_nonneg_left (hT s hs id chooser_id) (C.prob_pos s).le
    simp only [mul_sum, ← mul_assoc] at this
    exact this
  · refine sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (fine x) (C.weight_pos s₀ x).le)
      ⟨x₀, W.mem_upto.2 hTN, mul_lt_mul_of_pos_left more (C.weight_pos s₀ x₀)⟩

end InContract

example : (∃ z : ℝ, 0 ≤ z ∧ ∀ φ, Chooser φ → φ 5 + φ 5 ≤ φ (10 - 3 / 2 * z) + φ (2 + z)) ∧
    ¬ ∃ z : ℝ, 0 ≤ z ∧ ∀ φ, Chooser φ → φ 5 + φ 5 ≤ φ (10 - 9 / 4 * z) + φ (2 + z) :=
  ⟨(payment_iff (by norm_num)).2 (by norm_num), fun h => by
    have := ((payment_iff (by norm_num)).1 h).1; norm_num at this⟩

example : (∃ z : ℝ, 0 ≤ z ∧ ∀ φ, Chooser φ → φ 5 + φ 5 ≤ φ (10 - z) + φ (2 + z)) ∧
    (∀ φ, Chooser φ → φ 5 + φ 5 ≤ φ ((10 : ℝ) - 4) + φ ((2 : ℝ) + 4)) ∧
      ∀ φ, Chooser φ → φ (10 : ℝ) + φ 2 ≤ φ ((10 : ℝ) - 4) + φ ((2 : ℝ) + 4) :=
  ⟨free_payment (by norm_num) (by norm_num), free_payment_beats_both (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)⟩

example : ∃ z : ℝ, 0 ≤ z ∧ ∀ φ, Chooser φ → 100 * φ 9 + 5 * φ 4 ≤ 100 * φ (10 - 2 * 5 * z / 100) + 5 * φ (0 + z) :=
  (sides_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example : Weak (univ : Finset (Fin 2)) (fun _ => 1) ![6, 6] ![10, 2] ∧
    Weak (univ : Finset (Fin 2)) (fun _ => 1) ![6, 6] ![5, 5] :=
  (beats_both_iff fun _ _ => one_pos).2 fun j _ => by fin_cases j <;> norm_num [Fin.sum_univ_two, min_def]

def exThree (l : Fin 4) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then ![10, 5, 6, 10] l else if b = 1 then ![2, 5, 6, 1] l else 9

theorem exThree_onLots (l l' : Fin 4) : OnLots (SmallTable.mk exThree) ((SmallTable.mk exThree).welfare l)
    ((SmallTable.mk exThree).welfare l') (univ : Finset (Fin 2)) ![3, 3]
      ![![10, 5, 6, 10] l, ![2, 5, 6, 1] l] ![![10, 5, 6, 10] l', ![2, 5, 6, 1] l'] := by
  refine ⟨fun _ => 1, fun _ φ => 9 * φ 9, Eventually.of_forall fun T => ⟨one_pos, fun φ => ?_⟩⟩
  rw [SmallTable.valueP_eq, SmallTable.valueP_eq]
  show ∑ s : Fin 3, ∑ b : Fin 5, φ (exThree l s b) = _ ∧ ∑ s : Fin 3, ∑ b : Fin 5, φ (exThree l' s b) = _
  constructor <;> simp [Fin.sum_univ_succ, exThree] <;> ring

theorem example_beats_first : (SmallTable.mk exThree).Superior 2 0 := by
  rw [superior_iff (exThree_onLots 2 0), sup_iff_caps]
  refine ⟨fun k => ?_, 6, by norm_num [Fin.sum_univ_two, min_def]⟩
  have := (pair_iff (b₁ := 10) (b₂ := 2) (c₁ := 6) (c₂ := 6)).2 (by norm_num) _ (chooser_min k)
  simp only [Fin.sum_univ_two]
  norm_num
  linarith

theorem example_beats_second : (SmallTable.mk exThree).Superior 2 1 := by
  rw [superior_iff (exThree_onLots 2 1), sup_iff_caps]
  refine ⟨fun k => ?_, 6, by norm_num [Fin.sum_univ_two, min_def]⟩
  have := (pair_iff (b₁ := 5) (b₂ := 5) (c₁ := 6) (c₂ := 6)).2 (by norm_num) _ (chooser_min k)
  simp only [Fin.sum_univ_two]
  norm_num
  linarith

theorem example_worse (s : Fin 3) (x : Fin 5) : exThree 3 s x ≤ exThree 0 s x := by
  unfold exThree; split_ifs <;> norm_num

example : (SmallTable.mk exThree).Superior 2 3 ∧ (SmallTable.mk exThree).Prefers 0 3 ∧
    (¬ (SmallTable.mk exThree).Justified 0 ∧ ¬ (SmallTable.mk exThree).Justified 1) ∧ (SmallTable.mk exThree).Justified 2 := by
  have h23 : (SmallTable.mk exThree).Superior 2 3 := cost_added_superior example_beats_first.1 example_worse
    ⟨(0 : Fin 3), (1 : Fin 5), by show exThree 3 0 1 < exThree 0 0 1; norm_num [exThree]⟩
  refine ⟨h23, case_by_case fun s _ => Eventually.of_forall fun T φ hφ => sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (hφ.1 (example_worse s x)) ((SmallTable.mk exThree).chance_pos x).le,
    neither_justified (Set.mem_univ _) example_beats_first example_beats_second,
    (justified_iff_of_winner (C := SmallTable.mk exThree) (m := (2 : Fin 4)) (Set.mem_univ _) (fun l _ => ?_) (2 : Fin 4)).2 ⟨Set.mem_univ _, superior_irrefl _⟩⟩
  have h22 : (SmallTable.mk exThree).Prefers 2 2 := (prefersP_iff (exThree_onLots 2 2)).2 fun φ _ => le_rfl
  have all : ∀ l : Fin 4, (SmallTable.mk exThree).Prefers 2 l := fun l => by
    fin_cases l
    exacts [example_beats_first.1, example_beats_second.1, h22, h23.1]
  exact all l

example : ¬ ∀ φ, Chooser φ → φ 10 + φ 2 ≤ φ (10 - 3 / 2 * 3) + φ (2 + 3) :=
  costly_payment_leaves_efficient (by norm_num) (by norm_num)

example : ¬ (SmallTable.mk exThree).Superior 0 1 ∧ ¬ (SmallTable.mk exThree).Superior 1 0 ∧
    OrderOfDecision (SmallTable.mk exThree) id {l | (SmallTable.mk exThree).JustifiedWithin {2, 0, 1} l} (fun _ _ => True) 0
      = {2} := by
  refine ⟨fun h => ?_, fun h => ?_, order_of_winner (Set.mem_univ _) example_beats_first example_beats_second id _ _⟩
  · have := (sup_iff_caps.1 ((superior_iff (exThree_onLots 0 1)).1 h)).1 5
    norm_num [Fin.sum_univ_two, min_def] at this
  · have := ((superior_iff (exThree_onLots 1 0)).1 h).1.mean
    norm_num [Fin.sum_univ_two] at this

def exCase (l : Fin 3) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l = 2 then 7 else if l = 0 ↔ s = 0 then 7 else 3) else 5

example : (SmallTable.mk exCase).Superior 2 0 ∧ (SmallTable.mk exCase).Superior 2 1 := by
  have le : ∀ l s b, exCase l s b ≤ exCase 2 s b := fun l s b => by
    unfold exCase; split_ifs <;> norm_num at *
  refine ⟨case_by_case_superior (fun s _ => Eventually.of_forall fun T φ hφ => sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (le 0 s x)) ((SmallTable.mk exCase).chance_pos x).le) (s₀ := (1 : Fin 3))
      (x₀ := (0 : Fin 5)) (le 0 1) ?_,
    case_by_case_superior (fun s _ => Eventually.of_forall fun T φ hφ => sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (le 1 s x)) ((SmallTable.mk exCase).chance_pos x).le) (s₀ := (0 : Fin 3))
      (x₀ := (0 : Fin 5)) (le 1 0) ?_⟩
  · show exCase 0 1 0 < exCase 2 1 0
    norm_num [exCase]
  · show exCase 1 0 0 < exCase 2 0 0
    norm_num [exCase]

example : (∀ φ, Chooser φ → φ 4 + φ 6 ≤ φ ((4 : ℝ) + 5 - 5 / 4 * 4) + φ ((6 : ℝ) - 4 + 4)) ∧
    (∀ φ, Chooser φ → φ 4 + φ 6 ≤ φ ((4 : ℝ) + 5 - 5 / 4 * 2) + φ ((6 : ℝ) - 4 + 2)) ∧
    (∃ φ, Chooser φ ∧ φ ((4 : ℝ) + 3) + φ ((6 : ℝ) - 4) < φ 4 + φ 6) ∧
      ¬ ∀ φ, Chooser φ → φ ((2 : ℝ) + 1) + φ 5 + φ ((9 : ℝ) - 2) ≤ φ 2 + φ 5 + φ 9 :=
  ⟨allowed_on_payment_iff.2 (by norm_num),
    allowed_on_part_payment (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    (ban_beats_unpaid (by norm_num) (by norm_num) (by norm_num)).2,
    enforcement_refused (by norm_num) (by norm_num) (by norm_num)⟩

end Lex.ThirdLaw
