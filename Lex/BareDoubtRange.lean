import Lex.BareLastDay
import Lex.BareReport

namespace Lex.BareDoubtRange

open Finset Filter Contract MinCascade BareDoubt BareLastDay

section Range

variable {W : World} {C : Contract W} {Θ : Type*} {A : Finset Θ} {p : Θ → C.State → ℝ} {l l' : C.Law}

theorem range_by_ends (hB : AdmittedPriors.Beats C A p l' l) : ∀ᶠ T in atTop, ∀ π : Θ → ℝ, (∀ θ ∈ A, 0 ≤ π θ) →
    ∀ φ, Chooser φ → AdmittedPriors.valueP C (AdmittedPriors.mix C A p π) T φ l ≤
      AdmittedPriors.valueP C (AdmittedPriors.mix C A p π) T φ l' :=
  hB.1.mono fun T hT π hπ φ hφ => by
    rw [AdmittedPriors.valueP_mix, AdmittedPriors.valueP_mix]
    exact sum_le_sum fun θ hθ => mul_le_mul_of_nonneg_left (hT θ hθ φ hφ) (hπ θ hθ)

end Range

open BareLastDay.Example in

noncomputable def pq (q : ℝ) (s : Bool × Bool × Bool) : ℝ := (if s.2.1 then q else 1 - q) / 4

open BareLastDay.Example in

theorem no_common_horizon :
    (∀ q, 0 < q → q ≤ 1 → AdmittedPriors.Beats (C (fun _ => false) sure) ({()} : Finset Unit) (fun _ => pq q) true false) ∧
    ∀ T : ℕ, 1 ≤ T → ∃ q, 0 < q ∧ q ≤ 1 ∧
      AdmittedPriors.valueP (C (fun _ => false) sure) (pq q) T id true <
        AdmittedPriors.valueP (C (fun _ => false) sure) (pq q) T id false := by
  constructor
  · intro q h0 h1
    refine (last_day_plain (lastDay (fun _ => false) sure) (singleton_nonempty _)
      (fun _ _ s => by unfold pq; split_ifs <;> linarith)
      (fun _ _ => ⟨(true, true, true), by simp [pq]; linarith⟩) (fun _ => one_pos) (fun _ => one_pos) (fun _ => one_pos)
      (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (z := 8) (fun _ => by norm_num)
      (fun s b hb => by obtain ⟨h1, h2⟩ := payer (fun _ => false) sure s hb; rw [h1, h2]; norm_num)
      ⟨(0, 4), mem_singleton_self _, fun s => by
        obtain ⟨h1, h2⟩ := payer (fun _ => false) sure s (mem_singleton_self _); rw [h1, h2]; norm_num⟩).2 fun _ _ =>
      ⟨(true, true, true), by simp [pq]; linarith, false, by simp⟩
  · intro T hT
    have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    refine ⟨1 / (4 * T), by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ T := by exact_mod_cast hT
      linarith
    · set q : ℝ := 1 / (4 * T) with hq
      have h1 := value_sub (lastDay (fun _ => false) sure) (pq q) id hT (by simp)
      have h2 : each (C (fun _ => false) sure) (pq q) (fun k : Bool × Bool => wtP (fun _ : Bool => 1) (fun _ => 1) k.1 k.2)
          (fun (s : Bool × Bool × Bool) (k : Bool × Bool) =>
            levP (fun _ => 9) (fun _ => 1) (fun _ => 5) (fun _ => 4) (sure s.2.1 s.2.2) s.2.1 k.1 k.2)
          (fun (s : Bool × Bool × Bool) (k : Bool × Bool) =>
            levP (fun _ => 9) (fun _ => 1) (fun _ => 5) (fun _ => 4) ((fun _ => false) k.1) s.2.1 k.1 k.2) id
            = 6 * q := by
        show ∑ k ∈ (univ : Finset (Bool × Bool × Bool)) ×ˢ (univ : Finset (Bool × Bool)), _ = _
        rw [sum_product]
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, wtP, levP, sure, pq, id]
        norm_num
        ring
      have h3 : once (C (fun _ => false) sure) true false {(0, 4)} (pq q) id = -3 := by
        show ∑ k ∈ (univ : Finset (Bool × Bool × Bool)) ×ˢ ({(0, 4)} : Finset world.Being),
          pq q k.1 * (1 : ℝ) * (id (w (fun _ => false) sure true k.1 k.2) - id (w (fun _ => false) sure false k.1 k.2)) = _
        rw [sum_product]
        simp only [sum_singleton, Fintype.sum_prod_type, Fintype.sum_bool, pq, id, w]
        norm_num
        ring
      rw [h3] at h1
      have h4 : ((T + 1 - 1 : ℕ) : ℝ) = T := by simp
      rw [h4] at h1
      have h5 : (T : ℝ) * (6 * q) = 3 / 2 := by rw [hq]; field_simp; norm_num
      have h6 := h1.trans (congrArg (fun z => (T : ℝ) * z + -3) h2)
      linarith

noncomputable def record (j m : ℕ) (ε : ℝ) : ℝ := ε ^ j * (1 - ε) ^ m

theorem shown_mistake_iff {j m : ℕ} {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    (∀ q, 0 ≤ q → q ≤ 1 → α * record j m q ≤ record j m 0) ↔ j = 0 := by
  constructor
  · intro h
    by_contra hj
    have h2 := h (1 / 2) (by norm_num) (by norm_num)
    have h3 : record j m 0 = 0 := by simp [record, hj]
    have h4 : 0 < record j m (1 / 2) := by unfold record; positivity
    rw [h3] at h2
    exact absurd h2 (not_le.2 (mul_pos h0 h4))
  · rintro rfl q hq hq1
    have h2 : (1 - q) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h3 : 0 ≤ (1 - q) ^ m := pow_nonneg (by linarith) m
    simp only [record, pow_zero, one_mul, sub_zero, one_pow]
    nlinarith

theorem shown_mistake_least {j m : ℕ} (hj : 0 < j) {α q ε : ℝ} (h0 : 0 < α) (hq : 0 < q) (hq1 : q < 1) (he : 0 ≤ ε) (he1 : ε ≤ 1)
    (h : α * record j m q ≤ record j m ε) : 0 < α * record j m q ∧ α * record j m q ≤ ε := by
  refine ⟨mul_pos h0 (mul_pos (pow_pos hq j) (pow_pos (by linarith) m)), h.trans ?_⟩
  have h1 : ε ^ j ≤ ε := pow_le_of_le_one he he1 hj.ne'
  have h2 : (1 - ε) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  calc ε ^ j * (1 - ε) ^ m ≤ ε ^ j * 1 := mul_le_mul_of_nonneg_left h2 (pow_nonneg he j)
    _ ≤ ε := by rw [mul_one]; exact h1

theorem shown_mistake_numbers {ε : ℝ} (he : 0 ≤ ε) (he1 : ε ≤ 1) (h : 1 / 20 * record 1 9 (1 / 10) ≤ record 1 9 ε) :
    19 / 10000 < ε := by
  refine lt_of_lt_of_le ?_ (shown_mistake_least one_pos (by norm_num) (by norm_num) (by norm_num) he he1 h).2
  norm_num [record]

theorem loss_share {y c z m : ℝ} (hc : 0 ≤ c) (hm : 0 < m) (h1 : z ≤ y) (h2 : z - m ≤ y - c) (t : ℝ) :
    min y t - min (y - c) t ≤ c / m * (min z t - min (z - m) t) := by
  have hr : 0 ≤ c / m := div_nonneg hc hm.le
  rcases le_or_gt t (z - m) with ht | ht
  · rw [min_eq_right (show t ≤ y by linarith), min_eq_right (show t ≤ y - c by linarith),
      min_eq_right (show t ≤ z by linarith), min_eq_right ht]; simp
  rw [min_eq_left ht.le]
  rcases le_or_gt z t with hz | hz
  · rw [min_eq_left hz, sub_sub_cancel, div_mul_cancel₀ _ hm.ne']
    rcases le_total (y - c) t with h | h
    · rw [min_eq_left h]; linarith [min_le_left y t]
    · rw [min_eq_right h]; linarith [min_le_right y t]
  · rw [min_eq_right hz.le, min_eq_right (show t ≤ y by linarith)]
    rcases le_total t (y - c) with h | h
    · rw [min_eq_right h, sub_self]; exact mul_nonneg hr (by linarith)
    · rw [min_eq_left h]
      have e : c / m * m = c := div_mul_cancel₀ _ hm.ne'
      rcases le_total c m with hcm | hcm
      · have : c / m ≤ 1 := (div_le_one hm).2 hcm
        nlinarith [mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 hz.le)]
      · have : 1 ≤ c / m := (one_le_div hm).2 hcm
        nlinarith [mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 ht.le)]

theorem start_high_enough {ι : Type*} {P : Finset ι} {v c y : ι → ℝ} {w z m : ℝ} (hv : ∀ i ∈ P, 0 ≤ v i)
    (hc : ∀ i ∈ P, 0 ≤ c i) (hm : 0 < m) (hstart : ∀ i ∈ P, z ≤ y i) (hend : ∀ i ∈ P, z - m ≤ y i - c i)
    (hsum : ∑ i ∈ P, v i * c i ≤ w * m) (t : ℝ) :
    ∑ i ∈ P, v i * (min (y i) t - min (y i - c i) t) ≤ w * (min z t - min (z - m) t) := by
  have h0 : 0 ≤ min z t - min (z - m) t := sub_nonneg.2 (min_le_min_right t (by linarith))
  calc ∑ i ∈ P, v i * (min (y i) t - min (y i - c i) t)
      ≤ ∑ i ∈ P, v i * c i / m * (min z t - min (z - m) t) := sum_le_sum fun i hi => by
        have := mul_le_mul_of_nonneg_left (loss_share (hc i hi) hm (hstart i hi) (hend i hi) t) (hv i hi)
        rw [mul_div_assoc, mul_assoc]; exact this
    _ = (∑ i ∈ P, v i * c i) / m * (min z t - min (z - m) t) := by rw [← sum_mul, sum_div]
    _ ≤ w * (min z t - min (z - m) t) := mul_le_mul_of_nonneg_right ((div_le_iff₀ hm).2 hsum) h0

theorem ends_not_enough : (3 : ℝ) * 1 ≤ 3 ∧ (6 : ℝ) - 3 ≤ 4 - 1 ∧
    ¬ ∀ t, ∑ _i : Fin 3, (1 : ℝ) * (min 4 t - min (4 - 1) t) ≤ 1 * (min 6 t - min (6 - 3) t) := by
  refine ⟨by norm_num, by norm_num, fun h => ?_⟩
  have := h 4
  norm_num at this

section Ban

variable {W : World} {C : Contract W} {Θ : Type*} {A : Finset Θ} {p : Θ → C.State → ℝ} {ban free : C.Law}
  {D : ℕ} {e : ℕ → Bool → W.Being} {real : C.State → Prop} [DecidablePred real]

noncomputable def chanceOf (C : Contract W) (real : C.State → Prop) [DecidablePred real] (q : C.State → ℝ) : ℝ :=
  ∑ s ∈ C.states, if real s then q s else 0

theorem recurring_ban_iff {vy vx y f x h : ℝ}
    (hr : Repeats C ban free D ∅ e (fun i => if i then vx else vy) (fun _ i => if i then x else y - f)
      (fun s i => if i then (if real s then x - h else x) else y))
    (hA : A.Nonempty) (hp1 : ∀ θ ∈ A, ∑ s ∈ C.states, p θ s = 1) (hq : ∀ θ ∈ A, 0 < chanceOf C real (p θ))
    (hvy : 0 < vy) (hvx : 0 < vx) (hf : 0 < f) (hh : 0 < h) (hdeep : x - h < y - f) :
    AdmittedPriors.Beats C A p ban free ↔ ∀ θ ∈ A, vy * f ≤ chanceOf C real (p θ) * vx * min h (y - (x - h)) := by
  have he : ∀ θ ∈ A, ∀ t, each C (p θ) (fun i : Bool => if i then vx else vy) (fun _ i => if i then x else y - f)
      (fun s i => if i then (if real s then x - h else x) else y) (fun z => min z t) =
        chanceOf C real (p θ) * vx * (min x t - min (x - h) t) - vy * (min y t - min (y - f) t) := fun θ hθ t => by
    unfold each gain chanceOf
    rw [sum_product]
    have h1 : ∀ s ∈ C.states, ∑ i : Bool, p θ s * (if i then vx else vy) *
        (min (if i then x else y - f) t - min (if i then (if real s then x - h else x) else y) t) =
        (if real s then p θ s else 0) * (vx * (min x t - min (x - h) t)) - p θ s * (vy * (min y t - min (y - f) t)) :=
      fun s _ => by rw [Fintype.sum_bool]; by_cases hs : real s <;> simp [hs] <;> ring
    rw [sum_congr rfl h1, sum_sub_distrib, ← sum_mul, ← sum_mul, hp1 θ hθ]
    ring
  have ho : ∀ (q : C.State → ℝ) (φ : ℝ → ℝ), once C ban free ∅ q φ = 0 := fun q φ => by simp [once, gain]
  rw [beats_repeats_iff hr]
  constructor
  · rintro ⟨h1, -⟩ θ hθ
    refine ((two_losers_iff hvy (mul_pos (hq θ hθ) hvx) hf hh).1 fun t => ?_).2
    have := h1 θ hθ t
    rw [he θ hθ] at this
    rcases this with h2 | ⟨h2, -⟩ <;> linarith
  · intro h1
    have h2 : ∀ θ ∈ A, ∀ t, 0 ≤ each C (p θ) (fun i : Bool => if i then vx else vy) (fun _ i => if i then x else y - f)
        (fun s i => if i then (if real s then x - h else x) else y) (fun z => min z t) := fun θ hθ t => by
      rw [he θ hθ, sub_nonneg]
      exact (two_losers_iff hvy (mul_pos (hq θ hθ) hvx) hf hh).2 ⟨hdeep.le, h1 θ hθ⟩ t
    refine ⟨fun θ hθ t => (h2 θ hθ t).lt_or_eq.imp_right fun h3 => ⟨h3.symm, (ho _ _).ge⟩, ?_⟩
    obtain ⟨θ, hθ⟩ := hA
    refine ⟨θ, hθ, y - f, Or.inl ?_⟩
    rw [he θ hθ, min_eq_right (show y - f ≤ y by linarith), min_self, sub_self, mul_zero, sub_zero, min_eq_left hdeep.le]
    exact mul_pos (mul_pos (hq θ hθ) hvx) (sub_pos.2 (lt_min (by linarith) hdeep))

end Ban

open BareLastDay.Example in

def nothingEnds : Finding := fun r c => if c then r else false

open BareLastDay.Example in

theorem ends_without_result_fails {Θ : Type*} {A : Finset Θ} {p : Θ → (Bool × Bool × Bool) → ℝ} {θ : Θ} (hθ : θ ∈ A)
    (hp : ∀ s, 0 ≤ p θ s) {a : Bool} (hs : 0 < p θ (a, true, false)) :
    ¬ AdmittedPriors.Beats (C (fun _ => true) nothingEnds) A p true false := by
  intro hB
  have h1 := ((beats_repeats_iff (lastDay (fun _ => true) nothingEnds)).1 hB).1 θ hθ 5
  have h2 : each (C (fun _ => true) nothingEnds) (p θ) (fun k : Bool × Bool => wtP (fun _ : Bool => 1) (fun _ => 1) k.1 k.2)
      (fun (s : Bool × Bool × Bool) (k : Bool × Bool) =>
            levP (fun _ => 9) (fun _ => 1) (fun _ => 5) (fun _ => 4) (nothingEnds s.2.1 s.2.2) s.2.1 k.1 k.2)
      (fun (s : Bool × Bool × Bool) (k : Bool × Bool) =>
            levP (fun _ => 9) (fun _ => 1) (fun _ => 5) (fun _ => 4) ((fun _ => true) k.1) s.2.1 k.1 k.2)
      (fun z => min z 5) < 0 := by
    refine sum_neg' (fun k _ => ?_) ⟨((a, true, false), (true, true)), ?_, ?_⟩
    · obtain ⟨⟨b, r, c⟩, j, i⟩ := k
      have := hp (b, r, c)
      cases i <;> cases r <;> cases c <;> simp [wtP, levP, nothingEnds] <;> first | linarith | norm_num
    · exact mem_product.2 ⟨mem_univ _, mem_univ _⟩
    · simp [wtP, levP, nothingEnds]
      linarith
  rcases h1 with h1 | ⟨h1, -⟩
  · exact absurd h1 (not_lt.2 h2.le)
  · exact absurd h1 h2.ne

end Lex.BareDoubtRange
