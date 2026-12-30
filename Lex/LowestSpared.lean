import Lex.OrdinalSuffering
import Lex.GoodsAndPain

namespace Lex.LowestSpared

open Finset Contract FiniteLots

variable {W : World} {C : Contract W} {a b : C.Law} {c t : ℝ} {compt : C.State → W.Being → Prop}

theorem not_preferred (ha : Floor C c a) (hb : ¬ Floor C c b) : ¬ C.Prefers b a := by
  intro h
  have hb' : ∃ s x, C.welfare b s x < c := by
    unfold Floor at hb; push Not at hb; exact hb
  obtain ⟨s₀, b₀, hlt⟩ := hb'
  obtain ⟨T, hT, hg⟩ := ((h.apply (min · c) (chooser_min c)).and (Filter.eventually_ge_atTop (W.gen b₀))).exists
  refine absurd hT (not_le.2 ?_)
  unfold Contract.value
  have le : ∀ s x, C.prob s * C.chance x * min (C.welfare b s x) c ≤ C.prob s * C.chance x * min (C.welfare a s x) c := fun s x =>
    mul_le_mul_of_nonneg_left (by rw [min_eq_right (ha s x)]; exact min_le_right _ _) (Contract.weight_pos s x).le
  refine sum_lt_sum (fun s _ => sum_le_sum fun x _ => le s x) ⟨s₀, C.mem_states s₀, sum_lt_sum (fun x _ => le s₀ x) ⟨b₀, W.mem_upto.2 hg, ?_⟩⟩
  refine mul_lt_mul_of_pos_left ?_ (Contract.weight_pos s₀ b₀)
  show min _ c < min _ c
  rw [min_eq_right (ha s₀ b₀), min_eq_left hlt.le]; exact hlt

theorem floor_up (ha : Floor C c a) (hb : ¬ Floor C c b) (h : Floor C t b) : Floor C t a := fun s x => by
  rcases le_total t c with h1 | h1
  · exact h1.trans (ha s x)
  · exact absurd (fun s x => h1.trans (h s x)) hb

theorem alone (ha : Floor C c a) (hb : ¬ Floor C c b) (free : ∀ x y, C.free a x y) (hR : RightsTest C a ↔ RightsTest C b) (hS : SuperiorP C (negS C a) (negS C b)) :
    OrderOfDecision C id {a, b} compt t = {a} :=
  (OrdinalSuffering.plain_sup free hR hS (not_preferred ha hb)).1 (by
    by_cases h : Floor C t b
    · exact Or.inl (floor_up ha hb h)
    · exact Or.inr h)

theorem alone_in_goods (fa : ∀ x y, C.free a x y) (fb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b) (even : negS C a = negS C b) (ha : Floor C t a) (hb : ¬ Floor C t b) :
    OrderOfDecision C id {a, b} compt t = {a} := (PairModels.plain_eq fa fb hR even).2 ha hb

theorem both_kept (ha : Floor C c a) (hb : ¬ Floor C c b) {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : ExactLift C a p x b) (hf : b ∈ C.feasible) (fb : ∀ x y, C.free b x y)
    (hS : SuperiorP C (negS C a) (negS C b)) (cost : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b) :
    OrderOfDecision C id {a, b} compt t = {a, b} :=
  OrdinalSuffering.curb_protect_conflict_sup hx hl hf fb hS (not_preferred ha hb) cost

theorem suffering_against_floor (fb : ∀ x y, C.free b x y) (hR : RightsTest C b ↔ RightsTest C a) (hS : SuperiorP C (negS C b) (negS C a)) (hx : ¬ C.Prefers a b) (ha : Floor C t a) (hb : ¬ Floor C t b) :
    OrderOfDecision C id {b, a} compt t = {b, a} := (OrdinalSuffering.plain_sup fb hR hS hx).2 ha hb

namespace Example

open GoodsAndPain

noncomputable def two (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (g₀ p₀ : Bool → Fin 2 → ℝ) (g₁ : Bool → ℝ) (hg : ∀ l s, 0 ≤ g₀ l s) (hp : ∀ l s, 0 ≤ p₀ l s) (hg' : ∀ l, 0 ≤ g₁ l) (fr : Bool → Fin 5 → Prop) :
    Table Bool 0 where
  pr := ![q, 1 - q]
  pr_pos := fun s => by fin_cases s; exacts [h0, sub_pos.2 h1]
  g := fun l s b => if b = 0 then g₀ l s else if b = 1 then g₁ l else 40
  g_nonneg := fun l s b => by split_ifs; exacts [hg l s, hg' l, by norm_num]
  p := fun l s b => if b = 0 then p₀ l s else 0
  p_nonneg := fun l s b => by split_ifs; exacts [hp l s, le_rfl]
  fr := fr

variable {q : ℝ} {h0 : 0 < q} {h1 : q < 1} {g₀ p₀ : Bool → Fin 2 → ℝ} {g₁ : Bool → ℝ} {hg : ∀ l s, 0 ≤ g₀ l s} {hp : ∀ l s, 0 ≤ p₀ l s} {hg' : ∀ l, 0 ≤ g₁ l} {fr : Bool → Fin 5 → Prop}

theorem two_floor (l : Bool) (t : ℝ) : Floor (mk (two q h0 h1 g₀ p₀ g₁ hg hp hg' fr)) t l ↔ t ≤ g₀ l 0 - p₀ l 0 ∧ t ≤ g₀ l 1 - p₀ l 1 ∧ t ≤ g₁ l ∧ t ≤ 40 := by
  rw [floor_iff]
  constructor
  · intro h
    have h1 := h 0 0; have h2 := h 1 0; have h3 := h 0 1; have h4 := h 0 2
    simp [two] at h1 h2 h3 h4
    exact ⟨by linarith, by linarith, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩ s b
    by_cases hb : b = 0
    · subst hb; simp only [two, ite_true]; fin_cases s <;> assumption
    · by_cases hb' : b = 1
      · subst hb'; simpa [two] using h3
      · simpa [two, hb, hb'] using h4

theorem two_suffering (l l' : Bool) : SuperiorP (mk (two q h0 h1 g₀ p₀ g₁ hg hp hg' fr)) (negS (mk (two q h0 h1 g₀ p₀ g₁ hg hp hg' fr)) l) (negS (mk (two q h0 h1 g₀ p₀ g₁ hg hp hg' fr)) l') ↔
    Sup (univ : Finset (Fin 2)) ![q, 1 - q] (fun s => -p₀ l s) fun s => -p₀ l' s := by
  have h := lots_one (two q h0 h1 g₀ p₀ g₁ hg hp hg' fr) (u := negS (mk (two q h0 h1 g₀ p₀ g₁ hg hp hg' fr)) l) (v := negS (mk (two q h0 h1 g₀ p₀ g₁ hg hp hg' fr)) l')
    fun s b hb => by
      show -(if b = 0 then p₀ l s else 0) = -(if b = 0 then p₀ l' s else 0); simp [hb]
  have e : ∀ l s, negS (mk (two q h0 h1 g₀ p₀ g₁ hg hp hg' fr)) l s (0 : Fin 5) = -p₀ l s := fun l s => by
    show -(if (0 : Fin 5) = 0 then p₀ l s else 0) = _; simp
  simp only [e] at h
  exact superiorP_iff h

theorem two_total (l : Bool) (T : ℕ) : (mk (two q h0 h1 g₀ p₀ g₁ hg hp hg' fr)).value T id l = q * (g₀ l 0 - p₀ l 0) + (1 - q) * (g₀ l 1 - p₀ l 1) + g₁ l + 120 := by
  show valueP _ T id _ = _
  rw [valueP_eq]
  show ∑ s : Fin 2, ∑ b : Fin 5, (![q, 1 - q] s) * ((ite (b = 0) (g₀ l s) (ite (b = 1) (g₁ l) 40)) - ite (b = 0) (p₀ l s) 0) = _
  simp only [Fin.sum_univ_two, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  ring

variable {compt : Fin 2 → Fin 5 → Prop}

theorem decline_alone (h0 : 0 < q) (h1 : q < 1) (t : ℝ) : OrderOfDecision (mk (two q h0 h1 (fun l s => if l ∨ s = 1 then 10 else 4) (fun l s => if l ∨ s = 1 then 0 else 1) (fun l => if l then 19 else 20)
    (fun l s => by split_ifs <;> norm_num) (fun l s => by split_ifs <;> norm_num) (fun l => by split_ifs <;> norm_num) fun _ _ => True)) id {true, false} compt t = {true} := by
  refine alone (c := 10) ((two_floor _ _).2 (by norm_num)) (fun h => ?_) (fun _ _ => trivial) (iff_of_true (rights _ _) (rights _ _)) ((two_suffering _ _).2 ?_)
  · have := ((two_floor _ _).1 h).1; norm_num at this
  · refine sup_of_le (fun s _ => by fin_cases s; exacts [h0.le, (sub_pos.2 h1).le]) (fun s _ => ?_) (mem_univ 0) h0 (by norm_num)
    split_ifs <;> norm_num at *

theorem standard_and_none (t : ℝ) : OrderOfDecision (mk (two (1 / 100) (by norm_num) (by norm_num) (fun _ _ => 10) (fun l s => if l ∨ s = 1 then 0 else 1000) (fun l => if l then 19 else 30)
    (fun _ _ => by norm_num) (fun l s => by split_ifs <;> norm_num) (fun l => by split_ifs <;> norm_num) fun l b => ¬ (l = true ∧ b = 1))) id {true, false} compt t = {true, false} := by
  refine both_kept (c := 10) (p := (1 : Fin 5)) (x := ()) ((two_floor _ _).2 (by norm_num)) (fun h => ?_) (fun h => h ⟨rfl, rfl⟩) (lift _ (fun h => by simp at h) (fun c hc => ?_) _) (Set.mem_univ _)
    (fun _ _ h => by simp at h) ((two_suffering _ _).2 ?_) (Filter.Eventually.of_forall fun T => ?_)
  · have := ((two_floor _ _).1 h).1; norm_num at this
  · exact iff_of_true (fun h => by simp at h) fun h => hc h.2
  · refine sup_of_le (fun s _ => by fin_cases s <;> norm_num) (fun s _ => ?_) (mem_univ 0) (by norm_num) (by norm_num)
    split_ifs <;> norm_num at *
  · rw [two_total, two_total]; norm_num

theorem ward_both {t : ℝ} (ht : 0 < t) (ht' : t ≤ 5) : OrderOfDecision (mk (two (1 / 3) (by norm_num) (by norm_num) (fun l s => if l then 6 else ![0, 9] s) (fun l _ => if l then 1 else 0) (fun l => if l then 6 else 10)
    (fun l s => by split_ifs; exacts [by norm_num, by fin_cases s <;> norm_num]) (fun l _ => by split_ifs <;> norm_num) (fun l => by split_ifs <;> norm_num) fun _ _ => True)) id {false, true} compt t = {false, true} := by
  refine suffering_against_floor (fun _ _ => trivial) (iff_of_true (rights _ _) (rights _ _)) ((two_suffering _ _).2 ?_) (fun h => ?_) ((two_floor _ _).2 ⟨by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by linarith⟩) fun h => ?_
  · exact sup_of_le (fun s _ => by fin_cases s <;> norm_num) (fun s _ => by norm_num) (mem_univ 0) (by norm_num) (by norm_num)
  · obtain ⟨T, hT⟩ := (h.apply id chooser_id).exists
    rw [two_total, two_total] at hT; norm_num at hT
  · have := ((two_floor _ _).1 h).1; norm_num at this; linarith

noncomputable abbrev ward : Table Bool 0 := two (1 / 2) (by norm_num) (by norm_num) (fun l s => if l then 6 else ![0, 10] s) (fun _ _ => 0) (fun l => if l then 8 else 10)
    (fun l s => by split_ifs; exacts [by norm_num, by fin_cases s <;> norm_num]) (fun _ _ => le_rfl) (fun l => by split_ifs <;> norm_num) fun _ _ => True

theorem ward_kind {t : ℝ} (ht : 0 < t) (ht' : t ≤ 6) : (¬ (mk ward).Prefers true false ∧ ¬ (mk ward).Prefers false true) ∧ OrderOfDecision (mk ward) id {true, false} compt t = {true} := by
  have low : ∀ t : ℝ, 0 < t → ¬ Floor (mk ward) t false := fun t ht h => by
    have := ((two_floor _ _).1 h).1; norm_num at this; linarith
  have high : ∀ t : ℝ, t ≤ 6 → Floor (mk ward) t true := fun t ht => (two_floor _ _).2 ⟨by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by linarith⟩
  refine ⟨⟨fun h => ?_, not_preferred (high 6 le_rfl) (low 6 (by norm_num))⟩, alone_in_goods (fun _ _ => trivial) (fun _ _ => trivial) (iff_of_true (rights _ _) (rights _ _)) rfl (high t ht') (low t ht)⟩
  obtain ⟨T, hT⟩ := (h.apply id chooser_id).exists
  rw [two_total, two_total] at hT; norm_num at hT

end Example

end Lex.LowestSpared
