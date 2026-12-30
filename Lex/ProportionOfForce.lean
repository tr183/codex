import Lex.GoodsAndPain
import Lex.OrderOnForce

namespace Lex.ProportionOfForce

open Finset FiniteLots Contract AttackersLoss ForceFormula OrderOnForce

section Axioms

variable {W : World} {C : Contract W}

theorem in_bad_hands {b : W.Being} (hb : W.actor b) :
    0 < C.pBad b / ∑ s ∈ C.states, C.prob s ∧ (BadMinority C → C.pBad b / ∑ s ∈ C.states, C.prob s < 1 / 2) := by
  obtain ⟨⟨s, -⟩, -⟩ := C.bad_possible b hb
  exact ⟨div_pos (pBad_pos (C := C) hb) (sum_pos (fun s _ => C.prob_pos s) ⟨s, C.mem_states s⟩), fun h => h.share_lt_half hb⟩

def Wrongly (N : NeededForce C) (P B : C.Law) (s : C.State) : Prop := ∃ b, ¬ N.attacks P s b ∧ C.welfare P s b < C.welfare B s b

open Classical in

noncomputable def wrongShare (N : NeededForce C) (P B : C.Law) : ℝ := (∑ s ∈ C.states with Wrongly N P B s, C.prob s) / ∑ s ∈ C.states, C.prob s

end Axioms

section Model

open Lex.Checks.TwoOffices (world)

structure Alarm where
  f : ℝ
  A : ℝ
  ε : ℝ
  hits : Bool
  hf : 0 ≤ f
  hA : 0 < A
  hε : 0 < ε

variable (D : Alarm)

def Alarm.h : ℝ := if D.hits = true then D.f else 0

theorem Alarm.h_nonneg : 0 ≤ D.h := by unfold Alarm.h; split_ifs; exacts [D.hf, le_rfl]

noncomputable def veil : Assemble.Veil world where
  State := Fin 5 × Bool
  states := univ
  prob s := if s.2 = true then D.ε else 1
  prob_pos := fun s => by split_ifs; exacts [D.hε, one_pos]
  bad s b := b = s.1
  some_bad s := ⟨s.1, rfl⟩
  some_good s := ⟨s.1 + 1, trivial, fun h => absurd (left_eq_add.1 (Eq.symm h)) (by decide)⟩
  bad_possible b _ := ⟨⟨((b : Fin 5), false), rfl⟩, ⟨((b : Fin 5) + 1, false), fun h => absurd (left_eq_add.1 h) (by decide)⟩⟩
  animal_lower b _ hb _ := by apply le_of_lt; change Fin 5 at b; fin_cases b <;> simp [Checks.TwoOffices.kindT] at hb

noncomputable def lev (l : Bool) (s : Fin 5 × Bool) (b : Fin 5) : ℝ :=
  if l = true then (if s.2 = true ∧ b = s.1 + 2 then - D.h else 0) else if s.2 = false ∧ b = s.1 + 1 then - D.A else 0

noncomputable abbrev con : Contract world :=
  Assemble.assemble Bool Set.univ (veil D) (Assemble.Economy.table (lev D) fun _ _ _ h => absurd trivial h) (N := Assemble.Institutions.basic fun l _ _ => l = true)

noncomputable def needed : NeededForce (con D) where
  attacks _ s b := s.2 = false ∧ b = s.1
  loss l s b := if l = true ∧ s.2 = false ∧ b = s.1 then D.f else 0
  pain l s b := if l = true ∧ s.2 = false ∧ b = s.1 then D.f else 0
  pain_nonneg l s b := by split_ifs; exacts [D.hf, le_rfl]
  pain_le _ _ _ := le_rfl
  loss_only l s b h := ite_eq_right fun h' => h h'.2

theorem sum_five (g : Fin 5 → ℝ) (i : Fin 5) (a c : ℝ) (φ : ℝ → ℝ) (j : Fin 5) (h : ∀ b, g b = if b = i + j then a else c) :
    ∑ b, φ (g b) = φ a + 4 * φ c := by
  rw [← Finset.add_sum_erase univ (fun b => φ (g b)) (mem_univ (i + j))]
  have e : ∀ b ∈ univ.erase (i + j), φ (g b) = φ c := fun b hb => by rw [h, ite_eq_right (ne_of_mem_erase hb)]
  rw [sum_congr rfl e, sum_const, card_erase_of_mem (mem_univ _), h, ite_eq_left rfl]
  simp

theorem lots : OnLots (con D) ((con D).welfare true) ((con D).welfare false) univ ![5, 5 * D.ε] ![0, 0 - D.h] ![0 - D.A, 0] := by
  refine ⟨fun _ => 1, fun _ φ => (20 + 20 * D.ε) * φ 0, Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ => ?_⟩⟩
  have e : ∀ l : Bool, valueP (con D) T φ ((con D).welfare l) = ∑ i : Fin 5, ∑ k : Bool, (if k = true then D.ε else 1) * ∑ b : Fin 5, φ (lev D l (i, k) b) := fun l => by
    unfold valueP
    rw [Checks.TwoOffices.upto_eq T]
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_)
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by
      show (if k = true then D.ε else 1) * 1 * φ (lev D l (i, k) b) = _
      rw [mul_one]
  have c : ∀ _i : Fin 5, ∑ _b : Fin 5, φ 0 = 5 * φ 0 := fun _ => by simp
  constructor
  · rw [e]
    have h1 : ∀ i : Fin 5, ∑ b : Fin 5, φ (lev D true (i, true) b) = φ (0 - D.h) + 4 * φ 0 := fun i => sum_five _ i _ _ φ 2 fun b => by simp [lev]
    have h2 : ∀ i : Fin 5, ∑ b : Fin 5, φ (lev D true (i, false) b) = 5 * φ 0 := fun i => by rw [← c i]; exact sum_congr rfl fun b _ => by simp [lev]
    simp only [Fintype.sum_bool, h1, h2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sum_const, card_univ, Fintype.card_fin, ite_true, Bool.false_eq_true, ite_false]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  · rw [e]
    have h1 : ∀ i : Fin 5, ∑ b : Fin 5, φ (lev D false (i, false) b) = φ (0 - D.A) + 4 * φ 0 := fun i => sum_five _ i _ _ φ 1 fun b => by simp [lev]
    have h2 : ∀ i : Fin 5, ∑ b : Fin 5, φ (lev D false (i, true) b) = 5 * φ 0 := fun i => by rw [← c i]; exact sum_congr rfl fun b _ => by simp [lev]
    simp only [Fintype.sum_bool, h1, h2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sum_const, card_univ, Fintype.card_fin, ite_true, Bool.false_eq_true, ite_false]
    simp only [nsmul_eq_mul]
    push_cast
    ring

theorem weight : ∑ s ∈ (con D).states, (con D).prob s = 5 * (1 + D.ε) := by
  refine (Fintype.sum_prod_type _).trans ?_
  show ∑ _i : Fin 5, ∑ k : Bool, (if k = true then D.ε else 1) = _
  simp
  ring

theorem minority : BadMinority (con D) := by
  classical
  refine ⟨fun b _ => ?_⟩
  change Fin 5 at b
  rw [weight]
  have e : (con D).pBad b = 1 + D.ε := by
    unfold Contract.pBad
    rw [sum_filter]
    refine (Fintype.sum_prod_type _).trans ?_
    have h : ∀ i : Fin 5, ∑ k : Bool, (if (con D).bad (i, k) b then (con D).prob (i, k) else 0) = if i = b then 1 + D.ε else 0 := fun i => by
      by_cases hb : i = b
      · rw [ite_eq_left hb, Fintype.sum_bool, ite_eq_left (show (con D).bad (i, true) b from hb.symm), ite_eq_left (show (con D).bad (i, false) b from hb.symm)]
        show (if true = true then D.ε else 1) + (if false = true then D.ε else 1) = _
        simp
        ring
      · have hn : ∀ k, ¬ (con D).bad (i, k) b := fun k h => hb (Eq.symm h)
        rw [ite_eq_right hb, Fintype.sum_bool, ite_eq_right (hn true), ite_eq_right (hn false), add_zero]
    rw [sum_congr rfl fun i _ => h i]
    simp
  rw [e]
  linarith [D.hε]

theorem permission_iff : (con D).Superior true false ↔ Lighter (5 * D.ε) D.h 5 D.A :=
  (FiniteLots.superior_iff (lots D)).trans (level_sup (by norm_num) (mul_pos (by norm_num) D.hε) D.h_nonneg D.hA.le)

theorem ban_iff : (con D).Superior false true ↔ Lighter 5 D.A (5 * D.ε) D.h :=
  (FiniteLots.superior_iff (lots D).symm).trans (level_sup' (by norm_num) (mul_pos (by norm_num) D.hε) D.h_nonneg D.hA.le)

theorem no_limit_from_axioms {f A : ℝ} (hf : 0 ≤ f) (hA : 0 < A) : ∃ (C : Contract world) (N : NeededForce C) (P B : C.Law), BadMinority C ∧ P ∈ C.feasible ∧ B ∈ C.feasible ∧
    (∀ s b, N.attacks P s b → C.bad s b ∧ N.loss P s b = f) ∧ (∃ s b, N.attacks P s b) ∧ (∀ s b, C.welfare B s b ≤ C.welfare P s b) ∧ C.Superior P B := by
  let D : Alarm := ⟨f, A, 1, false, hf, hA, one_pos⟩
  have h0 : D.h = 0 := rfl
  refine ⟨con D, needed D, true, false, minority D, trivial, trivial, fun s b h => ⟨h.2, ite_eq_left ⟨rfl, h⟩⟩, ⟨((0 : Fin 5), false), (0 : Fin 5), rfl, rfl⟩, fun s b => ?_, ?_⟩
  · show lev D false s b ≤ lev D true s b
    unfold lev
    rw [h0]
    simp only [neg_zero, ite_self, ite_true, Bool.false_eq_true, ite_false]
    split_ifs
    exacts [neg_nonpos.2 hA.le, le_rfl]
  · rw [permission_iff, h0]
    unfold Lighter
    rw [mul_zero]
    exact ⟨hA.le, by positivity, Or.inl hA⟩

theorem no_least_share {f A δ : ℝ} (hf : 0 < f) (hA : 0 < A) (hδ : 0 < δ) : ∃ (C : Contract world) (N : NeededForce C) (P B : C.Law), BadMinority C ∧ P ∈ C.feasible ∧ B ∈ C.feasible ∧
    0 < wrongShare N P B ∧ wrongShare N P B < δ ∧ ¬ C.Superior B P := by
  classical
  let ε : ℝ := min δ (A / f) / 2
  have hm : 0 < min δ (A / f) := lt_min hδ (div_pos hA hf)
  have hε : 0 < ε := half_pos hm
  let D : Alarm := ⟨f, A, ε, true, hf.le, hA, hε⟩
  have h0 : D.h = f := rfl
  have key : wrongShare (needed D) true false = ε / (1 + ε) := by
    unfold wrongShare
    rw [weight]
    have h1 : ∀ s, Wrongly (needed D) true false s ↔ s.2 = true := fun s => by
      obtain ⟨i, k⟩ := s
      constructor
      · rintro ⟨b, -, hb⟩
        by_contra hk
        replace hb : lev D true (i, k) b < lev D false (i, k) b := hb
        rw [Bool.not_eq_true] at hk
        change k = false at hk
        subst hk
        simp only [lev, Bool.false_eq_true, false_and, ite_false, ite_true, true_and] at hb
        have hA' : 0 < D.A := hA
        split_ifs at hb <;> linarith
      · intro hk
        change k = true at hk
        subst hk
        refine ⟨(i + 2 : Fin 5), fun h => absurd (show true = false from h.1) (by decide), ?_⟩
        show lev D true (i, true) (i + 2) < lev D false (i, true) (i + 2)
        simp [lev, h0, hf]
    rw [sum_filter, sum_congr rfl fun s _ => by rw [if_congr (h1 s) rfl rfl]]
    have h2 : ∑ s : Fin 5 × Bool, (if s.2 = true then (if s.2 = true then ε else 1) else 0) = 5 * ε := by
      rw [Fintype.sum_prod_type]
      simp
    refine (congrArg (· / _) h2).trans ?_
    show 5 * ε / (5 * (1 + ε)) = _
    rw [mul_div_mul_left _ _ (by norm_num)]
  refine ⟨con D, needed D, true, false, minority D, trivial, trivial, ?_, ?_, ?_⟩
  · rw [key]; positivity
  · rw [key]
    calc ε / (1 + ε) ≤ ε := div_le_self hε.le (by linarith)
      _ < min δ (A / f) := half_lt_self hm
      _ ≤ δ := min_le_left _ _
  · rw [ban_iff, h0]
    rintro ⟨-, h2, -⟩
    have h3 : ε * f < A := by
      have h4 : ε < A / f := (half_lt_self hm).trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ hf] at h4
    have h5 : 5 * A ≤ 5 * ε * f := h2
    linarith

end Model

variable {e v m f A x z u k : ℝ}

theorem cautious_bars (hs : 0 < e + v) (h1 : x - f < k) (h2 : k ≤ x - A) (hA : 0 ≤ A) :
    ∑ i, who e v m i * min (allowed x x z f i) k < ∑ i, who e v m i * min (barred x x z A i) k := by
  simp only [Fin.sum_univ_four, who, barred, allowed, Matrix.cons_val]
  rw [min_eq_right (show k ≤ x by linarith), min_eq_left h1.le, min_eq_right h2]
  have := mul_lt_mul_of_pos_left h1 hs
  linarith

theorem limit_iff (hs : 0 < e + v) : ∑ i, who e v m i * barred x x z A i ≤ ∑ i, who e v m i * allowed x x z f i ↔ f ≤ (1 - e + m) / (e + v) * A := by
  rw [total_iff, div_mul_eq_mul_div, le_div_iff₀ hs, mul_comm f]

theorem limit_between (he : 0 ≤ e) (hv : 0 ≤ v) (hu : e + v = u) (h0 : 0 < u) : (1 - u + m) / u ≤ (1 - e + m) / (e + v) ∧ (1 - e + m) / (e + v) ≤ (1 + m) / u := by
  rw [hu]
  exact ⟨div_le_div_of_nonneg_right (by linarith) h0.le, div_le_div_of_nonneg_right (by linarith) h0.le⟩

theorem limit_tenth : (1 - 1 / 10 + 0 : ℝ) / (1 / 10 + 0) = 9 ∧ (1 - 0 + 0 : ℝ) / (0 + 1 / 10) = 10 ∧ (1 - 1 / 20 + 0 : ℝ) / (1 / 20 + 1 / 20) = 19 / 2 := by norm_num

theorem barred_of_share (he : 0 ≤ e) (he1 : 0 < 1 - e + m) (h0 : 0 < u) (hu : u ≤ e + v) (hA : 0 < A) (hAf : A ≤ f) (h : (1 + m) * A ≤ u * f) :
    Weak univ (who e v m) (barred x x z A) (allowed x x z f) := by
  have hf := hA.trans_le hAf
  refine (barred_iff_level (h0.trans_le hu) he1 hf hA).2 ⟨hAf, ?_⟩
  calc (1 - e + m) * A ≤ (1 + m) * A := mul_le_mul_of_nonneg_right (by linarith) hA.le
    _ ≤ u * f := h
    _ ≤ (e + v) * f := mul_le_mul_of_nonneg_right hu hf.le

theorem barred_of_error (hv : 0 ≤ v) (he1 : 0 < 1 - e + m) (h0 : 0 < u) (hu : u ≤ e) (hA : 0 < A) (hAf : A ≤ f) (h : (1 - u + m) * A ≤ u * f) :
    Weak univ (who e v m) (barred x x z A) (allowed x x z f) := by
  have hf := hA.trans_le hAf
  refine (barred_iff_level (by linarith) he1 hf hA).2 ⟨hAf, ?_⟩
  calc (1 - e + m) * A ≤ (1 - u + m) * A := mul_le_mul_of_nonneg_right (by linarith) hA.le
    _ ≤ u * f := h
    _ ≤ (e + v) * f := mul_le_mul_of_nonneg_right (by linarith) hf.le

theorem shot_shares (he : 0 ≤ e) (he1 : e < 1) :
    (1 / 2283 ≤ e + v → Weak univ (who e v 0) (barred x x z (1 / 10000)) (allowed x x z shot)) ∧
    (1 / 114 ≤ e + v → Weak univ (who e v 0) (barred x x z (1 / 500)) (allowed x x z shot)) ∧
    (1 / 7 ≤ e + v → Weak univ (who e v 0) (barred x x z (561 / 17791)) (allowed x x z shot)) ∧
    (1 / 6 ≤ e + v → Weak univ (who e v 0) (barred x x z (35 / 1000)) (allowed x x z shot)) ∧
    (1 / 4 ≤ e + v → Weak univ (who e v 0) (barred x x z (16 / 300)) (allowed x x z shot)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    exact barred_of_share he (by linarith) (by norm_num [shot]) h (by norm_num [shot]) (by norm_num [shot]) (by norm_num [shot])

theorem court_error : (∀ e v : ℝ, 41 / 1000 ≤ e → e < 1 → 0 ≤ v → Weak univ (who e v 0) (barred x x z (1 / 10000)) (allowed x x z shot) ∧ Weak univ (who e v 0) (barred x x z (1 / 500)) (allowed x x z shot)) ∧
    ∀ A ∈ ({561 / 17791, 35 / 1000, 16 / 300} : Set ℝ), ¬ Weak univ (who (41 / 1000) 0 0) (allowed x x z shot) (barred x x z A) ∧ ¬ Weak univ (who (41 / 1000) 0 0) (barred x x z A) (allowed x x z shot) := by
  refine ⟨fun e v h h1 hv => ⟨?_, ?_⟩, fun A hA => ?_⟩
  · exact barred_of_error hv (by linarith) (by norm_num [shot]) h (by norm_num [shot]) (by norm_num [shot]) (by norm_num [shot])
  · exact barred_of_error hv (by linarith) (by norm_num [shot]) h (by norm_num [shot]) (by norm_num [shot]) (by norm_num [shot])
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl <;> exact divided (by norm_num [shot]) (by norm_num [shot]) (by norm_num [shot]) (by norm_num [shot]) (by norm_num [shot])

end Lex.ProportionOfForce
