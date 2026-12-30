import Lex.CriminalProcedure
import Lex.Adjudication
import Lex.ExchangeMoves

namespace Lex.SecondLook

open Finset Contract FiniteLots

section Look

variable {W : World} {C : Contract W} {E X : Type} [DecidableEq E] [Fintype E] [DecidableEq X] (T : DueProcess.Trial C E)
  (f : E → X) (φ : ℝ → ℝ)

def firstOnly (q : Finset X) : Finset E := univ.filter fun e => f e ∈ q

theorem second_look (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) (q : Finset X) :
    ∀ᶠ n in Filter.atTop, C.value n φ (T.law (firstOnly f q)) ≤ C.value n φ (T.law (T.ruleAt (T.tOf φ))) :=
  T.ruleAt_best h₁ h₂ _

theorem second_look_iff : (∃ q : Finset X, T.gain φ (firstOnly f q) = T.gain φ (T.thr φ)) ↔
    ¬ ∃ e e', f e = f e' ∧ 0 < T.net φ e ∧ T.net φ e' < 0 := by
  constructor
  · rintro ⟨q, hq⟩ ⟨e, e', hf, h1, h2⟩
    have hopt := (DueProcess.optimal_iff (T.net φ) (firstOnly f q)).1 fun r' => by
      have := DueProcess.sum_le_sum_pos (T.net φ) r'
      exact this.trans hq.ge
    have h3 := (mem_filter.1 (hopt.1 e h1)).2
    exact hopt.2 e' h2 (mem_filter.2 ⟨mem_univ _, hf ▸ h3⟩)
  · intro h
    refine ⟨(univ.filter fun e => 0 < T.net φ e).image f, le_antisymm (DueProcess.sum_le_sum_pos _ _) ?_⟩
    refine (DueProcess.optimal_iff (T.net φ) _).2 ⟨fun e he => ?_, fun e he hm => ?_⟩ _
    · exact mem_filter.2 ⟨mem_univ _, mem_image_of_mem f (mem_filter.2 ⟨mem_univ _, he⟩)⟩
    · obtain ⟨e', he', hf⟩ := mem_image.1 (mem_filter.1 hm).2
      exact h ⟨e', e, hf, (mem_filter.1 he').2, he⟩

theorem second_look_iff_posterior (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) :
    (∃ q : Finset X, T.gain φ (firstOnly f q) = T.gain φ (T.thr φ)) ↔
      ¬ ∃ e e', f e = f e' ∧ 0 < T.pG e + T.pI e ∧ 0 < T.pG e' + T.pI e' ∧ T.tOf φ < T.post e ∧ T.post e' < T.tOf φ := by
  rw [second_look_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨e, e', hf, h1, h2⟩
    have p1 := T.possible_of_pos h₁ h₂ h1
    have p2 := T.possible_of_neg h₁ h₂ h2
    exact ⟨e, e', hf, p1, p2, (DueProcess.post_iff h₁ h₂ p1).1 h1, (DueProcess.post_iff_neg h₁ h₂ p2).1 h2⟩
  · rintro ⟨e, e', hf, p1, p2, h1, h2⟩
    exact ⟨e, e', hf, (DueProcess.post_iff h₁ h₂ p1).2 h1, (DueProcess.post_iff_neg h₁ h₂ p2).2 h2⟩

theorem look_worth [Fintype X] : ∃ q : Finset X, (∀ q', T.gain φ (firstOnly f q') ≤ T.gain φ (firstOnly f q)) ∧
    T.gain φ (T.thr φ) - T.gain φ (firstOnly f q) =
      ∑ x, min (∑ e ∈ univ.filter (fun e => f e = x), max (T.net φ e) 0)
        (∑ e ∈ univ.filter (fun e => f e = x), max (-T.net φ e) 0) := by
  set N : X → ℝ := fun x => ∑ e ∈ univ.filter (fun e => f e = x), T.net φ e with hN
  have hg : ∀ q : Finset X, T.gain φ (firstOnly f q) = ∑ x ∈ q, N x := fun q => by
    unfold DueProcess.Trial.gain firstOnly
    rw [hN, ← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun e => f e ∈ q) (t := q) (g := f)
      fun e he => (mem_filter.1 he).2]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩
  refine ⟨univ.filter fun x => 0 < N x, fun q' => ?_, ?_⟩
  · rw [hg, hg]; exact DueProcess.sum_le_sum_pos N q'
  · have h1 : T.gain φ (T.thr φ) = ∑ x, ∑ e ∈ univ.filter (fun e => f e = x), max (T.net φ e) 0 := by
      rw [Finset.sum_fiberwise]
      unfold DueProcess.Trial.gain DueProcess.Trial.thr
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with h
      · exact (max_eq_left h.le).symm
      · exact (max_eq_right (not_lt.1 h)).symm
    have h2 : ∑ x ∈ univ.filter (fun x => 0 < N x), N x = ∑ x, max (N x) 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with h
      · exact (max_eq_left h.le).symm
      · exact (max_eq_right (not_lt.1 h)).symm
    rw [h1, hg, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h3 : N x = ∑ e ∈ univ.filter (fun e => f e = x), max (T.net φ e) 0 -
        ∑ e ∈ univ.filter (fun e => f e = x), max (-T.net φ e) 0 := by
      rw [hN, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases le_total (T.net φ e) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    rw [h3]
    rcases le_total (∑ e ∈ univ.filter (fun e => f e = x), max (T.net φ e) 0)
      (∑ e ∈ univ.filter (fun e => f e = x), max (-T.net φ e) 0) with h | h
    · rw [max_eq_right (by linarith), min_eq_left h]; ring
    · rw [max_eq_left (by linarith), min_eq_right h]; ring

end Look

theorem lay_lowers_iff_mixture {εP εM k₀ k₁ r π β : ℝ} (hk : k₀ < k₁) (hπ : π < 1) (hβ : 0 < β) :
    εM + ((1 - r) * k₀ + r * k₁) * π * β < εP + ((1 - r) * k₀ + r * k₁) * β ↔
      ((εM - εP) / ((1 - π) * β) - k₀) / (k₁ - k₀) < r := by
  have h1 : 0 < (1 - π) * β := mul_pos (by linarith) hβ
  have h2 : ((εM - εP) / ((1 - π) * β) - k₀) / (k₁ - k₀) < r ↔ εM - εP < (r * (k₁ - k₀) + k₀) * ((1 - π) * β) := by
    rw [div_lt_iff₀ (by linarith), sub_lt_iff_lt_add, div_lt_iff₀ h1]
  rw [Adjudication.lay_lowers_iff, h2]
  constructor <;> intro h <;> nlinarith

theorem lay_numbers (r : ℝ) :
    (1 / 100 : ℝ) + ((1 - r) * (1 / 1000) + r * (4 / 5)) * (1 / 10) * (1 / 2) < 0 + ((1 - r) * (1 / 1000) + r * (4 / 5)) * (1 / 2) ↔
      191 / 7191 < r := by
  rw [lay_lowers_iff_mixture (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem waiting_iff {r q l v c : ℝ} : (1 - r) * q * v - c ≤ (1 - r) * (q * (1 - l) * v - c) ↔ (1 - r) * q * l * v ≤ r * c := by
  constructor <;> intro h <;> nlinarith

theorem disclosure_iff {p H k z : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hk : 0 ≤ k) :
    Weak univ ![p, 1 - p] ![z - k, z - k] ![z - H, z] ↔ k ≤ p * H := by
  constructor
  · intro h
    have := h.mean
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    nlinarith
  · intro h
    refine ExchangeMoves.exchange_weak (fun i _ => by fin_cases i <;> simp <;> linarith) (fun i _ j _ => ?_) ?_
    · fin_cases i <;> fin_cases j <;> simp <;> intros <;> constructor <;> linarith
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith

namespace Example

open CriminalProcedure

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

def seen (e : Fin 3) : Bool := e ≠ 2

theorem look_matters :
    ¬ ∃ q : Finset Bool, (dj1 (kd := kd) (hna := hna)).gain id (firstOnly seen q) =
      (dj1 (kd := kd) (hna := hna)).gain id ((dj1 (kd := kd) (hna := hna)).thr id) := by
  rw [second_look_iff, not_not]
  refine ⟨0, 1, rfl, ?_, ?_⟩
  · rw [djT_net]; norm_num
  · rw [djT_net]; norm_num

theorem costs_pos : 0 < (dj1 (kd := kd) (hna := hna)).cost₁ id ∧ 0 < (dj1 (kd := kd) (hna := hna)).cost₂ id := by
  refine ⟨?_, ?_⟩
  · rw [djT_cost₁]; norm_num
  · rw [djT_cost₂]; norm_num

theorem crosses : ∃ e e' : Fin 3, seen e = seen e' ∧ (dj1 (kd := kd) (hna := hna)).tOf id < (dj1 (kd := kd) (hna := hna)).post e ∧
    (dj1 (kd := kd) (hna := hna)).post e' < (dj1 (kd := kd) (hna := hna)).tOf id := by
  have h := mt (second_look_iff_posterior (dj1 (kd := kd) (hna := hna)) seen id costs_pos.1 costs_pos.2).2 look_matters
  obtain ⟨e, e', h1, -, -, h2, h3⟩ := not_not.1 h
  exact ⟨e, e', h1, h2, h3⟩

example : ∑ x : Bool, min
      (∑ e ∈ univ.filter (fun e => seen e = x), max ((dj1 (kd := kd) (hna := hna)).net id e) 0)
      (∑ e ∈ univ.filter (fun e => seen e = x), max (-(dj1 (kd := kd) (hna := hna)).net id e) 0) = 2 := by
  have h1 : univ.filter (fun e => seen e = true) = ({0, 1} : Finset (Fin 3)) := by decide
  have h2 : univ.filter (fun e => seen e = false) = ({2} : Finset (Fin 3)) := by decide
  rw [Fintype.sum_bool, h1, h2]
  simp only [djT_net, Finset.sum_pair (show (0 : Fin 3) ≠ 1 by decide), Finset.sum_singleton]
  norm_num [Fin.ext_iff]

theorem confession : (4 / 5 : ℝ) * (95 / 100) / (4 / 5 * (95 / 100) + 1 / 5 * (1 / 10)) = 38 / 39 ∧
    (4 / 5 : ℝ) * (5 / 100) / (4 / 5 * (5 / 100) + 1 / 5 * (9 / 10)) = 2 / 11 := by norm_num

example : (191 / 7191 : ℝ) < 1 / 30 ∧ (1 - 1 / 2) * (1 / 2) * (1 / 2) * 4 ≤ 1 / 2 * (1 : ℝ) ∧
    Weak univ ![1 / 2, 1 - 1 / 2] ![5 - 3, 5 - 3] ![5 - 10, 5] :=
  ⟨by norm_num, by norm_num, (disclosure_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)⟩

end Example

end Lex.SecondLook
