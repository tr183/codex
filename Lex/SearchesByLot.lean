import Lex.CoreOD
import Lex.ExchangeMoves
import Lex.Policing

namespace Lex.SearchesByLot

open Finset FiniteLots ExchangeMoves MinCascade

def wt : Fin 5 → ℝ := ![2, 1, 2, 2, 2]

noncomputable def lev (a c : ℝ) (g : ℝ → ℝ) (t : ℝ) : Fin 5 → ℝ := ![0, -(a * t), -(1 - t), -(c * t), -g t]

theorem wt_pos : ∀ i ∈ (univ : Finset (Fin 5)), 0 < wt i := by intro i _; fin_cases i <;> simp [wt]

theorem sum_lev (f : Fin 5 → ℝ) : ∑ i, wt i * f i = 2 * f 0 + f 1 + 2 * f 2 + 2 * f 3 + 2 * f 4 := by
  rw [Fin.sum_univ_five]; simp [wt]

def Beats (a c : ℝ) (g : ℝ → ℝ) (t t' : ℝ) : Prop := Sup univ wt (lev a c g t) (lev a c g t')

def Left (a c : ℝ) (g : ℝ → ℝ) : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ t' ∈ Set.Icc (0 : ℝ) 1, ¬ Beats a c g t' t}

theorem not_beats_of_lower {x y : Fin 5 → ℝ} {k : ℝ} (hy : ∀ i, k ≤ y i) {j : Fin 5} (hj : x j < k) : ¬ Sup univ wt x y := by
  intro h
  have h1 := (weak_iff_caps.1 h.1) k
  have h2 : ∑ i, wt i * min (x i) k < ∑ i, wt i * min (y i) k :=
    sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (by rw [min_eq_right (hy i)]; exact min_le_right _ _) (wt_pos i hi).le)
      ⟨j, mem_univ j, mul_lt_mul_of_pos_left (by rw [min_eq_right (hy j)]; exact min_lt_of_left_lt hj) (wt_pos j (mem_univ j))⟩
  linarith

theorem not_beats_of_total {x y : Fin 5 → ℝ} (h : ∑ i, wt i * x i < ∑ i, wt i * y i) : ¬ Sup univ wt x y :=
  fun hs => absurd hs.1.mean (not_le.2 h)

theorem total (a c : ℝ) (g : ℝ → ℝ) (t : ℝ) : ∑ i, wt i * lev a c g t i = -(a * t) - 2 * (1 - t) - 2 * (c * t) - 2 * g t := by
  rw [sum_lev]; simp [lev]; ring

section Deep

variable {g : ℝ → ℝ}

theorem deep_beaten (hq : g (1 / 4) ≤ 3 / 4) (hg : ∀ t, 1 / 4 < t → t ≤ 1 → g (1 / 4) - g t ≤ (t - 1 / 4) / 2) {t : ℝ} (h : 1 / 4 < t) (h1 : t ≤ 1) : Beats 3 1 g (1 / 4) t := by
  refine capped_sup (m := -(3 / 4)) (fun i hi => (wt_pos i hi).le) (fun i _ hi => ?_) ?_ ⟨1, mem_univ _, wt_pos 1 (mem_univ _), ?_⟩
  · fin_cases i <;> simp [lev] at hi ⊢ <;> linarith
  · rw [sum_lev, sum_lev]
    have e1 : max (lev 3 1 g t 1 - lev 3 1 g (1 / 4) 1) 0 = 0 := max_eq_right (by simp [lev]; linarith)
    have e2 : max (lev 3 1 g t 2 - lev 3 1 g (1 / 4) 2) 0 = t - 1 / 4 := by rw [max_eq_left (by simp [lev]; linarith)]; simp [lev]
    have e3 : max (lev 3 1 g t 3 - lev 3 1 g (1 / 4) 3) 0 = 0 := max_eq_right (by simp [lev]; linarith)
    have e4 : max (lev 3 1 g t 4 - lev 3 1 g (1 / 4) 4) 0 ≤ (t - 1 / 4) / 2 := max_le (by simp only [lev]; simp; linarith [hg t h h1]) (by linarith)
    have e0 : max (lev 3 1 g t 0 - lev 3 1 g (1 / 4) 0) 0 = 0 := max_eq_right (by simp [lev])
    have f1 : min (lev 3 1 g (1 / 4) 1) (-(3 / 4)) - min (lev 3 1 g t 1) (-(3 / 4)) = 3 * (t - 1 / 4) := by
      rw [min_eq_right (by simp [lev]; norm_num), min_eq_left (by simp [lev]; linarith)]; simp [lev]; ring
    rw [e0, e1, e2, e3]
    have := le_max_left (min (lev 3 1 g (1 / 4) 1) (-(3 / 4)) - min (lev 3 1 g t 1) (-(3 / 4))) 0
    have h0 := fun i => le_max_right (min (lev 3 1 g (1 / 4) i) (-(3 / 4)) - min (lev 3 1 g t i) (-(3 / 4))) (0 : ℝ)
    linarith [h0 0, h0 2, h0 3, h0 4]
  · simp [lev]; intro h'; linarith

theorem deep_survivors (h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t ∧ g t ≤ t) (hg : ∀ t, 1 / 4 < t → t ≤ 1 → g (1 / 4) - g t ≤ (t - 1 / 4) / 2)
    (hl : ∀ t t', 0 ≤ t → t < t' → t' ≤ 1 → g t - g t' ≤ t' - t) : Left 3 1 g = Set.Icc 0 (1 / 4) := by
  have hq : g (1 / 4) ≤ 3 / 4 := by linarith [(h0 (1 / 4) (by norm_num)).2]
  ext t
  constructor
  · rintro ⟨⟨ht0, ht1⟩, h⟩
    exact ⟨ht0, not_lt.1 fun hlt => h (1 / 4) (by norm_num) (deep_beaten hq hg hlt ht1)⟩
  · rintro ⟨ht0, ht⟩
    refine ⟨⟨ht0, by linarith⟩, fun t' ⟨h0', h1'⟩ => ?_⟩
    rcases lt_trichotomy t' t with hlt | rfl | hlt
    · refine not_beats_of_lower (k := -(1 - t)) (fun i => ?_) (j := 2) (by simp [lev]; linarith)
      have := (h0 t ⟨ht0, by linarith⟩).2
      fin_cases i <;> simp [lev] <;> linarith
    · exact not_sup_self
    · refine not_beats_of_total ?_
      rw [total, total]
      linarith [hl t t' ht0 hlt h1']

theorem deep_all : Left 3 1 (fun t => t) = Set.Icc 0 (1 / 4) :=
  deep_survivors (fun _ h => ⟨h.1, le_rfl⟩) (fun t h _ => by linarith) (fun t t' _ h _ => by linarith)

theorem deep_stop : Left 3 1 (fun t => t * (1 - t)) = Set.Icc 0 (1 / 4) :=
  deep_survivors (fun t h => ⟨mul_nonneg h.1 (by linarith [h.2]), by nlinarith [h.1]⟩) (fun t h h1 => by nlinarith) (fun t t' h0 h h1 => by nlinarith)

end Deep

noncomputable def by4 (t : ℝ) : ℝ := t * (1 - t) / 4

theorem shallow_beaten {t : ℝ} (h0 : 0 ≤ t) (h : t < 5 / 11) : Beats (6 / 5) (1 / 4) by4 (5 / 11) t := by
  refine capped_sup (m := -(6 / 11)) (fun i hi => (wt_pos i hi).le) (fun i _ hi => ?_) ?_ ⟨2, mem_univ _, wt_pos 2 (mem_univ _), ?_⟩
  · fin_cases i <;> simp [lev, by4] at hi ⊢ <;> norm_num at hi ⊢
  · rw [sum_lev, sum_lev]
    have e0 : max (lev (6 / 5) (1 / 4) by4 t 0 - lev (6 / 5) (1 / 4) by4 (5 / 11) 0) 0 = 0 := max_eq_right (by simp [lev])
    have e1 : max (lev (6 / 5) (1 / 4) by4 t 1 - lev (6 / 5) (1 / 4) by4 (5 / 11) 1) 0 = 6 / 5 * (5 / 11 - t) := by
      rw [max_eq_left (by simp [lev]; linarith)]; simp [lev]; ring
    have e2 : max (lev (6 / 5) (1 / 4) by4 t 2 - lev (6 / 5) (1 / 4) by4 (5 / 11) 2) 0 = 0 := max_eq_right (by simp [lev]; linarith)
    have e3 : max (lev (6 / 5) (1 / 4) by4 t 3 - lev (6 / 5) (1 / 4) by4 (5 / 11) 3) 0 = 1 / 4 * (5 / 11 - t) := by
      rw [max_eq_left (by simp [lev]; linarith)]; simp [lev]; ring
    have e4 : max (lev (6 / 5) (1 / 4) by4 t 4 - lev (6 / 5) (1 / 4) by4 (5 / 11) 4) 0 ≤ 3 / 22 * (5 / 11 - t) :=
      max_le (by simp [lev, by4]; nlinarith) (by linarith)
    have f2 : min (lev (6 / 5) (1 / 4) by4 (5 / 11) 2) (-(6 / 11)) - min (lev (6 / 5) (1 / 4) by4 t 2) (-(6 / 11)) = 5 / 11 - t := by
      rw [min_eq_right (by simp [lev]; norm_num), min_eq_left (by simp [lev]; linarith)]; simp [lev]; ring
    rw [e0, e1, e2, e3]
    have := le_max_left (min (lev (6 / 5) (1 / 4) by4 (5 / 11) 2) (-(6 / 11)) - min (lev (6 / 5) (1 / 4) by4 t 2) (-(6 / 11))) 0
    have h0 := fun i => le_max_right (min (lev (6 / 5) (1 / 4) by4 (5 / 11) i) (-(6 / 11)) - min (lev (6 / 5) (1 / 4) by4 t i) (-(6 / 11))) (0 : ℝ)
    linarith [h0 0, h0 1, h0 3, h0 4]
  · simp [lev]; intro h'; linarith

theorem shallow_survivors : Left (6 / 5) (1 / 4) by4 = Set.Icc (5 / 11) 1 := by
  ext t
  constructor
  · rintro ⟨⟨ht0, ht1⟩, h⟩
    exact ⟨not_lt.1 fun hlt => h (5 / 11) (by norm_num) (shallow_beaten ht0 hlt), ht1⟩
  · rintro ⟨ht, ht1⟩
    refine ⟨⟨by linarith, ht1⟩, fun t' ⟨h0', h1'⟩ => ?_⟩
    rcases lt_trichotomy t' t with hlt | rfl | hlt
    · refine not_beats_of_total ?_
      rw [total, total]; unfold by4
      nlinarith
    · exact not_sup_self
    · refine not_beats_of_lower (k := -(6 / 5 * t)) (fun i => ?_) (j := 1) (by simp [lev]; linarith)
      fin_cases i <;> simp [lev, by4] <;> nlinarith

theorem kept_eq {S : Set ℝ} {Suff Fl : ℝ → Prop} (h : ∀ t ∈ S, Suff t) :
    undom [Suff, fun _ => True, fun _ => True, Fl] S = {t | t ∈ S ∧ ((∃ t' ∈ S, Fl t') → Fl t)} := by
  ext t
  constructor
  · rintro ⟨ht, hd⟩
    refine ⟨ht, fun ⟨t', ht', hf⟩ => ?_⟩
    by_contra hn
    refine hd t' ht' ⟨fun P hP _ => ?_, Fl, by simp, hf, hn⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    exacts [h t' ht', trivial, trivial, hf]
  · rintro ⟨ht, hf⟩
    refine ⟨ht, fun t' ht' ⟨_, P, hP, hP', hn⟩ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    exacts [hn (h t ht), hn trivial, hn trivial, hn (hf ⟨t', ht', hP'⟩)]

def Suffering (a c : ℝ) (g : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ t' ∈ Left a c g, Sup univ wt (fun i => min (lev a c g t' i) 0) (fun i => min (lev a c g t i) 0) → Weak univ wt (lev a c g t) (lev a c g t')

noncomputable def lowest (a t : ℝ) : ℝ := if t = 0 then -1 else -a

theorem suffering_all {a c : ℝ} {g : ℝ → ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t) {t : ℝ} (ht : t ∈ Left a c g) : Suffering a c g t := by
  intro t' ht' hs
  have e : ∀ s ∈ Set.Icc (0 : ℝ) 1, (fun i => min (lev a c g s i) 0) = lev a c g s := fun s hs => funext fun i => min_eq_left (by
    have h1 := mul_nonneg ha hs.1; have h2 := mul_nonneg hc hs.1; have h3 := hg s hs; have h4 := hs.2
    fin_cases i <;> simp [lev] <;> linarith)
  rw [e t' ht'.1, e t ht.1] at hs
  exact absurd hs (ht.2 t' ht'.1)

def kept (a c : ℝ) (g : ℝ → ℝ) : Set ℝ := undom [Suffering a c g, fun _ => True, fun _ => True, fun t => -1 ≤ lowest a t] (Left a c g)

theorem lowest_le {a : ℝ} (ha : 1 ≤ a) (t : ℝ) : lowest a t ≤ -1 := by unfold lowest; split_ifs <;> linarith

theorem deep_kept {g : ℝ → ℝ} (h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t) (hJ : Left 3 1 g = Set.Icc 0 (1 / 4)) : kept 3 1 g = {0} := by
  unfold kept
  rw [kept_eq fun t ht => suffering_all (by norm_num) (by norm_num) h0 ht, hJ]
  ext t
  constructor
  · rintro ⟨_, h⟩
    have := h ⟨0, by norm_num, by simp [lowest]⟩
    by_contra hne
    rw [lowest, ite_eq_right (show ¬ t = 0 from hne)] at this
    norm_num at this
  · rintro rfl
    exact ⟨by norm_num, fun _ => by simp [lowest]⟩

theorem deep_kept_all : kept 3 1 (fun t => t) = {0} := deep_kept (fun _ h => h.1) deep_all
theorem deep_kept_stop : kept 3 1 (fun t => t * (1 - t)) = {0} := deep_kept (fun t h => mul_nonneg h.1 (by linarith [h.2])) deep_stop

theorem shallow_kept : kept (6 / 5) (1 / 4) by4 = Set.Icc (5 / 11) 1 := by
  unfold kept
  rw [kept_eq fun t ht => suffering_all (by norm_num) (by norm_num) (fun s hs => by unfold by4; nlinarith [hs.1, hs.2]) ht, shallow_survivors]
  ext t
  refine ⟨fun h => h.1, fun h => ⟨h, fun ⟨t', ht', hf⟩ => ?_⟩⟩
  rw [lowest, ite_eq_right (by linarith [ht'.1])] at hf
  norm_num at hf

noncomputable def raw (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * φ 0 + (t * φ (-(6 / 5)) + (1 - t) * φ 0) + 2 * (((1 - t) * φ (-1) + t * φ 0) + (t * φ (-(1 / 4)) + (1 - t) * φ 0) + (t * (1 - t) * φ (-(1 / 4)) + (1 - t * (1 - t)) * φ 0))

def RawBeats (t t' : ℝ) : Prop := (∀ φ, Chooser φ → raw φ t' ≤ raw φ t) ∧ ∃ φ, Chooser φ ∧ raw φ t' < raw φ t

theorem raw_none_beaten {t t' : ℝ} : ¬ RawBeats t' t := by
  rintro ⟨h, φ, _, hs⟩
  rcases lt_trichotomy t' t with hlt | rfl | hlt
  · have := h _ (chooser_min (-(1 / 4)))
    unfold raw at this
    norm_num at this
    linarith
  · exact lt_irrefl _ hs
  · have := h _ (chooser_min (-1))
    unfold raw at this
    norm_num at this
    linarith

theorem raw_kept : undom [fun t => ∀ t' ∈ Set.Icc (0 : ℝ) 1, RawBeats t' t → ∀ φ, Chooser φ → raw φ t' ≤ raw φ t, fun _ => True, fun _ => True, fun t => -1 ≤ lowest (6 / 5) t]
    {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ t' ∈ Set.Icc (0 : ℝ) 1, ¬ RawBeats t' t} = {0} := by
  rw [kept_eq fun t _ t' _ h => absurd h raw_none_beaten]
  ext t
  constructor
  · rintro ⟨_, h⟩
    have := h ⟨0, ⟨by norm_num, fun _ _ => raw_none_beaten⟩, by simp [lowest]⟩
    by_contra hne
    rw [lowest, ite_eq_right (show ¬ t = 0 from hne)] at this
    norm_num at this
  · rintro rfl
    exact ⟨⟨by norm_num, fun _ _ => raw_none_beaten⟩, fun _ => by simp [lowest]⟩

open Policing.Models in

theorem ends_are_the_models (l : Bool) :
    (wSV l (0, ()) 0 = lev 3 1 (fun t => t) (if l then 1 else 0) 0 ∧ wSV l (0, ()) 1 = lev 3 1 (fun t => t) (if l then 1 else 0) 1 ∧
      wSV l (1, ()) 2 = lev 3 1 (fun t => t) (if l then 1 else 0) 2 ∧ wSV l (1, ()) 1 = lev 3 1 (fun t => t) (if l then 1 else 0) 3 ∧ wSV l (1, ()) 0 = lev 3 1 (fun t => t) (if l then 1 else 0) 4) ∧
    (wSS l (0, ()) 0 = lev (6 / 5) (1 / 4) (fun t => t / 4) (if l then 1 else 0) 0 ∧ wSS l (0, ()) 1 = lev (6 / 5) (1 / 4) (fun t => t / 4) (if l then 1 else 0) 1 ∧
      wSS l (1, ()) 2 = lev (6 / 5) (1 / 4) (fun t => t / 4) (if l then 1 else 0) 2 ∧ wSS l (1, ()) 1 = lev (6 / 5) (1 / 4) (fun t => t / 4) (if l then 1 else 0) 3 ∧
      wSS l (1, ()) 0 = lev (6 / 5) (1 / 4) (fun t => t / 4) (if l then 1 else 0) 4) := by
  cases l <;> simp [wSV, wSS, lev]; norm_num [Fin.ext_iff]

end Lex.SearchesByLot
