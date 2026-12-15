import Lex.Revision.JointWeights
import Lex.ModelPriors

open Finset

namespace Lex.Revision.RejectionChoice

open Lex Lex.Revision.JointWeights

section Abstract

variable {L Θ Φ : Type*} [Fintype Θ] [Fintype Φ]

def RobustRival (E : Set L) (v : L → Θ → Φ → ℝ) (b : L) : Prop :=
  ∃ a ∈ E, (∀ θ φ, v b θ φ ≤ v a θ φ) ∧ ∃ θ φ, v b θ φ < v a θ φ

def SupAt (π : Θ → ℝ) (v : L → Θ → Φ → ℝ) (a b : L) : Prop :=
  (∀ φ, ∑ θ, π θ * v b θ φ ≤ ∑ θ, π θ * v a θ φ) ∧ ∃ φ, ∑ θ, π θ * v b θ φ < ∑ θ, π θ * v a θ φ

def EveryPrior (E : Set L) (v : L → Θ → Φ → ℝ) (b : L) : Prop :=
  ∀ π : Θ → ℝ, (∀ θ, 0 < π θ) → ∑ θ, π θ = 1 → ∃ a ∈ E, SupAt π v a b

def JointRejects (E : Set L) (v : L → Θ → Φ → ℝ) (b : L) : Prop :=
  ∀ w : Θ × Φ → ℝ, (∀ k, 0 < w k) → ∃ a ∈ E, 0 < ∑ k, w k * (v a k.1 k.2 - v b k.1 k.2)

def RobustRivalDraws [Fintype L] (v : L → Θ → Φ → ℝ) (b : L) : Prop :=
  ∃ μ : L → ℝ, (∀ l, 0 ≤ μ l) ∧ ∑ l, μ l = 1 ∧ (∀ θ φ, v b θ φ ≤ ∑ l, μ l * v l θ φ) ∧
    ∃ θ φ, v b θ φ < ∑ l, μ l * v l θ φ

noncomputable def regret [Fintype L] (v : L → Θ → Φ → ℝ) (l : L) (θ : Θ) (φ : Φ) : ℝ :=
  (⨆ a, v a θ φ) - v l θ φ

noncomputable def maxRegret [Fintype L] (v : L → Θ → Φ → ℝ) (l : L) : ℝ := ⨆ k : Θ × Φ, regret v l k.1 k.2

def RegretRejects [Fintype L] (v : L → Θ → Φ → ℝ) (b : L) : Prop := ∃ a, maxRegret v a < maxRegret v b

theorem robust_imp_everyPrior {E : Set L} {v : L → Θ → Φ → ℝ} {b : L} (h : RobustRival E v b) :
    EveryPrior E v b := by
  obtain ⟨a, ha, hw, θ0, φ0, hlt⟩ := h
  intro π hπ _
  refine ⟨a, ha, fun φ => Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hw θ φ) (hπ θ).le, φ0, ?_⟩
  exact Finset.sum_lt_sum (fun θ _ => mul_le_mul_of_nonneg_left (hw θ φ0) (hπ θ).le)
    ⟨θ0, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt (hπ θ0)⟩

theorem robust_imp_joint {E : Set L} {v : L → Θ → Φ → ℝ} {b : L} (h : RobustRival E v b) :
    JointRejects E v b := by
  obtain ⟨a, ha, hw, θ0, φ0, hlt⟩ := h
  intro w hw'
  refine ⟨a, ha, Finset.sum_pos' (fun k _ => mul_nonneg (hw' k).le (sub_nonneg.2 (hw k.1 k.2))) ?_⟩
  exact ⟨(θ0, φ0), Finset.mem_univ _, mul_pos (hw' _) (sub_pos.2 hlt)⟩

theorem nonneg_of_pos_weights {κ : Type*} [Fintype κ] (g : κ → ℝ)
    (h : ∀ w : κ → ℝ, (∀ k, 0 < w k) → 0 ≤ ∑ k, w k * g k) (k0 : κ) : 0 ≤ g k0 := by
  classical
  by_contra hneg
  push_neg at hneg
  set T := ∑ k, |g k| with hT
  set c := T / (-g k0) + 1 with hc
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hc0 : 0 < c := by
    have : 0 ≤ T / (-g k0) := div_nonneg hT0 (by linarith)
    linarith
  have h1 := h (fun k => 1 + if k = k0 then c else 0) fun k => by
    split_ifs <;> linarith
  have e : ∑ k, (1 + if k = k0 then c else 0) * g k = ∑ k, g k + c * g k0 := by
    simp [add_mul, Finset.sum_add_distrib, ite_mul]
  rw [e] at h1
  have hle : ∑ k, g k ≤ T := Finset.sum_le_sum fun k _ => le_abs_self _
  have hg0 : g k0 ≠ 0 := hneg.ne
  have hcg : c * g k0 = -T + g k0 := by
    rw [hc]
    field_simp
  linarith

theorem exists_pos_of_sum_pos {κ : Type*} [Fintype κ] (g : κ → ℝ) (h : 0 < ∑ k, g k) : ∃ k, 0 < g k := by
  by_contra hno
  push_neg at hno
  exact absurd h (not_lt.2 (Finset.sum_nonpos fun k _ => hno k))

theorem not_supAt_self (π : Θ → ℝ) (v : L → Θ → Φ → ℝ) (b : L) : ¬ SupAt π v b b :=
  fun ⟨_, _, h⟩ => lt_irrefl _ h

theorem pair_rules_agree [Nonempty Θ] (v : L → Θ → Φ → ℝ) (a b : L) :
    (RobustRival {a, b} v b ↔ EveryPrior {a, b} v b) ∧ (RobustRival {a, b} v b ↔ JointRejects {a, b} v b) := by
  have hrob : RobustRival {a, b} v b ↔ (∀ θ φ, v b θ φ ≤ v a θ φ) ∧ ∃ θ φ, v b θ φ < v a θ φ := by
    constructor
    · rintro ⟨x, hx, hw, θ, φ, hlt⟩
      rcases hx with rfl | hx
      · exact ⟨hw, θ, φ, hlt⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact absurd hlt (lt_irrefl _)
    · rintro h
      exact ⟨a, Set.mem_insert _ _, h⟩
  refine ⟨⟨robust_imp_everyPrior, fun h => hrob.2 ?_⟩, ⟨robust_imp_joint, fun h => hrob.2 ?_⟩⟩
  ·
    have hsup : ∀ π : Θ → ℝ, (∀ θ, 0 < π θ) → ∑ θ, π θ = 1 → SupAt π v a b := by
      intro π hπ h1
      obtain ⟨x, hx, hs⟩ := h π hπ h1
      rcases hx with rfl | hx
      · exact hs
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact absurd hs (not_supAt_self π v x)
    have hweak : ∀ θ φ, v b θ φ ≤ v a θ φ := by
      intro θ φ
      have hw' : ∀ w : Θ → ℝ, (∀ θ, 0 < w θ) → 0 ≤ ∑ θ, w θ * (v a θ φ - v b θ φ) := by
        intro w hw
        set Z := ∑ θ, w θ with hZ
        have hZ0 : 0 < Z := Finset.sum_pos (fun θ _ => hw θ) Finset.univ_nonempty
        have hs : ∑ θ, w θ / Z * v b θ φ ≤ ∑ θ, w θ / Z * v a θ φ := (hsup (fun θ => w θ / Z)
          (fun θ => div_pos (hw θ) hZ0) (by rw [← Finset.sum_div, ← hZ, div_self hZ0.ne'])).1 φ
        have e : ∀ l, ∑ θ, w θ / Z * v l θ φ = (∑ θ, w θ * v l θ φ) / Z := fun l => by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun θ _ => by ring
        rw [e, e, div_le_div_iff_of_pos_right hZ0] at hs
        simp only [mul_sub, Finset.sum_sub_distrib]
        linarith
      have h0 : 0 ≤ v a θ φ - v b θ φ := nonneg_of_pos_weights (fun θ => v a θ φ - v b θ φ) hw' θ
      linarith
    refine ⟨hweak, ?_⟩
    set N : ℝ := (Fintype.card Θ : ℝ) with hN
    have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
    obtain ⟨φ, hφ⟩ := (hsup (fun _ => 1 / N) (fun _ => div_pos one_pos hN0)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]; exact mul_one_div_cancel hN0.ne')).2
    by_contra hno
    push_neg at hno
    exact absurd hφ (not_lt.2 (Finset.sum_le_sum fun θ _ =>
      le_of_eq (by rw [le_antisymm (hweak θ φ) (hno θ φ)])))
  ·
    have hpos : ∀ w : Θ × Φ → ℝ, (∀ k, 0 < w k) → 0 < ∑ k, w k * (v a k.1 k.2 - v b k.1 k.2) := by
      intro w hw
      obtain ⟨x, hx, hs⟩ := h w hw
      rcases hx with rfl | hx
      · exact hs
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        simp at hs
    refine ⟨fun θ φ => ?_, ?_⟩
    · have h0 : 0 ≤ v a θ φ - v b θ φ := nonneg_of_pos_weights (fun k : Θ × Φ => v a k.1 k.2 - v b k.1 k.2)
        (fun w hw => (hpos w hw).le) (θ, φ)
      linarith
    · obtain ⟨k, hk⟩ := exists_pos_of_sum_pos (fun k : Θ × Φ => v a k.1 k.2 - v b k.1 k.2)
        (by simpa using hpos (fun _ => 1) fun _ => one_pos)
      have hk' : 0 < v a k.1 k.2 - v b k.1 k.2 := hk
      exact ⟨k.1, k.2, by linarith⟩

theorem robustDraws_iff_joint [Fintype L] (v : L → Θ → Φ → ℝ) (b : L) :
    RobustRivalDraws v b ↔ JointRejects Set.univ v b := by
  let v' : L → Θ × Φ → ℝ := fun l k => v l k.1 k.2
  have h1 : RobustRivalDraws v b ↔ ∃ μ, MixDominates v' b μ := by
    constructor
    · rintro ⟨μ, h0, hs, hw, θ, φ, hlt⟩
      exact ⟨μ, h0, hs, fun k => hw k.1 k.2, (θ, φ), hlt⟩
    · rintro ⟨μ, h0, hs, hw, k, hlt⟩
      exact ⟨μ, h0, hs, fun θ φ => hw (θ, φ), k.1, k.2, hlt⟩
  have h2 : JointRejects Set.univ v b ↔ ¬ JointSurvives v' b := by
    constructor
    · rintro h ⟨w, hw, hneg⟩
      obtain ⟨a, -, ha⟩ := h w hw
      exact absurd (hneg a) (not_le.2 ha)
    · intro h w hw
      by_contra hno
      push_neg at hno
      exact h ⟨w, hw, fun a => hno a (Set.mem_univ a)⟩
  rw [h1, h2, not_jointSurvives_iff]

end Abstract

section Choosers

open ModelCertify ModelPriors

variable {n : ℕ} {L : Type*}

def RobustRivalC (E : Set L) (v : L → Fin n → (ℝ → ℝ) → ℝ) (b : L) : Prop := ∃ a ∈ E, Certified (v a) (v b)

def DrawRivalC [Fintype L] (E : Set L) (v : L → Fin n → (ℝ → ℝ) → ℝ) (b : L) : Prop :=
  ∃ μ : L → ℝ, (∀ l, 0 ≤ μ l) ∧ (∀ l ∉ E, μ l = 0) ∧ ∑ l, μ l = 1 ∧
    Certified (fun m φ => ∑ l, μ l * v l m φ) (v b)

theorem not_mem_pair {a b x : L} (ha : x ≠ a) (hb : x ≠ b) : x ∉ ({a, b} : Set L) := by
  rintro (h | h)
  · exact ha h
  · exact hb h

theorem pair_rules_agree_choosers [Fintype L] (hn : 0 < n) (v : L → Fin n → (ℝ → ℝ) → ℝ) {a b : L} (hab : a ≠ b) :
    (RobustRivalC {a, b} v b ↔ Certified (v a) (v b)) ∧ (RejectedEvery {a, b} v b ↔ Certified (v a) (v b)) ∧
      (DrawRivalC {a, b} v b ↔ Certified (v a) (v b)) := by
  classical
  have hself : ¬ Certified (v b) (v b) := fun h => by
    obtain ⟨_, _, _, _, hlt⟩ := (certified_iff _ _).1 h
    exact lt_irrefl _ hlt
  refine ⟨⟨?_, fun h => ⟨a, Set.mem_insert _ _, h⟩⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, h⟩
    rcases hx with rfl | hx
    · exact h
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact absurd h hself
  · intro h
    rw [certified_iff_fullSupport hn]
    intro π hπ hpos
    obtain ⟨x, hx, hs⟩ := h π hπ hpos
    rcases hx with rfl | hx
    · exact hs
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact absurd hs (superiorAt_irrefl _ _)
  · exact fun h => certified_rejectedEvery (Set.mem_insert _ _) h
  · rintro ⟨μ, h0, hout, h1, hc⟩
    have hsum : ∀ m φ, ∑ l, μ l * v l m φ = μ a * v a m φ + μ b * v b m φ := fun m φ =>
      Fintype.sum_eq_add a b hab fun x hx => by rw [hout x (not_mem_pair hx.1 hx.2), zero_mul]
    have hab1 : μ a + μ b = 1 := by
      rw [← h1]; exact (Fintype.sum_eq_add a b hab fun x hx => hout x (not_mem_pair hx.1 hx.2)).symm
    obtain ⟨hw, m0, φ0, hφ0, hlt⟩ := (certified_iff _ _).1 hc
    simp only [hsum] at hw hlt
    have hμb : μ b = 1 - μ a := by linarith
    rw [hμb] at hw hlt
    have hpa : 0 < μ a := by
      by_contra hle
      push_neg at hle
      have : μ a = 0 := le_antisymm hle (h0 a)
      rw [this] at hlt
      linarith
    refine (certified_iff _ _).2 ⟨fun m φ hφ => ?_, m0, φ0, hφ0, ?_⟩
    · have := hw m φ hφ
      nlinarith
    · nlinarith
  · intro h
    refine ⟨fun l => if l = a then 1 else 0, fun l => by dsimp only; split_ifs <;> norm_num, fun l hl => ?_, by simp, ?_⟩
    · dsimp only
      rw [if_neg (fun e : l = a => hl (e ▸ Set.mem_insert _ _))]
    · simpa [ite_mul] using h

end Choosers

section Reviewer

open ModelCertify ModelPriors

noncomputable def val9 (c : Fin 3 → ℝ) (φ : ℝ → ℝ) : ℝ := (c 0 * φ 0 + c 1 * φ 1 + c 2 * φ 2) / 9

noncomputable def rev08 : Fin 3 → Fin 2 → (ℝ → ℝ) → ℝ :=
  ![fun _ => val9 ![3, 4, 2], ![val9 ![2, 3, 4], val9 ![3, 6, 0]], ![val9 ![5, 0, 4], val9 ![0, 9, 0]]]

theorem min01 : min (0 : ℝ) 1 = 0 := min_eq_left zero_le_one
theorem min11 : min (1 : ℝ) 1 = 1 := min_self 1
theorem min21 : min (2 : ℝ) 1 = 1 := min_eq_right (by norm_num)

theorem chooser_three {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ φ 2 - φ 1 ∧ φ 2 - φ 1 ≤ φ 1 - φ 0 := by
  refine ⟨sub_nonneg.2 (hφ.1 (by norm_num)), ?_⟩
  have := hφ.2.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [smul_eq_mul] at this
  linarith

theorem three_level_gap (φ : ℝ → ℝ) (c c' : Fin 3 → ℝ) (hs : c 0 + c 1 + c 2 = c' 0 + c' 1 + c' 2) :
    val9 c φ - val9 c' φ =
      ((φ 1 - φ 0) - (φ 2 - φ 1)) * (val9 c (fun w => min w 1) - val9 c' (fun w => min w 1)) +
        (φ 2 - φ 1) * (val9 c id - val9 c' id) := by
  simp only [val9, id, min01, min11, min21]
  linear_combination (φ 0 / 9) * hs

theorem rev08_everyPrior : RejectedEvery Set.univ rev08 0 := by
  intro π hπ hpos
  have hsum : π 0 + π 1 = 1 := by simpa [Fin.sum_univ_two] using hπ.2
  have h0 := hpos 0
  have h1 := hpos 1
  have e : π 1 = 1 - π 0 := by linarith
  rcases le_or_gt (2 / 5) (π 0) with hp | hp
  · refine ⟨1, trivial, fun φ hφ => ?_, fun w => min w 1, chooser_min 1, ?_⟩
    · obtain ⟨d2, d12⟩ := chooser_three hφ
      simp [priorValue, rev08, Fin.sum_univ_two, val9, e]
      nlinarith [mul_nonneg h0.le (sub_nonneg.2 d12), mul_nonneg (by linarith : (0 : ℝ) ≤ 5 * π 0 - 2) d2]
    · norm_num [priorValue, rev08, Fin.sum_univ_two, val9, e, min01, min11, min21]
      linarith
  · refine ⟨2, trivial, fun φ hφ => ?_, id, chooser_id, ?_⟩
    · obtain ⟨d2, d12⟩ := chooser_three hφ
      simp [priorValue, rev08, Fin.sum_univ_two, val9, e]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 - 5 * π 0) (sub_nonneg.2 d12),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - π 0) d2]
    · norm_num [priorValue, rev08, Fin.sum_univ_two, val9, e]
      linarith

theorem rev08_not_robust : ¬ RobustRivalC Set.univ rev08 0 := by
  rintro ⟨l, -, h⟩
  obtain ⟨hw, m, φ, -, hlt⟩ := (certified_iff _ _).1 h
  fin_cases l
  · exact lt_irrefl _ hlt
  · have := hw 1 id chooser_id
    norm_num [rev08, val9] at this
  · have := hw 0 (fun w => min w 1) (chooser_min 1)
    norm_num [rev08, val9, min01, min11, min21] at this

theorem rev08_no_draw : ¬ DrawRivalC Set.univ rev08 0 := by
  rintro ⟨μ, h0, -, h1, hc⟩
  obtain ⟨hw, m, φ, -, hlt⟩ := (certified_iff _ _).1 hc
  have hA := hw 0 (fun w => min w 1) (chooser_min 1)
  have hB := hw 1 id chooser_id
  norm_num [rev08, val9, Fin.sum_univ_three, min01, min11, min21] at hA hB h1
  have hx := h0 1
  have hy := h0 2
  have e1 : μ 1 = 0 := by linarith
  have e2 : μ 2 = 0 := by linarith
  have e0 : μ 0 = 1 := by linarith
  simp [Fin.sum_univ_three, e0, e1, e2] at hlt

def rev08Coord : Fin 3 → Fin 4 → ℝ := ![![6, 8, 6, 8], ![7, 11, 6, 6], ![4, 8, 9, 9]]

theorem rev08Coord_eq (l : Fin 3) :
    rev08Coord l = ![9 * rev08 l 0 (fun w => min w 1), 9 * rev08 l 0 id, 9 * rev08 l 1 (fun w => min w 1),
      9 * rev08 l 1 id] := by
  funext k
  fin_cases l <;> fin_cases k <;> norm_num [rev08Coord, rev08, val9, min01, min11, min21]

theorem rev08_weights :
    ∑ k, ![(4 : ℝ), 1, 1, 4] k * (rev08Coord 1 k - rev08Coord 0 k) = -1 ∧
      ∑ k, ![(4 : ℝ), 1, 1, 4] k * (rev08Coord 2 k - rev08Coord 0 k) = -1 := by
  norm_num [Fin.sum_univ_four, rev08Coord]

theorem rev08_jointSurvives : JointSurvives rev08Coord 0 := by
  refine ⟨![4, 1, 1, 4], fun k => by fin_cases k <;> norm_num, fun l => ?_⟩
  fin_cases l <;> norm_num [Fin.sum_univ_four, rev08Coord]

theorem rev08_no_mixture : ¬ ∃ μ, MixDominates rev08Coord 0 μ :=
  (joint_weights_iff rev08Coord 0).2 rev08_jointSurvives

end Reviewer

section Codex

open ModelCertify ModelPriors

theorem codex_draw_rejects :
    Certified (fun m φ => (review 1 m φ + review 2 m φ) / 2) (review 0) := by
  rw [certified_iff]
  refine ⟨fun m φ hφ => ?_, 0, id, chooser_id, ?_⟩
  · obtain ⟨b0, b6, b1, b8⟩ := chooser_bounds hφ
    fin_cases m <;> norm_num [review, pair] <;> linarith
  · norm_num [review, pair]

theorem codex_drawRival : DrawRivalC Set.univ review 0 := by
  refine ⟨![0, 1 / 2, 1 / 2], fun l => by fin_cases l <;> norm_num, fun l hl => absurd (Set.mem_univ l) hl, ?_, ?_⟩
  · norm_num [Fin.sum_univ_three]
  · have h := codex_draw_rejects
    have e : (fun m φ => ∑ l, (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) l * review l m φ) =
        fun m φ => (review 1 m φ + review 2 m φ) / 2 := by
      funext m φ
      simp [Fin.sum_univ_three]
      ring
    rw [e]
    exact h

end Codex

end Lex.Revision.RejectionChoice
