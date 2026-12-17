import Lex.Revision.RejectionChoice

open Finset

set_option linter.unusedSectionVars false

namespace Lex.MinimaxRegret

open Lex.Revision.RejectionChoice

variable {L Θ Φ : Type*} [Fintype L] [Fintype Θ] [Fintype Φ]

def rescale (α β : Θ → Φ → ℝ) (v : L → Θ → Φ → ℝ) : L → Θ → Φ → ℝ := fun l θ φ => α θ φ * v l θ φ + β θ φ

abbrev scale (α : Θ → Φ → ℝ) (v : L → Θ → Φ → ℝ) : L → Θ → Φ → ℝ := rescale α (fun _ _ => 0) v

def Twin (v : L → Θ → Φ → ℝ) (a b : L) : Prop := ∀ θ φ, v a θ φ = v b θ φ

theorem best_rescale [Nonempty L] {α : Θ → Φ → ℝ} (hα : ∀ θ φ, 0 ≤ α θ φ) (β : Θ → Φ → ℝ)
    (v : L → Θ → Φ → ℝ) (θ : Θ) (φ : Φ) :
    (⨆ a, rescale α β v a θ φ) = α θ φ * (⨆ a, v a θ φ) + β θ φ := by
  unfold rescale
  rw [Real.mul_iSup_of_nonneg (hα θ φ), ciSup_add (Set.finite_range _).bddAbove]

theorem regret_rescale [Nonempty L] {α : Θ → Φ → ℝ} (hα : ∀ θ φ, 0 ≤ α θ φ) (β : Θ → Φ → ℝ)
    (v : L → Θ → Φ → ℝ) (l : L) (θ : Θ) (φ : Φ) :
    regret (rescale α β v) l θ φ = α θ φ * regret v l θ φ := by
  unfold regret
  rw [best_rescale hα β v θ φ]
  unfold rescale
  ring

theorem regret_nonneg (v : L → Θ → Φ → ℝ) (l : L) (θ : Θ) (φ : Φ) : 0 ≤ regret v l θ φ :=
  sub_nonneg.2 (le_ciSup (f := fun a => v a θ φ) (Set.finite_range _).bddAbove l)

theorem regret_le_maxRegret (v : L → Θ → Φ → ℝ) (l : L) (θ : Θ) (φ : Φ) :
    regret v l θ φ ≤ maxRegret v l :=
  le_ciSup (f := fun k : Θ × Φ => regret v l k.1 k.2) (Set.finite_range _).bddAbove (θ, φ)

theorem maxRegret_le [Nonempty Θ] [Nonempty Φ] {v : L → Θ → Φ → ℝ} {l : L} {c : ℝ}
    (h : ∀ θ φ, regret v l θ φ ≤ c) : maxRegret v l ≤ c :=
  ciSup_le fun k => h k.1 k.2

theorem regret_le_of_le {v : L → Θ → Φ → ℝ} {a b : L} (h : ∀ θ φ, v b θ φ ≤ v a θ φ) (θ : Θ) (φ : Φ) :
    regret v a θ φ ≤ regret v b θ φ := by
  unfold regret
  linarith [h θ φ]

theorem maxRegret_le_of_le [Nonempty Θ] [Nonempty Φ] {v : L → Θ → Φ → ℝ} {a b : L}
    (h : ∀ θ φ, v b θ φ ≤ v a θ φ) : maxRegret v a ≤ maxRegret v b :=
  maxRegret_le fun θ φ => (regret_le_of_le h θ φ).trans (regret_le_maxRegret v b θ φ)

theorem maxRegret_twin [Nonempty Θ] [Nonempty Φ] {v : L → Θ → Φ → ℝ} {a b : L} (h : Twin v a b) :
    maxRegret v a = maxRegret v b :=
  le_antisymm (maxRegret_le_of_le fun θ φ => (h θ φ).ge) (maxRegret_le_of_le fun θ φ => (h θ φ).le)

theorem scale_le {α : Θ → Φ → ℝ} (hα : ∀ θ φ, 0 < α θ φ) {v : L → Θ → Φ → ℝ} {a b : L} {θ : Θ} {φ : Φ} :
    scale α v b θ φ ≤ scale α v a θ φ ↔ v b θ φ ≤ v a θ φ := by
  unfold scale rescale
  simp only [add_zero]
  exact mul_le_mul_iff_of_pos_left (hα θ φ)

theorem robustRival_twin {v : L → Θ → Φ → ℝ} {a b : L} (h : Twin v a b) :
    RobustRival Set.univ v a ↔ RobustRival Set.univ v b := by
  unfold RobustRival
  constructor
  · rintro ⟨c, hc, hw, θ, φ, hlt⟩
    exact ⟨c, hc, fun θ' φ' => (h θ' φ').symm ▸ hw θ' φ', θ, φ, (h θ φ).symm ▸ hlt⟩
  · rintro ⟨c, hc, hw, θ, φ, hlt⟩
    exact ⟨c, hc, fun θ' φ' => (h θ' φ') ▸ hw θ' φ', θ, φ, (h θ φ) ▸ hlt⟩

theorem choice_of_dominated [Nonempty Θ] [Nonempty Φ] {α : Θ → Φ → ℝ} (hα : ∀ θ φ, 0 < α θ φ)
    {v : L → Θ → Φ → ℝ} {a b : L} (h : ∀ θ φ, v b θ φ ≤ v a θ φ) :
    maxRegret (scale α v) a ≤ maxRegret (scale α v) b :=
  maxRegret_le_of_le fun _ _ => (scale_le hα).2 (h _ _)

theorem unrejected_iff [Nonempty Θ] [Nonempty Φ] (v : L → Θ → Φ → ℝ) (b : L) :
    ¬ RobustRival Set.univ v b ↔
      ∃ α : Θ → Φ → ℝ, (∀ θ φ, 0 < α θ φ) ∧ ¬ RegretRejects (scale α v) b ∧
        ∀ a, maxRegret (scale α v) a ≤ maxRegret (scale α v) b → Twin v a b := by
  classical
  have : Nonempty L := ⟨b⟩
  constructor
  · intro hb
    set R := regret v with hR
    let α : Θ → Φ → ℝ := fun θ φ =>
      if 0 < R b θ φ then 1 / R b θ φ else 1 + ∑ a, (if 0 < R a θ φ then 1 / R a θ φ else 0)
    have hsum : ∀ θ φ, 0 ≤ ∑ a, (if 0 < R a θ φ then 1 / R a θ φ else 0) := fun θ φ =>
      Finset.sum_nonneg fun a _ => by split_ifs with h <;> [exact (one_div_pos.2 h).le; exact le_rfl]
    have hαpos : ∀ θ φ, 0 < α θ φ := fun θ φ => by
      simp only [α]
      split_ifs with h
      · exact one_div_pos.2 h
      · linarith [hsum θ φ]
    have hRs : ∀ l θ φ, regret (scale α v) l θ φ = α θ φ * R l θ φ := fun l θ φ =>
      regret_rescale (fun θ φ => (hαpos θ φ).le) _ v l θ φ

    have hb1 : ∀ θ φ, α θ φ * R b θ φ ≤ 1 := fun θ φ => by
      simp only [α]
      split_ifs with h
      · rw [one_div, inv_mul_cancel₀ h.ne']
      · have h0 : R b θ φ = 0 := le_antisymm (not_lt.1 h) (regret_nonneg v b θ φ)
        rw [h0, mul_zero]; norm_num

    have hgt : ∀ a, ¬ Twin v a b → ∃ θ φ, 1 < α θ φ * R a θ φ := by
      intro a ha
      have hlt : ∃ θ φ, v a θ φ < v b θ φ := by
        by_contra hn
        push Not at hn
        unfold Twin at ha
        push Not at ha
        obtain ⟨θ, φ, hne⟩ := ha
        exact hb ⟨a, Set.mem_univ _, hn, θ, φ, lt_of_le_of_ne (hn θ φ) (Ne.symm hne)⟩
      obtain ⟨θ, φ, hθ⟩ := hlt
      have hRab : R b θ φ < R a θ φ := by
        simp only [hR, regret]
        linarith
      refine ⟨θ, φ, ?_⟩
      simp only [α]
      split_ifs with h
      · rw [one_div, inv_mul_eq_div, one_lt_div h]
        exact hRab
      · have hRa : 0 < R a θ φ := lt_of_le_of_lt (regret_nonneg v b θ φ) hRab
        have hterm : (if 0 < R a θ φ then 1 / R a θ φ else 0) ≤
            ∑ a', (if 0 < R a' θ φ then 1 / R a' θ φ else 0) :=
          Finset.single_le_sum (f := fun a' => if 0 < R a' θ φ then 1 / R a' θ φ else 0)
            (fun a' _ => by split_ifs with h' <;> [exact (one_div_pos.2 h').le; exact le_rfl])
            (Finset.mem_univ a)
        simp only [hRa, ↓reduceIte] at hterm
        have : (1 + 1 / R a θ φ) * R a θ φ ≤
            (1 + ∑ a', (if 0 < R a' θ φ then 1 / R a' θ φ else 0)) * R a θ φ :=
          mul_le_mul_of_nonneg_right (by linarith) hRa.le
        have e : (1 + 1 / R a θ φ) * R a θ φ = R a θ φ + 1 := by field_simp
        linarith
    have hmaxb : maxRegret (scale α v) b ≤ 1 := maxRegret_le fun θ φ => by rw [hRs]; exact hb1 θ φ
    have hmaxa : ∀ a, ¬ Twin v a b → 1 < maxRegret (scale α v) a := fun a ha => by
      obtain ⟨θ, φ, h⟩ := hgt a ha
      rw [← hRs] at h
      exact h.trans_le (regret_le_maxRegret _ a θ φ)
    have htwin : ∀ a, Twin v a b → Twin (scale α v) a b := fun a h θ φ => by
      simp only [scale, rescale, h θ φ]
    refine ⟨α, hαpos, ?_, fun a ha => ?_⟩
    · rintro ⟨a, ha⟩
      by_cases ht : Twin v a b
      · rw [maxRegret_twin (htwin a ht)] at ha
        exact lt_irrefl _ ha
      · linarith [hmaxa a ht]
    · by_contra ht
      linarith [hmaxa a ht]
  · rintro ⟨α, hα, -, htw⟩ ⟨a, -, hw, θ, φ, hlt⟩
    have := htw a (choice_of_dominated hα hw)
    exact (ne_of_lt hlt) (this θ φ).symm

theorem exists_unrejected_choice [Nonempty L] [Nonempty Θ] [Nonempty Φ] (v : L → Θ → Φ → ℝ)
    {α : Θ → Φ → ℝ} (hα : ∀ θ φ, 0 < α θ φ) :
    ∃ b, ¬ RobustRival Set.univ v b ∧ ¬ RegretRejects (scale α v) b := by
  classical
  obtain ⟨b₀, -, hb₀⟩ := Finset.exists_min_image Finset.univ (maxRegret (scale α v)) Finset.univ_nonempty
  set S := Finset.univ.filter fun l => maxRegret (scale α v) l ≤ maxRegret (scale α v) b₀ with hS
  have hne : S.Nonempty := ⟨b₀, by simp [hS]⟩
  obtain ⟨b, hbS, hbmax⟩ := Finset.exists_max_image S (fun l => ∑ θ, ∑ φ, v l θ φ) hne
  have hbm : maxRegret (scale α v) b ≤ maxRegret (scale α v) b₀ := (Finset.mem_filter.1 hbS).2
  refine ⟨b, ?_, ?_⟩
  · rintro ⟨a, -, hw, θ, φ, hlt⟩
    have haS : a ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, (choice_of_dominated hα hw).trans hbm⟩
    have h1 := hbmax a haS
    have h2 : ∑ θ, ∑ φ, v b θ φ < ∑ θ, ∑ φ, v a θ φ :=
      Finset.sum_lt_sum (fun θ' _ => Finset.sum_le_sum fun φ' _ => hw θ' φ')
        ⟨θ, Finset.mem_univ _, Finset.sum_lt_sum (fun φ' _ => hw θ φ') ⟨φ, Finset.mem_univ _, hlt⟩⟩
    linarith
  · rintro ⟨a, ha⟩
    linarith [hb₀ a (Finset.mem_univ _)]

theorem choice_every_scale_iff [Nonempty Θ] [Nonempty Φ] (v : L → Θ → Φ → ℝ) (b : L) :
    (∀ α : Θ → Φ → ℝ, (∀ θ φ, 0 < α θ φ) → ¬ RegretRejects (scale α v) b) ↔
      ¬ RobustRival Set.univ v b ∧ ∀ c, ¬ RobustRival Set.univ v c → Twin v b c := by
  have : Nonempty L := ⟨b⟩
  have hall : (∀ α : Θ → Φ → ℝ, (∀ θ φ, 0 < α θ φ) → ¬ RegretRejects (scale α v) b) →
      ∀ c, ¬ RobustRival Set.univ v c → Twin v b c := by
    intro h c hc
    obtain ⟨α, hα, -, htw⟩ := (unrejected_iff v c).1 hc
    refine htw b (not_lt.1 fun hlt => h α hα ⟨c, hlt⟩)
  constructor
  · intro h
    refine ⟨?_, hall h⟩
    obtain ⟨c, hc, -⟩ := exists_unrejected_choice v (α := fun _ _ => 1) fun _ _ => one_pos
    exact (robustRival_twin (hall h c hc)).not.2 hc
  · rintro ⟨-, htw⟩ α hα ⟨a, ha⟩
    obtain ⟨c, hc, hcmin⟩ := exists_unrejected_choice v hα
    have e : maxRegret (scale α v) b = maxRegret (scale α v) c :=
      maxRegret_twin fun θ φ => by simp only [scale, rescale, htw c hc θ φ]
    exact hcmin ⟨a, e ▸ ha⟩

end Lex.MinimaxRegret

#print axioms Lex.MinimaxRegret.regret_rescale
#print axioms Lex.MinimaxRegret.choice_of_dominated
#print axioms Lex.MinimaxRegret.unrejected_iff
#print axioms Lex.MinimaxRegret.exists_unrejected_choice
#print axioms Lex.MinimaxRegret.choice_every_scale_iff
